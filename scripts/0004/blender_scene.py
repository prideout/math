"""Render tubes and sheets to transparent PNGs. Run by generate_figures.py with
Blender in the background; the argument after -- is a JSON file."""

import json
import sys

import bmesh
import bpy
from mathutils import Vector


def linear(color):
    values = [int(color[i : i + 2], 16) / 255 for i in (1, 3, 5)]
    return [v / 12.92 if v <= 0.04045 else ((v + 0.055) / 1.055) ** 2.4 for v in values] + [1]


def material(color, roughness, alpha=1):
    result = bpy.data.materials.new(color)
    result.use_nodes = True
    shader = result.node_tree.nodes["Principled BSDF"]
    shader.inputs["Base Color"].default_value = linear(color)
    shader.inputs["Roughness"].default_value = roughness
    shader.inputs["Alpha"].default_value = alpha
    return result


def add(name, data, location=(0, 0, 0)):
    result = bpy.data.objects.new(name, data)
    result.location = location
    bpy.context.scene.collection.objects.link(result)
    return result


def tube(points, color, closed, radius):
    curve = bpy.data.curves.new("tube", "CURVE")
    curve.dimensions = "3D"
    curve.bevel_depth, curve.bevel_resolution = radius, 12
    spline = curve.splines.new("POLY")
    spline.points.add(len(points) - 1)
    for target, point in zip(spline.points, points):
        target.co = (*point, 1)
    spline.use_cyclic_u, spline.use_smooth = closed, True
    curve.use_fill_caps = not closed
    curve.materials.append(material(color, 0.3))
    return add("tube", curve)


def sheet(grid, color, alpha):
    n = len(grid[0])
    faces = [(i * n + j, i * n + j + 1, (i + 1) * n + j + 1, (i + 1) * n + j)
             for i in range(len(grid) - 1) for j in range(n - 1)]
    return surface([p for row in grid for p in row], faces, color, alpha)


def surface(points, faces, color, alpha):
    mesh = bpy.data.meshes.new("sheet")
    mesh.from_pydata(points, [], faces)
    # Weld points that coincide, such as the center of a disk.
    welded = bmesh.new()
    welded.from_mesh(mesh)
    bmesh.ops.remove_doubles(welded, verts=welded.verts, dist=1e-5)
    welded.to_mesh(mesh)
    welded.free()
    for face in mesh.polygons:
        face.use_smooth = True
    mesh.materials.append(material(color, 0.45, alpha))
    result = add("sheet", mesh)
    if alpha == 1:
        solid = result.modifiers.new("solid", "SOLIDIFY")
        solid.thickness, solid.offset = 0.025, 0
    return result


def light(location, size, energy):
    lamp = bpy.data.lights.new("light", "AREA")
    lamp.size, lamp.energy = size, energy
    add("light", lamp, location).rotation_euler = (-Vector(location)).to_track_quat("-Z", "Y").to_euler()


def main(job):
    bpy.ops.wm.read_factory_settings(use_empty=True)
    scene = bpy.context.scene
    key, rim, ambient = job.get("lights", (900, 60, 0.35))
    light((-4, 5, 6), 2, key)
    light((5, -4, 4), 4, rim)
    scene.world = bpy.data.worlds.new("world")
    scene.world.use_nodes = True
    scene.world.node_tree.nodes["Background"].inputs["Strength"].default_value = ambient
    scene.world.node_tree.nodes["Background"].inputs["Color"].default_value = (1, 1, 1, 1)
    camera = bpy.data.cameras.new("camera")
    camera.type, camera.ortho_scale = "ORTHO", job["extent"]
    scene.camera = add("camera", camera, (0, 0, 20))

    scene.render.engine = "CYCLES"
    cycles = bpy.context.preferences.addons["cycles"].preferences
    cycles.compute_device_type = "METAL"
    cycles.get_devices()
    for device in cycles.devices:
        device.use = device.type == "METAL"
    scene.cycles.device = "GPU"
    scene.cycles.samples, scene.cycles.use_denoising = job["samples"], True
    scene.render.film_transparent = True
    scene.render.resolution_x, scene.render.resolution_y = job["pixels"]
    scene.view_settings.view_transform = "Standard"  # keep the colors of the palette

    for panel in job["panels"]:
        objects = [tube(points, color, *(rest + [True, job["radius"]][len(rest):]))
                   for points, color, *rest in panel["tubes"]]
        objects += [sheet(grid, color, job.get("alpha", 1)) for grid, color in panel["sheets"]]
        objects += [surface(*mesh, job.get("alpha", 1)) for mesh in panel.get("meshes", [])]
        objects += [tube(points, color, False, 0.4 * job["radius"]) for points, color in panel.get("arcs", [])]
        scene.render.filepath = panel["output"]
        bpy.ops.render.render(write_still=True)
        for item in objects:
            bpy.data.objects.remove(item)


if __name__ == "__main__":
    with open(sys.argv[sys.argv.index("--") + 1], encoding="utf-8") as file:
        main(json.load(file))
