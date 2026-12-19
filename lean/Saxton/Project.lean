import Saxton.Form

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem rem_un (a : Pt K V) : remove a un = 0 := by ext;simp [remove,un]

theorem project_un (P : V →ₗ[K] V) : project P un = un := by ext;simp [project,un]

theorem project_comp (P Q : V →ₗ[K] V) (f : Ω K V) :
    project P (project Q f) = project (P.comp Q) f := by
  ext t l
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,List.map_map]
  rfl

theorem project_tens (P : V →ₗ[K] V) (x : V) (f : Ω K V) :
    project P (tens x f) = tens (P x) (project P f) := rfl

theorem rem_project (P : V →ₗ[K] V) (a : Pt K V) (f : Ω K V) :
    remove a (project P f) = project P (remove (a.comp P) f) := rfl

theorem project_wedge (P : V →ₗ[K] V) (x : V) (f : Ω K V) :
    project P (wedge x f) = wedge (P x) (project P f) := by
  ext t l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    change wedge x f (t.comp P) (a.comp P :: l.map _) = _
    rw [wedge_cons,wedge_cons,rem_project,← ih (remove (a.comp P) f)]
    rfl

theorem int_un (P : V →ₗ[K] V) : interior P un = 0 := by ext;simp [interior,un]

theorem int_tens (P : V →ₗ[K] V) (x : V) (f : Ω K V) :
    interior P (tens x f) = tens x (interior P f) := rfl

theorem int_wedge (P : V →ₗ[K] V) (x : V) (f : Ω K V) :
    interior P (wedge x f) = tens (P x) f - wedge x (interior P f) := by
  have h (t : Pt K V) (f g : Ω K V) (he : ∀ l, f t l = g t l) (l) :
      wedge x f t l = wedge x g t l := by
    induction l generalizing f g with
    | nil => rfl
    | cons a l ih =>
      rw [wedge_cons,wedge_cons,he,ih (remove a f) (remove a g) (fun _ => he _)]
  ext t l
  exact congrArg (t (P x) * f t l - ·) (h t (remove (t.comp P) f) (interior P f)
    (fun _ => rfl) l)
end
end Saxton.Log
