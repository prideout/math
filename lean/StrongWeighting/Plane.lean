/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Hypergraph123
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Constructions

/-!
# The flag hypergraph of a projective plane

For a finite field `F` with `q` elements, the projective plane over `F` has `q² + q + 1` points,
and as many lines. Both are the points of `ℙ F (Fin 3 → F)`, and a point lies on a line when the
two are orthogonal. Every line has `q + 1` points and every point lies on `q + 1` lines.

The vertices of the flag hypergraph `flags F` are the flags: the incident point-line pairs. It
has one edge for each point, made of the flags that contain the point, and one edge for each
line, made of the flags that contain the line. It is `(q + 1)`-uniform, no two flags are twins,
and every flag lies in exactly one point edge and one line edge. Any two points lie on a common
line, so a strong weighting must give the `q² + q + 1` point edges distinct labels
(`exists_eq_color`).
-/

noncomputable section

open Finset Projectivization
open scoped LinearAlgebra.Projectivization

namespace LittleGrasshopper.StrongWeighting

open Hypergraph123

variable (F : Type) [Field F] [Finite F]

/-- The points of the projective plane over `F`. The lines are points too: a point lies on a
line when the two are orthogonal. -/
abbrev Point := ℙ F (Fin 3 → F)

/-- The plane has `q² + q + 1` points. -/
theorem card_point : Nat.card (Point F) = 1 + Nat.card F + Nat.card F ^ 2 := by
  rw [card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F)]
  simp [sum_range_succ]

/-- Every line has `q + 1` points, and by symmetry every point lies on `q + 1` lines. -/
theorem card_orthogonal (u : Point F) :
    Nat.card {v : Point F // v.orthogonal u} = Nat.card F + 1 := by
  induction u using Projectivization.ind with
  | h u hu =>
  let φ : (Fin 3 → F) →ₗ[F] F :=
    { toFun v := v ⬝ᵥ u
      map_add' v w := add_dotProduct v w u
      map_smul' c v := smul_dotProduct c v u }
  have hφ (v : Fin 3 → F) : φ v = v ⬝ᵥ u := rfl
  obtain ⟨w, hw⟩ : ∃ w, w ⬝ᵥ u ≠ 0 := by
    by_contra! h
    exact hu (dotProduct_eq_zero_iff.mp fun w ↦ by rw [dotProduct_comm]; exact h w)
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(c / (w ⬝ᵥ u)) • w, by rw [map_smul, hφ, smul_eq_mul, div_mul_cancel₀ c hw]⟩
  have hker : Module.finrank F (LinearMap.ker φ) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h
    omega
  rw [← card_of_finrank_two F (LinearMap.ker φ) hker]
  have hι : Function.Injective (LinearMap.ker φ).subtype := Subtype.val_injective
  let f (p : ℙ F (LinearMap.ker φ)) :
      {v : Point F // v.orthogonal (Projectivization.mk F u hu)} :=
    ⟨Projectivization.map (LinearMap.ker φ).subtype hι p, by
      induction p using Projectivization.ind with
      | h v hv =>
      rw [Projectivization.map_mk, orthogonal_mk]
      exact LinearMap.mem_ker.mp v.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p p' h ↦ Projectivization.map_injective _ hι (congrArg Subtype.val h), ?_⟩
    rintro ⟨v, hv⟩
    induction v using Projectivization.ind with
    | h v hv0 =>
    refine ⟨Projectivization.mk F ⟨v, hv⟩ fun h ↦ hv0 (congrArg Subtype.val h), ?_⟩
    exact Subtype.ext (Projectivization.map_mk _ hι _ _)
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- A flag: a point and a line through it. -/
abbrev Flag := {pl : Point F × Point F // pl.1.orthogonal pl.2}

/-- The point edge of `p`: the flags whose point is `p`. -/
def pointEdge (p : Point F) : Set (Flag F) := {v | v.val.1 = p}

/-- The line edge of `l`: the flags whose line is `l`. -/
def lineEdge (l : Point F) : Set (Flag F) := {v | v.val.2 = l}

/-- The flag hypergraph of the projective plane over `F`. -/
def flags : Hypergraph (Flag F) where
  vertexSet := Set.univ
  edgeSet := Set.range (pointEdge F) ∪ Set.range (lineEdge F)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

omit [Finite F] in
theorem pointEdge_mem (p : Point F) : pointEdge F p ∈ (flags F).edgeSet :=
  Or.inl ⟨p, rfl⟩

omit [Finite F] in
theorem lineEdge_mem (l : Point F) : lineEdge F l ∈ (flags F).edgeSet :=
  Or.inr ⟨l, rfl⟩

theorem ncard_pointEdge (p : Point F) : (pointEdge F p).ncard = Nat.card F + 1 := by
  rw [← Nat.card_coe_set_eq, ← card_orthogonal F p]
  exact Nat.card_congr
    { toFun v := ⟨v.val.val.2, by rcases v with ⟨⟨⟨a, l⟩, h⟩, rfl⟩; exact orthogonal_comm.mp h⟩
      invFun l := ⟨⟨(p, l.val), orthogonal_comm.mp l.property⟩, rfl⟩
      left_inv := by rintro ⟨⟨⟨a, l⟩, h⟩, rfl⟩; rfl
      right_inv _ := rfl }

theorem ncard_lineEdge (l : Point F) : (lineEdge F l).ncard = Nat.card F + 1 := by
  rw [← Nat.card_coe_set_eq, ← card_orthogonal F l]
  exact Nat.card_congr
    { toFun v := ⟨v.val.val.1, by rcases v with ⟨⟨⟨a, l⟩, h⟩, rfl⟩; exact h⟩
      invFun p := ⟨⟨(p.val, l), p.property⟩, rfl⟩
      left_inv := by rintro ⟨⟨⟨p, a⟩, h⟩, rfl⟩; rfl
      right_inv _ := rfl }

/-- The flag hypergraph is `(q + 1)`-uniform. -/
theorem ncard_flags {e : Set (Flag F)} (he : e ∈ (flags F).edgeSet) :
    e.ncard = Nat.card F + 1 := by
  rcases he with ⟨p, rfl⟩ | ⟨l, rfl⟩
  · exact ncard_pointEdge F p
  · exact ncard_lineEdge F l

omit [Finite F] in
/-- Any two distinct flags are separated by an edge. -/
theorem flags_separated {u v : Flag F} (h : u ≠ v) :
    ∃ e ∈ (flags F).edgeSet, ¬(u ∈ e ↔ v ∈ e) := by
  by_cases hp : u.val.1 = v.val.1
  · have hl : u.val.2 ≠ v.val.2 := fun hl ↦ h (Subtype.ext (Prod.ext hp hl))
    exact ⟨lineEdge F u.val.2, lineEdge_mem F _, fun hiff ↦ hl (hiff.mp rfl).symm⟩
  · exact ⟨pointEdge F u.val.1, pointEdge_mem F _, fun hiff ↦ hp (hiff.mp rfl).symm⟩

/-- A point edge is never a line edge, since every point lies on at least two lines. -/
theorem pointEdge_ne_lineEdge (p l : Point F) : pointEdge F p ≠ lineEdge F l := by
  intro h
  have : Nontrivial {m : Point F // m.orthogonal p} := by
    rw [← Finite.one_lt_card_iff_nontrivial, card_orthogonal]
    have := Finite.one_lt_card (α := F)
    omega
  obtain ⟨a, b, hab⟩ := exists_pair_ne {m : Point F // m.orthogonal p}
  have key (m : {m : Point F // m.orthogonal p}) : m.val = l := by
    have hm : (⟨(p, m.val), orthogonal_comm.mp m.property⟩ : Flag F) ∈ pointEdge F p := rfl
    rw [h] at hm
    exact hm
  exact hab (Subtype.ext ((key a).trans (key b).symm))

variable [Fintype (Flag F)]

/-- Every flag lies in exactly one point edge and one line edge. -/
theorem color_flags (x : (flags F).edgeSet → ℝ) (v : Flag F) :
    color (flags F) x v = x ⟨_, pointEdge_mem F v.val.1⟩ + x ⟨_, lineEdge_mem F v.val.2⟩ := by
  classical
  rw [color, Fintype.sum_eq_add ⟨_, pointEdge_mem F v.val.1⟩ ⟨_, lineEdge_mem F v.val.2⟩
    fun h ↦ pointEdge_ne_lineEdge F _ _ (congrArg Subtype.val h)]
  · exact congrArg₂ (· + ·) (ite_eq_left rfl) (ite_eq_left rfl)
  · rintro ⟨e, he⟩ ⟨hp, hl⟩
    refine ite_eq_right fun hv ↦ ?_
    rcases he with ⟨p, rfl⟩ | ⟨l, rfl⟩
    · exact hp (Subtype.ext (congrArg (pointEdge F) hv.symm))
    · exact hl (Subtype.ext (congrArg (lineEdge F) hv.symm))

/-- If at most `q² + q` labels are used, then two adjacent flags get the same sum. -/
theorem exists_eq_color (S : Finset ℝ) (hS : #S ≤ (Nat.card F + 1) * Nat.card F)
    (x : (flags F).edgeSet → ℝ) (hx : ∀ e, x e ∈ S) :
    ∃ u v, (flags F).Adj u v ∧ u ≠ v ∧ color (flags F) x u = color (flags F) x v := by
  classical
  by_contra! h
  let g (p : Point F) : S := ⟨x ⟨_, pointEdge_mem F p⟩, hx _⟩
  have hg : Function.Injective g := by
    intro p p' hpp'
    by_contra hne
    let l := cross p p'
    let u : Flag F := ⟨(p, l), orthogonal_cross_left hne⟩
    let v : Flag F := ⟨(p', l), orthogonal_cross_right hne⟩
    refine h u v ⟨lineEdge F l, lineEdge_mem F l, rfl, rfl⟩
      (fun e ↦ hne (congrArg (fun w : Flag F ↦ w.val.1) e)) ?_
    rw [color_flags, color_flags]
    exact congrArg (· + _) (congrArg Subtype.val hpp')
  have hcard := Nat.card_le_card_of_injective g hg
  rw [card_point, Nat.card_eq_finsetCard] at hcard
  nlinarith

end LittleGrasshopper.StrongWeighting
