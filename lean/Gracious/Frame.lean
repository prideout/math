/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Product
import Gracious.Cells

/-!
# The random placement of the pieces

A `Frame` collects the data of the main construction, after the hubs have been labeled: the graph
`G` with its lower side `A`, the hubs `H`, the big hubs `L ⊆ H`, the piece `pc w` of every other
vertex, and, for every piece, a finite probability space `Ω` with the positions `X` and `Y` of its
lower and its upper vertices. Given an outcome in `Ω`, the labels of the vertices are independent
and uniform in windows of length `U`; neighbors of big hubs only use central labels.

A *role* of a piece is a vertex `w` of the piece, or an edge `(x, y)` at the piece with `x ∈ A` and
no end in `L`. Every role uses up one label or one length, its *value*.
-/

open Finset Function

open scoped Classical in
/-- The data and the basic properties of the main construction. -/
structure LittleGrasshopper.Gracious.Frame (V Pc Ω : Type) [Fintype V] [Fintype Pc]
    [Fintype Ω] where
  /-- the graph -/
  G : SimpleGraph V
  /-- the lower side -/
  A : Set V
  /-- the hubs -/
  H : Finset V
  /-- the big hubs -/
  L : Finset V
  /-- the piece of a vertex outside `H` -/
  pc : V → Pc
  /-- the range -/
  N : ℕ
  /-- the length of a cell -/
  ℓ : ℕ
  /-- a bound for the distances of the big hubs from the ends -/
  q : ℕ
  /-- the length of a window -/
  U : ℕ
  /-- a lower bound for the number of central labels in a window -/
  s₀ : ℕ
  /-- the distance of the label of a hub from its end of the range -/
  hat : V → ℕ
  /-- the total weight of a piece -/
  φ : ℝ
  /-- the probabilities of the positions -/
  π : Pc → Ω → ℝ
  /-- the position of the lower vertices -/
  X : Pc → Ω → ℤ
  /-- the position of the upper vertices -/
  Y : Pc → Ω → ℤ
  /-- a bound for the density of `X` -/
  gX : Pc → ℤ → ℝ
  /-- a bound for the density of `Y` -/
  gY : Pc → ℤ → ℝ
  /-- a bound for the density of `Y - X` -/
  gD : Pc → ℤ → ℝ
  bip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)
  L_sub : L ⊆ H
  pc_adj : ∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y
  one_big : ∀ w ∉ H, ∀ x ∈ L, ∀ x' ∈ L, G.Adj w x → G.Adj w x' → x = x'
  ℓ_pos : 0 < ℓ
  ℓ_le : ℓ ≤ U
  q_le : q ≤ ℓ
  N_ge : 25 * U ≤ N
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ U
  central_card : ∀ x : ℕ, q ≤ x → x + U + q ≤ N → s₀ ≤ #{z ∈ Ico x (x + U) | Central N ℓ q z}
  hat_big : ∀ x ∈ L, hat x < q
  hat_small : ∀ h ∈ H, h ∉ L → 2 * ℓ ≤ hat h
  hat_lt : ∀ h ∈ H, hat h < U
  φ_nonneg : 0 ≤ φ
  φ_le : φ ≤ 1
  π_nonneg : ∀ P ω, 0 ≤ π P ω
  π_sum : ∀ P, ∑ ω, π P ω = 1
  X_ge : ∀ P ω, π P ω ≠ 0 → 10 * U ≤ X P ω
  XY : ∀ P ω, π P ω ≠ 0 → X P ω + 10 * U ≤ Y P ω
  Y_le : ∀ P ω, π P ω ≠ 0 → Y P ω + 10 * U ≤ N
  gX_nonneg : ∀ P z, 0 ≤ gX P z
  gY_nonneg : ∀ P z, 0 ≤ gY P z
  gD_nonneg : ∀ P z, 0 ≤ gD P z
  X_window : ∀ P (z z' : ℤ), |z - z'| ≤ 5 * U →
    N * ∑ ω with X P ω ≤ z ∧ z < X P ω + U, π P ω ≤ U * gX P z'
  Y_window : ∀ P (z z' : ℤ), |z - z'| ≤ 5 * U →
    N * ∑ ω with Y P ω ≤ z ∧ z < Y P ω + U, π P ω ≤ U * gY P z'
  D_window : ∀ P (z z' : ℤ), |z - z'| ≤ 5 * U →
    N * ∑ ω with z - U < Y P ω - X P ω ∧ Y P ω - X P ω ≤ z, π P ω ≤ U * gD P z'

namespace LittleGrasshopper.Gracious.Frame

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω] (F : Frame V Pc Ω)

/-- The labels of the hubs. -/
noncomputable def hub (v : V) : Fin (F.N + 1) :=
  if v ∈ F.A then Fin.ofNat _ (F.hat v) else Fin.ofNat _ (F.N - F.hat v)

/-- The label of `v`, if the vertices outside `H` have the labels `p`. -/
noncomputable def lab (p : V → Fin (F.N + 1)) (v : V) : Fin (F.N + 1) :=
  if v ∈ F.H then F.hub v else p v

/-- Vertices and edges that use up a label or a length. -/
abbrev Role (V : Type) := V ⊕ V × V

/-- The roles of the piece `P`. -/
noncomputable def roles (P : Pc) : Finset (Role V) :=
  univ.filter fun r ↦ match r with
    | .inl w => w ∉ F.H ∧ F.pc w = P
    | .inr (x, y) => x ∈ F.A ∧ F.G.Adj x y ∧ x ∉ F.L ∧ y ∉ F.L ∧
        ((x ∉ F.H ∧ F.pc x = P) ∨ (y ∉ F.H ∧ F.pc y = P))

/-- The label or the length that a role uses. Labels are marked by `true`. Lengths are computed
modulo `N + 1`. -/
noncomputable def val (p : V → Fin (F.N + 1)) : Role V → Bool × Fin (F.N + 1)
  | .inl w => (true, p w)
  | .inr (x, y) => (false, F.lab p y - F.lab p x)

/-- The vertices outside `H` on which the value of a role depends. -/
noncomputable def supp : Role V → Finset V
  | .inl w => {w}
  | .inr (x, y) => ({x, y} : Finset V).filter (· ∉ F.H)

/-- The labels that are possible for `v`. -/
noncomputable def win (P : Pc) (ω : Ω) (v : V) : Finset (Fin (F.N + 1)) :=
  if v ∉ F.H ∧ F.pc v = P then
    univ.filter fun z ↦ (if v ∈ F.A then F.X P ω else F.Y P ω) ≤ (z : ℕ) ∧
      ((z : ℕ) : ℤ) < (if v ∈ F.A then F.X P ω else F.Y P ω) + F.U ∧
      ((∃ x ∈ F.L, F.G.Adj v x) → Central F.N F.ℓ F.q z)
  else {0}

/-- The probability of an event for the piece `P`. -/
noncomputable def pr (P : Pc) (E : Ω → (V → Fin (F.N + 1)) → Prop) : ℝ :=
  ∑ ω, F.π P ω * ∑ p with E ω p, mass (F.win P ω) p

variable {F}

theorem mem_roles_inl {P : Pc} {w : V} : .inl w ∈ F.roles P ↔ w ∉ F.H ∧ F.pc w = P := by
  simp [roles]

theorem mem_roles_inr {P : Pc} {x y : V} : .inr (x, y) ∈ F.roles P ↔
    x ∈ F.A ∧ F.G.Adj x y ∧ x ∉ F.L ∧ y ∉ F.L ∧
      ((x ∉ F.H ∧ F.pc x = P) ∨ (y ∉ F.H ∧ F.pc y = P)) := by
  simp [roles]

theorem lab_of_mem {p : V → Fin (F.N + 1)} {v : V} (h : v ∈ F.H) : F.lab p v = F.hub v := by
  simp [lab, h]

theorem lab_of_notMem {p : V → Fin (F.N + 1)} {v : V} (h : v ∉ F.H) : F.lab p v = p v := by
  simp [lab, h]

theorem hat_le {h : V} (hh : h ∈ F.H) : F.hat h ≤ F.N := by
  have := F.hat_lt h hh; have := F.N_ge; omega

theorem hub_val_of_mem {v : V} (hv : v ∈ F.H) (hA : v ∈ F.A) : (F.hub v : ℕ) = F.hat v := by
  have := hat_le hv
  simp only [hub, hA, ite_true, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem hub_val_of_notMem {v : V} (hA : v ∉ F.A) : (F.hub v : ℕ) = F.N - F.hat v := by
  simp only [hub, hA, ite_false, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem mem_supp_of_mem_roles {P : Pc} {r : Role V} (hr : r ∈ F.roles P) {v : V}
    (hv : v ∈ F.supp r) : v ∉ F.H ∧ F.pc v = P := by
  rcases r with w | ⟨x, y⟩
  · rw [supp, mem_singleton] at hv
    exact hv ▸ mem_roles_inl.1 hr
  · obtain ⟨-, hxy, -, -, h⟩ := mem_roles_inr.1 hr
    simp only [supp, mem_filter, mem_insert, mem_singleton] at hv
    obtain ⟨rfl | rfl, hv⟩ := hv
    · refine ⟨hv, ?_⟩
      rcases h with h | h
      · exact h.2
      · rw [F.pc_adj _ _ hxy hv h.1, h.2]
    · refine ⟨hv, ?_⟩
      rcases h with h | h
      · rw [← F.pc_adj _ _ hxy h.1 hv, h.2]
      · exact h.2

theorem supp_nonempty {P : Pc} {r : Role V} (hr : r ∈ F.roles P) : (F.supp r).Nonempty := by
  rcases r with w | ⟨x, y⟩
  · exact singleton_nonempty w
  · obtain ⟨-, -, -, -, h | h⟩ := mem_roles_inr.1 hr
    · exact ⟨x, by simp [supp, h.1]⟩
    · exact ⟨y, by simp [supp, h.1]⟩

/-- The value of a role depends only on the labels in its support. -/
theorem val_congr {p p' : V → Fin (F.N + 1)} {r : Role V} (h : ∀ v ∈ F.supp r, p v = p' v) :
    F.val p r = F.val p' r := by
  rcases r with w | ⟨x, y⟩
  · simp only [val, h w (mem_singleton_self w)]
  · have key : ∀ v ∈ ({x, y} : Finset V), F.lab p v = F.lab p' v := by
      intro v hv
      by_cases hH : v ∈ F.H
      · rw [lab_of_mem hH, lab_of_mem hH]
      · rw [lab_of_notMem hH, lab_of_notMem hH, h v (by simpa [supp, hH] using hv)]
    simp only [val, key x (by simp), key y (by simp)]

/-- If all labels but one are fixed, then the value of a role is an injective function of the
remaining label. -/
theorem val_injective {P : Pc} {r : Role V} (hr : r ∈ F.roles P) {v : V} (hv : v ∈ F.supp r)
    (p : V → Fin (F.N + 1)) : Injective fun z ↦ (F.val (update p v z) r).2 := by
  have hv' := (mem_supp_of_mem_roles hr hv).1
  rcases r with w | ⟨x, y⟩
  · rw [supp, mem_singleton] at hv
    subst hv
    intro z z' h
    simpa [val] using h
  · obtain ⟨-, hxy, -⟩ := mem_roles_inr.1 hr
    have hne := hxy.ne
    simp only [supp, mem_filter, mem_insert, mem_singleton] at hv
    intro z z' h
    simp only [val] at h
    obtain ⟨rfl | rfl, -⟩ := hv
    · have h₁ : ∀ z, F.lab (update p v z) y = F.lab p y := fun z ↦ by
        simp [lab, update_of_ne hne.symm]
      rw [h₁, h₁, lab_of_notMem hv', lab_of_notMem hv', update_self, update_self] at h
      exact sub_right_injective h
    · have h₁ : ∀ z, F.lab (update p v z) x = F.lab p x := fun z ↦ by
        simp [lab, update_of_ne hne]
      rw [h₁, h₁, lab_of_notMem hv', lab_of_notMem hv', update_self, update_self] at h
      exact sub_left_injective h

/-- Two different roles with the same support are determined by a single vertex. -/
theorem supp_eq_singleton {P : Pc} {r s : Role V} (hr : r ∈ F.roles P) (hs : s ∈ F.roles P)
    (hrs : r ≠ s) (h : F.supp r = F.supp s) : ∃ w, F.supp r = {w} := by
  have key : ∀ {x y : V}, x ∉ F.H → y ∉ F.H → F.supp (.inr (x, y)) = {x, y} := fun hx hy ↦ by
    simp [supp, filter_insert, filter_singleton, hx, hy]
  have single : ∀ {x y : V}, .inr (x, y) ∈ F.roles P → (x ∈ F.H ∨ y ∈ F.H) →
      ∃ w, F.supp (.inr (x, y)) = {w} := by
    intro x y hr hH
    obtain ⟨-, -, -, -, h | h⟩ := mem_roles_inr.1 hr
    · have hy := hH.resolve_left h.1
      exact ⟨x, by simp [supp, filter_insert, filter_singleton, h.1, hy]⟩
    · have hx := hH.resolve_right h.1
      exact ⟨y, by simp [supp, filter_insert, filter_singleton, h.1, hx]⟩
  rcases r with w | ⟨x, y⟩
  · exact ⟨w, rfl⟩
  rcases s with w | ⟨x', y'⟩
  · exact ⟨w, h⟩
  by_cases hH : x ∈ F.H ∨ y ∈ F.H
  · exact single hr hH
  by_cases hH' : x' ∈ F.H ∨ y' ∈ F.H
  · rw [h]; exact single hs hH'
  push Not at hH hH'
  exfalso
  rw [key hH.1 hH.2, key hH'.1 hH'.2] at h
  obtain ⟨hxA, hxy, -⟩ := mem_roles_inr.1 hr
  obtain ⟨hxA', hxy', -⟩ := mem_roles_inr.1 hs
  have hyA := (F.bip _ _ hxy).1 hxA
  have hyA' := (F.bip _ _ hxy').1 hxA'
  have hx : x ∈ ({x', y'} : Finset V) := h ▸ mem_insert_self x {y}
  have hy : y ∈ ({x', y'} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self y)
  simp only [mem_insert, mem_singleton] at hx hy
  have hx := hx.resolve_right fun e ↦ hyA' (e ▸ hxA)
  have hy := hy.resolve_left fun e ↦ hyA (e ▸ hxA')
  exact hrs (by rw [hx, hy])

end LittleGrasshopper.Gracious.Frame
