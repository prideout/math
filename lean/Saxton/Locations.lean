import Saxton.Parts

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem Fit.killed (hf : Fit F N p q f) (h : ∀ v ∈ F, P v = 0)
    (hq : 0 < q) : project P f = 0 := by
  induction hf with
  | unit => omega
  | times v _ ih =>
    rw [project_tens]
    by_cases hv : v ∈ F
    · rw [h v hv,tens_zero]
    rw [wt_out hv] at hq
    rw [ih (by omega),map_zero]
  | out v _ ih =>
    rw [project_wedge]
    by_cases hv : v ∈ F
    · rw [h v hv,wedge_zero]
    rw [wt_out hv] at hq
    rw [ih (by omega),map_zero]
  | zero => rw [map_zero]
  | add _ _ i j => rw [map_add,i hq,j hq,add_zero]
  | scale c _ i => rw [map_smul,i hq,smul_zero]
  | relax _ _ i => exact i (by omega)

theorem occ_mono (h : F ≤ G) (L : List V) : occ F L ≤ occ G L := by
  induction L with
  | nil => exact le_rfl
  | cons v L ih =>
    rw [occ_cons,occ_cons]
    exact Nat.add_le_add (wt_mono fun hv => h hv) ih

theorem occ_map (P : V →ₗ[K] V) (h : ∀ v, v ∈ F ↔ P v ∈ G) (L : List V) :
    occ G (L.map P) = occ F L := by
  induction L with
  | nil => rfl
  | cons v L ih => simp [ih,wt,h]

theorem occ_ne (h : occ F L = 0) (hx : x ∈ L) : x ∉ F := by
  induction L with
  | nil => contradiction
  | cons v L ih =>
    rw [occ_cons] at h
    rcases List.mem_cons.mp hx with rfl|he
    · intro hh;rw [wt_mem hh] at h;omega
    exact ih (by omega) he

omit [DecidableEq E] in
theorem flat_map (P : V →ₗ[K] V) (a : E → V) (s : Finset E) :
    (flat K a s).map P = flat K (P ∘ a) s := by
  rw [flat,flat,Submodule.map_span,Set.image_image];rfl

omit [DecidableEq E] in
theorem flat_line (hi : a i = x) (hb : b x = 1) :
    ∀ v ∈ flat K a {i}, cut x b v = 0 := by
  have hl : flat K a {i} ≤ LinearMap.ker (cut x b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have hh : j = i := by simpa using hj
    change cut x b (a j) = 0
    rw [hh,hi,cut_self hb]
  exact fun _ hv => hl hv

theorem projected_flat (hi : a i = x) (hb : b x = 1) (s : Finset E) :
    (flat K a (insert i s)).map (cut x b) = flat K (cut x b ∘ a) s := by
  rw [flat_map]
  simp [flat,hi,cut_self hb]
end
end Saxton.Log
