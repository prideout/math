import Saxton.Wedge
import Saxton.Project

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def wt (F : Submodule K V) (x : V) : ℕ := if x ∈ F then 1 else 0
def occ (F : Submodule K V) (L : List V) := (L.map (wt F)).sum

@[simp] theorem occ_nil (F : Submodule K V) : occ F [] = 0 := rfl

@[simp] theorem occ_cons (F : Submodule K V) (x : V) (L : List V) :
    occ F (x::L) = wt F x + occ F L := by simp [occ]

theorem wt_le (F : Submodule K V) (x : V) : wt F x ≤ 1 := by unfold wt;split <;> omega

theorem wt_mem (h : x ∈ F) : wt F x = 1 := by simp [wt,h]

theorem wt_out (h : x ∉ F) : wt F x = 0 := by simp [wt,h]

theorem wt_mono (h : x ∈ F → y ∈ G) : wt F x ≤ wt G y := by
  unfold wt;split <;> split <;> grind

/-- The total degree counts both linear forms and their differentials.
The last index counts the required number of factors from F. -/
inductive Fit (F : Submodule K V) : ℕ → ℕ → ℕ → Ω K V → Prop
  | unit : Fit F 0 0 0 un
  | times {N p q : ℕ} {f : Ω K V} (x : V) : Fit F N p q f → Fit F (N+1) p (wt F x + q) (tens x f)
  | out {N p q : ℕ} {f : Ω K V} (x : V) : Fit F N p q f → Fit F (N+1) (p+1) (wt F x + q) (wedge x f)
  | zero {N p q : ℕ} : Fit F N p q 0
  | add {N p q : ℕ} {f g : Ω K V} : Fit F N p q f → Fit F N p q g → Fit F N p q (f+g)
  | scale {N p q : ℕ} {f : Ω K V} (c : K) : Fit F N p q f → Fit F N p q (c • f)
  | relax {N p q r : ℕ} {f : Ω K V} : Fit F N p q f → r ≤ q → Fit F N p r f

def forms (F : Submodule K V) (N p q : ℕ) : Submodule K (Ω K V) where
  carrier := {f | Fit F N p q f}
  zero_mem' := Fit.zero
  add_mem' := Fit.add
  smul_mem' := fun c _ h => Fit.scale c h

theorem mem_forms : f ∈ forms F N p q ↔ Fit F N p q f := Iff.rfl

abbrev space (K V : Type) [Field K] [AddCommGroup V] [Module K V] (N p : ℕ) :=
  forms (⊥:Submodule K V) N p 0

abbrev Degree (N p : ℕ) (f : Ω K V) := Fit ⊥ N p 0 f

theorem Fit.neg (h : Fit F N p q f) : Fit F N p q (-f) :=
  (forms F N p q).neg_mem h

theorem Fit.sub (h : Fit F N p q f) (hg : Fit F N p q g) : Fit F N p q (f-g) :=
  (forms F N p q).sub_mem h hg

theorem Fit.free (G : Submodule K V) (h : Fit F N p q f) : Fit G N p 0 f := by
  induction h with
  | unit => exact .unit
  | times x _ ih => exact (Fit.times x ih).relax (Nat.zero_le _)
  | out x _ ih => exact (Fit.out x ih).relax (Nat.zero_le _)
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | scale c _ i => exact .scale c i
  | relax _ _ i => exact i

theorem Fit.degree (h : Fit F N p q f) : Degree N p f := h.free ⊥

theorem forms_le (F : Submodule K V) (N p q : ℕ) :
    forms F N p q ≤ space K V N p := fun _ h => (mem_forms.mp h).degree
end
end Saxton.Log
