import Saxton.Powers
import Saxton.Normalized

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

def exponent (a : I → ℕ) (L : List I) (R : Finset I) (k : ℕ) :=
  k • meter L + target a R

theorem exponent_step (a : I → ℕ) (L : List I) (R : Finset I) (k : ℕ) :
    exponent a L R (k+1) = meter L + exponent a L R k := by
  rw [exponent,exponent,succ_nsmul,add_comm _ (meter L),add_assoc]

def seed (K : Type) [Field K] (b : I → ℕ) (L : List I) : Ω K (I →₀ K) :=
  central (axes K L) (axes K (copies b L))

theorem seed_closed (K : Type) [Field K] [Infinite K] (b : I → ℕ) (L : List I) :
    diff (baseWt K b) 0 (axes K L) (seed K b L) = 0 := by
  apply central_closed _ (axes_sub (copies_sub _ _))
  rw [base_mass,occ_top,occ_top]

variable [DecidableEq I] [Infinite K] {E : Type} {d : Arrangement K (I →₀ K) E}

theorem seed_period (hn : (i::L).Nodup) (hr : (i::L).toFinset = R) (ha : 0 < a i) :
    (readPoly (dirs K L) (seed K (lower a i) (i::L))).coeff (target a R) = 1 := by
  have hi : i ∈ R := hr ▸ List.mem_toFinset.mpr List.mem_cons_self
  rw [lower_target hi ha,add_comm,← hr,target,List.sum_toFinset _ hn,← copies_sum]
  exact initial_one hn _

omit [DecidableEq I] in
theorem period_up (hc : d.coord = axes K L) (hf : f ∈ d.slab 0 p) (A : List I)
    (h : (readPoly (dirs K A) f).coeff (target a R) = 1) (k : ℕ) :
    (d.up^[k] f ∈ d.slab k p) ∧
    (readPoly (dirs K A) (d.up^[k] f)).coeff (exponent a L R k) = 1 := by
  induction k with
  | zero => simpa [exponent] using And.intro hf h
  | succ k ih =>
    obtain ⟨hs,he⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨slab_up hs,?_⟩
    have hm : Degree (d.size k) p (d.up^[k] f) := hs
    have hu (u : Ω K (I →₀ K)) : d.up u = stock (axes K L) u := by rw [Arrangement.up,hc]
    rw [exponent_step,hu,stock_coeff _ _ _ _ (fun y => (hm.eval_read y _).symm),he]

theorem exact_period (hn : (i::L).Nodup) (hr : (i::L).toFinset = R)
    (hf : Degree N p f) (a : I → ℕ) (k : ℕ) :
    (readPoly (dirs K L) (diff (baseWt K (lower a i)) k (axes K (i::L)) f)).coeff
      (exponent a (i::L) R (k+1)) = 0 := by
  rw [exponent_step]
  apply exact_zero _ hn _ hf
  intro j hj
  have hm := List.mem_cons_of_mem i hj
  have hrj : j ∈ R := hr ▸ List.mem_toFinset.mpr hm
  have hnij : i ≠ j := fun e => (List.nodup_cons.mp hn).1 (e.symm ▸ hj)
  refine ⟨hm,?_⟩
  simp [base_unit,lower,hnij,exponent,meter_map hn,hr,target_apply,hrj]
  omega

end
end Saxton.Log
