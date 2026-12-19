import Saxton.RowPowers
import Saxton.Existence

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

/-- Exchanging row powers for column products counts the permutations
of the copies of each row. -/
theorem squarefree_eq (c : I → J → K) (hB : B ⊆ D) (h : B.card = budget a R) :
    (rowPowers c a R D).coeff (target (fun _ => 1) B) =
      (multiplicity a R : K) * weight c a R B := by
  induction hn : budget a R generalizing a B with
  | zero =>
    have hz : ∀ i ∈ R, a i = 0 := sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp hn
    have ht : target a R = 0 := sum_eq_zero fun i hi => by rw [hz i hi,Finsupp.single_zero]
    have hp : rowPowers c a R D = 1 := prod_eq_one fun i hi => by rw [hz i hi,pow_zero]
    have hm : multiplicity a R = 1 := prod_eq_one fun i hi => by rw [hz i hi,Nat.factorial_zero]
    have he := card_eq_zero.mp (h.trans hn)
    subst B
    rw [weight,ht,hp,hm]
    simp [target,product]
  | succ n ih =>
    have hx : ∃ i ∈ R, 0 < a i := by
      by_contra! hz
      have h0 : budget a R = 0 := sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hz i hi)
      omega
    obtain ⟨i,hi,ha⟩ := hx
    have hb := lower_budget hi ha
    have he : budget (lower a i) R = n := by omega
    rw [step_power hi ha,row_single hB,step_mult hi ha,Nat.cast_mul,weight,lower_target hi ha,
      add_comm (Finsupp.single _ _)]
    have hd := derivative_id hi c B (target (lower a i) R)
    rw [target_apply,ite_eq_left hi,lower,ite_eq_left rfl,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha] at hd
    rw [mul_comm (a i:K),mul_assoc,mul_comm (a i:K),hd,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [ih ((erase_subset j B).trans hB) (by rw [card_erase_of_mem hj];omega) he,weight]
    ring

/-- Yu L7.3 in the row variables of the matrix. -/
theorem squarefree [CharZero K] (hp : Positive a R) (h : Expands c a R D) :
    ∃ B ⊆ D, B.card = budget a R ∧
      (rowPowers c a R D).coeff (target (fun _ => 1) B) ≠ 0 := by
  obtain ⟨B,hB,hc,hw⟩ := Log.selection hp h
  refine ⟨B,hB,hc,?_⟩
  rw [squarefree_eq c hB hc]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (prod_ne_zero_iff.mpr
    fun _ _ => Nat.factorial_ne_zero _)) hw

end
end Saxton
