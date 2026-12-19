import Saxton.Selected
import Saxton.Induction

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

variable [DecidableEq I]

variable [DecidableEq J] [CharZero K]

theorem survives_tight (h : Tight c a R D) : Survives c a R D := by
  by_contra hh
  have hz : Vanishes c R D (budget a R) (target a R) := by
    intro B hb he
    by_contra hw
    exact hh ⟨B,hb,he,hw⟩
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.size)
  let A := (R.erase i).toList
  let M := i::A
  have hn : (i::A).Nodup := by simp [A,Finset.nodup_toList]
  have hr : (i::A).toFinset = R := by simp [A,hi]
  let d := make c R D (lower a i) M
  let f := seed K (lower a i) M
  let p := M.length-1
  have hw : ∀ s, f ∈ d.wall d.initial 0 p s := walls h hi hn hr
  have hf : f ∈ d.slab 0 p := wall_le _ _ _ _ _ (hw ∅)
  have hc : d.D 0 f = 0 := seed_closed K _ _
  obtain ⟨k,g,hg,hsel⟩ := logarithmic (d:=d) (columns_valid h.all _ _) (axes_valid hr _ _ _)
    hw hc
  have h1 := (period_up (d:=d) (L:=M) rfl hf A (seed_period hn hr (h.pos i hi)) (k+1)).2
  have h0 : (readPoly (dirs K A) (d.D k g)).coeff (exponent a M R (k+1)) = 0 :=
    exact_period hn hr (show Degree (d.size k) (p-1) g from hg) a k
  have he := impossible h hn hr hz (b:=lower a i) (k:=k+1) hsel (dirs K A)
  rw [map_sub,AddMonoidAlgebra.coeff_sub_apply,h1,h0,sub_zero] at he
  exact one_ne_zero he

/-- Weighted selection in the column polynomial formulation. -/
theorem selection (hp : Positive a R) (h : Expands c a R D) : Survives c a R D :=
  of_tight c a (fun _ _ => survives_tight) R D hp h

end
end Saxton.Log
