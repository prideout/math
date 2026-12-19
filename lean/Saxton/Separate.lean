import Saxton.Terms

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable {T : Finset I}

def liftRows (h : S ⊆ R) (f : B → S) : B → R := fun j => ⟨(f j).val,h (f j).property⟩

omit [DecidableEq I] [DecidableEq J] in
theorem lift_inj (h : S ⊆ R) : Function.Injective (liftRows (B:=B) h) :=
  fun _ _ he => funext fun j => Subtype.ext (congrArg (fun k : R => k.val) (congrFun he j))

omit [DecidableEq J] in
theorem index_mem (h : Disjoint S T)
    (f : B → R) (g : D → T) (hb : B.card = budget a S)
    (he : index (fun j => (f j).val) + index (fun j => (g j).val) = target a (S ∪ T)) :
    ∀ j, (f j).val ∈ S := by
  have hh (i : I) (hi : i ∈ S) : index (fun j => (f j).val) i = a i := by
    have hg : index (fun j => (g j).val) i = 0 :=
      idx_zero _ (fun j he => disjoint_left.mp h hi (he ▸ (g j).property))
    have hu := DFunLike.congr_fun he i
    simpa [hg,target_apply,hi] using hu
  have hq := sum_congr (s₁:=S) (s₂:=S) rfl hh
  rw [idx_hit,← show budget a S = ∑ i ∈ S, a i from rfl,← hb] at hq
  have hu : univ.filter (fun j => (f j).val ∈ S) = univ := by
    exact eq_of_subset_of_card_le (filter_subset _ _) (by rw [hq,card_univ,Fintype.card_coe])
  intro j
  have hh' : j ∈ univ.filter (fun j => (f j).val ∈ S) := by rw [hu];exact mem_univ _
  exact (mem_filter.mp hh').2

omit [DecidableEq J] in
theorem hit_equiv (h : Disjoint S T) (f : B → S) (g : D → T) :
    index (fun j => (f j).val) + index (fun j => (g j).val) = target a (S ∪ T) ↔
    index (fun j => (f j).val) = target a S ∧ index (fun j => (g j).val) = target a T := by
  have hg : ∀ i ∈ S, index (fun j => (g j).val) i = 0 :=
    fun i hi => idx_zero _ (fun j he => disjoint_left.mp h hi (he ▸ (g j).property))
  rw [target,sum_union h]
  refine ⟨fun he => ?_,fun ⟨h₁,h₂⟩ => congrArg₂ (· + ·) h₁ h₂⟩
  have he' : index (fun j => (f j).val) = target a S := by
    ext i
    by_cases hi : i ∈ S
    · have ht := DFunLike.congr_fun he i
      change (index _ + index _ : I →₀ ℕ) i = (target a S + target a T) i at ht
      simpa [hg i hi,target_apply,hi,disjoint_left.mp h hi] using ht
    · rw [idx_zero (i:=i) (fun j => (f j).val) (fun j he => hi (he ▸ (f j).property)),target_apply,ite_eq_right hi]
  rw [he'] at he
  exact ⟨he',add_left_cancel he⟩

end
end Saxton
