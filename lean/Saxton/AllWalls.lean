import Saxton.Begin
import Mathlib.Data.Fintype.Powerset

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [CharZero K]

def Arrangement.initial (d : Arrangement K V E) (s : Finset E) :=
  min (d.goal s) (d.floorAt s + 1)

omit [CharZero K] in
theorem increase_one [Fintype E] (hr : d.initial ≤ r) (ht : r ≤ d.goal)
    (hne : r ≠ d.goal) : ∃ s z, Rise d r z s ∧ z ≤ d.goal ∧
      (∑ i, (d.goal i - z i)) < ∑ i, (d.goal i - r i) := by
  obtain ⟨s,hs⟩ : ∃ s, r s < d.goal s := by
    by_contra! h
    exact hne (le_antisymm ht h)
  let z := Function.update r s (r s + 1)
  have he : z s = r s+1 := Function.update_self _ _ _
  have hb (t) (h : t ≠ s) : z t = r t := Function.update_of_ne h _ _
  have h : Rise d r z s := by
    refine ⟨?_,he,hb⟩
    have hh := hr s
    rw [Arrangement.initial] at hh
    exact (min_le_iff.mp hh).resolve_left (not_le.mpr hs)
  refine ⟨s,z,h,?_,?_⟩
  · intro t
    rcases eq_or_ne t s with rfl|hh
    · rw [he];exact hs
    rw [hb _ hh];exact ht _
  exact sum_lt_sum (fun i _ => Nat.sub_le_sub_left (h.mono i) _)
    ⟨s,mem_univ _,by rw [he];omega⟩

theorem all_walls [Fintype E]
    (hr : d.initial ≤ r) (ht : r ≤ d.goal)
    (h : Tower d r k p 0 (fun _ => (d.up^[k]) f))
    (hd : d.D k ((d.up^[k]) f) = 0) :
    ∃ t, Tower d d.goal t p 0 (fun _ => (d.up^[t]) f) := by
  induction hn : (∑ i, (d.goal i - r i)) using Nat.strong_induction_on generalizing r k with
  | ind n ih =>
    by_cases he : r = d.goal
    · exact ⟨k,he ▸ h⟩
    obtain ⟨s,z,hz,hg,hlt⟩ := increase_one hr ht he
    rw [hn] at hlt
    have hb := bump_constant h hd hz
    have hd' := (up_closed (h.on [] (by simp [Flag])) hd (p+1)).2
    rw [← Function.iterate_add_apply, Nat.add_comm (p+1) k] at hb hd'
    exact ih _ hlt (hr.trans hz.mono) hg hb hd' rfl
end
end Saxton.Log
