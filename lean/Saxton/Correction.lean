import Saxton.Slide

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

variable {U G B : Submodule K M}

def answer (U G : Submodule K M) (W : A → Submodule K M) (n : ℕ) (f : List A → M) :=
  ∃ g, On U (n-1) g ∧ ∃ a ∈ G, (0 < n → a = 0) ∧
    ∀ l, Flag n l → f l - cob g l - a ∈ ideal W l

theorem zero_on (U : Submodule K M) (n : ℕ) : On U n (0 : List A → M) :=
  fun _ _ => U.zero_mem

theorem answer.of_local (hl : Local W n f) : answer U G W n f := by
  refine ⟨0,zero_on _ _,0,G.zero_mem,fun _ => rfl,?_⟩
  intro l hh
  have h₀ : cob (0:List A → M) l = 0 := by
    simpa using (cob_sub (0:List A → M) 0 l)
  simpa [h₀] using hl l hh

theorem On.prev (h : On U (n-1) g) : On U n (cob g) := by
  cases n with
  | zero =>
    intro l hl
    have := List.eq_nil_of_length_eq_zero hl.1
    simp [this]
  | succ n => exact h.step

omit [Preorder A] in
theorem cob_add (f g : List A → M) (l : List A) :
    cob (f+g) l = cob f l + cob g l := by
  exact eq_add_of_sub_eq (by simpa using (cob_sub (f+g) g l).symm)

theorem answer.lift (hg : On U (n-1) g) {a : M} (ha : a ∈ G) (hn : 0 < n → a = 0)
    (hf : Local W (n+1) (cob f)) (hG : ∀ s, G ≤ W s)
    (hc : ∀ l, Flag n l → f l - cob g l - a ∈ ideal W l ⊔ B)
    (step : ∀ b, On B n b → Local W (n+1) (cob b) → answer U G W n b) :
    answer U G W n f := by
  have he (l : List A) : ∃ b ∈ B, Flag n l → f l - cob g l - a - b ∈ ideal W l := by
    by_cases hl : Flag n l
    · obtain ⟨x,hx,b,hb,h⟩ := Submodule.mem_sup.mp (hc l hl)
      exact ⟨b,hb,fun _ => by rwa [← h,add_sub_cancel_right]⟩
    exact ⟨0,B.zero_mem,fun h => (hl h).elim⟩
  choose b hb he using he
  have hl : Local W n (f - cob g - (fun _ => a) - b) := he
  have hx : Local W (n+1) (cob (fun _ => a)) := by
    intro l h
    cases l with
    | nil => simp [Flag] at h
    | cons s l =>
      refine cob_mem h fun r _ _ => ?_
      exact summand W (List.mem_cons_self) (hG s ha)
  have h₁ : Local W (n+1) (cob (f - cob g - fun _ => a)) := by
    intro l h
    rw [cob_sub]
    exact (ideal W l).sub_mem (hf.correct g l h) (hx _ h)
  have hh := h₁.change hl
  have hb' : Local W (n+1) (cob b) := by
    simpa only [sub_sub_cancel] using hh
  obtain ⟨g',hg',a',ha',hn',hc'⟩ := step b (fun l _ => hb l) hb'
  refine ⟨g+g',fun l h => U.add_mem (hg _ h) (hg' _ h),a+a',G.add_mem ha ha',
    fun h => by rw [hn h,hn' h,add_zero],?_⟩
  intro l h
  rw [cob_add]
  convert (ideal W l).add_mem (he l h) (hc' l h) using 1
  abel
end
end Saxton.Log
