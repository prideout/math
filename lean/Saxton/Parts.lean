import Saxton.Flats

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def xpart (K : Type) [Field K] [Module K V] (x : V) (N p : ℕ) :=
  (space K V N p).map (tens x)

def wpart (K : Type) [Field K] [Module K V] (x : V) (N p : ℕ) : Submodule K (Ω K V) :=
  if p = 0 then ⊥ else (space K V N (p-1)).map (wedge x)

def both (K : Type) [Field K] [Module K V] (x : V) (N p : ℕ) :=
  xpart K x N p ⊔ wpart K x N p

theorem both_le : both K x N p ≤ space K V (N+1) p := by
  apply sup_le
  · rintro _ ⟨f,hf,rfl⟩
    exact (Fit.times x (mem_forms.mp hf)).degree
  cases p with
  | zero => simp [wpart]
  | succ p =>
    rw [wpart,ite_eq_right (by omega),Nat.succ_sub_one]
    rintro _ ⟨f,hf,rfl⟩
    exact (Fit.out x (mem_forms.mp hf)).degree

theorem w_mem (h : Degree N p f) : wedge x f ∈ both K x N (p+1) := by
  apply Submodule.mem_sup_right
  rw [wpart,ite_eq_right (by omega),Nat.succ_sub_one]
  exact ⟨f,h,rfl⟩

theorem both_iff (hb : b x = 1) :
    f ∈ both K x N p ↔ Degree (N+1) p f ∧ project (cut x b) f = 0 := by
  constructor
  · intro h
    refine ⟨both_le h,?_⟩
    obtain ⟨_,⟨u,_,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add,kill_tens hb,zero_add]
    unfold wpart at hv
    split at hv
    · rw [show v = 0 by simpa using hv,map_zero]
    obtain ⟨g,_,rfl⟩ := hv
    exact kill_wedge hb g
  rintro ⟨hf,h₀⟩
  obtain ⟨g,hg,_,he⟩ := hf.divide (adapt_bot x b)
  rw [extra_def,h₀,sub_zero] at he
  refine Submodule.mem_sup.mpr ⟨_,⟨g,hg.degree,rfl⟩,_,?_,(eq_sub_iff_add_eq.mp he.symm)⟩
  rw [wpart]
  split
  · next h => rw [residue_def,hf.rem_zero b h,map_zero,map_zero];exact Submodule.zero_mem _
  · exact ⟨_,(hf.res (adapt_bot x b)).degree,rfl⟩

theorem project_idem (hb : b x = 1) (f : Ω K V) :
    project (cut x b) (project (cut x b) f) = project (cut x b) f := by
  rw [project_comp,cut_comp _ hb]

theorem left_over (hb : b x = 1) (hf : Degree (N+1) p f) :
    f - project (cut x b) f ∈ both K x N p := by
  rw [both_iff hb]
  exact ⟨hf.sub (Degree.map' _ hf),by rw [map_sub,project_idem hb,sub_self]⟩
end
end Saxton.Log
