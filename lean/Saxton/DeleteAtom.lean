import Saxton.Gamma

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

omit [DecidableEq E] in
theorem tail_ideal (x : V) (h : f ∈ ideal (regularAt K a L p) l) :
    tens x f ∈ ideal (regularAt K a (x::L) p) l := by
  refine ideal_map (tens x) ?_ h
  intro s hs v hv
  apply summand _ hs
  rw [regularAt,occ_cons]
  exact Fit.times x (mem_forms.mp hv)

omit [DecidableEq E] in
theorem from_tail [Infinite K] (hl : l.Pairwise (· ≤ ·)) (hx : x ≠ 0)
    (hf : Degree L.length p f)
    (h : tens x f ∈ ideal (regularAt K a (x::L) p) l) :
    f ∈ ideal (regularAt K a L p) l := by
  obtain ⟨b,hb,ha⟩ := adapt_flag (K:=K) a hl hx
  have he : extra x b (tens x f) ∈ (ideal (regularAt K a L p) l).map (tens x) := by
    refine ideal_map (extra x b) ?_ h
    intro s hs v hv
    obtain ⟨g,hg,_,he⟩ := (mem_forms.mp hv).divide (ha _ hs)
    rw [occ_cons,Nat.add_sub_cancel_left,List.length_cons,Nat.succ_sub_one] at hg
    exact ⟨g,summand _ hs hg,he.symm⟩
  rw [extra_self hb] at he
  obtain ⟨v,hv,he⟩ := he
  have hd : Degree L.length p v := ideal_le (fun _ _ => reg_le) hv
  rwa [← tens_injective hb hd hf he]

omit [DecidableEq E] in
theorem delete_atom [Infinite K] (hx : x ≠ 0) (ih : ClosedFamily K a L)
    (hf : On (xpart K x L.length p) n u)
    (hc : Local (regularAt K a (x::L) p) (n+1) (cob u)) :
    answer (space K V (x::L).length p) (sections K (x::L) p) (regularAt K a (x::L) p) n u := by
  have hv (l) : ∃ v, Degree L.length p v ∧ (Flag n l → tens x v = u l) := by
    by_cases h : Flag n l
    · obtain ⟨v,hv,he⟩ := hf l h
      exact ⟨v,hv,fun _ => he⟩
    exact ⟨0,.zero,fun he => (h he).elim⟩
  choose v hv he using hv
  have h' : Local (regularAt K a L p) (n+1) (cob v) := by
    intro l hl
    refine from_tail hl.2 hx (On.step (U:=space K V L.length p) (f:=v) (fun r _ => hv r) l hl) ?_
    have hd : Local (regularAt K a (x::L) p) n (u - (fun r => tens x (v r))) :=
      fun r hr => by simp [he r hr]
    have hh := hc.change hd
    rw [sub_sub_cancel] at hh
    exact (cob_map v (tens x).toAddMonoidHom l) ▸ hh l hl
  obtain ⟨g,hg,z,hz,hn,h⟩ := ih _ n v (fun l _ => hv l) h'
  refine ⟨fun l => tens x (g l),fun l h => (Fit.times x (mem_forms.mp (hg _ h))).degree,
    tens x z,Global.times x (mem_sections.mp hz),fun hp => by rw [hn hp,map_zero],?_⟩
  intro l hl
  have heq : cob (fun l => tens x (g l)) l = tens x (cob g l) :=
    cob_map g (tens x).toAddMonoidHom l
  rw [← he l hl,heq,← map_sub,← map_sub]
  exact tail_ideal x (h _ hl)
end
end Saxton.Log
