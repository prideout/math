import Saxton.Arrangement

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

structure Rise (d : Arrangement K V E) (r z : Finset E → ℕ) (s : Finset E) : Prop where
  above : d.floorAt s < r s
  here : z s = r s + 1
  away : ∀ t, t ≠ s → z t = r t

theorem exists_projection (F : Submodule K V) : ∃ P, Projection F P := by
  obtain ⟨g,hg⟩ := F.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr F.subtype_injective)
  refine ⟨F.subtype.comp g,fun v => (g v).property,?_⟩
  intro v hv
  let w : F := ⟨v,hv⟩
  have hh : g v = w := congrArg (fun q : F →ₗ[K] F => q w) hg
  exact congrArg F.subtype hh

theorem Rise.mono (h : Rise d r z s) : r ≤ z := by
  intro t
  rcases eq_or_ne t s with rfl|he
  · rw [h.here];exact Nat.le_succ _
  rw [h.away _ he]

theorem wall_mono (h : r ≤ z) (s : Finset E) : d.wall z k p s ≤ d.wall r k p s :=
  fun _ hf => (mem_forms.mp hf).relax (Nat.add_le_add_right (h s) _)

omit [Module K V] [Field K] [AddCommGroup V] in
theorem Flag.comparable {t : Finset E} (hl : Flag n l) (hs : s ∈ l) (ht : t ∈ l) :
    s ≤ t ∨ t ≤ s := by
  induction l generalizing n with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha,h⟩ := List.pairwise_cons.mp hl.2
    rcases List.mem_cons.mp hs with rfl|hs'
    · rcases List.mem_cons.mp ht with rfl|ht
      · exact Or.inl le_rfl
      exact Or.inl (ha _ ht)
    rcases List.mem_cons.mp ht with rfl|ht
    · exact Or.inr (ha _ hs')
    exact ih (n:=l.length) ⟨rfl,h⟩ hs' ht

theorem contract_ideal (hl : Flag n l) (hs : s ∈ l) (hp : Projection (flat K d.a s) P)
    (h : f ∈ ideal (d.wall r k p) l) : interior P f ∈ ideal (d.wall r k (p-1)) l := by
  refine ideal_map _ ?_ h
  intro t ht v hv
  refine summand _ ht ((mem_forms.mp hv).contract (hp.preserve ?_))
  exact (hl.comparable ht hs).imp (fun h => flat_mono h) (fun h => flat_mono h)

theorem wall_same (hr : Rise d r z s) (hs : s ∉ l)
    (h : f ∈ ideal (d.wall r k p) l) : f ∈ ideal (d.wall z k p) l := by
  refine ideal_le ?_ h
  intro t ht
  have hh : d.wall r k p t = d.wall z k p t := by
    rw [Arrangement.wall,Arrangement.wall,hr.away t (by rintro rfl;contradiction)]
  rw [hh]
  exact summand _ ht
end
end Saxton.Log
