import Saxton.Improve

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

omit [Module K V] [Field K] [AddCommGroup V] in
def Arrangement.pile (d : Arrangement K V E) : ℕ → List V
  | 0 => d.cols
  | k+1 => d.coord ++ d.pile k

theorem occ_append (F : Submodule K V) (A B : List V) :
    occ F (A++B) = occ F A + occ F B := by simp [occ]

omit [Module K V] [Field K] [AddCommGroup V] in
theorem pile_size (d : Arrangement K V E) (k : ℕ) : (d.pile k).length = d.size k := by
  induction k with
  | zero => simp [Arrangement.pile,Arrangement.size]
  | succ k i => rw [Arrangement.pile,List.length_append,i,size_succ,Nat.add_comm]

theorem pile_occ (d : Arrangement K V E) (k : ℕ) (F : Submodule K V) :
    occ F (d.pile k) = occ F d.cols + k * occ F d.coord := by
  induction k with
  | zero => simp [Arrangement.pile]
  | succ k i => rw [Arrangement.pile,occ_append,i,Nat.succ_mul];omega

omit [Module K V] [Field K] in
theorem pile_valid (hd : valid d.a d.cols) (hc : valid d.a d.coord) (k : ℕ) :
    valid d.a (d.pile k) := by
  induction k with
  | zero => exact hd
  | succ k i =>
    intro v hv
    rw [Arrangement.pile,List.mem_append] at hv
    exact hv.elim (hc v) (i v)

theorem pile_wall (d : Arrangement K V E) (k p : ℕ) :
    regularAt K d.a (d.pile k) p = d.wall d.goal k p := by
  funext s
  rw [regularAt,pile_occ,pile_size]
  rfl

theorem complete [Infinite K] (hd : valid d.a d.cols) (hc : valid d.a d.coord)
    (hu : On (d.slab k p) n u) (h : Local (d.wall d.goal k p) (n+1) (cob u)) :
    answer (d.slab k p) (sections K (d.pile k) p) (d.wall d.goal k p) n u := by
  have he := horizontal (K:=K) (pile_valid hd hc k) p n u
  rw [pile_size,pile_wall] at he
  exact he hu h

theorem primitive [Infinite K] (hd : valid d.a d.cols) (hc : valid d.a d.coord)
    (hu : On (d.slab k p) (n+1) u)
    (h : Local (d.wall d.goal k p) (n+1+1) (cob u)) :
    ∃ g, On (d.slab k p) n g ∧ Local (d.wall d.goal k p) (n+1) (u - cob g) := by
  obtain ⟨g,hg,z,_,hz,he⟩ := complete hd hc hu h
  refine ⟨g,hg,fun l hl => ?_⟩
  simpa only [hz (by omega),sub_zero,Pi.sub_apply] using he l hl
end
end Saxton.Log
