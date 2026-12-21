/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Dependency closures and greedy reservation

The constraints `g ∈ C` have sizes `t g ≥ 1` and coordinate sets `W g`. With a parameter `a`
(which will be `4 r`), a constraint `g` is *low* at level `n` if `(a * t g) ^ 8 ≤ n`. The closure
`clo n f` of a coordinate `f` at level `n` consists of `f` and, for every low constraint `g` with
`f ∈ W g`, of the closures `clo (t g) j` of all `j ∈ W g`. Since `t g < n`, the recursion
terminates.

* `card_clo_le` and `card_back_le`: if `#(W g) ≤ a * t g`, and at most `a * τ` constraints with
  `t g ≤ τ` contain any one coordinate, then every closure at level `n` has at most `n ^ (1/3)`
  elements, and every coordinate lies in at most `n ^ (1/3)` closures.
* `exists_greedy_blocks`: a greedy choice of `h` coordinates in each of several disjoint sets, with
  pairwise disjoint closures.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Large

variable {ι κ : Type*} [DecidableEq ι]

/-- The closure of the coordinate `f` at level `n`. -/
def clo (C : Finset κ) (W : κ → Finset ι) (t : κ → ℕ) (a : ℕ) (n : ℕ) (f : ι) : Finset ι :=
  insert f ((C.filter fun g ↦ f ∈ W g ∧ (a * t g) ^ 8 ≤ n ∧ t g < n).attach.biUnion fun g ↦
    (W g.val).biUnion fun j ↦ clo C W t a (t g.val) j)
termination_by n
decreasing_by exact (mem_filter.mp g.property).2.2.2

variable {C : Finset κ} {W : κ → Finset ι} {t : κ → ℕ} {a : ℕ}

theorem mem_clo {n : ℕ} {f x : ι} : x ∈ clo C W t a n f ↔ x = f ∨ ∃ g ∈ C, f ∈ W g ∧
    (a * t g) ^ 8 ≤ n ∧ t g < n ∧ ∃ j ∈ W g, x ∈ clo C W t a (t g) j := by
  rw [clo]
  simp only [mem_insert, mem_biUnion, mem_attach, true_and, Subtype.exists, mem_filter]
  constructor
  · rintro (h | ⟨g, ⟨hgC, hf, h1, h2⟩, j, hj, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hgC, hf, h1, h2, j, hj, hx⟩
  · rintro (h | ⟨g, hgC, hf, h1, h2, j, hj, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, ⟨hgC, hf, h1, h2⟩, j, hj, hx⟩

theorem self_mem_clo (n : ℕ) (f : ι) : f ∈ clo C W t a n f := mem_clo.mpr (Or.inl rfl)

theorem clo_mono {n n' : ℕ} (h : n ≤ n') (f : ι) : clo C W t a n f ⊆ clo C W t a n' f := by
  intro x hx
  rcases mem_clo.mp hx with hx | ⟨g, hg, hf, h1, h2, hj⟩
  · exact mem_clo.mpr (Or.inl hx)
  · exact mem_clo.mpr (Or.inr ⟨g, hg, hf, h1.trans h, h2.trans_le h, hj⟩)

/-- The closure of a constraint `g` lies in the closure of every coordinate `f ∈ W g` for which
`g` is low. -/
theorem biUnion_clo_subset {n : ℕ} {f : ι} {g : κ} (hg : g ∈ C) (hf : f ∈ W g)
    (h : (a * t g) ^ 8 ≤ n) (h' : t g < n) :
    (W g).biUnion (clo C W t a (t g)) ⊆ clo C W t a n f := by
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
  exact mem_clo.mpr (Or.inr ⟨g, hg, hf, h, h', j, hj, hx⟩)

theorem lt_of_low {n τ : ℕ} (ha : 2 ≤ a) (hτ : 1 ≤ τ) (h : (a * τ) ^ 8 ≤ n) : τ < n := by
  calc τ < 2 * τ := by omega
    _ ≤ a * τ := Nat.mul_le_mul_right τ ha
    _ ≤ (a * τ) ^ 8 := Nat.le_self_pow (by norm_num) _
    _ ≤ n := h

/-- The largest cube root. -/
def cbrt (n : ℕ) : ℕ := Nat.findGreatest (fun c ↦ c ^ 3 ≤ n) n

theorem cbrt_pow_le (n : ℕ) : cbrt n ^ 3 ≤ n := by
  have := Nat.findGreatest_spec (P := fun c ↦ c ^ 3 ≤ n) (Nat.zero_le n) (by simp)
  exact this

theorem le_cbrt {n c : ℕ} (h : c ^ 3 ≤ n) : c ≤ cbrt n :=
  Nat.le_findGreatest ((Nat.le_self_pow (by norm_num) c).trans h) h

theorem cbrt_mono {m n : ℕ} (h : m ≤ n) : cbrt m ≤ cbrt n := le_cbrt ((cbrt_pow_le m).trans h)

theorem one_le_cbrt {n : ℕ} (h : 1 ≤ n) : 1 ≤ cbrt n := le_cbrt (by simpa using h)

/-- The size recursion: `(1 + (a τ) ^ 2 c) ^ 3 ≤ n` if `c ^ 3 ≤ τ` and `(a τ) ^ 8 ≤ n`. -/
theorem recursion_bound {n τ c : ℕ} (ha : 3 ≤ a) (hτ : 1 ≤ τ) (hn : (a * τ) ^ 8 ≤ n)
    (hc : c ^ 3 ≤ τ) : (1 + (a * τ) * ((a * τ) * c)) ^ 3 ≤ n := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · simp only [mul_zero, add_zero, one_pow]
    exact (Nat.one_le_pow _ _ (by positivity)).trans hn
  set x := (a * τ) * ((a * τ) * c)
  have hx : 1 ≤ x := Nat.succ_le_of_lt (by positivity)
  have h1 : (1 + x) ^ 3 ≤ 8 * x ^ 3 := by
    have : 1 + x ≤ 2 * x := by omega
    calc (1 + x) ^ 3 ≤ (2 * x) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 8 * x ^ 3 := by ring
  have h2 : 8 * x ^ 3 ≤ (a * τ) ^ 8 := by
    calc 8 * x ^ 3 = 8 * (a * τ) ^ 6 * c ^ 3 := by simp only [x]; ring
      _ ≤ 8 * (a * τ) ^ 6 * τ := by gcongr
      _ ≤ (a * τ) ^ 2 * (a * τ) ^ 6 := by
          have h9 : 3 * 3 ≤ a * a := Nat.mul_le_mul ha ha
          have hττ : τ ≤ τ * τ := Nat.le_mul_self τ
          have : 8 * τ ≤ (a * τ) ^ 2 := by
            calc 8 * τ ≤ 3 * 3 * (τ * τ) := by omega
              _ ≤ a * a * (τ * τ) := Nat.mul_le_mul_right _ h9
              _ = (a * τ) ^ 2 := by ring
          calc 8 * (a * τ) ^ 6 * τ = 8 * τ * (a * τ) ^ 6 := by ring
            _ ≤ (a * τ) ^ 2 * (a * τ) ^ 6 := Nat.mul_le_mul_right _ this
      _ = (a * τ) ^ 8 := by ring
  exact h1.trans (h2.trans hn)

/-- Every closure at level `n ≥ 1` has at most `n ^ (1/3)` elements. -/
theorem card_clo_le (ha : 3 ≤ a) (ht : ∀ g ∈ C, 1 ≤ t g) (hW : ∀ g ∈ C, #(W g) ≤ a * t g)
    (hdeg : ∀ f τ, #(C.filter fun g ↦ f ∈ W g ∧ t g ≤ τ) ≤ a * τ) :
    ∀ n ≥ 1, ∀ f, #(clo C W t a n f) ≤ cbrt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn f
  set L := C.filter fun g ↦ f ∈ W g ∧ (a * t g) ^ 8 ≤ n ∧ t g < n
  have hclo : clo C W t a n f ⊆ insert f (L.biUnion fun g ↦ (W g).biUnion (clo C W t a (t g))) := by
    intro x hx
    rcases mem_clo.mp hx with hx | ⟨g, hg, hf, h1, h2, j, hj, hx⟩
    · exact mem_insert.mpr (Or.inl hx)
    · exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨hg, hf, h1, h2⟩,
        mem_biUnion.mpr ⟨j, hj, hx⟩⟩))
  refine le_cbrt ?_
  refine (Nat.pow_le_pow_left (card_le_card hclo) 3).trans ?_
  rcases L.eq_empty_or_nonempty with hL | hL
  · rw [hL, biUnion_empty, insert_empty_eq, card_singleton]; simpa using hn
  obtain ⟨g₀, hg₀, hτ⟩ := exists_mem_eq_sup L hL t
  set τ := L.sup t
  have hg₀' := mem_filter.mp hg₀
  have hτ1 : 1 ≤ τ := hτ ▸ ht g₀ hg₀'.1
  have hτn : (a * τ) ^ 8 ≤ n := hτ ▸ hg₀'.2.2.1
  have hle : ∀ g ∈ L, t g ≤ τ := fun g hg ↦ le_sup (f := t) hg
  refine le_trans (Nat.pow_le_pow_left ?_ 3) (recursion_bound ha hτ1 hτn (cbrt_pow_le τ))
  calc #(insert f (L.biUnion fun g ↦ (W g).biUnion (clo C W t a (t g))))
      ≤ #(L.biUnion fun g ↦ (W g).biUnion (clo C W t a (t g))) + 1 := card_insert_le _ _
    _ ≤ ∑ g ∈ L, #((W g).biUnion (clo C W t a (t g))) + 1 := by gcongr; exact card_biUnion_le
    _ ≤ ∑ _g ∈ L, (a * τ) * cbrt τ + 1 := by
        gcongr with g hg
        have hg' := mem_filter.mp hg
        have hgτ := hle g hg
        calc #((W g).biUnion (clo C W t a (t g))) ≤ ∑ j ∈ W g, #(clo C W t a (t g) j) :=
              card_biUnion_le
          _ ≤ ∑ _j ∈ W g, cbrt τ := sum_le_sum fun j _ ↦
              (ih (t g) hg'.2.2.2 (ht g hg'.1) j).trans (cbrt_mono hgτ)
          _ = #(W g) * cbrt τ := by rw [sum_const, smul_eq_mul]
          _ ≤ (a * τ) * cbrt τ := by
              gcongr
              exact (hW g hg'.1).trans (Nat.mul_le_mul_left a hgτ)
    _ ≤ (a * τ) * ((a * τ) * cbrt τ) + 1 := by
        rw [sum_const, smul_eq_mul]
        gcongr
        refine le_trans (card_le_card fun g hg ↦ ?_) (hdeg f τ)
        have hg' := mem_filter.mp hg
        exact mem_filter.mpr ⟨hg'.1, hg'.2.1, hle g hg⟩
    _ = 1 + (a * τ) * ((a * τ) * cbrt τ) := by ring

variable [Fintype ι]

/-- Every coordinate lies in at most `n ^ (1/3)` closures at level `n ≥ 1`. -/
theorem card_back_le (ha : 3 ≤ a) (ht : ∀ g ∈ C, 1 ≤ t g) (hW : ∀ g ∈ C, #(W g) ≤ a * t g)
    (hdeg : ∀ f τ, #(C.filter fun g ↦ f ∈ W g ∧ t g ≤ τ) ≤ a * τ) :
    ∀ n ≥ 1, ∀ x, #(univ.filter fun f ↦ x ∈ clo C W t a n f) ≤ cbrt n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn x
  set L := C.filter fun g ↦ (a * t g) ^ 8 ≤ n ∧ t g < n
  refine le_cbrt ?_
  rcases L.eq_empty_or_nonempty with hL | hL
  · have hsub : (univ.filter fun f ↦ x ∈ clo C W t a n f) ⊆ {x} := by
      intro f hf
      rcases mem_clo.mp (mem_filter.mp hf).2 with h | ⟨g, hg, _, h1, h2, _⟩
      · exact mem_singleton.mpr h.symm
      · have hgL : g ∈ L := mem_filter.mpr ⟨hg, h1, h2⟩
        rw [hL] at hgL
        exact absurd hgL (notMem_empty g)
    refine (Nat.pow_le_pow_left (card_le_card hsub) 3).trans ?_
    simpa using hn
  obtain ⟨g₀, hg₀, hτ⟩ := exists_mem_eq_sup L hL t
  set τ := L.sup t
  have hg₀' := mem_filter.mp hg₀
  have hτ1 : 1 ≤ τ := hτ ▸ ht g₀ hg₀'.1
  have hτn : (a * τ) ^ 8 ≤ n := hτ ▸ hg₀'.2.1
  have hτlt : τ < n := hτ ▸ hg₀'.2.2
  have hle : ∀ g ∈ L, t g ≤ τ := fun g hg ↦ le_sup (f := t) hg
  set J := univ.filter fun f ↦ x ∈ clo C W t a τ f
  have hJ : #J ^ 3 ≤ τ := (Nat.pow_le_pow_left (ih τ hτlt hτ1 x) 3).trans (cbrt_pow_le τ)
  have hsub : (univ.filter fun f ↦ x ∈ clo C W t a n f) ⊆ insert x
      ((J.biUnion fun j ↦ C.filter fun g ↦ j ∈ W g ∧ t g ≤ τ).biUnion W) := by
    intro f hf
    rcases mem_clo.mp (mem_filter.mp hf).2 with h | ⟨g, hg, hfg, h1, h2, j, hj, hx⟩
    · exact mem_insert.mpr (Or.inl h.symm)
    · have hgL : g ∈ L := mem_filter.mpr ⟨hg, h1, h2⟩
      have hgτ := hle g hgL
      refine mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨g, mem_biUnion.mpr ⟨j, ?_, ?_⟩, hfg⟩))
      · exact mem_filter.mpr ⟨mem_univ _, clo_mono hgτ j hx⟩
      · exact mem_filter.mpr ⟨hg, hj, hgτ⟩
  refine (Nat.pow_le_pow_left (card_le_card hsub) 3).trans ?_
  refine le_trans (Nat.pow_le_pow_left ?_ 3) (recursion_bound ha hτ1 hτn hJ)
  calc #(insert x ((J.biUnion fun j ↦ C.filter fun g ↦ j ∈ W g ∧ t g ≤ τ).biUnion W))
      ≤ #((J.biUnion fun j ↦ C.filter fun g ↦ j ∈ W g ∧ t g ≤ τ).biUnion W) + 1 :=
        card_insert_le _ _
    _ ≤ ∑ g ∈ J.biUnion fun j ↦ C.filter fun g ↦ j ∈ W g ∧ t g ≤ τ, #(W g) + 1 := by
        gcongr; exact card_biUnion_le
    _ ≤ ∑ _g ∈ J.biUnion fun j ↦ C.filter fun g ↦ j ∈ W g ∧ t g ≤ τ, a * τ + 1 := by
        gcongr with g hg
        obtain ⟨j, _, hg⟩ := mem_biUnion.mp hg
        obtain ⟨hgC, _, hgτ⟩ := mem_filter.mp hg
        exact (hW g hgC).trans (Nat.mul_le_mul_left a hgτ)
    _ = #(J.biUnion fun j ↦ C.filter fun g ↦ j ∈ W g ∧ t g ≤ τ) * (a * τ) + 1 := by
        rw [sum_const, smul_eq_mul]
    _ ≤ (#J * (a * τ)) * (a * τ) + 1 := by
        gcongr
        refine card_biUnion_le.trans ?_
        calc ∑ j ∈ J, #(C.filter fun g ↦ j ∈ W g ∧ t g ≤ τ) ≤ ∑ _j ∈ J, a * τ :=
              sum_le_sum fun j _ ↦ hdeg j τ
          _ = #J * (a * τ) := by rw [sum_const, smul_eq_mul]
    _ = 1 + (a * τ) * ((a * τ) * #J) := by ring

/-- At most `cbrt n ^ 2` coordinates have closures at level `n` that meet a given closure. -/
theorem card_conflict_le (ha : 3 ≤ a) (ht : ∀ g ∈ C, 1 ≤ t g) (hW : ∀ g ∈ C, #(W g) ≤ a * t g)
    (hdeg : ∀ f τ, #(C.filter fun g ↦ f ∈ W g ∧ t g ≤ τ) ≤ a * τ) {n : ℕ} (hn : 1 ≤ n) (f : ι) :
    #(univ.filter fun f' ↦ ¬ Disjoint (clo C W t a n f) (clo C W t a n f')) ≤ cbrt n * cbrt n := by
  have hsub : (univ.filter fun f' ↦ ¬ Disjoint (clo C W t a n f) (clo C W t a n f')) ⊆
      (clo C W t a n f).biUnion fun x ↦ univ.filter fun f' ↦ x ∈ clo C W t a n f' := by
    intro f' hf'
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp (mem_filter.mp hf').2
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hx'⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ x ∈ clo C W t a n f, #(univ.filter fun f' ↦ x ∈ clo C W t a n f')
      ≤ ∑ _x ∈ clo C W t a n f, cbrt n := sum_le_sum fun x _ ↦ card_back_le ha ht hW hdeg n hn x
    _ = #(clo C W t a n f) * cbrt n := by rw [sum_const, smul_eq_mul]
    _ ≤ cbrt n * cbrt n := by gcongr; exact card_clo_le ha ht hW hdeg n hn f

omit [Fintype ι] in
/-- **Greedy choice.** If every element conflicts with at most `K` elements, and `A` has at least
`(#X + n) K` elements, then `n` elements of `A` can be added to the conflict-free set `X`. -/
theorem exists_greedy {N : ι → Finset ι} {K : ℕ} (hself : ∀ x, x ∈ N x)
    (hsymm : ∀ x y, y ∈ N x → x ∈ N y) (hK : ∀ x, #(N x) ≤ K) (hK1 : 1 ≤ K) :
    ∀ (n : ℕ) (A X : Finset ι), (∀ x ∈ X, ∀ y ∈ X, x ≠ y → y ∉ N x) → (#X + n) * K ≤ #A →
      ∃ Y ⊆ A, #Y = n ∧ Disjoint X Y ∧ ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x ≠ y → y ∉ N x := by
  intro n
  induction n with
  | zero =>
    intro A X hX _
    exact ⟨∅, empty_subset _, card_empty, disjoint_empty_right _, by simpa using hX⟩
  | succ n ih =>
    intro A X hX hA
    have hlt : #(X.biUnion N) < #A := by
      calc #(X.biUnion N) ≤ ∑ x ∈ X, #(N x) := card_biUnion_le
        _ ≤ ∑ _x ∈ X, K := sum_le_sum fun x _ ↦ hK x
        _ = #X * K := by rw [sum_const, smul_eq_mul]
        _ < (#X + (n + 1)) * K := by nlinarith
        _ ≤ #A := hA
    obtain ⟨y, hyA, hyN⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hyX : y ∉ X := fun h ↦ hyN (mem_biUnion.mpr ⟨y, h, hself y⟩)
    have hyN' : ∀ x ∈ X, y ∉ N x := fun x hx h ↦ hyN (mem_biUnion.mpr ⟨x, hx, h⟩)
    have hX' : ∀ x ∈ insert y X, ∀ z ∈ insert y X, x ≠ z → z ∉ N x := by
      intro x hx z hz hne
      rcases mem_insert.mp hx with hxy | hx' <;> rcases mem_insert.mp hz with hzy | hz'
      · exact absurd (hxy.trans hzy.symm) hne
      · subst hxy; exact fun h ↦ hyN' z hz' (hsymm _ _ h)
      · subst hzy; exact hyN' x hx'
      · exact hX x hx' z hz' hne
    obtain ⟨Y, hYA, hYn, hYX, hY⟩ := ih A (insert y X) hX' (by
      rw [card_insert_of_notMem hyX]
      calc (#X + 1 + n) * K = (#X + (n + 1)) * K := by ring
        _ ≤ #A := hA)
    have hyY : y ∉ Y := fun h ↦ disjoint_left.mp hYX (mem_insert_self y X) h
    refine ⟨insert y Y, insert_subset hyA hYA, by rw [card_insert_of_notMem hyY, hYn], ?_, ?_⟩
    · rw [disjoint_insert_right]
      exact ⟨hyX, (disjoint_insert_left.mp hYX).2⟩
    · intro x hx z hz
      refine hY x ?_ z ?_
      · rw [insert_union]
        rcases mem_union.mp hx with hx | hx
        · exact mem_insert_of_mem (mem_union_left _ hx)
        · rcases mem_insert.mp hx with rfl | hx
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_right _ hx)
      · rw [insert_union]
        rcases mem_union.mp hz with hz | hz
        · exact mem_insert_of_mem (mem_union_left _ hz)
        · rcases mem_insert.mp hz with rfl | hz
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_right _ hz)

omit [Fintype ι] in
/-- Greedy choice of `h` conflict-free elements in each of several sets `P v`. -/
theorem exists_greedy_blocks {β : Type*} {N : ι → Finset ι} {K : ℕ} (hself : ∀ x, x ∈ N x)
    (hsymm : ∀ x y, y ∈ N x → x ∈ N y) (hK : ∀ x, #(N x) ≤ K) (hK1 : 1 ≤ K) {h M : ℕ}
    {P : β → Finset ι} (V : Finset β) (hV : #V ≤ M) (hP : ∀ v ∈ V, (M * h) * K ≤ #(P v)) :
    ∃ X : Finset ι, #X ≤ #V * h ∧ (∀ v ∈ V, h ≤ #(X ∩ P v)) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → y ∉ N x := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert v V hv ih =>
    rw [card_insert_of_notMem hv] at hV
    obtain ⟨X, hX, hXV, hXN⟩ := ih (by omega) fun u hu ↦ hP u (mem_insert_of_mem hu)
    have hPv := hP v (mem_insert_self v V)
    obtain ⟨Y, hYP, hYh, _, hYN⟩ := exists_greedy hself hsymm hK hK1 h (P v) X hXN (by
      refine le_trans (Nat.mul_le_mul_right K ?_) hPv
      calc #X + h ≤ #V * h + h := by omega
        _ = (#V + 1) * h := by ring
        _ ≤ M * h := Nat.mul_le_mul_right h hV)
    refine ⟨X ∪ Y, ?_, ?_, hYN⟩
    · rw [card_insert_of_notMem hv]
      calc #(X ∪ Y) ≤ #X + #Y := card_union_le _ _
        _ ≤ #V * h + h := by omega
        _ = (#V + 1) * h := by ring
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · rw [← hYh]
        exact card_le_card fun x hx ↦ mem_inter.mpr ⟨mem_union_right _ hx, hYP hx⟩
      · refine (hXV u hu).trans (card_le_card ?_)
        exact inter_subset_inter_right subset_union_left

end LittleGrasshopper.TwoWeight.Large
