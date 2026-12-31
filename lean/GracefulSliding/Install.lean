/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Value
import GracefulSliding.Crossing

/-!
# Installing a chain of edges at a label

Let `a` be a label, and let `g 1, …, g l` be lengths of edges in the tree of `a`, such that the edge
of length `g (i + 1)` lies on the path from `a` to `a + g i`. We can move the edges of length
`g l, …, g 1`, in this order: the first one to a position between two trees, and the others to the
label `a`. Short edges keep the pieces of the tree attached.
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

variable {c N k b : ℕ} {D A : Finset ℕ} {p p' : ℕ → ℕ}

/-! ### Paths inside a tree -/

/-- A path uses only edges in its own tree. -/
theorem join_restrict {D₀ : Finset ℕ} {w r : ℕ}
    (h : ∀ d ∈ D, Join (Sp D p) (p d) w → d ∈ D₀) (hj : Join (Sp D p) w r) :
    Join (Sp D₀ p) w r := by
  obtain ⟨D', hD', h1, h2, -⟩ := join_inside hj
  exact h2.mono (Sp_mono fun d hd ↦ h d (hD' hd) (h1 d hd))

theorem mem_sup_span_exchange {K : Submodule ℚ V} {x y : V} (h : x ∈ K ⊔ span ℚ {y})
    (hx : x ∉ K) : y ∈ K ⊔ span ℚ {x} := by
  have h1 : x ∈ span ℚ (insert y (K : Set V)) := by
    rw [span_insert, span_eq, sup_comm]; exact h
  have h2 := mem_span_insert_exchange h1 (by rwa [span_eq])
  rwa [span_insert, span_eq, sup_comm] at h2

/-- An independent pair of pairs. -/
theorem pair_exchange {K : Submodule ℚ V} {x y x' y' : ℕ}
    (h : Join (K ⊔ span ℚ {δ x' - δ y'}) x y) (hn : ¬ Join K x y) :
    Join (K ⊔ span ℚ {δ x - δ y}) x' y' :=
  mem_sup_span_exchange h hn

/-- A tree that contains no end of the pair is not affected. -/
theorem not_join_pair {K : Submodule ℚ V} (hK : Graphic K) {w y x x' : ℕ} (h : ¬ Join K w y)
    (h1 : ¬ Join K w x) (h2 : ¬ Join K w x') : ¬ Join (K ⊔ span ℚ {δ x - δ x'}) w y := by
  intro hj
  rcases join_sup_pair hK hj with h' | h' | h'
  exacts [h h', h1 h'.1, h2 h'.1]

/-- Remove some representatives. -/
theorem Rooted.exists_drop (h : Rooted N (Set.Iic c) D p) (hcN : c ≤ N) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ≤ N) (hd : ∀ s ∈ S, ∀ s' ∈ S, Join (Sp D p) s s' → s = s') :
    ∃ R : Finset ℕ, (R : Set ℕ) ⊆ Set.Iic c ∧ #D + #R + #S = N + 1 ∧
      ∀ w ≤ N, (∀ s ∈ S, ¬ Join (Sp D p) w s) → ∃ r ∈ R, Join (Sp D p) w r := by
  classical
  obtain ⟨R, hRc, hc, ht⟩ := h.exists_reps fun w hw ↦ by rw [Set.mem_Iic] at hw; omega
  have hrep : ∀ x ≤ N, ∃ r ∈ R, Join (Sp D p) x r := fun x hx ↦ by
    obtain ⟨w, hw, h'⟩ := exists_join_of_mem (graphic_Sp _ _) (ht x hx)
    exact ⟨w, by simpa using hw, h'⟩
  choose! f hf hf' using hrep
  have h1 : S.image f ⊆ R := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hr
    exact hf s (hS s hs)
  have h2 : #(S.image f) = #S := card_image_of_injOn fun s hs s' hs' he ↦ by
    have he' : f s = f s' := he
    exact hd s hs s' hs' ((hf' s (hS s hs)).trans (he' ▸ (hf' s' (hS s' hs')).symm))
  refine ⟨R \ S.image f, fun x hx ↦ hRc (mem_sdiff.1 (mem_coe.1 hx)).1, ?_, fun w hw hn ↦ ?_⟩
  · rw [card_sdiff_of_subset h1, h2]
    have := card_le_card h1
    omega
  · refine ⟨f w, mem_sdiff.2 ⟨hf w hw, fun h3 ↦ ?_⟩, hf' w hw⟩
    obtain ⟨s, hs, he⟩ := mem_image.1 h3
    exact hn s hs ((hf' w hw).trans (he ▸ (hf' s (hS s hs)).symm))

/-! ### Chains -/

/-- The lengths `g i, …, g l`. -/
def gs (g : ℕ → ℕ) (i l : ℕ) : Finset ℕ := (Icc i l).image g

theorem mem_gs {g : ℕ → ℕ} {i l d : ℕ} : d ∈ gs g i l ↔ ∃ m, i ≤ m ∧ m ≤ l ∧ g m = d := by
  simp [gs, and_assoc]

/-- A chain in the tree of `a`, whose edges have the lengths in `A`. -/
structure Local (A : Finset ℕ) (p : ℕ → ℕ) (a l : ℕ) (g : ℕ → ℕ) : Prop where
  tree : ∀ d ∈ A, Join (Sp A p) (p d) a
  mem : ∀ m, 1 ≤ m → m ≤ l → g m ∈ A
  inj : ∀ m m', 1 ≤ m → m ≤ l → 1 ≤ m' → m' ≤ l → g m = g m' → m = m'
  path : ∀ i < l, Join (Sp (A \ gs g (i + 2) l : Finset ℕ) p) (a + g i) a
  edge : ∀ i < l, vec (g (i + 1)) (p (g (i + 1))) ∈
    Sp (A \ gs g (i + 1) l : Finset ℕ) p ⊔ span ℚ {δ (a + g i) - δ a}

variable {a l q : ℕ} {g : ℕ → ℕ}

theorem Local.congr (h : Local A p a l g) (hp : ∀ d ∈ A, p d = p' d) : Local A p' a l g := by
  have e : ∀ B : Finset ℕ, Sp (A \ B : Finset ℕ) p = Sp (A \ B : Finset ℕ) p' := fun B ↦
    Sp_congr fun d hd ↦ hp d (mem_sdiff.1 (mem_coe.1 hd)).1
  refine ⟨fun d hd ↦ ?_, h.mem, h.inj, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [← hp d hd, ← Sp_congr (p := p) hp]; exact h.tree d hd
  · rw [← e]; exact h.path i hi
  · rw [← e, ← hp _ (h.mem _ (by omega) (by omega))]; exact h.edge i hi

/-- The edges of the tree are spanned after the chain has been moved. -/
theorem Local.le_of_chain (h : Local A p a l g) {M : Submodule ℚ V} {i : ℕ} (hi : 1 ≤ i)
    (h1 : Sp (A \ gs g i l : Finset ℕ) p ≤ M) (h2 : ∀ m, i ≤ m + 1 → m < l → Join M (a + g m) a) :
    Sp A p ≤ M := by
  induction hn : l + 1 - i generalizing i with
  | zero =>
    refine le_trans (Sp_mono fun d hd ↦ ?_) h1
    rw [mem_coe, mem_sdiff, mem_gs]
    exact ⟨hd, fun ⟨m, h3, h4, _⟩ ↦ by omega⟩
  | succ n ih =>
    refine ih (i := i + 1) (by omega) (Sp_le fun d hd ↦ ?_) (fun m h3 h4 ↦ h2 m (by omega) h4)
      (by omega)
    rw [mem_coe, mem_sdiff, mem_gs] at hd
    by_cases hdi : d = g i
    · subst hdi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine sup_le h1 ?_ (h.edge j (by omega))
      rw [span_le, Set.singleton_subset_iff]
      exact h2 j le_rfl (by omega)
    · refine h1 (vec_mem_Sp ?_)
      rw [mem_coe, mem_sdiff, mem_gs]
      refine ⟨hd.1, fun ⟨m, h3, h4, h5⟩ ↦ hd.2 ⟨m, ?_, h4, h5⟩⟩
      have : m ≠ i := by rintro rfl; exact hdi h5.symm
      omega

/-- The positions after the lengths `g i, …, g l` have been moved. -/
def inst (g : ℕ → ℕ) (l a q i : ℕ) (p : ℕ → ℕ) : ℕ → ℕ :=
  open scoped Classical in
  fun d ↦ if ∃ m, i ≤ m ∧ m < l ∧ g m = d then a else if g l = d ∧ i ≤ l then q else p d

theorem inst_mid {i m : ℕ} (h1 : i ≤ m) (h2 : m < l) : inst g l a q i p (g m) = a :=
  ite_eq_left ⟨m, h1, h2, rfl⟩

theorem inst_last {i : ℕ} (h1 : i ≤ l) (h2 : ∀ m, i ≤ m → m < l → g m ≠ g l) :
    inst g l a q i p (g l) = q := by
  unfold inst
  rw [ite_eq_right (by rintro ⟨m, h3, h4, h5⟩; exact h2 m h3 h4 h5), ite_eq_left ⟨rfl, h1⟩]

theorem inst_other {i d : ℕ} (h : d ∉ gs g i l) : inst g l a q i p d = p d := by
  rw [mem_gs] at h
  unfold inst
  rw [ite_eq_right (by rintro ⟨m, h3, h4, h5⟩; exact h ⟨m, h3, h4.le, h5⟩),
    ite_eq_right (by rintro ⟨h1, h2⟩; exact h ⟨l, h2, le_rfl, h1⟩)]

theorem inst_succ {i : ℕ} (hi : i < l) :
    inst g l a q i p = Function.update (inst g l a q (i + 1) p) (g i) a := by
  funext d
  by_cases hd : d = g i
  · subst hd; rw [Function.update_self, inst_mid le_rfl hi]
  · rw [Function.update_of_ne hd]
    have h1 : (∃ m, i ≤ m ∧ m < l ∧ g m = d) ↔ ∃ m, i + 1 ≤ m ∧ m < l ∧ g m = d := by
      constructor
      · rintro ⟨m, h1, h2, h3⟩
        have : m ≠ i := by rintro rfl; exact hd h3.symm
        exact ⟨m, by omega, h2, h3⟩
      · rintro ⟨m, h1, h2, h3⟩; exact ⟨m, by omega, h2, h3⟩
    have h2 : (g l = d ∧ i ≤ l) ↔ (g l = d ∧ i + 1 ≤ l) := and_congr_right fun _ ↦ by omega
    unfold inst
    by_cases h3 : ∃ m, i ≤ m ∧ m < l ∧ g m = d
    · rw [ite_eq_left h3, ite_eq_left (h1.1 h3)]
    · rw [ite_eq_right h3, ite_eq_right fun h ↦ h3 (h1.2 h)]
      by_cases h4 : g l = d ∧ i ≤ l
      · rw [ite_eq_left h4, ite_eq_left (h2.1 h4)]
      · rw [ite_eq_right h4, ite_eq_right fun h ↦ h4 (h2.2 h)]

theorem inst_self : inst g l a q l p = Function.update p (g l) q := by
  funext d
  by_cases hd : d = g l
  · subst hd
    rw [Function.update_self]; exact inst_last le_rfl fun m h1 h2 ↦ by omega
  · rw [Function.update_of_ne hd]
    refine inst_other ?_
    rw [mem_gs]; rintro ⟨m, h1, h2, h3⟩
    obtain rfl : m = l := by omega
    exact hd h3.symm

theorem inst_of_lt {i : ℕ} (h : l < i) : inst g l a q i p = p := by
  funext d
  refine inst_other ?_
  rw [mem_gs]; rintro ⟨m, h1, h2, -⟩; omega

/-- All moved edges lie in a subspace. -/
theorem inst_mem {M : Submodule ℚ V} {i d : ℕ} (h : vec d (p d) ∈ M)
    (h1 : ∀ m < l, Join M (a + g m) a) (h2 : Join M (q + g l) q) :
    vec d (inst g l a q i p d) ∈ M := by
  by_cases hd : ∃ m, i ≤ m ∧ m < l ∧ g m = d
  · obtain ⟨m, h3, h4, rfl⟩ := hd
    rw [inst_mid h3 h4]; exact h1 m h4
  · unfold inst
    rw [ite_eq_right hd]
    split_ifs with h3
    · rw [← h3.1]; exact h2
    · exact h

theorem inst_bound {i d : ℕ} (h : p d + d ≤ N) (h1 : ∀ m < l, a + g m ≤ N) (h2 : q + g l ≤ N) :
    inst g l a q i p d + d ≤ N := by
  by_cases hd : ∃ m, i ≤ m ∧ m < l ∧ g m = d
  · obtain ⟨m, h3, h4, rfl⟩ := hd
    rw [inst_mid h3 h4]; exact h1 m h4
  · unfold inst
    rw [ite_eq_right hd]
    split_ifs with h3
    · rw [← h3.1]; exact h2
    · exact h

/-! ### The states between the original state and the installed chain -/

/-- Everything is spanned. -/
theorem stage_top {M : Submodule ℚ V} {y i : ℕ} (hl : Local A p a l g)
    (he : ¬ Join (Sp D p) (q + g l) q) (hy : y = q ∨ y = q + g l) (hq : q + g l ≤ N)
    (hw : ∀ w ≤ N, ¬ Join (Sp D p) w a → ¬ Join (Sp D p) w y → δ w ∈ M)
    (h2 : Sp (D \ A : Finset ℕ) p ≤ M) (h3 : Join M (q + g l) q) (h4 : δ a ∈ M) (hi : 1 ≤ i)
    (h5 : Sp (A \ gs g i l : Finset ℕ) p ≤ M)
    (h6 : ∀ m, i ≤ m + 1 → m < l → Join M (a + g m) a) : ∀ x ≤ N, δ x ∈ M := by
  have h7 := hl.le_of_chain hi h5 h6
  have h8 : Sp D p ≤ M := Sp_le fun d hd ↦ by
    by_cases hdA : d ∈ A
    · exact h7 (vec_mem_Sp hdA)
    · exact h2 (vec_mem_Sp (by simpa using ⟨hd, hdA⟩))
  have move : ∀ {u w : ℕ}, Join M u w → δ w ∈ M → δ u ∈ M := fun {u w} h h' ↦ by
    have := add_mem h h'; rwa [sub_add_cancel] at this
  have h9 : ∀ x ≤ N, ¬ Join (Sp D p) x y → δ x ∈ M := by
    intro x hx hxy
    by_cases hxa : Join (Sp D p) x a
    · exact move (hxa.mono h8) h4
    · exact hw x hx hxa hxy
  have h10 : δ y ∈ M := by
    rcases hy with rfl | rfl
    · exact move h3.symm (h9 _ hq he)
    · exact move h3 (h9 q (by omega) fun h ↦ he h.symm)
  intro x hx
  by_cases hxy : Join (Sp D p) x y
  · exact move (hxy.mono h8) h10
  · exact h9 x hx hxy

/-- A length for a short edge from the tree of `a` to the tree of `a + J`. -/
structure Contact (c : ℕ) (D A : Finset ℕ) (p : ℕ → ℕ) (a l : ℕ) (g : ℕ → ℕ) (q J : ℕ) :
    Prop where
  J2 : 2 ≤ J
  Jc : J < c
  JD : J ∉ D
  ac : a + J ≤ c
  per : ∀ i < l, Join (Sp (D \ A : Finset ℕ) p) (a + g i + J) (a + J)
  na : ¬ Join (Sp D p) (a + J) a
  nq : ¬ Join (Sp D p) (a + J) q
  nq' : ¬ Join (Sp D p) (a + J) (q + g l)

/-- New short edges do not affect the other conditions on a state. -/
theorem St.extend {r : ℕ} (h : St c N k b (D, p)) {D₁ E : Finset ℕ} {P : ℕ → ℕ} (hD : D₁ = E ∪ D)
    (hE : ∀ e ∈ E, 2 ≤ e ∧ e < c) (hEr : #E ≤ r) (hcN : c ≤ N)
    (hP : ∀ e, N - c < e → e ≤ N → P e = p e) (hr : Rooted N (Set.Iic c) D₁ P) :
    St c N k (b + r) (D₁, P) := by
  subst hD
  refine ⟨union_subset (fun e he ↦ ?_) h.sub, hr, ?_, ?_, fun e h1 h2 ↦ ?_⟩
  · have := hE e he; rw [mem_Icc]; omega
  · exact (card_le_card (sdiff_subset_sdiff subset_rfl subset_union_right)).trans h.miss
  · have h1 : ({e ∈ E ∪ D | e < c} : Finset ℕ) ⊆ {e ∈ D | e < c} ∪ E := by
      intro e he
      rw [mem_filter, mem_union] at he
      rw [mem_union, mem_filter]; tauto
    exact (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add h.short hEr))
  · obtain ⟨h3, h4⟩ := h.frozen e h1 h2
    exact ⟨mem_union_right _ h3, (hP e h1 h2).trans h4⟩

section

variable {J : ℕ → ℕ}

/-- The situation in which a chain can be installed. -/
structure Ready (c N k b : ℕ) (D A : Finset ℕ) (p : ℕ → ℕ) (a l : ℕ) (g : ℕ → ℕ) (q : ℕ)
    (J : ℕ → ℕ) : Prop where
  st : St c N k b (D, p)
  hcN : 2 * c ≤ N
  sub : A ⊆ D
  loc : Local A p a l g
  ac : a ≤ c
  he : ¬ Join (Sp D p) (q + g l) q
  hq : q + g l ≤ N
  hg : ∀ m ≤ l, g m ≤ N - c
  con : ∀ i, Contact c D A p a l g q (J i)
  ne : ∀ i, J i ≠ J (i + 1)
  nj : ∀ i, ¬ Join (Sp D p) (a + J i) (a + J (i + 1))

/-- One short edge. -/
def one (D : Finset ℕ) (P : ℕ → ℕ) (a : ℕ) (g J : ℕ → ℕ) (i : ℕ) : Pos :=
  (insert (J i) D, Function.update P (J i) (a + g (i - 1)))

/-- Two short edges. -/
def two (D : Finset ℕ) (P : ℕ → ℕ) (a : ℕ) (g J : ℕ → ℕ) (i : ℕ) : Pos :=
  (insert (J i) (insert (J (i + 1)) D),
    Function.update (Function.update P (J (i + 1)) (a + g i)) (J i) (a + g (i - 1)))

namespace Ready

variable (h : Ready c N k b D A p a l g q J)

include h

theorem loc_le : Sp A p ≤ Sp D p := Sp_mono (by exact_mod_cast h.sub)

theorem ne_J {d : ℕ} (hd : d ∈ D) (i : ℕ) : d ≠ J i := by
  rintro rfl; exact (h.con i).JD hd

theorem frozen_inst {i e : ℕ} (h1 : N - c < e) : inst g l a q i p e = p e := by
  refine inst_other ?_
  rw [mem_gs]; rintro ⟨m, -, h2, rfl⟩
  have := h.hg m h2; omega

theorem exists_reps : ∃ (R : Finset ℕ) (y : ℕ), (R : Set ℕ) ⊆ Set.Iic c ∧ #D + #R + 2 = N + 1 ∧
    (y = q ∨ y = q + g l) ∧ a ∉ R ∧
    ∀ w ≤ N, ¬ Join (Sp D p) w a → ¬ Join (Sp D p) w y →
      δ w ∈ Sp (D \ A : Finset ℕ) p ⊔ Lab (R : Set ℕ) := by
  classical
  have hcN := h.hcN; have hq := h.hq; have hac := h.ac
  obtain ⟨y, hy, hya⟩ : ∃ y, (y = q ∨ y = q + g l) ∧ ¬ Join (Sp D p) y a := by
    by_cases h1 : Join (Sp D p) q a
    · exact ⟨q + g l, .inr rfl, fun h2 ↦ h.he (h2.trans h1.symm)⟩
    · exact ⟨q, .inl rfl, h1⟩
  have hne : a ≠ y := by rintro rfl; exact hya (.refl _)
  obtain ⟨R, hR, hc, hw⟩ := h.st.rooted.exists_drop (by omega) {a, y}
    (by
      intro s hs; rw [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · omega
      · rcases hy with rfl | rfl <;> omega)
    (by
      intro s hs s' hs' hj
      rw [mem_insert, mem_singleton] at hs hs'
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
      exacts [rfl, absurd hj.symm hya, absurd hj hya, rfl])
  rw [card_pair hne] at hc
  dsimp only at hc hw
  have haR : a ∉ R := by
    intro haR
    -- the remaining labels would span everything
    have h1 : #D + #(insert y R) < N + 1 := by have := card_insert_le y R; omega
    have h2 : ∀ x ≤ N, δ x ∈ Sp D p ⊔ Lab (insert y R : Finset ℕ) := by
      intro x hx
      by_cases h3 : Join (Sp D p) x a
      · exact mem_of_join (by simp [haR]) h3
      by_cases h4 : Join (Sp D p) x y
      · exact mem_of_join (by simp) h4
      obtain ⟨r, hr, h5⟩ := hw x hx fun s hs ↦ by
        rw [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      exact mem_of_join (by simp [hr]) h5
    have h3 := h.st.rooted.exists_drop (by omega) ∅ (by simp) (by simp)
    obtain ⟨R', -, h4, -⟩ := h3
    have hi := indep_of_card h1.le h2
    -- add a dummy label outside of `[0, N]`
    have h5 : ∀ x ≤ N, δ x ∈ Sp D p ⊔ Lab (insert y R : Finset ℕ) := h2
    have h6 : Module.finrank ℚ (Lab (Set.Iic N)) ≤ #D + #(insert y R) := by
      have h7 : Lab (Set.Iic N) ≤ span ℚ ((D.image fun d ↦ vec d (p d)) ∪ (insert y R).image δ :
          Finset V) := by
        rw [coe_union, coe_image, coe_image, span_union]
        exact Lab_le fun x hx ↦ h5 x hx
      refine (Submodule.finrank_mono h7).trans ((finrank_span_finset_le_card _).trans ?_)
      exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    rw [finrank_Lab_Iic] at h6
    omega
  refine ⟨R, y, hR, by omega, hy, haR, fun w hwN hwa hwy ↦ ?_⟩
  obtain ⟨r, hr, h1⟩ := hw w hwN fun s hs ↦ by
    rw [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl <;> assumption
  refine mem_of_join (mem_coe.2 hr) (join_restrict (fun d hd hdw ↦ ?_) h1)
  exact mem_sdiff.2 ⟨hd, fun hdA ↦ hwa (hdw.symm.trans ((h.loc.tree d hdA).mono h.loc_le))⟩

theorem inst_spec {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ l) :
    inst g l a q i p (g l) = q ∧ (∀ d ∈ D \ gs g i l, inst g l a q i p d = p d) ∧
      ∀ m, i ≤ m → m < l → inst g l a q i p (g m) = a := by
  refine ⟨inst_last hil fun m h1 h2 h3 ↦ ?_, fun d hd ↦ inst_other (mem_sdiff.1 hd).2,
    fun m h1 h2 ↦ inst_mid h1 h2⟩
  have := h.loc.inj m l (by omega) h2.le (by omega) le_rfl h3; omega

theorem contact_mem {M : Submodule ℚ V} {y : ℕ} (hy : y = q ∨ y = q + g l)
    (hw : ∀ w ≤ N, ¬ Join (Sp D p) w a → ¬ Join (Sp D p) w y → δ w ∈ M)
    (h2 : Sp (D \ A : Finset ℕ) p ≤ M) {i j : ℕ} (hi : i < l)
    (h3 : Join M (a + g i + J j) (a + g i)) : δ (a + g i) ∈ M := by
  have hc := h.con j
  have h1 : δ (a + J j) ∈ M := by
    refine hw _ (by have := hc.ac; have := h.hcN; omega) hc.na ?_
    rcases hy with rfl | rfl
    exacts [hc.nq, hc.nq']
  have h4 := add_mem ((hc.per i hi).mono h2 : Join M _ _) h1
  rw [sub_add_cancel] at h4
  have h5 := sub_mem h4 h3
  rwa [sub_sub_cancel] at h5

/-- The state with one short edge. -/
theorem st_one {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ l) :
    St c N k (b + 1) (one D (inst g l a q i p) a g J i) := by
  classical
  obtain ⟨R, y, hR, hc, hy, haR, hw⟩ := h.exists_reps
  obtain ⟨e1, e2, e3⟩ := h.inst_spec hi hil
  have hcN := h.hcN
  set P := Function.update (inst g l a q i p) (J i) (a + g (i - 1)) with hP
  have hPD : ∀ d ∈ D, P d = inst g l a q i p d := fun d hd ↦
    Function.update_of_ne (h.ne_J hd i) _ _
  have hPJ : P (J i) = a + g (i - 1) := Function.update_self _ _ _
  set M := Sp (insert (J i) D : Finset ℕ) P ⊔ Lab (insert a R : Finset ℕ) with hM
  have m0 : ∀ d ∈ D, vec d (inst g l a q i p d) ∈ M := fun d hd ↦ by
    rw [← hPD d hd]; exact mem_sup_left (vec_mem_Sp (by simp [hd]))
  have m1 : ∀ d ∈ D \ gs g i l, vec d (p d) ∈ M := fun d hd ↦ by
    rw [← e2 d hd]; exact m0 d (mem_sdiff.1 hd).1
  have hgA : ∀ d ∈ gs g i l, d ∈ A := fun d hd ↦ by
    obtain ⟨m, h1, h2, rfl⟩ := mem_gs.1 hd; exact h.loc.mem m (by omega) h2
  have m2 : Sp (D \ A : Finset ℕ) p ≤ M := Sp_le fun d hd ↦ by
    have hd' := mem_sdiff.1 (mem_coe.1 hd)
    exact m1 d (mem_sdiff.2 ⟨hd'.1, fun h' ↦ hd'.2 (hgA d h')⟩)
  have m3 : δ a ∈ M := mem_sup_right (δ_mem_Lab (by simp))
  have m4 : ∀ w ≤ N, ¬ Join (Sp D p) w a → ¬ Join (Sp D p) w y → δ w ∈ M := fun w h1 h2 h3 ↦
    sup_le m2 ((Lab_mono (by simp)).trans le_sup_right) (hw w h1 h2 h3)
  have m5 : δ (a + g (i - 1)) ∈ M := by
    refine h.contact_mem hy m4 m2 (j := i) (by omega) ?_
    have : vec (J i) (P (J i)) ∈ M := mem_sup_left (vec_mem_Sp (by simp))
    rwa [hPJ] at this
  have top := stage_top (N := N) (M := M) (y := y) (i := i) h.loc h.he hy h.hq m4 m2
    (by have := m0 _ (h.sub (h.loc.mem l (by omega) le_rfl)); rwa [e1] at this) m3 hi
    (Sp_le fun d hd ↦ m1 d (by
      have hd' := mem_sdiff.1 (mem_coe.1 hd); exact mem_sdiff.2 ⟨h.sub hd'.1, hd'.2⟩))
    (fun m h1 h2 ↦ by
      by_cases hm : m = i - 1
      · subst hm; exact sub_mem m5 m3
      · have := m0 _ (h.sub (h.loc.mem m (by omega) h2.le))
        rwa [e3 m (by omega) h2] at this)
  refine h.st.extend (E := {J i}) (by rw [singleton_union]) (by
    intro e he; rw [mem_singleton] at he; subst he; exact ⟨(h.con i).J2, (h.con i).Jc⟩) (by simp)
    (by omega) (fun e h1 _ ↦ ?_) (rooted_of_card (R := insert a R) (fun d hd ↦ ?_) ?_ ?_ top)
  · change P e = p e
    rw [hP, Function.update_of_ne (by have := (h.con i).Jc; omega)]; exact h.frozen_inst h1
  · rcases mem_insert.1 hd with rfl | hd'
    · have := h.hg (i - 1) (by omega); have := (h.con i).ac; have := (h.con i).J2
      change _ ∧ P (J i) + J i ≤ N
      rw [hPJ]; omega
    · have h1 := h.st.rooted.bound d hd'
      refine ⟨h1.1, ?_⟩
      change P d + d ≤ N
      rw [hPD d hd']
      exact inst_bound h1.2 (fun m hm ↦ by have := h.hg m hm.le; have := h.ac; omega) h.hq
  · intro x hx
    rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx
    · exact h.ac
    · exact hR hx
  · rw [card_insert_of_notMem (h.con i).JD, card_insert_of_notMem haR]; omega

/-- The states with two short edges. The length `g i` may have been moved already. -/
theorem st_two {i i' : ℕ} (hi : 1 ≤ i) (hil : i < l) (hi' : i' = i ∨ i' = i + 1) :
    St c N k (b + 2) (two D (inst g l a q i' p) a g J i) := by
  classical
  obtain ⟨R, y, hR, hc, hy, haR, hw⟩ := h.exists_reps
  obtain ⟨e1, e2, e3⟩ := h.inst_spec (i := i') (by omega) (by omega)
  have hcN := h.hcN
  set P := Function.update (Function.update (inst g l a q i' p) (J (i + 1)) (a + g i)) (J i)
    (a + g (i - 1)) with hP
  have hPD : ∀ d ∈ D, P d = inst g l a q i' p d := fun d hd ↦ by
    rw [hP, Function.update_of_ne (h.ne_J hd i), Function.update_of_ne (h.ne_J hd _)]
  have hPJ : P (J i) = a + g (i - 1) := Function.update_self _ _ _
  have hPJ' : P (J (i + 1)) = a + g i := by
    rw [hP, Function.update_of_ne (h.ne i).symm, Function.update_self]
  set D₁ := insert (J i) (insert (J (i + 1)) D) with hD₁
  set M := Sp D₁ P ⊔ Lab (R : Set ℕ) with hM
  have m0 : ∀ d ∈ D, vec d (inst g l a q i' p d) ∈ M := fun d hd ↦ by
    rw [← hPD d hd]; exact mem_sup_left (vec_mem_Sp (by simp [hD₁, hd]))
  have m1 : ∀ d ∈ D \ gs g i' l, vec d (p d) ∈ M := fun d hd ↦ by
    rw [← e2 d hd]; exact m0 d (mem_sdiff.1 hd).1
  have hgA : ∀ d ∈ gs g i' l, d ∈ A := fun d hd ↦ by
    obtain ⟨m, h1, h2, rfl⟩ := mem_gs.1 hd; exact h.loc.mem m (by omega) h2
  have m2 : Sp (D \ A : Finset ℕ) p ≤ M := Sp_le fun d hd ↦ by
    have hd' := mem_sdiff.1 (mem_coe.1 hd)
    exact m1 d (mem_sdiff.2 ⟨hd'.1, fun h' ↦ hd'.2 (hgA d h')⟩)
  have m2' : Sp (A \ gs g i' l : Finset ℕ) p ≤ M := Sp_le fun d hd ↦ m1 d (by
    have hd' := mem_sdiff.1 (mem_coe.1 hd); exact mem_sdiff.2 ⟨h.sub hd'.1, hd'.2⟩)
  have m4 : ∀ w ≤ N, ¬ Join (Sp D p) w a → ¬ Join (Sp D p) w y → δ w ∈ M := fun w h1 h2 h3 ↦
    sup_le m2 le_sup_right (hw w h1 h2 h3)
  have m5 : δ (a + g (i - 1)) ∈ M := by
    refine h.contact_mem hy m4 m2 (j := i) (by omega) ?_
    have : vec (J i) (P (J i)) ∈ M := mem_sup_left (vec_mem_Sp (by simp [hD₁]))
    rwa [hPJ] at this
  have m6 : δ (a + g i) ∈ M := by
    refine h.contact_mem hy m4 m2 (j := i + 1) hil ?_
    have : vec (J (i + 1)) (P (J (i + 1))) ∈ M := mem_sup_left (vec_mem_Sp (by simp [hD₁]))
    rwa [hPJ'] at this
  have m3 : δ a ∈ M := by
    rcases hi' with rfl | rfl
    · have h1 := m0 _ (h.sub (h.loc.mem i' hi hil.le))
      rw [e3 i' le_rfl hil] at h1
      have h1' : Join M (a + g i') a := h1
      have h2 := sub_mem m6 h1'
      rwa [sub_sub_cancel] at h2
    · have h1 := h.loc.path (i - 1) (by omega)
      have h0 : i - 1 + 2 = i + 1 := by omega
      rw [h0] at h1
      have h2 := sub_mem m5 (m2' h1)
      rwa [sub_sub_cancel] at h2
  have top := stage_top (N := N) (M := M) (y := y) (i := i') h.loc h.he hy h.hq m4 m2
    (by have := m0 _ (h.sub (h.loc.mem l (by omega) le_rfl)); rwa [e1] at this) m3 (by omega) m2'
    (fun m h1 h2 ↦ by
      by_cases hm : m = i - 1
      · subst hm; exact sub_mem m5 m3
      by_cases hm' : m = i
      · subst hm'; exact sub_mem m6 m3
      · have := m0 _ (h.sub (h.loc.mem m (by omega) h2.le))
        rwa [e3 m (by omega) h2] at this)
  refine h.st.extend (E := {J i, J (i + 1)}) (by ext e; simp) (by
    intro e he; rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    exacts [⟨(h.con _).J2, (h.con _).Jc⟩, ⟨(h.con _).J2, (h.con _).Jc⟩]) card_le_two
    (by omega) (fun e h1 _ ↦ ?_) (rooted_of_card (R := R) (fun d hd ↦ ?_) hR ?_ top)
  · have := (h.con i).Jc; have := (h.con (i + 1)).Jc
    change P e = p e
    rw [hP, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h.frozen_inst h1
  · rcases mem_insert.1 hd with rfl | hd'
    · have := h.hg (i - 1) (by omega); have := (h.con i).ac; have := (h.con i).J2
      change _ ∧ P (J i) + J i ≤ N
      rw [hPJ]; omega
    rcases mem_insert.1 hd' with rfl | hd'
    · have := h.hg i (by omega); have := (h.con (i + 1)).ac; have := (h.con (i + 1)).J2
      change _ ∧ P (J (i + 1)) + J (i + 1) ≤ N
      rw [hPJ']; omega
    · have h1 := h.st.rooted.bound d hd'
      refine ⟨h1.1, ?_⟩
      change P d + d ≤ N
      rw [hPD d hd']
      exact inst_bound h1.2 (fun m hm ↦ by have := h.hg m hm.le; have := h.ac; omega) h.hq
  · rw [card_insert_of_notMem, card_insert_of_notMem (h.con _).JD]
    · omega
    · rw [mem_insert, not_or]; exact ⟨h.ne i, (h.con i).JD⟩

/-- **Install a chain**, except for the length `g 0`. -/
theorem install {b' : ℕ} {v : Pos → Cls N} (hv : Val c N k b' v) (hb : b + 2 ≤ b') (hl : 1 ≤ l) :
    v (D, p) = v (one D (inst g l a q 1 p) a g J 1) := by
  classical
  have key : ∀ n i, l - i = n → 1 ≤ i → i ≤ l →
      v (D, p) = v (one D (inst g l a q i p) a g J i) := by
    intro n
    induction n with
    | zero =>
      intro i hn hi hil
      obtain rfl : i = l := by omega
      have hc := h.con i
      have h1 : St c N k (b + 1) (one D p a g J i) := by
        have := h.hg (i - 1) (by omega); have := hc.ac; have := h.hcN
        refine h.st.insert_short hc.J2 hc.JD hc.Jc (by omega) fun hj ↦ hc.na ?_
        have h2 := (hc.per (i - 1) (by omega)).mono (Sp_mono (D' := D) (by simp))
        have h3 := (h.loc.path (i - 1) (by omega)).mono
          ((Sp_mono (D' := A) (by simp)).trans h.loc_le)
        exact h2.symm.trans (hj.trans h3)
      rw [hv.adj _ _ (h.st.mono le_rfl (by omega)) (h1.mono le_rfl (by omega)) adj_insert]
      refine hv.adj _ _ (h1.mono le_rfl (by omega)) ((h.st_one hi hil).mono le_rfl (by omega))
        ⟨g i, rfl, fun e he ↦ ?_⟩
      have he' := (mem_erase.1 he).1
      unfold one
      by_cases hej : e = J i
      · subst hej; simp only [Function.update_self]
      · dsimp only
        rw [Function.update_of_ne hej, Function.update_of_ne hej, inst_self,
          Function.update_of_ne he']
    | succ n ih =>
      intro i hn hi hil
      have hil' : i < l := by omega
      rw [ih (i + 1) (by omega) (by omega) (by omega)]
      have s1 := (h.st_one (i := i + 1) (by omega) (by omega)).mono (b' := b') le_rfl (by omega)
      have s2 := (h.st_two hi hil' (.inr rfl)).mono (b' := b') le_rfl hb
      have s3 := (h.st_two hi hil' (.inl rfl)).mono (b' := b') le_rfl hb
      have s4 := (h.st_one hi hil).mono (b' := b') le_rfl (by omega)
      rw [hv.adj _ _ s1 s2 ?_, hv.adj _ _ s2 s3 ?_, hv.adj _ _ s3 s4 ?_]
      · refine ⟨J (i + 1), ?_, fun e he ↦ ?_⟩
        · ext e
          have := h.ne i
          have := (h.con (i + 1)).JD
          simp only [one, two, mem_erase, mem_insert]
          tauto
        · have he' := (mem_erase.1 he).1
          unfold one two
          dsimp only
          by_cases hej : e = J i
          · subst hej; simp only [Function.update_self]
          · rw [Function.update_of_ne hej, Function.update_of_ne hej, Function.update_of_ne he']
      · refine ⟨g i, rfl, fun e he ↦ ?_⟩
        have he' := (mem_erase.1 he).1
        unfold two
        dsimp only
        by_cases hej : e = J i
        · subst hej; simp only [Function.update_self]
        rw [Function.update_of_ne hej, Function.update_of_ne hej]
        by_cases hej' : e = J (i + 1)
        · subst hej'; simp only [Function.update_self]
        rw [Function.update_of_ne hej', Function.update_of_ne hej', inst_succ hil',
          Function.update_of_ne he']
      · refine ⟨J i, ?_, fun e he ↦ ?_⟩
        · unfold one two
          simp [erase_insert_eq_erase]
        · have he' := (mem_erase.1 he).1
          unfold one two
          dsimp only
          rw [Function.update_of_ne he', Nat.add_sub_cancel]
  exact key (l - 1) 1 rfl le_rfl hl

end Ready

end

end LittleGrasshopper.Sliding
