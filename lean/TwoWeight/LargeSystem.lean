/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.LargeProb
import TwoWeight.LargeChoose

/-!
# Avoiding monochromatic candidates

`exists_not_mono` is the common part of both halves of Theorem 2. The candidates in a set `S`
(the small ones) come with a test event `T e ⊇ monoEvent e`, a set `P e` of labels that are left
undecided, and a bound for the probability of `T e` given all other labels. Every other candidate
`e` comes with a set `V e` of `M` vertices that have many private edges. Given the numerical
conditions of the local lemma of `TwoWeight.LargeProb`, some labeling makes no candidate
monochromatic.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Large

open Hypergraph123

variable {α : Type} [Fintype α] (H : Hypergraph α)

/-- The union bound for nonnegative weights. -/
theorem sum_biUnion_le {ι κ : Type*} [DecidableEq κ] {B : Finset ι}
    {t : ι → Finset κ} {q : κ → ℝ} (hq : ∀ f ∈ B, ∀ g ∈ t f, 0 ≤ q g) :
    ∑ g ∈ B.biUnion t, q g ≤ ∑ f ∈ B, ∑ g ∈ t f, q g := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert f B hf ih =>
    rw [biUnion_insert, sum_insert hf]
    have h1 := sum_union_inter (s₁ := t f) (s₂ := B.biUnion t) (f := q)
    have h2 : 0 ≤ ∑ g ∈ t f ∩ B.biUnion t, q g :=
      sum_nonneg fun g hg ↦ hq f (mem_insert_self _ _) g (mem_inter.mp hg).1
    have h3 := ih fun f' hf' ↦ hq f' (mem_insert_of_mem hf')
    linarith

theorem choose_le_pointBound {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (j : ℕ) :
    (n.choose j : ℝ) ≤ pointBound k * 2 ^ n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hk.trans hn
  have h1 : (n.choose j : ℝ) ≤ 1 / 2 * 2 ^ n := by
    have : (2 : ℝ) * n.choose j ≤ 2 ^ n := by exact_mod_cast two_mul_choose_le (hk.trans hn) j
    linarith
  have h2 : (n.choose j : ℝ) ≤ 1 / √(k : ℝ) * 2 ^ n := by
    have h3 : (n.choose j : ℝ) ^ 2 * n ≤ (2 ^ n) ^ 2 := by
      have : (n.choose j : ℝ) ^ 2 * n ≤ 4 ^ n := by exact_mod_cast choose_sq_mul_le n j
      rwa [← pow_mul, mul_comm n 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have h4 : (n.choose j : ℝ) * √(k : ℝ) ≤ 2 ^ n := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hk'.le]
      refine le_trans ?_ h3
      gcongr
    rw [one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hk')]
    exact h4
  unfold pointBound
  rcases min_choice (1 / 2 : ℝ) (1 / √(k : ℝ)) with h | h <;> rw [h] <;> assumption

open scoped Classical in
/-- **Anticoncentration for a large candidate.** If the labels are fixed outside the reserved
edges, and at least `k` reserved edges at every chosen vertex are free, the edge is monochromatic
with probability at most `pointBound k ^ (#V - 1)`. -/
theorem card_mono_le {e : H.edgeSet} {V : Finset α} (hVe : V ⊆ vs H e)
    (hV : V.Nonempty) {R : α → Finset H.edgeSet} (hR : ∀ v ∈ V, R v ⊆ priv H V e v) {k : ℕ}
    (hk : 1 ≤ k) (A : H.edgeSet → Finset Bool)
    (hA : ∀ v ∈ V, k ≤ #((R v).filter fun f ↦ A f = univ)) :
    (#((Fintype.piFinset A).filter (· ∈ monoEvent H e)) : ℝ) ≤
      pointBound k ^ (#V - 1) * #(Fintype.piFinset A) := by
  obtain ⟨v₀, hv₀⟩ := hV
  have hstar : ∀ v ∈ V, R v ⊆ star H v := fun v hv f hf ↦
    (mem_star H).mpr ((mem_priv H).mp (hR v hv hf)).2.1
  have h := card_equal_sums_le (A := A) (V := V) (B := R) (v₀ := v₀) (k := k)
    (β := pointBound k) (s := fun v ω ↦ color H (lab H ω) v)
    (g := fun v ω ↦ deg H v + #((star H v \ R v).filter fun f ↦ ω f = true))
    (pointBound_nonneg k) (fun n hn j ↦ choose_le_pointBound hk hn j) hv₀
    (by
      intro v hv ω
      rw [color_lab, add_assoc]
      congr 1
      have h1 := card_union_of_disjoint (disjoint_filter_filter
        (p := fun f ↦ ω f = true) (q := fun f ↦ ω f = true) (sdiff_disjoint (s := R v)
          (t := star H v)))
      rw [← filter_union, sdiff_union_of_subset (hstar v hv)] at h1
      exact_mod_cast h1)
    (by
      intro v _ ω ω' h
      have : (star H v \ R v).filter (fun f ↦ ω f = true) =
          (star H v \ R v).filter (fun f ↦ ω' f = true) :=
        filter_congr fun f hf ↦ by rw [h f (mem_sdiff.mp hf).2]
      simp only [this])
    (by
      intro u hu v hv huv ω ω' h
      have : (star H u).filter (fun f ↦ ω f = true) = (star H u).filter (fun f ↦ ω' f = true) :=
        filter_congr fun f hf ↦ by
          rw [h f fun hfR ↦ ((mem_priv H).mp (hR v hv hfR)).2.2 u hu huv ((mem_star H).mp hf)]
      change color H (lab H ω) u = color H (lab H ω') u
      rw [color_lab, color_lab, this])
    (fun v hv _ ↦ hA v hv)
  have h' : (#((Fintype.piFinset A).filter fun ω ↦
      ∀ v ∈ V, color H (lab H ω) v = color H (lab H ω) v₀) : ℝ) ≤
      pointBound k ^ (#V - 1) * #(Fintype.piFinset A) := by convert h
  refine le_trans (Nat.cast_le.mpr (card_le_card fun ω hω ↦ ?_)) h'
  obtain ⟨hω, hm⟩ := mem_filter.mp hω
  refine mem_filter.mpr ⟨hω, fun v hv ↦ ?_⟩
  exact (mem_monoEvent H).mp hm v ((mem_vs H).mp (hVe hv)) v₀ ((mem_vs H).mp (hVe hv₀))

/-- Fixing the labels outside `P` leaves `2 ^ #P` labelings. -/
theorem piFinset_eq_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι} {ω : ι → Bool}
    {A : ι → Finset Bool} (hA : ∀ i ∉ P, A i = {ω i}) (hP : ∀ i ∈ P, A i = univ) :
    Fintype.piFinset A = univ.filter (fun ω' : ι → Bool ↦ ∀ i ∉ P, ω' i = ω i) ∧
      #(Fintype.piFinset A) = 2 ^ #P := by
  constructor
  · ext ω'
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    refine ⟨fun h i hi ↦ by simpa [hA i hi] using h i, fun h i ↦ ?_⟩
    by_cases hi : i ∈ P
    · simp [hP i hi]
    · simp [hA i hi, h i hi]
  · rw [Fintype.card_piFinset, ← prod_subset (subset_univ P) fun i _ hi ↦ by simp [hA i hi],
      prod_congr rfl fun i hi ↦ by rw [hP i hi]]
    simp

/-- The conditional bound for a test whose undecided labels `P` are all free. -/
theorem card_test_le {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι} {ω : ι → Bool}
    {T : Finset (ι → Bool)} {A : ι → Finset Bool} {p : ℝ} (hA : ∀ i ∉ P, A i = {ω i})
    (hP : #P ≤ #(P.filter fun f ↦ A f = univ))
    (h : (#((univ.filter fun ω' : ι → Bool ↦ ∀ i ∉ P, ω' i = ω i).filter (· ∈ T)) : ℝ) ≤
      p * 2 ^ #P) :
    (#((Fintype.piFinset A).filter (· ∈ T)) : ℝ) ≤ p * #(Fintype.piFinset A) := by
  obtain ⟨h1, h2⟩ := piFinset_eq_fiber hA (filter_card_eq (le_antisymm (card_filter_le _ _) hP))
  rw [h2, h1]
  exact_mod_cast h

open scoped Classical in
/-- The union bound for the dropped constraints: `N` reserved edges meet dropped constraints of
total weight at most `1 / 2` if `N` times the weight at any single edge is at most `1 / 2`. -/
theorem sum_drop_le {W : H.edgeSet → Finset H.edgeSet} {q : H.edgeSet → ℝ}
    (hq0 : ∀ e ∈ cands H, 0 ≤ q e) {V : Finset α} {R : α → Finset H.edgeSet}
    {low : H.edgeSet → Bool} {N : ℕ} (hN : #(V.biUnion R) ≤ N) (hN0 : 0 < N)
    (h : ∀ f, (N : ℝ) * ∑ g ∈ cands H with f ∈ W g ∧ low g = false, q g ≤ 1 / 2) :
    ∑ g ∈ cands H with low g = false ∧ ¬ Disjoint (W g) (V.biUnion R), q g ≤ 1 / 2 := by
  set B := V.biUnion R
  set bad := fun f ↦ (cands H).filter fun g ↦ f ∈ W g ∧ low g = false
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN' : (#B : ℝ) ≤ N := by exact_mod_cast hN
  have hf : ∀ f ∈ B, ∑ g ∈ bad f, q g ≤ 1 / 2 / N := fun f _ ↦ by
    rw [le_div_iff₀ hN0', mul_comm]
    exact h f
  calc _ ≤ ∑ g ∈ B.biUnion bad, q g := by
        refine sum_le_sum_of_subset_of_nonneg (fun g hg ↦ ?_) fun g hg _ ↦ ?_
        · obtain ⟨hg, hlow, hdis⟩ := mem_filter.mp hg
          obtain ⟨f, hfW, hfB⟩ := not_disjoint_iff.mp hdis
          exact mem_biUnion.mpr ⟨f, hfB, mem_filter.mpr ⟨hg, hfW, hlow⟩⟩
        · obtain ⟨f, -, hg⟩ := mem_biUnion.mp hg
          exact hq0 g (mem_filter.mp hg).1
    _ ≤ ∑ f ∈ B, ∑ g ∈ bad f, q g := sum_biUnion_le fun f _ g hg ↦ hq0 g (mem_filter.mp hg).1
    _ ≤ #B • (1 / 2 / (N : ℝ)) := sum_le_card_nsmul _ _ _ hf
    _ ≤ N * (1 / 2 / (N : ℝ)) := by rw [nsmul_eq_mul]; gcongr
    _ = 1 / 2 := mul_div_cancel₀ _ hN0'.ne'

open scoped Classical in
/-- **The common part of Theorem 2.** -/
theorem exists_not_mono {r M : ℕ} (hr256 : 256 ≤ r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hM1 : 1 ≤ M) (hMr : M ≤ r) (S : Finset H.edgeSet)
    {W P : H.edgeSet → Finset H.edgeSet} {T : H.edgeSet → Finset (H.edgeSet → Bool)}
    {q ρ : H.edgeSet → ℝ} {h k : H.edgeSet → ℕ} {V : H.edgeSet → Finset α}
    (hq0 : ∀ e ∈ cands H, 0 ≤ q e) (hq1 : ∀ e ∈ cands H, q e < 1)
    -- small candidates
    (hWS : ∀ e ∈ cands H, e ∈ S → W e ⊆ meet H e)
    (hTS : ∀ e ∈ cands H, e ∈ S → monoEvent H e ⊆ T e)
    (hdepS : ∀ e ∈ cands H, e ∈ S → ∀ ω ω' : H.edgeSet → Bool, (∀ i ∈ W e, ω i = ω' i) →
      (ω ∈ T e ↔ ω' ∈ T e))
    (hPS : ∀ e ∈ cands H, e ∈ S → P e ⊆ W e)
    (hpS : ∀ e ∈ cands H, e ∈ S → ∀ ω : H.edgeSet → Bool,
      (#((univ.filter fun ω' : H.edgeSet → Bool ↦ ∀ i ∉ P e, ω' i = ω i).filter (· ∈ T e)) : ℝ) ≤
        q e / 2 * 2 ^ #(P e))
    (hdropS : ∀ e ∈ cands H, e ∈ S → ∑ g ∈ cands H with ¬ Disjoint (W g) (P e), q g ≤ 1 / 2)
    -- large candidates
    (hWL : ∀ e ∈ cands H, e ∉ S → W e = meet H e)
    (hTL : ∀ e ∈ cands H, e ∉ S → T e = monoEvent H e)
    (hV : ∀ e ∈ cands H, e ∉ S → V e ⊆ vs H e ∧ #(V e) = M ∧
      ∀ v ∈ V e, size H e ≤ 2 * #(priv H (V e) e v))
    (hh : ∀ e ∈ cands H, e ∉ S → h e ≤ root8 (size H e))
    (hk1 : ∀ e ∈ cands H, e ∉ S → 1 ≤ k e) (hkh : ∀ e ∈ cands H, e ∉ S → k e ≤ h e)
    (hdropL : ∀ e ∈ cands H, e ∉ S → ∀ f, (M * h e : ℝ) *
      ∑ g ∈ cands H with f ∈ W g ∧ ¬ (4 * r * size H g) ^ 8 ≤ size H e, q g ≤ 1 / 2)
    (hρ0 : ∀ e ∈ cands H, e ∉ S → 0 ≤ ρ e)
    (hwit : ∀ e ∈ cands H, e ∉ S → ∀ f,
      ∑ g ∈ cands H with f ∈ W g ∧ (4 * r * size H g) ^ 8 ≤ size H e, q g ≤ ρ e)
    (hnum : ∀ e ∈ cands H, e ∉ S → 2 * (pointBound (k e) ^ (M - 1) +
      M * ((h e).choose (h e + 1 - k e) : ℝ) * ρ e ^ (h e + 1 - k e)) ≤ q e) :
    ∃ ω : H.edgeSet → Bool, ∀ e ∈ cands H, ¬ Mono H ω e := by
  have hR : ∀ e, ∃ R : α → Finset H.edgeSet, e ∈ cands H → e ∉ S →
      (∀ v ∈ V e, R v ⊆ priv H (V e) e v ∧ #(R v) = h e) ∧
      ∀ u ∈ V e, ∀ v ∈ V e, ∀ x ∈ R u, ∀ y ∈ R v, x ≠ y →
        Disjoint (cl H r (size H e) x) (cl H r (size H e) y) := by
    intro e
    by_cases he : e ∈ cands H ∧ e ∉ S
    · obtain ⟨-, hVM, hVp⟩ := hV e he.1 he.2
      obtain ⟨R, hR⟩ := exists_reserved_le H hr256 hr hMr he.1 (hh e he.1 he.2) hVM.le hVp
      exact ⟨R, fun _ _ ↦ hR⟩
    · exact ⟨fun _ ↦ ∅, fun h1 h2 ↦ absurd ⟨h1, h2⟩ he⟩
  choose R hR using hR
  have hW : ∀ e ∈ cands H, W e ⊆ meet H e := fun e he ↦ by
    by_cases heS : e ∈ S
    · exact hWS e he heS
    · exact (hWL e he heS).subset
  have hRW : ∀ e ∈ cands H, e ∉ S → ∀ v ∈ V e, R e v ⊆ meet H e := by
    intro e he heS v hv f hf
    refine (mem_meet H).mpr ⟨v, ?_, (mem_vs H).mp ((hV e he heS).1 hv)⟩
    exact ((mem_priv H).mp (((hR e he heS).1 v hv).1 hf)).2.1
  let D : H.edgeSet → Finset H.edgeSet := fun e ↦ (meet H e).biUnion (cl H r (size H e))
  have hself : ∀ e, meet H e ⊆ D e := fun e f hf ↦ mem_biUnion.mpr ⟨f, hf, self_mem_clo _ f⟩
  let X : System H.edgeSet H.edgeSet :=
    { C := cands H
      W := W
      D := D
      t := size H
      q := q
      bad := T
      R := fun e ↦ if e ∈ S then P e else (V e).biUnion (R e)
      blocks := fun e ↦ if e ∈ S then {P e} else (V e).image (R e)
      h := fun e ↦ if e ∈ S then #(P e) else h e
      k := fun e ↦ if e ∈ S then #(P e) else k e
      clos := fun e f ↦ if e ∈ S then {f} else cl H r (size H e) f
      low := fun e g ↦ decide (e ∉ S ∧ (4 * r * size H g) ^ 8 ≤ size H e)
      p := fun e ↦ if e ∈ S then q e / 2 else pointBound (k e) ^ (M - 1)
      ρ := fun e ↦ if e ∈ S then 0 else ρ e
      bad_dep := by
        intro g hg ω ω' hω
        by_cases hgS : g ∈ S
        · exact hdepS g hg hgS ω ω' hω
        · rw [hTL g hg hgS]
          rw [hWL g hg hgS] at hω
          exact monoEvent_dep H g hω
      W_sub := fun g hg ↦ (hW g hg).trans (hself g)
      t_pos := fun g hg ↦ one_le_size H hg
      q_nonneg := hq0
      q_lt := hq1
      block_sub := by
        intro e he b hb
        by_cases heS : e ∈ S
        · simp only [heS, ite_true, mem_singleton] at hb ⊢
          exact hb.subset
        · simp only [heS, ite_false, mem_image] at hb ⊢
          obtain ⟨v, hv, rfl⟩ := hb
          exact subset_biUnion_of_mem (R e) hv
      card_block := by
        intro e he b hb
        by_cases heS : e ∈ S
        · simp only [heS, ite_true, mem_singleton] at hb ⊢
          rw [hb]
        · simp only [heS, ite_false, mem_image] at hb ⊢
          obtain ⟨v, hv, rfl⟩ := hb
          exact ((hR e he heS).1 v hv).2
      k_le := by
        intro e he
        split_ifs with heS
        exacts [le_rfl, hkh e he heS]
      mem_clos := by
        intro e he f hf
        split_ifs with heS
        exacts [mem_singleton_self f, self_mem_clo _ f]
      clos_sub := by
        intro e he f hf
        by_cases heS : e ∈ S
        · simp only [heS, ite_true] at hf ⊢
          exact singleton_subset_iff.mpr (hself e (hW e he (hPS e he heS hf)))
        · simp only [heS, ite_false, mem_biUnion] at hf ⊢
          obtain ⟨v, hv, hf⟩ := hf
          exact subset_biUnion_of_mem (cl H r (size H e)) (hRW e he heS v hv hf)
      clos_disj := by
        intro e he f hf f' hf' hff'
        by_cases heS : e ∈ S
        · simp only [heS, ite_true]
          exact disjoint_singleton.mpr hff'
        · simp only [heS, ite_false, mem_biUnion] at hf hf' ⊢
          obtain ⟨u, hu, hf⟩ := hf
          obtain ⟨v, hv, hf'⟩ := hf'
          exact (hR e he heS).2 u hu v hv f hf f' hf' hff'
      low_sub := by
        intro e he g hg hlow f _ hfg
        obtain ⟨heS, hlow⟩ := of_decide_eq_true hlow
        simp only [heS, ite_false]
        exact biUnion_clo_subset hg (hW g hg hfg) hlow
          (lt_of_low (by omega) (one_le_size H hg) hlow)
      low_t := by
        intro e he g hg hlow
        obtain ⟨heS, hlow⟩ := of_decide_eq_true hlow
        simp only [heS, ite_false]
        have h1 := hk1 e he heS
        exact witness_size_lt (h := h e) (by omega) (one_le_size H he)
          ((Nat.pow_le_pow_left (hh e he heS) 8).trans (root8_pow_le _)) (by omega) hlow
      drop := by
        intro e he
        by_cases heS : e ∈ S
        · simp only [heS, ite_true]
          refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hdropS e he heS)
          · intro g hg
            obtain ⟨hg, -, hg'⟩ := mem_filter.mp hg
            exact mem_filter.mpr ⟨hg, hg'⟩
          · exact fun g hg _ ↦ hq0 g (mem_filter.mp hg).1
        · simp only [heS, ite_false]
          refine sum_drop_le H hq0 (V := V e) (R := R e) (N := M * h e) ?_ ?_ ?_
          · refine (card_biUnion_le.trans_eq (sum_congr rfl fun v hv ↦
              ((hR e he heS).1 v hv).2)).trans_eq ?_
            rw [sum_const, smul_eq_mul, (hV e he heS).2.1]
          · exact Nat.mul_pos hM1 ((hk1 e he heS).trans (hkh e he heS))
          · intro f
            have := hdropL e he heS f
            push_cast
            refine le_trans (le_of_eq ?_) this
            congr 1
      wit := by
        intro e he f hf
        by_cases heS : e ∈ S
        · simp [heS]
        · simp only [heS, ite_false]
          refine le_trans (le_of_eq (sum_congr (filter_congr fun g _ ↦ ?_) fun _ _ ↦ rfl))
            (hwit e he heS f)
          simp [and_comm]
      ρ_nonneg := by
        intro e he
        split_ifs with heS
        exacts [le_rfl, hρ0 e he heS]
      p_nonneg := by
        intro e he
        split_ifs with heS
        exacts [div_nonneg (hq0 e he) zero_le_two, pow_nonneg (pointBound_nonneg _) _]
      anti := by
        intro e he ω A hA hne hbl
        by_cases heS : e ∈ S
        · simp only [heS, ite_true, mem_singleton, forall_eq] at hA hbl ⊢
          exact card_test_le hA hbl (hpS e he heS ω)
        · simp only [heS, ite_false, mem_image, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂] at hA hbl ⊢
          obtain ⟨hVe, hVM, -⟩ := hV e he heS
          rw [hTL e he heS]
          have := card_mono_le H hVe (card_pos.mp (by omega))
            (fun v hv ↦ ((hR e he heS).1 v hv).1) (hk1 e he heS) A hbl
          rwa [hVM] at this
      numeric := by
        intro e he
        by_cases heS : e ∈ S
        · simp only [heS, ite_true, card_singleton]
          have : #(P e) + 1 - #(P e) = 1 := by omega
          rw [this]
          simp
          linarith
        · simp only [heS, ite_false]
          refine le_trans ?_ (hnum e he heS)
          have h1 : (#((V e).image (R e)) : ℝ) ≤ M := by
            exact_mod_cast card_image_le.trans_eq (hV e he heS).2.1
          have h2 := pow_nonneg (hρ0 e he heS) (h e + 1 - k e)
          gcongr }
  obtain ⟨ω, hω⟩ := X.exists_avoiding
  refine ⟨ω, fun e he hm ↦ hω e he ?_⟩
  change ω ∈ T e
  have hm' := (mem_monoEvent H).mpr hm
  by_cases heS : e ∈ S
  · exact hTS e he heS hm'
  · rwa [hTL e he heS]

end LittleGrasshopper.TwoWeight.Large
