/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.BoundedDegree
import TwoWeight.LargeSystem
import TwoWeight.SmallNumeric

/-!
# Theorem 2, first part: hypergraphs with small intersections

A candidate edge is *small* if its size is at most `s ≈ r ^ (1/4)`. Small candidates use the tests
of Theorem 1, second part, on a set `U ⊆ e` of rows and at most `K` undecided labels
(`exists_small_test`). Large candidates use `512` chosen vertices with `root16 (size e)` reserved
edges each, and have the weight `r ^ (-3) * size e ^ (-2)`.

* `sum_weight_le`: the constraints at any edge have total weight at most `smallRho r s K`.
* `mixed_dropped`: the dropped constraints of a large candidate have total weight at most `1 / 2`.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Large

open Hypergraph123 Bounded

variable {α : Type} [Fintype α] (H : Hypergraph α)

open scoped Classical in
/-- **The test of a small candidate.** -/
theorem exists_small_test {r K : ℕ} (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (htwin : TwinFree H)
    (hr0 : 0 < r) (hr3 : r ^ 3 ≤ 2 ^ K) (e : H.edgeSet) :
    ∃ (W P : Finset H.edgeSet) (T : Finset (H.edgeSet → Bool)) (q : ℝ),
      W ⊆ meet H e ∧ monoEvent H e ⊆ T ∧
      (∀ ω ω' : H.edgeSet → Bool, (∀ i ∈ W, ω i = ω' i) → (ω ∈ T ↔ ω' ∈ T)) ∧
      P ⊆ W ∧ #P ≤ K ∧
      (∀ ω : H.edgeSet → Bool, (#((univ.filter fun ω' : H.edgeSet → Bool ↦
        ∀ i ∉ P, ω' i = ω i).filter (· ∈ T)) : ℝ) ≤ q / 2 * 2 ^ #P) ∧
      (q = 2 / r ^ 3 ∨ (q = 4 / r ∧ ∀ f ∈ W, r < 2 * K * #((vs H e).filter (· ∈ f.val)))) := by
  obtain ⟨U, hU, P, q, hP, hPK, hq, hq'⟩ := exists_test (F := edgeFinset H) (r := r) (K := K)
    (e := e) ((card_edgeFinset H e).trans (hr e.val e.property)) (twin_edgeFinset H htwin e)
    (by exact_mod_cast hr3) hr0
  refine ⟨sep (edgeFinset H) U, P, bad (edgeFinset H) (fun _ ↦ 1) (fun _ ↦ 2) U, q, ?_, ?_,
    dependsOn_bad _ _ U, ?_, hPK, fun ω ↦ ?_, ?_⟩
  · intro f hf
    obtain ⟨u, hu, -, -, huf, -⟩ := (mem_filter.mp hf).2
    exact (mem_meet H).mpr ⟨u, (mem_edgeFinset H).mp huf, (mem_edgeFinset H).mp (hU hu)⟩
  · intro ω hω
    have hm := (mem_monoEvent H).mp hω
    simp only [bad, mem_filter, mem_univ, true_and]
    intro u hu v hv
    have hcol : ∀ w, incidentSum (edgeFinset H) (Bounded.lab (fun _ ↦ 1) (fun _ ↦ 2) ω) w =
        color H (lab H ω) w := by
      intro w
      simp [incidentSum, color, Bounded.lab, lab]
    rw [hcol, hcol]
    exact hm u ((mem_edgeFinset H).mp (hU hu)) v ((mem_edgeFinset H).mp (hU hv))
  · intro f hf
    exact mem_sep_of_col_ne_zero (hP.ne_zero (mem_coe.mpr hf))
  · refine le_trans ?_ hq
    have h1 := card_bad_inter_fiber_le_one (F := edgeFinset H) (a := fun _ ↦ 1) (b := fun _ ↦ 2)
      (fun _ ↦ by norm_num) hP ω
    refine le_trans (Nat.cast_le.mpr (card_le_card fun ω' hω' ↦ ?_)) (Nat.cast_le_one.mpr h1)
    obtain ⟨h2, h3⟩ := mem_filter.mp hω'
    exact mem_inter.mpr ⟨h3, Bounded.mem_fiber.mpr (mem_filter.mp h2).2⟩
  · refine hq'.imp_right fun h ↦ ⟨h.1, fun f hf ↦ (h.2 f hf).trans_le ?_⟩
    refine Nat.mul_le_mul_left _ (card_le_card fun v hv ↦ ?_)
    obtain ⟨hv, hvf⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_vs H).mpr ((mem_edgeFinset H).mp (hU hv)),
      (mem_edgeFinset H).mp hvf⟩

/-- The weight of a large candidate. -/
noncomputable def bigWeight (r : ℕ) (e : H.edgeSet) : ℝ :=
  1 / ((r : ℝ) ^ 3 * (size H e : ℝ) ^ 2)

theorem bigWeight_nonneg (r : ℕ) (e : H.edgeSet) : 0 ≤ bigWeight H r e := by
  unfold bigWeight; positivity

/-- The large candidates of a set `A` that all meet `f` have small total weight. -/
theorem sum_bigWeight_le {r : ℕ} (hr0 : 0 < r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r)
    (f : H.edgeSet) {c : ℝ} (hc : 0 ≤ c) {A : Finset H.edgeSet}
    (hA : ∀ g ∈ A, g ∈ cands H ∧ f ∈ meet H g ∧ (1 : ℝ) / size H g ≤ c) :
    ∑ g ∈ A, bigWeight H r g ≤ 4 * c / r ^ 2 := by
  classical
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  calc ∑ g ∈ A, bigWeight H r g ≤ ∑ g ∈ A, c / r ^ 3 * (1 / size H g) := by
        refine sum_le_sum fun g hg ↦ ?_
        obtain ⟨hgC, -, hgc⟩ := hA g hg
        have h1 : (0 : ℝ) < size H g := by exact_mod_cast one_le_size H hgC
        calc bigWeight H r g = (1 / size H g) / r ^ 3 * (1 / size H g) := by
              unfold bigWeight; field_simp
          _ ≤ c / r ^ 3 * (1 / size H g) := by gcongr
    _ ≤ ∑ g ∈ cands H with f ∈ meet H g, c / r ^ 3 * (1 / size H g) :=
        sum_le_sum_of_subset_of_nonneg
          (fun g hg ↦ mem_filter.mpr ⟨(hA g hg).1, (hA g hg).2.1⟩) fun g _ _ ↦ by positivity
    _ ≤ c / r ^ 3 * (4 * r) := by
        rw [← mul_sum]
        gcongr
        exact sum_inv_size_le H hr f
    _ = 4 * c / r ^ 2 := by field_simp

open scoped Classical in
/-- At most `8 K s` small candidates contain more than `r / (2 K)` vertices of `f`. -/
theorem card_heavy_le {r s K : ℕ} (hr0 : 0 < r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r)
    (f : H.edgeSet) {A : Finset H.edgeSet} (hA : ∀ g ∈ A, g ∈ cands H ∧ size H g ≤ s)
    (hheavy : ∀ g ∈ A, r < 2 * K * #((vs H g).filter (· ∈ f.val))) : #A ≤ 8 * K * s := by
  have h1 : ∑ g ∈ A, #((vs H g).filter (· ∈ f.val)) =
      ∑ v ∈ vs H f, #(A.filter fun g ↦ v ∈ vs H g) := by
    have h0 : ∀ g, (vs H g).filter (· ∈ f.val) = (vs H f).filter (· ∈ vs H g) := by
      intro g; ext v; simp only [mem_filter, mem_vs, and_comm]
    simp_rw [h0, card_filter]
    exact sum_comm
  have h2 : ∀ v ∈ vs H f, #(A.filter fun g ↦ v ∈ vs H g) ≤ 4 * s := by
    intro v _
    rcases (A.filter fun g ↦ v ∈ vs H g).eq_empty_or_nonempty with h0 | ⟨g, hg⟩
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hgA, hvg⟩ := mem_filter.mp hg
      have h3 := deg_le_size H (hA g hgA).1 ((mem_vs H).mp hvg)
      have h4 := (hA g hgA).2
      have h5 : #(A.filter fun g ↦ v ∈ vs H g) ≤ deg H v := card_le_card fun g hg ↦
        (mem_star H).mpr ((mem_vs H).mp (mem_filter.mp hg).2)
      omega
  have h3 : #A * r ≤ 8 * K * s * r := by
    calc #A * r = ∑ _g ∈ A, r := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ A, 2 * K * #((vs H g).filter (· ∈ f.val)) := sum_le_sum fun g hg ↦ (hheavy g hg).le
      _ = 2 * K * ∑ v ∈ vs H f, #(A.filter fun g ↦ v ∈ vs H g) := by rw [← mul_sum, h1]
      _ ≤ 2 * K * ∑ _v ∈ vs H f, 4 * s := Nat.mul_le_mul_left _ (sum_le_sum h2)
      _ = 8 * K * s * r := by rw [sum_const, smul_eq_mul, card_vs H hr f]; ring
  exact Nat.le_of_mul_le_mul_right h3 hr0

open scoped Classical in
/-- The properties of the dependency sets `W` and weights `q` that bound the total weight. -/
structure Weights (r s K : ℕ) (W : H.edgeSet → Finset H.edgeSet) (q : H.edgeSet → ℝ) : Prop where
  sub : ∀ g ∈ cands H, W g ⊆ meet H g
  small : ∀ g ∈ cands H, size H g ≤ s → q g = 2 / r ^ 3 ∨
    (q g = 4 / r ∧ ∀ f ∈ W g, r < 2 * K * #((vs H g).filter (· ∈ f.val)))
  big : ∀ g ∈ cands H, s < size H g → q g = bigWeight H r g

variable {H}

theorem Weights.nonneg {r s K : ℕ} {W : H.edgeSet → Finset H.edgeSet} {q : H.edgeSet → ℝ}
    (h : Weights H r s K W q) : ∀ g ∈ cands H, 0 ≤ q g := by
  intro g hg
  rcases Nat.lt_or_ge s (size H g) with hs | hs
  · rw [h.big g hg hs]; exact bigWeight_nonneg H r g
  · rcases h.small g hg hs with hq | ⟨hq, -⟩ <;> rw [hq] <;> positivity

theorem Weights.lt_one {r s K : ℕ} {W : H.edgeSet → Finset H.edgeSet} {q : H.edgeSet → ℝ}
    (h : Weights H r s K W q) (hr : 256 ≤ r) : ∀ g ∈ cands H, q g < 1 := by
  intro g hg
  have hr' : (256 : ℝ) ≤ r := by exact_mod_cast hr
  have hr3 : (256 : ℝ) ≤ (r : ℝ) ^ 3 := hr'.trans (le_self_pow₀ (by linarith) (by norm_num))
  rcases Nat.lt_or_ge s (size H g) with hs | hs
  · rw [h.big g hg hs, bigWeight]
    have h1 : (1 : ℝ) ≤ (size H g : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast one_le_size H hg)
    rw [div_lt_one (by positivity)]
    nlinarith
  · rcases h.small g hg hs with hq | ⟨hq, -⟩ <;> rw [hq, div_lt_one (by positivity)] <;> linarith

open scoped Classical in
/-- **The total weight at any edge.** -/
theorem Weights.sum_le {r s K : ℕ} {W : H.edgeSet → Finset H.edgeSet} {q : H.edgeSet → ℝ}
    (h : Weights H r s K W q) (hr0 : 0 < r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (hs : 1 ≤ s)
    (hK : 1 ≤ K) (f : H.edgeSet) :
    ∑ g ∈ cands H with f ∈ W g, q g ≤ smallRho r s K := by
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set A := (cands H).filter fun g ↦ f ∈ W g
  have hAC : ∀ g ∈ A, g ∈ cands H ∧ f ∈ W g := fun g hg ↦ mem_filter.mp hg
  set A₁ := (A.filter fun g ↦ size H g ≤ s).filter fun g ↦ q g = 2 / r ^ 3
  set A₂ := (A.filter fun g ↦ size H g ≤ s).filter fun g ↦ ¬ q g = 2 / r ^ 3
  set A₃ := A.filter fun g ↦ ¬ size H g ≤ s
  have hsplit : ∑ g ∈ A, q g = ∑ g ∈ A₁, q g + ∑ g ∈ A₂, q g + ∑ g ∈ A₃, q g := by
    rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not]
  have h1 : ∑ g ∈ A₁, q g ≤ 8 * s / r ^ 2 := by
    have hcard : #A₁ ≤ 4 * r * s := by
      refine (card_le_card fun g hg ↦ ?_).trans (card_cand_le H hr f s)
      obtain ⟨hg, -⟩ := mem_filter.mp hg
      obtain ⟨hg, hgs⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨(hAC g hg).1, h.sub g (hAC g hg).1 (hAC g hg).2, hgs⟩
    have hcard' : (#A₁ : ℝ) ≤ 4 * r * s := by exact_mod_cast hcard
    calc ∑ g ∈ A₁, q g = #A₁ * (2 / (r : ℝ) ^ 3) := by
          rw [sum_congr rfl fun g hg ↦ (mem_filter.mp hg).2, sum_const, nsmul_eq_mul]
      _ ≤ 4 * r * s * (2 / (r : ℝ) ^ 3) := by gcongr
      _ = 8 * s / r ^ 2 := by field_simp; ring
  have h2 : ∑ g ∈ A₂, q g ≤ 32 * K * s / r := by
    have hA₂ : ∀ g ∈ A₂, (g ∈ cands H ∧ size H g ≤ s) ∧ q g = 4 / r ∧
        r < 2 * K * #((vs H g).filter (· ∈ f.val)) := by
      intro g hg
      obtain ⟨hg, hgq⟩ := mem_filter.mp hg
      obtain ⟨hg, hgs⟩ := mem_filter.mp hg
      obtain ⟨hgC, hgW⟩ := hAC g hg
      obtain ⟨hq, hq'⟩ := (h.small g hgC hgs).resolve_left hgq
      exact ⟨⟨hgC, hgs⟩, hq, hq' f hgW⟩
    have hcard := card_heavy_le H (K := K) hr0 hr f (fun g hg ↦ (hA₂ g hg).1)
      fun g hg ↦ (hA₂ g hg).2.2
    have hcard' : (#A₂ : ℝ) ≤ 8 * K * s := by exact_mod_cast hcard
    calc ∑ g ∈ A₂, q g = #A₂ * (4 / (r : ℝ)) := by
          rw [sum_congr rfl fun g hg ↦ (hA₂ g hg).2.1, sum_const, nsmul_eq_mul]
      _ ≤ 8 * K * s * (4 / (r : ℝ)) := by gcongr
      _ = 32 * K * s / r := by ring
  have h3 : ∑ g ∈ A₃, q g ≤ 4 * 1 / r ^ 2 := by
    rw [sum_congr rfl fun g hg ↦ h.big g (hAC g (mem_filter.mp hg).1).1
      (not_le.mp (mem_filter.mp hg).2)]
    refine sum_bigWeight_le H hr0 hr f zero_le_one fun g hg ↦ ?_
    obtain ⟨hgC, hgW⟩ := hAC g (mem_filter.mp hg).1
    have h1 : (1 : ℝ) ≤ size H g := by exact_mod_cast one_le_size H hgC
    exact ⟨hgC, h.sub g hgC hgW, (div_le_one (by linarith)).mpr h1⟩
  have hKs : (1 : ℝ) ≤ K * s := one_le_mul_of_one_le_of_one_le hK' hs'
  have h4 : 8 * (s : ℝ) / r ^ 2 ≤ 8 * K * s / r := by
    rw [div_le_div_iff₀ (by positivity) hr0']
    have h5 : (s : ℝ) ≤ K * s := le_mul_of_one_le_left (by linarith) hK'
    have h6 : (r : ℝ) ≤ r ^ 2 := le_self_pow₀ hr1 (by norm_num)
    calc 8 * (s : ℝ) * r ≤ 8 * (K * s) * r ^ 2 := by gcongr
      _ = 8 * K * s * r ^ 2 := by ring
  have h5 : 4 * 1 / (r : ℝ) ^ 2 ≤ 4 * K * s / r := by
    rw [div_le_div_iff₀ (by positivity) hr0']
    have h6 : (r : ℝ) ≤ r ^ 2 := le_self_pow₀ hr1 (by norm_num)
    calc 4 * 1 * (r : ℝ) ≤ 4 * (K * s) * r ^ 2 := by gcongr
      _ = 4 * K * s * r ^ 2 := by ring
  have h6 : smallRho r s K = 8 * K * s / r + 32 * K * s / r + 4 * K * s / r := by
    unfold smallRho; ring
  rw [hsplit, h6]
  linarith

open scoped Classical in
/-- **The dropped constraints** of a large candidate. -/
theorem Weights.dropped {r s K : ℕ} {W : H.edgeSet → Finset H.edgeSet} {q : H.edgeSet → ℝ}
    (hw : Weights H r s K W q) (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (hs : 2 ^ 256 ≤ s)
    (hsr : s ^ 4 ≤ r) (hK : 1 ≤ K) (hKs : 2 ^ 34 * K ^ 2 ≤ s) {e : H.edgeSet}
    (he : e ∈ cands H) (f : H.edgeSet) :
    (((512 : ℕ) : ℝ) * root16 (size H e)) * ∑ g ∈ cands H with
      f ∈ W g ∧ ¬ (4 * r * size H g) ^ 8 ≤ size H e, q g ≤ 1 / 2 := by
  have hs1 : 1 ≤ s := le_trans (by norm_num) hs
  have hr256 : 2 ^ 256 ≤ r := hs.trans ((Nat.le_self_pow (by norm_num) s).trans hsr)
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr256
  have hsq := root16_sq_le (size H e)
  have hpow := root8_pow_le (size H e)
  have hh1 : 1 ≤ root16 (size H e) := Nat.sqrt_pos.mpr (one_le_root8 (one_le_size H he))
  generalize root8 (size H e) = h' at *
  generalize root16 (size H e) = h at *
  set A := (cands H).filter fun g ↦ f ∈ W g ∧ ¬ (4 * r * size H g) ^ 8 ≤ size H e
  push_cast
  by_cases hbig : (4 * r * s) ^ 8 ≤ size H e
  · -- All dropped constraints are large.
    have hA : ∀ g ∈ A, g ∈ cands H ∧ f ∈ W g ∧ s < size H g ∧ h' < 4 * r * size H g := by
      intro g hg
      obtain ⟨hgC, hgW, hlow⟩ := mem_filter.mp hg
      refine ⟨hgC, hgW, not_le.mp fun hle ↦ hlow ?_, ?_⟩
      · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hle) 8).trans hbig
      · exact lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _) (hpow.trans_lt (not_le.mp hlow))
    have hh1' : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    have h1 : ∑ g ∈ A, q g ≤ 4 * (4 * r / h ^ 2) / r ^ 2 := by
      rw [sum_congr rfl fun g hg ↦ hw.big g (hA g hg).1 (hA g hg).2.2.1]
      refine sum_bigWeight_le H hr0 hr f (by positivity) fun g hg ↦ ?_
      obtain ⟨hgC, hgW, -, hg'⟩ := hA g hg
      have h2 : (h : ℝ) ^ 2 ≤ 4 * r * size H g := by exact_mod_cast hsq.trans hg'.le
      have h3 : (1 : ℝ) ≤ size H g := by exact_mod_cast one_le_size H hgC
      refine ⟨hgC, hw.sub g hgC hgW, ?_⟩
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    have hr' : (16384 : ℝ) ≤ r := by
      exact_mod_cast (by norm_num : 16384 ≤ 2 ^ 256).trans hr256
    calc (512 * h : ℝ) * ∑ g ∈ A, q g ≤ (512 * h : ℝ) * (4 * (4 * r / h ^ 2) / r ^ 2) := by gcongr
      _ = 8192 / (r * h) := by field_simp; norm_num
      _ ≤ 8192 / (16384 * 1) := by gcongr
      _ = 1 / 2 := by norm_num
  · -- The candidate has size less than `(4 r s) ^ 8`.
    have hh : h ^ 2 ≤ 4 * r * s :=
      hsq.trans (lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _) (hpow.trans_lt (not_le.mp hbig))).le
    refine le_trans ?_ (reserved_smallRho_le hs hsr hKs hh)
    gcongr
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun g hg ↦ ?_) fun g hg _ ↦ ?_)
      (hw.sum_le hr0 hr hs1 hK f)
    · exact mem_filter.mpr ⟨(mem_filter.mp hg).1, (mem_filter.mp hg).2.1⟩
    · exact hw.nonneg g (mem_filter.mp hg).1

open scoped Classical in
/-- **The dropped constraints** of a small candidate with at most `K` undecided labels. -/
theorem Weights.dropped_small {r s K : ℕ} {W : H.edgeSet → Finset H.edgeSet} {q : H.edgeSet → ℝ}
    (hw : Weights H r s K W q) (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (hr0 : 0 < r) (hs : 1 ≤ s)
    (hK : 1 ≤ K) (hρ : (K : ℝ) * smallRho r s K ≤ 1 / 2) {P : Finset H.edgeSet} (hP : #P ≤ K) :
    ∑ g ∈ cands H with ¬ Disjoint (W g) P, q g ≤ 1 / 2 := by
  set bad := fun f ↦ (cands H).filter fun g ↦ f ∈ W g
  calc _ ≤ ∑ g ∈ P.biUnion bad, q g := by
        refine sum_le_sum_of_subset_of_nonneg (fun g hg ↦ ?_) fun g hg _ ↦ ?_
        · obtain ⟨hg, hdis⟩ := mem_filter.mp hg
          obtain ⟨f, hfW, hfP⟩ := not_disjoint_iff.mp hdis
          exact mem_biUnion.mpr ⟨f, hfP, mem_filter.mpr ⟨hg, hfW⟩⟩
        · obtain ⟨f, -, hg⟩ := mem_biUnion.mp hg
          exact hw.nonneg g (mem_filter.mp hg).1
    _ ≤ ∑ f ∈ P, ∑ g ∈ bad f, q g :=
        sum_biUnion_le fun f _ g hg ↦ hw.nonneg g (mem_filter.mp hg).1
    _ ≤ #P • smallRho r s K := sum_le_card_nsmul _ _ _ fun f _ ↦ hw.sum_le hr0 hr hs hK f
    _ ≤ K * smallRho r s K := by
        rw [nsmul_eq_mul]
        have := smallRho_nonneg r s K
        gcongr
    _ ≤ 1 / 2 := hρ

/-- **Theorem 2, first part**, for labelings by bits. -/
theorem exists_not_mono_small {r : ℕ} (hr1024 : (2 ^ 256) ^ 4 ≤ r)
    (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (htwin : TwinFree H)
    (hinter : InterAtMost H (1 + ((r : ℝ) - 2) / 4096)) :
    ∃ ω : H.edgeSet → Bool, ∀ e ∈ cands H, ¬ Mono H ω e := by
  classical
  obtain ⟨s, K, hs, hsr, hrs, hK, hr3, hKs⟩ := exists_params hr1024
  have hs1 : 1 ≤ s := le_trans (by norm_num) hs
  have hr256 : 2 ^ 256 ≤ r := hs.trans ((Nat.le_self_pow (by norm_num) s).trans hsr)
  have hr512 : 512 ≤ r := le_trans (by norm_num) hr256
  have hr0 : 0 < r := by omega
  choose W' P T' q' hWm hTm hTdep hPW hPK hTP hq' using exists_small_test H hr htwin hr0 hr3
  have hVex : ∀ e, ∃ V : Finset α, e ∈ cands H → V ⊆ vs H e ∧ #V = 512 ∧
      ∀ v ∈ V, size H e ≤ 2 * #(priv H V e v) := by
    intro e
    by_cases he : e ∈ cands H
    · obtain ⟨V, hV⟩ := exists_chosen H hr (M := 512) (by norm_num) hr512 (by
        have : (8 : ℝ) * (512 : ℕ) = 4096 := by norm_num
        rwa [this]) he
      exact ⟨V, fun _ ↦ hV⟩
    · exact ⟨∅, fun h ↦ absurd h he⟩
  choose V hV using hVex
  let W : H.edgeSet → Finset H.edgeSet := fun e ↦ if size H e ≤ s then W' e else meet H e
  let T : H.edgeSet → Finset (H.edgeSet → Bool) :=
    fun e ↦ if size H e ≤ s then T' e else monoEvent H e
  let q : H.edgeSet → ℝ := fun e ↦ if size H e ≤ s then q' e else bigWeight H r e
  have hW1 : ∀ e, size H e ≤ s → W e = W' e := fun e he ↦ ite_eq_left he
  have hW2 : ∀ e, ¬ size H e ≤ s → W e = meet H e := fun e he ↦ ite_eq_right he
  have hT1 : ∀ e, size H e ≤ s → T e = T' e := fun e he ↦ ite_eq_left he
  have hT2 : ∀ e, ¬ size H e ≤ s → T e = monoEvent H e := fun e he ↦ ite_eq_right he
  have hq1 : ∀ e, size H e ≤ s → q e = q' e := fun e he ↦ ite_eq_left he
  have hq2 : ∀ e, ¬ size H e ≤ s → q e = bigWeight H r e := fun e he ↦ ite_eq_right he
  have hw : Weights H r s K W q := by
    refine ⟨fun g _ ↦ ?_, fun g _ hg ↦ ?_, fun g _ hg ↦ hq2 g (not_le.mpr hg)⟩
    · by_cases hg : size H g ≤ s
      · rw [hW1 g hg]; exact hWm g
      · rw [hW2 g hg]
    · rw [hW1 g hg, hq1 g hg]; exact hq' g
  set S := (cands H).filter fun e ↦ size H e ≤ s
  have hS1 : ∀ e ∈ S, size H e ≤ s := fun e he ↦ (mem_filter.mp he).2
  have hS2 : ∀ e ∈ cands H, e ∉ S → ¬ size H e ≤ s := fun e he heS hle ↦
    heS (mem_filter.mpr ⟨he, hle⟩)
  have hh1 : ∀ e ∈ cands H, 1 ≤ root16 (size H e) := fun e he ↦
    Nat.sqrt_pos.mpr (one_le_root8 (one_le_size H he))
  refine exists_not_mono H (M := 512) (by omega) hr (by norm_num) hr512 S (W := W) (P := P)
    (T := T) (q := q) (ρ := fun _ ↦ smallRho r s K) (h := fun e ↦ root16 (size H e))
    (k := fun e ↦ (root16 (size H e) + 1) / 2) (V := V) hw.nonneg (hw.lt_one (by omega))
    (fun e he _ ↦ hw.sub e he) ?_ ?_ ?_ ?_
    (fun e _ _ ↦ hw.dropped_small hr hr0 hs1 hK (mul_smallRho_le hs hsr hKs) (hPK e))
    (fun e he heS ↦ hW2 e (hS2 e he heS)) (fun e he heS ↦ hT2 e (hS2 e he heS))
    (fun e he _ ↦ hV e he) (fun e _ _ ↦ root16_le _) ?_ ?_
    (fun e he _ f ↦ hw.dropped hr hs hsr hK hKs he f) (fun _ _ _ ↦ smallRho_nonneg r s K) ?_ ?_
  · intro e _ heS
    rw [hT1 e (hS1 e heS)]; exact hTm e
  · intro e _ heS
    rw [hT1 e (hS1 e heS), hW1 e (hS1 e heS)]; exact hTdep e
  · intro e _ heS
    rw [hW1 e (hS1 e heS)]; exact hPW e
  · intro e _ heS
    rw [hT1 e (hS1 e heS), hq1 e (hS1 e heS)]; exact hTP e
  · intro e he _
    have := hh1 e he
    omega
  · intro e he _
    have := hh1 e he
    omega
  · intro e _ _ f
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun g hg ↦ ?_) fun g hg _ ↦ ?_)
      (hw.sum_le hr0 hr hs1 hK f)
    · exact mem_filter.mpr ⟨(mem_filter.mp hg).1, (mem_filter.mp hg).2.1⟩
    · exact hw.nonneg g (mem_filter.mp hg).1
  · intro e he heS
    rw [hq2 e (hS2 e he heS)]
    exact large_numeric hs hr0 hrs (not_le.mp (hS2 e he heS)) (smallRho_nonneg r s K)
      (four_smallRho_le hs hsr hKs)

/-- **Theorem 2, first part**, for all `r ≥ 2 ^ 1024`. -/
theorem smallIntersections : SmallIntersections := by
  refine ⟨(2 ^ 256) ^ 4, fun r hr1024 α _ H hr htwin hinter ↦ ?_⟩
  obtain ⟨ω, hω⟩ := exists_not_mono_small hr1024 hr htwin hinter
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr1024
  refine ⟨lab H ω, lab_eq H ω, fun e he ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hmono : Mono H ω ⟨e, he⟩ := hcon
  have hne : e.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hr e he]; omega)
  refine hω ⟨e, he⟩ ((mem_cands H).mpr (cand_of_mono H hne ?_ hmono)) hmono
  -- By twin-freeness, some other edge meets `e`.
  by_contra hiso
  obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard (Set.toFinite e)).mp (by rw [hr e he]; omega)
  have honly : ∀ w ∈ e, ∀ f ∈ H.edgeSet, w ∈ f ↔ f = e := by
    intro w hw f hf
    refine ⟨fun hwf ↦ by_contra fun hfe ↦ hiso ?_, fun h ↦ h ▸ hw⟩
    exact ⟨⟨f, hf⟩, fun h ↦ hfe (congrArg Subtype.val h), w, hw, hwf⟩
  refine huv (htwin u (H.mem_vertexSet_of_mem_edgeSet he hu) v
    (H.mem_vertexSet_of_mem_edgeSet he hv) fun f hf ↦ ?_)
  rw [honly u hu f hf, honly v hv f hf]

end LittleGrasshopper.TwoWeight.Large
