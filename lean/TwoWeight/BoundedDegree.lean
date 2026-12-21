/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.Basic
import TwoWeight.BoundedDegreeRank

/-!
# Theorem 1: bounded degree via incidence-matrix rank

Every edge `e` gets a test: a set `U ⊆ e` of rows, whose vertex sums should not all be equal,
and a set of independent pivot columns of the difference matrix of `U`, whose labels stay
undecided. The test fails with probability at most `2^{-#pivots}` given the other labels.

* `exists_good_rank`: if every edge has rank at least `K`, the symmetric local lemma applies.
* `exists_good_log`: high-rank edges test all their rows; low-rank edges first delete the rows
  that meet a light separating column. The weighted local lemma applies.

Both are stated for edges given as finsets of vertices; `bridge` transfers them to `Hypergraph`.
-/

open Finset Module Submodule

namespace LittleGrasshopper.TwoWeight.Bounded

open Hypergraph123

section Generic

variable {α E : Type} [Finite α] [DecidableEq α] [Fintype E] [DecidableEq E] {F : E → Finset α}

omit [Finite α] in
/-- Double counting the incidences between an edge and the other edges. -/
theorem sum_card_inter_le {d : ℕ} (hdeg : ∀ v, #(univ.filter (v ∈ F ·)) ≤ d) (f : E) :
    ∑ j ∈ univ.erase f, #(F j ∩ F f) ≤ #(F f) * (d - 1) := by
  have h : ∑ j ∈ univ.erase f, #(F j ∩ F f) =
      ∑ v ∈ F f, #((univ.erase f).filter (v ∈ F ·)) := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  rw [h, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ (d - 1) fun v hv ↦ ?_
  have hf : f ∈ univ.filter (v ∈ F ·) := by simpa using hv
  rw [filter_erase, card_erase_of_mem hf]
  exact Nat.sub_le_sub_right (hdeg v) 1

omit [Finite α] in
/-- An edge meets at most `#(F f) * (d - 1)` other edges. -/
theorem card_meet_le {d : ℕ} (hdeg : ∀ v, #(univ.filter (v ∈ F ·)) ≤ d) (f : E) :
    #(univ.filter fun j ↦ j ≠ f ∧ ¬Disjoint (F j) (F f)) ≤ #(F f) * (d - 1) := by
  refine le_trans ?_ (sum_card_inter_le hdeg f)
  rw [card_eq_sum_ones]
  refine (sum_le_sum fun j hj ↦ ?_).trans (sum_le_sum_of_subset fun j hj ↦ ?_)
  · exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hj).2.2)
  · exact mem_erase.mpr ⟨(mem_filter.mp hj).2.1, mem_univ _⟩

omit [Finite α] [DecidableEq E] in
theorem ne_and_meet_of_mem_sep {U : Finset α} {e f : E} (hU : U ⊆ F e) (hf : f ∈ sep F U) :
    e ≠ f ∧ ¬Disjoint (F e) (F f) := by
  obtain ⟨u, hu, v, hv, huf, hvf⟩ := (mem_filter.mp hf).2
  exact ⟨fun h ↦ hvf (h ▸ hU hv), not_disjoint_iff.mpr ⟨u, hU hu, huf⟩⟩

omit [Finite α] [DecidableEq E] in
/-- The pivots of an edge in a twin-free hypergraph of degree at most `d`: since the rows stay
distinct on the pivots, and each row has at most `d - 1` ones there, there are at least `K`
pivots. -/
theorem le_card_pivots {d K r : ℕ} (hd : 1 ≤ d) {e : E} (hr : #(F e) = r)
    (hdeg : ∀ v, #(univ.filter (v ∈ F ·)) ≤ d)
    (htwin : ∀ u ∈ F e, ∀ v ∈ F e, (∀ f, u ∈ F f ↔ v ∈ F f) → u = v)
    (hK : ∀ k < K, ∑ j ∈ range d, k.choose j < r) {P : Finset E}
    (hP : LinearIndepOn ℝ (col F (F e)) (P : Set E))
    (hspan : ∀ f, col F (F e) f ∈ span ℝ (col F (F e) '' P)) : K ≤ #P := by
  classical
  by_contra hlt
  push Not at hlt
  have he : e ∉ P := by
    intro he
    apply hP.ne_zero he
    funext p
    by_cases hp : p.1 ∈ F e ∧ p.2 ∈ F e <;> simp [col, hp]
  have hmaps : Set.MapsTo (fun u ↦ P.filter (u ∈ F ·)) (F e)
      (P.powerset.filter fun s ↦ #s < d) := by
    intro u hu
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩)
    have hsub : P.filter (u ∈ F ·) ⊆ (univ.filter (u ∈ F ·)).erase e := by
      intro f hf
      obtain ⟨hfP, huf⟩ := mem_filter.mp hf
      exact mem_erase.mpr ⟨fun h ↦ he (h ▸ hfP), mem_filter.mpr ⟨mem_univ _, huf⟩⟩
    have h1 := card_le_card hsub
    have he' : e ∈ univ.filter (u ∈ F ·) := by simpa using hu
    rw [card_erase_of_mem he'] at h1
    have := hdeg u
    simp only
    omega
  have h1 := card_le_card_of_injOn _ hmaps (injOn_filter_pivots subset_rfl htwin hspan)
  have h2 : #(P.powerset.filter fun s ↦ #s < d) ≤ ∑ j ∈ range d, (#P).choose j := by
    calc #(P.powerset.filter fun s ↦ #s < d)
        ≤ #((range d).biUnion fun j ↦ P.powersetCard j) := by
          refine card_le_card fun s hs ↦ ?_
          obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
          exact mem_biUnion.mpr ⟨#s, mem_range.mpr hs2,
            mem_powersetCard.mpr ⟨mem_powerset.mp hs1, rfl⟩⟩
      _ ≤ ∑ j ∈ range d, #(P.powersetCard j) := card_biUnion_le
      _ = ∑ j ∈ range d, (#P).choose j := by simp only [card_powersetCard]
  have := hK _ hlt
  omega

/-- The numerical condition of the symmetric local lemma with `x = 1 / (Δ + 1)`. -/
theorem inv_exp_le (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    (Real.exp 1 * (1 + (Δ : ℝ)))⁻¹ ≤ 1 / ((Δ : ℝ) + 1) * (1 - 1 / ((Δ : ℝ) + 1)) ^ Δ := by
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h1 : 1 - 1 / ((Δ : ℝ) + 1) = (1 + 1 / (Δ : ℝ))⁻¹ := by
    field_simp
    ring
  have h2 : (1 + 1 / (Δ : ℝ)) ^ Δ ≤ Real.exp 1 := by
    calc (1 + 1 / (Δ : ℝ)) ^ Δ ≤ Real.exp (1 / Δ) ^ Δ := by
          gcongr
          linarith [Real.add_one_le_exp (1 / (Δ : ℝ))]
      _ = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]
          congr 1
          field_simp
  rw [h1, inv_pow, one_div, ← mul_inv, add_comm (1 : ℝ)]
  apply inv_anti₀ (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

omit [Finite α] in
/-- **Theorem 1, part 1**, for edges given as finsets. -/
theorem exists_good_rank (a b : E → ℝ) (hab : ∀ f, a f ≠ b f) {r d K : ℕ} (hr1 : 1 ≤ r)
    (hd : 2 ≤ d) (hr : ∀ e, #(F e) = r) (hdeg : ∀ v, #(univ.filter (v ∈ F ·)) ≤ d)
    (htwin : ∀ e, ∀ u ∈ F e, ∀ v ∈ F e, (∀ f, u ∈ F f ↔ v ∈ F f) → u = v)
    (hK : ∀ k < K, ∑ j ∈ range d, k.choose j < r)
    (hexp : Real.exp 1 * (1 + (r : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 2) ≤ 2 ^ K) :
    ∃ ω : E → Bool, ∀ e, ω ∉ bad F a b (F e) := by
  choose P hP _ hspan using fun e ↦ exists_pivots (F := F) (F e)
  have hKP : ∀ e, K ≤ #(P e) := fun e ↦
    le_card_pivots (by omega) (hr e) hdeg (htwin e) hK (hP e) (hspan e)
  set Δ := (r * (d - 1)) ^ 2 with hΔdef
  have hΔ : 1 ≤ Δ := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  set N : E → Finset E := fun i ↦ univ.filter fun j ↦ j ≠ i ∧ ¬Disjoint (sep F (F j)) (P i)
  have hN : ∀ i ∈ (univ : Finset E), #(N i) ≤ Δ := by
    intro i _
    have hsub : N i ⊆ (P i).biUnion fun f ↦ univ.filter fun j ↦ j ≠ f ∧ ¬Disjoint (F j) (F f) := by
      intro j hj
      obtain ⟨f, hfj, hfP⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2.2
      exact mem_biUnion.mpr ⟨f, hfP, mem_filter.mpr ⟨mem_univ _,
        ne_and_meet_of_mem_sep subset_rfl hfj⟩⟩
    have hPi : #(P i) ≤ r * (d - 1) := by
      rw [← hr i]
      refine le_trans (card_le_card fun f hf ↦ ?_) (card_meet_le hdeg i)
      have := ne_and_meet_of_mem_sep subset_rfl (mem_sep_of_col_ne_zero ((hP i).ne_zero hf))
      exact mem_filter.mpr ⟨mem_univ _, this.1.symm, fun h ↦ this.2 h.symm⟩
    calc #(N i) ≤ _ := card_le_card hsub
      _ ≤ ∑ f ∈ P i, #(univ.filter fun j ↦ j ≠ f ∧ ¬Disjoint (F j) (F f)) := card_biUnion_le
      _ ≤ ∑ _f ∈ P i, r * (d - 1) := sum_le_sum fun f _ ↦ hr f ▸ card_meet_le hdeg f
      _ = #(P i) * (r * (d - 1)) := by rw [sum_const, smul_eq_mul]
      _ ≤ Δ := by rw [hΔdef, sq]; exact Nat.mul_le_mul_right _ hPi
  have hΔr : (Δ : ℝ) = (r : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 2 := by
    rw [hΔdef]
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
    ring
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  obtain ⟨ω, hω⟩ := exists_good_symm univ (fun e ↦ bad F a b (F e)) (fun e ↦ sep F (F e)) P N
    ((2 : ℝ) ^ K)⁻¹ (1 / (Δ + 1)) Δ (fun i _ ↦ dependsOn_bad a b (F i))
    (fun i _ ω ↦ by
      refine (Nat.cast_le.mpr (card_bad_inter_fiber_le_one hab (hP i) ω)).trans ?_
      rw [Nat.cast_one, inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_right₀ one_le_two (hKP i))
    hN
    (fun i _ j _ hji hjN ↦ by
      by_contra h
      exact hjN (mem_filter.mpr ⟨mem_univ _, hji, h⟩))
    (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
    ((inv_anti₀ (by positivity) (by rw [hΔr]; exact hexp)).trans (inv_exp_le Δ hΔ))
  refine ⟨ω, fun e ↦ ?_⟩
  simp only [good, mem_filter, mem_univ, true_and, forall_const] at hω
  exact hω e

omit [DecidableEq E] in
/-- The test of an edge in part 2: either all rows and `K` pivots (high rank), or the rows that
survive the deletion of light separating columns, and all their pivots (low rank). -/
theorem exists_test {r K : ℕ} {e : E} (hr : #(F e) = r)
    (htwin : ∀ u ∈ F e, ∀ v ∈ F e, (∀ f, u ∈ F f ↔ v ∈ F f) → u = v)
    (hr3 : (r : ℝ) ^ 3 ≤ 2 ^ K) (hr0 : 0 < r) :
    ∃ U ⊆ F e, ∃ P : Finset E, ∃ q : ℝ, LinearIndepOn ℝ (col F U) (P : Set E) ∧ #P ≤ K ∧
      1 ≤ q / 2 * 2 ^ #P ∧
      (q = 2 / r ^ 3 ∨ (q = 4 / r ∧ ∀ f ∈ sep F U, r < 2 * K * #(U.filter (· ∈ F f)))) := by
  obtain ⟨P₀, hP₀, hcard₀, -⟩ := exists_pivots (F := F) (F e)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
  by_cases hhigh : K ≤ rk F (F e)
  · obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq (hcard₀ ▸ hhigh : K ≤ #P₀)
    refine ⟨F e, subset_rfl, P, 2 / r ^ 3, hP₀.mono (by exact_mod_cast hPsub), hPcard.le, ?_,
      Or.inl rfl⟩
    rw [hPcard, show (2 : ℝ) / r ^ 3 / 2 * 2 ^ K = 2 ^ K / r ^ 3 by field_simp,
      one_le_div (by positivity)]
    exact hr3
  · push Not at hhigh
    obtain ⟨U, hU, h1, -, h3⟩ := exists_shrink (F := F) (2 * K) r (F e)
    obtain ⟨P, hP, hPcard, hspan⟩ := exists_pivots (F := F) U
    have hUP : #U ≤ 2 ^ #P := by
      have := card_le_card_of_injOn _
        (fun u _ ↦ mem_coe.mpr (mem_powerset.mpr (filter_subset _ P)))
        (injOn_filter_pivots hU htwin hspan)
      rwa [card_powerset] at this
    have hrU : r < 2 * #U := by
      rw [hr] at h1
      have h4 : r * rk F (F e) + r ≤ r * K := by
        rw [← mul_add_one]; exact Nat.mul_le_mul_left r hhigh
      have h5 : K * r < K * (2 * #U) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left h5
    have hPK : #P ≤ K := by
      have := rk_le_of_subset (F := F) hU
      omega
    refine ⟨U, hU, P, 4 / r, hP, hPK, ?_, Or.inr ⟨rfl, h3⟩⟩
    have : (r : ℝ) ≤ 2 * 2 ^ #P := by exact_mod_cast (by omega : r ≤ 2 * 2 ^ #P)
    rw [div_div, show (4 : ℝ) / (r * 2) * 2 ^ #P = 2 * 2 ^ #P / r by field_simp; ring,
      one_le_div hrpos]
    exact this

/-- The numerical condition of the weighted local lemma. -/
theorem mul_rho_le {r K D : ℝ} (hr : 1 ≤ r) (hK : 1 ≤ K) (hD0 : 0 ≤ D)
    (hD : D ≤ r / (20 * K ^ 2)) :
    K * (r * D * (2 / r ^ 3) + 2 * K * D * (4 / r)) ≤ 1 / 2 := by
  have hD' : D * (20 * K ^ 2) ≤ r := by rwa [le_div_iff₀ (by positivity)] at hD
  have e1 : K * (r * D * (2 / r ^ 3) + 2 * K * D * (4 / r)) =
      (2 * K * D + 8 * K ^ 2 * D * r) / r ^ 2 := by
    field_simp
    ring
  rw [e1, div_le_iff₀ (by positivity)]
  have h1 : 8 * K ^ 2 * D * r ≤ 2 / 5 * r * r := by nlinarith
  have h2 : K * D ≤ K ^ 2 * D := mul_le_mul_of_nonneg_right (by nlinarith) hD0
  have h3 : 2 * K * D ≤ r / 10 := by nlinarith
  nlinarith

/-- **Theorem 1, part 2**, for edges given as finsets. -/
theorem exists_good_log (a b : E → ℝ) (hab : ∀ f, a f ≠ b f) {r d K : ℕ} (hd : 2 ≤ d)
    (hK : 1 ≤ K) (hr : ∀ e, #(F e) = r) (hdeg : ∀ v, #(univ.filter (v ∈ F ·)) ≤ d)
    (htwin : ∀ e, ∀ u ∈ F e, ∀ v ∈ F e, (∀ f, u ∈ F f ↔ v ∈ F f) → u = v)
    (hr3 : (r : ℝ) ^ 3 ≤ 2 ^ K) (hdr : (d : ℝ) - 1 ≤ r / (20 * (K : ℝ) ^ 2)) :
    ∃ ω : E → Bool, ∀ e, ω ∉ bad F a b (F e) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr20 : (20 : ℝ) ≤ r := by
    have : (1 : ℝ) ≤ r / (20 * (K : ℝ) ^ 2) := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hr0 : 0 < r := by exact_mod_cast (by linarith : (0 : ℝ) < r)
  have hrpos : (0 : ℝ) < r := by linarith
  choose U hUsub P q hP hPK hfib hcase using fun e ↦ exists_test (hr e) (htwin e) hr3 hr0
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ by
    rcases hcase i with h | ⟨h, -⟩ <;> rw [h] <;> positivity
  have hq1 : ∀ i, q i < 1 := fun i ↦ by
    rcases hcase i with h | ⟨h, -⟩ <;> rw [h, div_lt_one (by positivity)]
    · nlinarith [pow_le_pow_left₀ (by norm_num) hr20 3]
    · linarith
  set ρ : ℝ := ((r * (d - 1) : ℕ) : ℝ) * (2 / r ^ 3) + ((2 * K * (d - 1) : ℕ) : ℝ) * (4 / r)
  have hρ : ∀ f, ∑ i ∈ univ with f ∈ sep F (U i), q i ≤ ρ := by
    intro f
    set A := univ.filter fun i ↦ f ∈ sep F (U i)
    set L := univ.filter fun i ↦ i ≠ f ∧ r < 2 * K * #(F i ∩ F f)
    have hA : #A ≤ r * (d - 1) := by
      rw [← hr f]
      refine le_trans (card_le_card fun i hi ↦ ?_) (card_meet_le hdeg f)
      exact mem_filter.mpr ⟨mem_univ _, ne_and_meet_of_mem_sep (hUsub i) (mem_filter.mp hi).2⟩
    have hL : #L ≤ 2 * K * (d - 1) := by
      have hsum : r * #L ≤ 2 * K * (r * (d - 1)) := by
        calc r * #L = ∑ _i ∈ L, r := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ L, 2 * K * #(F i ∩ F f) := sum_le_sum fun i hi ↦ (mem_filter.mp hi).2.2.le
          _ ≤ ∑ i ∈ univ.erase f, 2 * K * #(F i ∩ F f) :=
            sum_le_sum_of_subset fun i hi ↦ mem_erase.mpr ⟨(mem_filter.mp hi).2.1, mem_univ _⟩
          _ = 2 * K * ∑ i ∈ univ.erase f, #(F i ∩ F f) := by rw [mul_sum]
          _ ≤ 2 * K * (r * (d - 1)) := Nat.mul_le_mul_left _ (hr f ▸ sum_card_inter_le hdeg f)
      rw [show 2 * K * (r * (d - 1)) = r * (2 * K * (d - 1)) by ring] at hsum
      exact Nat.le_of_mul_le_mul_left hsum hr0
    have hterm : ∀ i ∈ A, q i ≤ 2 / r ^ 3 + if i ∈ L then (4 : ℝ) / r else 0 := by
      intro i hi
      have hpos : (0 : ℝ) ≤ 2 / r ^ 3 := by positivity
      rcases hcase i with h | ⟨h, hstop⟩
      · rw [h]
        split_ifs <;> linarith [show (0 : ℝ) ≤ 4 / r by positivity]
      · have hfi := (mem_filter.mp hi).2
        have hiL : i ∈ L := by
          refine mem_filter.mpr ⟨mem_univ _, (ne_and_meet_of_mem_sep (hUsub i) hfi).1, ?_⟩
          refine (hstop f hfi).trans_le (Nat.mul_le_mul_left _ (card_le_card fun v hv ↦ ?_))
          obtain ⟨hvU, hvf⟩ := mem_filter.mp hv
          exact mem_inter.mpr ⟨hUsub i hvU, hvf⟩
        rw [h, ite_eq_left_iff.mpr (fun h' ↦ absurd hiL h')]
        linarith
    calc ∑ i ∈ A, q i ≤ ∑ i ∈ A, (2 / r ^ 3 + if i ∈ L then (4 : ℝ) / r else 0) := sum_le_sum hterm
      _ = #A * (2 / r ^ 3) + ∑ i ∈ A, (if i ∈ L then (4 : ℝ) / r else 0) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ #A * (2 / r ^ 3) + #L * (4 / r) := by
          gcongr
          calc ∑ i ∈ A, (if i ∈ L then (4 : ℝ) / r else 0)
              ≤ ∑ i ∈ univ, (if i ∈ L then (4 : ℝ) / r else 0) :=
                sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ ↦ by
                  split_ifs <;> positivity
            _ = #L * (4 / r) := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      _ ≤ ρ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity))
  have hρ0 : 0 ≤ ρ := by positivity
  have hKρ : K * ρ ≤ 1 / 2 := by
    have := mul_rho_le (r := r) (K := K) (D := (d : ℝ) - 1) (by linarith) hK' (by linarith) hdr
    convert this using 2
    simp only [ρ]
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
    ring
  obtain ⟨ω, hω⟩ := exists_good_weighted univ (fun e ↦ bad F a b (U e)) (fun e ↦ sep F (U e)) P q
    K ρ (fun i _ ↦ dependsOn_bad a b (U i))
    (fun i _ ω ↦ (Nat.cast_le.mpr (card_bad_inter_fiber_le_one hab (hP i) ω)).trans
      (by rw [Nat.cast_one]; exact hfib i))
    (fun i _ ↦ hPK i) hρ hρ0 hKρ (fun i _ ↦ hq0 i) (fun i _ ↦ hq1 i)
  refine ⟨ω, fun e he ↦ ?_⟩
  simp only [good, mem_filter, mem_univ, true_and, forall_const] at hω
  refine hω e ?_
  simp only [bad, mem_filter, mem_univ, true_and] at he ⊢
  exact fun u hu v hv ↦ he u (hUsub e hu) v (hUsub e hv)

end Generic

section Edges

variable {α : Type} [Finite α] (H : Hypergraph α)

/-- The edges of `H` as finsets. -/
noncomputable def edgeFinset (e : H.edgeSet) : Finset α := e.val.toFinite.toFinset

@[simp] theorem mem_edgeFinset {e : H.edgeSet} {v : α} : v ∈ edgeFinset H e ↔ v ∈ e.val :=
  Set.Finite.mem_toFinset _

theorem card_edgeFinset (e : H.edgeSet) : #(edgeFinset H e) = e.val.ncard :=
  (Set.ncard_eq_toFinset_card _).symm

theorem twin_edgeFinset (htwin : TwinFree H) (e : H.edgeSet) :
    ∀ u ∈ edgeFinset H e, ∀ v ∈ edgeFinset H e,
      (∀ f, u ∈ edgeFinset H f ↔ v ∈ edgeFinset H f) → u = v := by
  intro u hu v hv huv
  rw [mem_edgeFinset] at hu hv
  refine htwin u (H.mem_vertexSet_of_mem_edgeSet e.property hu) v
    (H.mem_vertexSet_of_mem_edgeSet e.property hv) fun f hf ↦ ?_
  simpa using huv ⟨f, hf⟩

end Edges

section Hypergraph

variable {α : Type} [Fintype α] (H : Hypergraph α)

open scoped Classical in
theorem card_filter_eq_degree (v : α) :
    #(univ.filter fun e : H.edgeSet ↦ v ∈ edgeFinset H e) = degree H v := by
  rw [degree]
  have : {e | e ∈ H.edgeSet ∧ v ∈ e} =
      Subtype.val '' (↑(univ.filter fun e : H.edgeSet ↦ v ∈ edgeFinset H e) : Set H.edgeSet) := by
    ext e
    simp [and_comm]
  rw [this, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

open scoped Classical in
/-- A labeling of the edges of `H` from two-element lists that makes no edge `bad` is a weak
weighting. -/
theorem bridge {r d : ℕ} (uniform : ∀ e ∈ H.edgeSet, e.ncard = r) (htwin : TwinFree H)
    (hdeg : ∀ v, degree H v ≤ d) (L : H.edgeSet → Finset ℝ) (hL : ∀ e, #(L e) = 2)
    (h : ∀ a b : H.edgeSet → ℝ, (∀ f, a f ≠ b f) → (∀ e, #(edgeFinset H e) = r) →
      (∀ v, #(univ.filter (v ∈ edgeFinset H ·)) ≤ d) →
      (∀ e, ∀ u ∈ edgeFinset H e, ∀ v ∈ edgeFinset H e,
        (∀ f, u ∈ edgeFinset H f ↔ v ∈ edgeFinset H f) → u = v) →
      ∃ ω : H.edgeSet → Bool, ∀ e, ω ∉ bad (edgeFinset H) a b (edgeFinset H e)) :
    ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧ IsWeakWeighting H x := by
  choose a b hab hLab using fun e ↦ card_eq_two.mp (hL e)
  obtain ⟨ω, hω⟩ := h a b hab (fun e ↦ (card_edgeFinset H e).trans (uniform _ e.property))
    (fun v ↦ (card_filter_eq_degree H v).trans_le (hdeg v)) (twin_edgeFinset H htwin)
  refine ⟨lab a b ω, fun e ↦ ?_, fun e he ↦ ?_⟩
  · rw [hLab e, lab]
    split_ifs <;> simp
  · have := hω ⟨e, he⟩
    simp only [bad, mem_filter, mem_univ, true_and, not_forall] at this
    obtain ⟨u, hu, v, hv, huv⟩ := this
    have hsum : ∀ w, incidentSum (edgeFinset H) (lab a b ω) w = color H (lab a b ω) w := by
      intro w
      simp [incidentSum, color]
    exact ⟨u, (mem_edgeFinset H).mp hu, v, (mem_edgeFinset H).mp hv, by rwa [← hsum, ← hsum]⟩

/-- **Theorem 1, part 1.** -/
theorem boundedDegreeRank : BoundedDegreeRank := by
  intro α _ H r d K hr hd uniform htwin hdeg hK hexp L hL
  classical
  exact bridge H uniform htwin hdeg L hL fun a b hab hr' hdeg' htwin' ↦
    exists_good_rank a b hab (by omega) hd hr' hdeg' htwin' hK hexp

/-- **Theorem 1, part 2.** -/
theorem boundedDegreeLog : BoundedDegreeLog := by
  intro α _ H r d hr hd uniform htwin hdeg hdr L hL
  classical
  set K := ⌈3 * Real.logb 2 r⌉₊
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : 1 ≤ Real.logb 2 r := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
    exact hr'
  have hK : 1 ≤ K := Nat.lt_ceil.mpr (by push_cast; linarith)
  have hr3 : (r : ℝ) ^ 3 ≤ 2 ^ K := by
    calc (r : ℝ) ^ 3 = (2 : ℝ) ^ (3 * Real.logb 2 r) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
          norm_cast
      _ ≤ 2 ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ K := Real.rpow_natCast 2 K
  exact bridge H uniform htwin hdeg L hL fun a b hab hr' hdeg' htwin' ↦
    exists_good_log a b hab hd hK hr' hdeg' htwin' hr3 hdr

end Hypergraph

end LittleGrasshopper.TwoWeight.Bounded
