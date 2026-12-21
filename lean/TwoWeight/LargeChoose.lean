/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.LargeHyper
import TwoWeight.LargeNumeric
import TwoWeight.LargeSample

/-!
# Reserved edges of a candidate

Two choices for a candidate edge `e` of size `t` in a hypergraph whose edges have small
intersections.

* `exists_chosen`: `M` vertices of `e` that each have at least
  `t / 2` *private* edges, which avoid `e`'s other chosen vertices.
* `exists_reserved`: at every chosen vertex, `h ≤ root8 t` private edges, such that the closures at
  level `t` of all these reserved edges are pairwise disjoint.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Large

open Hypergraph123

variable {α : Type} [Fintype α] (H : Hypergraph α)

/-! ### Choosing vertices with many private edges -/

open scoped Classical in
/-- The edges other than `e` through `v` that avoid the other vertices of `V`. -/
noncomputable def priv (V : Finset α) (e : H.edgeSet) (v : α) : Finset H.edgeSet :=
  univ.filter fun f ↦ f ≠ e ∧ v ∈ f.val ∧ ∀ u ∈ V, u ≠ v → u ∉ f.val

theorem mem_priv {V : Finset α} {e f : H.edgeSet} {v : α} :
    f ∈ priv H V e v ↔ f ≠ e ∧ v ∈ f.val ∧ ∀ u ∈ V, u ≠ v → u ∉ f.val := by
  classical simp [priv]

open scoped Classical in
/-- If distinct edges share at most one vertex, all edges through a vertex are private. -/
theorem exists_chosen_linear {r M : ℕ} (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (hM : M ≤ r)
    (hlin : ∀ e f : H.edgeSet, e ≠ f → (e.val ∩ f.val).ncard ≤ 1) (e : H.edgeSet) :
    ∃ V ⊆ vs H e, #V = M ∧ ∀ v ∈ V, deg H v - 1 ≤ #(priv H V e v) := by
  obtain ⟨V, hV, hVM⟩ := exists_subset_card_eq (hM.trans_eq (card_vs H hr e).symm)
  refine ⟨V, hV, hVM, fun v hv ↦ ?_⟩
  have hve := (mem_vs H).mp (hV hv)
  have hsub : (star H v).erase e ⊆ priv H V e v := by
    intro f hf
    obtain ⟨hfe, hf⟩ := mem_erase.mp hf
    have hvf := (mem_star H).mp hf
    refine (mem_priv H).mpr ⟨hfe, hvf, fun u hu huv huf ↦ ?_⟩
    have hue := (mem_vs H).mp (hV hu)
    have h2 : ({u, v} : Set α).ncard ≤ (e.val ∩ f.val).ncard := by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro x hx
      rcases hx with rfl | hx
      · exact ⟨hue, huf⟩
      · rw [Set.mem_singleton_iff.mp hx]; exact ⟨hve, hvf⟩
    rw [Set.ncard_pair huv] at h2
    have := hlin e f hfe.symm
    omega
  have h1 : #((star H v).erase e) = deg H v - 1 := by
    rw [card_erase_of_mem ((mem_star H).mpr hve)]; rfl
  rw [← h1]
  exact card_le_card hsub

open scoped Classical in
/-- The other edges through `v ∈ e` meet the other vertices of `e` at most `c - 1` times each. -/
theorem sum_col_le {c : ℝ} (hinter : ∀ e f : H.edgeSet, e ≠ f → ((e.val ∩ f.val).ncard : ℝ) ≤ c)
    {e : H.edgeSet} {v : α} (hve : v ∈ e.val) :
    ∑ u ∈ (vs H e).erase v, (#(((star H v).erase e).filter fun f ↦ u ∈ f.val) : ℝ) ≤
      #((star H v).erase e) * (c - 1) := by
  have hswap : ∑ u ∈ (vs H e).erase v, (#(((star H v).erase e).filter fun f ↦ u ∈ f.val) : ℝ) =
      ∑ f ∈ (star H v).erase e, (#(((vs H e).erase v).filter fun u ↦ u ∈ f.val) : ℝ) := by
    simp only [card_eq_sum_ones, sum_filter, Nat.cast_sum]
    exact sum_comm
  rw [hswap, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun f hf ↦ ?_
  obtain ⟨hfe, hf⟩ := mem_erase.mp hf
  have hvf := (mem_star H).mp hf
  have h1 := hinter e f hfe.symm
  have h2 : #(((vs H e).erase v).filter fun u ↦ u ∈ f.val) + 1 ≤ (e.val ∩ f.val).ncard := by
    rw [← card_insert_of_notMem (a := v) (s := ((vs H e).erase v).filter fun u ↦ u ∈ f.val)
      (fun h ↦ (mem_erase.mp (mem_filter.mp h).1).1 rfl), ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro x hx
    rcases mem_insert.mp (mem_coe.mp hx) with rfl | hx
    · exact ⟨hve, hvf⟩
    · obtain ⟨hx, hxf⟩ := mem_filter.mp hx
      exact ⟨(mem_vs H).mp (mem_of_mem_erase hx), hxf⟩
  have h3 : (#(((vs H e).erase v).filter fun u ↦ u ∈ f.val) : ℝ) + 1 ≤ (e.val ∩ f.val).ncard := by
    exact_mod_cast h2
  linarith

open scoped Classical in
/-- An edge through `v` is private, or it contains another chosen vertex. -/
theorem card_erase_le_priv (V : Finset α) (e : H.edgeSet) (v : α) :
    #((star H v).erase e) ≤ #(priv H V e v) +
      ∑ u ∈ V.erase v, #(((star H v).erase e).filter fun f ↦ u ∈ f.val) := by
  have hsub : (star H v).erase e ⊆ priv H V e v ∪
      (V.erase v).biUnion fun u ↦ ((star H v).erase e).filter fun f ↦ u ∈ f.val := by
    intro f hf
    obtain ⟨hfe, hfv⟩ := mem_erase.mp hf
    by_cases h : ∃ u ∈ V, u ≠ v ∧ u ∈ f.val
    · obtain ⟨u, hu, huv, huf⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨huv, hu⟩,
        mem_filter.mpr ⟨hf, huf⟩⟩)
    · refine mem_union_left _ ((mem_priv H).mpr ⟨hfe, (mem_star H).mp hfv, fun u hu huv huf ↦ ?_⟩)
      exact h ⟨u, hu, huv, huf⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left card_biUnion_le _

open scoped Classical in
/-- If distinct edges share at most `c` vertices, where `4 (2 M - 1) (c - 1) ≤ r - 1`, some `M`
vertices of `e` have at least half of their other incident edges private. -/
theorem exists_chosen_sample {r M : ℕ} (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (hM : 1 ≤ M)
    (h2M : 2 * M ≤ r) {c : ℝ} (hc : 4 * (2 * M - 1) * (c - 1) ≤ r - 1)
    (hinter : ∀ e f : H.edgeSet, e ≠ f → ((e.val ∩ f.val).ncard : ℝ) ≤ c) (e : H.edgeSet)
    (hdeg : ∀ v ∈ e.val, 2 ≤ deg H v) :
    ∃ V ⊆ vs H e, #V = M ∧ ∀ v ∈ V, deg H v - 1 ≤ 2 * #(priv H V e v) := by
  have hE : ∀ v ∈ e.val, #((star H v).erase e) = deg H v - 1 := by
    intro v hv
    rw [card_erase_of_mem ((mem_star H).mpr hv)]; rfl
  let b : α → α → ℝ := fun u v ↦
    #(((star H v).erase e).filter fun f ↦ u ∈ f.val) / #((star H v).erase e)
  have hb : ∀ u v, 0 ≤ b u v := fun u v ↦ by positivity
  have hpos : ∀ v ∈ e.val, (0 : ℝ) < #((star H v).erase e) := by
    intro v hv
    have := hdeg v hv
    rw [hE v hv]
    exact_mod_cast (by omega : 0 < deg H v - 1)
  have hcol : ∀ v ∈ vs H e, ∑ u ∈ (vs H e).erase v, b u v ≤ c - 1 := by
    intro v hv
    have hve := (mem_vs H).mp hv
    simp only [b]
    rw [← sum_div, div_le_iff₀ (hpos v hve), mul_comm]
    exact sum_col_le H hinter hve
  obtain ⟨V, hV, hVM, hVb⟩ := exists_sample (s := vs H e) hM (by rwa [card_vs H hr e]) hb hcol
    (by rw [card_vs H hr e]; exact hc)
  refine ⟨V, hV, hVM, fun v hv ↦ ?_⟩
  have hve := (mem_vs H).mp (hV hv)
  have h1 := card_erase_le_priv H V e v
  have h2 : (∑ u ∈ V.erase v, #(((star H v).erase e).filter fun f ↦ u ∈ f.val) : ℝ) ≤
      #((star H v).erase e) / 2 := by
    have h3 := hVb v hv
    simp only [b] at h3
    rw [← sum_div, div_le_iff₀ (hpos v hve)] at h3
    linarith
  have h4 : 2 * ∑ u ∈ V.erase v, #(((star H v).erase e).filter fun f ↦ u ∈ f.val) ≤
      #((star H v).erase e) := by
    have : (2 : ℝ) * ∑ u ∈ V.erase v, (#(((star H v).erase e).filter fun f ↦ u ∈ f.val) : ℝ) ≤
        #((star H v).erase e) := by linarith
    exact_mod_cast this
  rw [← hE v hve]
  omega

/-- Choosing vertices for a candidate, in both ranges of `r`. -/
theorem exists_chosen {r M : ℕ} (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (hM : 1 ≤ M) (hMr : M ≤ r)
    (hinter : InterAtMost H (1 + ((r : ℝ) - 2) / (8 * M))) {e : H.edgeSet} (he : e ∈ cands H) :
    ∃ V ⊆ vs H e, #V = M ∧ ∀ v ∈ V, size H e ≤ 2 * #(priv H V e v) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hint : ∀ e f : H.edgeSet, e ≠ f →
      ((e.val ∩ f.val).ncard : ℝ) ≤ 1 + ((r : ℝ) - 2) / (8 * M) := fun e f hef ↦
    hinter e.val e.property f.val f.property fun h ↦ hef (Subtype.ext h)
  have hsize : ∀ v ∈ e.val, size H e + 1 ≤ deg H v := fun v hv ↦ size_lt_deg H he hv
  rcases Nat.lt_or_ge r (8 * M + 2) with hlt | hge
  · -- Distinct edges share at most one vertex.
    have hlin : ∀ e f : H.edgeSet, e ≠ f → (e.val ∩ f.val).ncard ≤ 1 := by
      intro e f hef
      have h1 : ((r : ℝ) - 2) / (8 * M) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (r : ℝ) < 8 * M + 2 := by exact_mod_cast hlt
        linarith
      have h2 : ((e.val ∩ f.val).ncard : ℝ) < 2 := by linarith [hint e f hef]
      have : (e.val ∩ f.val).ncard < 2 := by exact_mod_cast h2
      omega
    obtain ⟨V, hV, hVM, hVp⟩ := exists_chosen_linear H hr hMr hlin e
    refine ⟨V, hV, hVM, fun v hv ↦ ?_⟩
    have h1 := hVp v hv
    have h2 := hsize v ((mem_vs H).mp (hV hv))
    omega
  · obtain ⟨V, hV, hVM, hVp⟩ := exists_chosen_sample H hr hM (by omega)
      (c := 1 + ((r : ℝ) - 2) / (8 * M)) (by
        have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        rw [add_sub_cancel_left, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith) hint e (fun v hv ↦ by
        have := hsize v hv; have := one_le_size H he; omega)
    refine ⟨V, hV, hVM, fun v hv ↦ ?_⟩
    have h1 := hVp v hv
    have h2 := hsize v ((mem_vs H).mp (hV hv))
    omega

/-! ### Reserving labels with disjoint closures -/

/-- The closures at level `n`, for `r`-uniform hypergraphs. -/
noncomputable abbrev cl (r n : ℕ) (f : H.edgeSet) : Finset H.edgeSet := by
  classical exact clo (cands H) (meet H) (size H) (4 * r) n f

open scoped Classical in
/-- If every chosen vertex has `t ≤ 2 #(priv v)`, we can reserve `root8 t` private edges at every
chosen vertex, so that all their closures at level `t` are pairwise disjoint. -/
theorem exists_reserved {r M : ℕ} (hr256 : 256 ≤ r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hM : M ≤ r) {e : H.edgeSet} (he : e ∈ cands H) {V : Finset α} (hV : #V ≤ M)
    (hpriv : ∀ v ∈ V, size H e ≤ 2 * #(priv H V e v)) :
    ∃ R : α → Finset H.edgeSet, (∀ v ∈ V, R v ⊆ priv H V e v ∧ #(R v) = root8 (size H e)) ∧
      ∀ u ∈ V, ∀ v ∈ V, ∀ x ∈ R u, ∀ y ∈ R v, x ≠ y →
        Disjoint (cl H r (size H e) x) (cl H r (size H e) y) := by
  set t := size H e
  have ht : 1 ≤ t := one_le_size H he
  have hh := root8_pow_le t
  have ha : 3 ≤ 4 * r := by omega
  have hts : ∀ g ∈ cands H, 1 ≤ size H g := fun g hg ↦ one_le_size H hg
  have hW : ∀ g ∈ cands H, #(meet H g) ≤ 4 * r * size H g := fun g hg ↦ card_meet_le H hr hg
  have hdeg := fun f τ ↦ card_cand_le H hr f τ
  by_cases h4r : (4 * r) ^ 8 ≤ t
  · -- Greedy choice.
    set c := cbrt t
    have hc := cbrt_pow_le t
    have hc1 : 1 ≤ c := one_le_cbrt ht
    set N : H.edgeSet → Finset H.edgeSet := fun x ↦
      univ.filter fun y ↦ ¬ Disjoint (cl H r t x) (cl H r t y)
    have hNself : ∀ x, x ∈ N x := fun x ↦ mem_filter.mpr ⟨mem_univ _, fun h ↦
      disjoint_left.mp h (self_mem_clo t x) (self_mem_clo t x)⟩
    have hNsymm : ∀ x y, y ∈ N x → x ∈ N y := fun x y h ↦
      mem_filter.mpr ⟨mem_univ _, fun h' ↦ (mem_filter.mp h).2 h'.symm⟩
    have hNcard : ∀ x, #(N x) ≤ c * c := fun x ↦ card_conflict_le ha hts hW hdeg ht x
    have hnum := greedy_numeric (M := M) (by omega : 1 ≤ r) hM hh hc h4r
    obtain ⟨X, _, hXP, hXN⟩ := exists_greedy_blocks hNself hNsymm hNcard
      (Nat.mul_le_mul hc1 hc1) (h := root8 t) V hV (P := fun v ↦ priv H V e v) (by
        intro v hv
        have := hpriv v hv
        change M * root8 t * (c * c) ≤ #(priv H V e v)
        exact Nat.le_of_mul_le_mul_left (hnum.trans this) two_pos)
    have hR : ∀ v, ∃ S : Finset H.edgeSet, v ∈ V → S ⊆ X ∩ priv H V e v ∧ #S = root8 t := by
      intro v
      by_cases hv : v ∈ V
      · obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (hXP v hv)
        exact ⟨S, fun _ ↦ ⟨hS, hSc⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hv⟩
    choose R hR using hR
    refine ⟨R, fun v hv ↦ ⟨fun f hf ↦ (mem_inter.mp ((hR v hv).1 hf)).2, (hR v hv).2⟩, ?_⟩
    intro u hu v hv x hx y hy hxy
    have hxX := (mem_inter.mp ((hR u hu).1 hx)).1
    have hyX := (mem_inter.mp ((hR v hv).1 hy)).1
    have h := hXN x hxX y hyX hxy
    simp only [N, mem_filter, mem_univ, true_and, not_not] at h
    exact h
  · -- No constraint is low, so every closure is a singleton.
    have hsing : ∀ x : H.edgeSet, cl H r t x = {x} := by
      intro x
      refine subset_antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr (self_mem_clo t x))
      rcases mem_clo.mp hy with hy | ⟨g, hg, _, h1, _⟩
      · exact mem_singleton.mpr hy
      · refine absurd ((Nat.pow_le_pow_left ?_ 8).trans h1) h4r
        calc 4 * r = 4 * r * 1 := (mul_one _).symm
          _ ≤ 4 * r * size H g := Nat.mul_le_mul_left _ (hts g hg)
    have hhP : ∀ v ∈ V, root8 t ≤ #(priv H V e v) := by
      intro v hv
      have h1 := hpriv v hv
      rcases Nat.lt_or_ge (root8 t) 2 with h2 | h2
      · omega
      · have h3 : 2 * root8 t ≤ root8 t ^ 8 := by
          calc 2 * root8 t ≤ root8 t * root8 t := Nat.mul_le_mul_right _ h2
            _ = root8 t ^ 2 := by ring
            _ ≤ root8 t ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
    have hR : ∀ v, ∃ S : Finset H.edgeSet, v ∈ V → S ⊆ priv H V e v ∧ #S = root8 t := by
      intro v
      by_cases hv : v ∈ V
      · obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (hhP v hv)
        exact ⟨S, fun _ ↦ ⟨hS, hSc⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hv⟩
    choose R hR using hR
    refine ⟨R, fun v hv ↦ hR v hv, ?_⟩
    intro u hu v hv x _ y _ hxy
    rw [hsing, hsing]
    exact disjoint_singleton.mpr hxy

/-- `exists_reserved` for any smaller number of reserved edges. -/
theorem exists_reserved_le {r M h : ℕ} (hr256 : 256 ≤ r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hM : M ≤ r) {e : H.edgeSet} (he : e ∈ cands H) (hh : h ≤ root8 (size H e)) {V : Finset α}
    (hV : #V ≤ M) (hpriv : ∀ v ∈ V, size H e ≤ 2 * #(priv H V e v)) :
    ∃ R : α → Finset H.edgeSet, (∀ v ∈ V, R v ⊆ priv H V e v ∧ #(R v) = h) ∧
      ∀ u ∈ V, ∀ v ∈ V, ∀ x ∈ R u, ∀ y ∈ R v, x ≠ y →
        Disjoint (cl H r (size H e) x) (cl H r (size H e) y) := by
  classical
  obtain ⟨R, hR, hdisj⟩ := exists_reserved H hr256 hr hM he hV hpriv
  have hS : ∀ v, ∃ S : Finset H.edgeSet, v ∈ V → S ⊆ R v ∧ #S = h := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (hh.trans_eq (hR v hv).2.symm)
      exact ⟨S, fun _ ↦ ⟨hS, hSc⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hv⟩
  choose S hS using hS
  exact ⟨S, fun v hv ↦ ⟨(hS v hv).1.trans (hR v hv).1, (hS v hv).2⟩, fun u hu v hv x hx y hy ↦
    hdisj u hu v hv x ((hS u hu).1 hx) y ((hS v hv).1 hy)⟩

end LittleGrasshopper.TwoWeight.Large
