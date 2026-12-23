/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Minor

/-!
# Gluing graphs at a vertex

The graph `glue G φ` is the union of copies of the graphs `G i` that have only the vertex `p` in
common. It is connected and bipartite if all `G i` are, its number of edges is the sum of the
numbers for the `G i`, and its common neighborhoods are not larger. A complete minor of the glued
graph gives one of some `G i`: only one branch set contains `p`, the others lie in one copy, and the
retraction to this copy keeps them connected, disjoint and adjacent.
-/

namespace LittleGrasshopper.Gracious

theorem connected_iff_connOn {V : Type*} {G : SimpleGraph V} :
    G.Connected ↔ Nonempty V ∧ ConnOn G Set.univ := by
  rw [← (SimpleGraph.induceUnivIso G).connected_iff, connected_induce_iff,
    Set.nonempty_iff_univ_nonempty]

/-- The image of a connected set under a map that sends every edge to an edge or to a vertex. -/
theorem ConnOn.image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}
    (hS : ConnOn G S) (r : V → W) (hr : ∀ x y, G.Adj x y → r x = r y ∨ H.Adj (r x) (r y)) :
    ConnOn H (r '' S) := by
  rintro T ⟨_, ⟨x, hx, rfl⟩, hxT⟩ hT
  refine Set.image_subset_iff.2 (hS (r ⁻¹' T) ⟨x, hx, hxT⟩ fun x hx hxT y hy hxy ↦ ?_)
  obtain h | h := hr x y hxy
  · rwa [Set.mem_preimage, ← h]
  · exact hT _ ⟨x, hx, rfl⟩ hxT _ ⟨y, hy, rfl⟩ h

variable {ι : Type*} {V : ι → Type*} {W : Type*} {G : ∀ i, SimpleGraph (V i)} {φ : ∀ i, V i ↪ W}
  {root : ∀ i, V i} {p : W}

/-- The embeddings `φ i` cover `W`, and their images have exactly the vertex `p` in common, which is
the image of the vertices `root i`. -/
structure IsGluing (φ : ∀ i, V i ↪ W) (root : ∀ i, V i) (p : W) : Prop where
  map_root : ∀ i, φ i (root i) = p
  eq_of_ne : ∀ i j v w, i ≠ j → φ i v = φ j w → φ i v = p
  cover : ∀ w, ∃ i v, φ i v = w

/-- The union of the images of the graphs `G i`. -/
def glue (G : ∀ i, SimpleGraph (V i)) (φ : ∀ i, V i ↪ W) : SimpleGraph W := ⨆ i, (G i).map (φ i)

theorem glue_adj {x y : W} :
    (glue G φ).Adj x y ↔ ∃ i, ∃ u v, (G i).Adj u v ∧ φ i u = x ∧ φ i v = y := by
  simp [glue]

namespace IsGluing

theorem ne_root (h : IsGluing φ root p) {i : ι} {v : V i} (hv : φ i v ≠ p) (j : ι) (w : V j)
    (hw : φ j w = φ i v) : j = i := by
  by_contra hij
  exact hv (hw ▸ h.eq_of_ne j i w v hij hw)

theorem connected [Nonempty ι] (h : IsGluing φ root p) (hG : ∀ i, (G i).Connected) :
    (glue G φ).Connected := by
  refine connected_iff_connOn.2 ⟨⟨p⟩, ?_⟩
  have : (Set.univ : Set W) = ⋃₀ (Set.range fun i ↦ φ i '' Set.univ) := by
    refine (Set.eq_univ_of_forall fun w ↦ ?_).symm
    obtain ⟨i, v, rfl⟩ := h.cover w
    exact ⟨_, ⟨i, rfl⟩, v, trivial, rfl⟩
  rw [this]
  refine ConnOn.sUnion (x := p) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact (connected_iff_connOn.1 (hG i)).2.image _ fun x y hxy ↦
      .inr (glue_adj.2 ⟨i, x, y, hxy, rfl, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact ⟨root i, trivial, h.map_root i⟩

theorem isBipartiteWith (h : IsGluing φ root p) {A B : ∀ i, Set (V i)}
    (hG : ∀ i, (G i).IsBipartiteWith (A i) (B i)) (hA : ∀ i, root i ∈ A i) :
    (glue G φ).IsBipartiteWith (⋃ i, φ i '' A i) (⋃ i, φ i '' B i) where
  disjoint := by
    rw [Set.disjoint_left]
    intro w hw hw'
    obtain ⟨i, a, ha, rfl⟩ := Set.mem_iUnion.1 hw
    obtain ⟨j, b, hb, hab⟩ := Set.mem_iUnion.1 hw'
    obtain rfl | hij := eq_or_ne j i
    · exact Set.disjoint_left.1 (hG j).disjoint ha ((φ j).injective hab ▸ hb)
    · have := h.eq_of_ne j i b a hij hab
      rw [← h.map_root j] at this
      exact Set.disjoint_left.1 (hG j).disjoint (hA j) ((φ j).injective this ▸ hb)
  mem_of_adj x y hxy := by
    obtain ⟨i, u, v, huv, rfl, rfl⟩ := glue_adj.1 hxy
    exact ((hG i).mem_of_adj huv).imp
      (fun h ↦ ⟨Set.mem_iUnion.2 ⟨i, u, h.1, rfl⟩, Set.mem_iUnion.2 ⟨i, v, h.2, rfl⟩⟩)
      fun h ↦ ⟨Set.mem_iUnion.2 ⟨i, u, h.1, rfl⟩, Set.mem_iUnion.2 ⟨i, v, h.2, rfl⟩⟩

/-- Different edges of the graphs `G i` are different in the glued graph. -/
theorem edge_inj (h : IsGluing φ root p) {i j : ι} {x y : V i} {x' y' : V j} (hxy : (G i).Adj x y)
    (he : s(φ i x, φ i y) = s(φ j x', φ j y')) : i = j := by
  by_contra hij
  have key : ∀ (a b : V j), φ i x = φ j a → φ i y = φ j b → False := fun a b hx hy ↦ by
    have := (h.eq_of_ne i j x a hij hx).trans (h.eq_of_ne i j y b hij hy).symm
    exact hxy.ne ((φ i).injective this)
  obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ := Sym2.eq_iff.1 he
  exacts [key _ _ hx hy, key _ _ hx hy]

theorem ncard_edgeSet [Fintype ι] [∀ i, Finite (V i)] (h : IsGluing φ root p) :
    (glue G φ).edgeSet.ncard = ∑ i, (G i).edgeSet.ncard := by
  have key : ∀ e : Σ i, (G i).edgeSet, Sym2.map (φ e.1) e.2 ∈ (glue G φ).edgeSet := by
    rintro ⟨i, e, he⟩
    induction e with
    | _ x y => exact glue_adj.2 ⟨i, x, y, he, rfl, rfl⟩
  have hbij : Function.Bijective fun e : Σ i, (G i).edgeSet ↦
      (⟨Sym2.map (φ e.1) e.2, key e⟩ : (glue G φ).edgeSet) := by
    constructor
    · rintro ⟨i, e, he⟩ ⟨j, e', he'⟩ hee'
      have hee := congrArg Subtype.val hee'
      dsimp only at hee
      obtain rfl : i = j := by
        induction e with
        | _ x y => induction e' with
          | _ x' y' => exact h.edge_inj (G := G) he hee
      obtain rfl := Sym2.map.injective (φ i).injective hee
      rfl
    · rintro ⟨e, he⟩
      induction e with
      | _ x y =>
        obtain ⟨i, u, v, huv, rfl, rfl⟩ := glue_adj.1 he
        exact ⟨⟨i, s(u, v), huv⟩, rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective _ hbij, Nat.card_sigma]
  simp

theorem commonNeighborsLE [∀ i, Finite (V i)] (h : IsGluing φ root p) {c : ℝ} (hc : 1 ≤ c)
    (hG : ∀ i, CommonNeighborsLE c (G i)) : CommonNeighborsLE c (glue G φ) := by
  intro a b hab
  by_cases hsame : ∃ i u v, φ i u = a ∧ φ i v = b
  · obtain ⟨i, u, v, rfl, rfl⟩ := hsame
    have key : ∀ u v : V i, φ i u ≠ φ i v → ∀ w, (glue G φ).Adj (φ i u) w →
        (glue G φ).Adj (φ i v) w → ∃ w', φ i w' = w ∧ (G i).Adj u w' := by
      intro u v huv w hu hv
      obtain ⟨j, u', w', hj, hu', rfl⟩ := glue_adj.1 hu
      obtain ⟨k, v', w'', hk, hv', hw⟩ := glue_adj.1 hv
      obtain rfl | hji := eq_or_ne j i
      · exact ⟨w', rfl, (φ j).injective hu' ▸ hj⟩
      · have hup := (hu' ▸ h.eq_of_ne j i u' u hji hu' : φ i u = p)
        obtain rfl := h.ne_root (fun hvp ↦ huv (hup.trans hvp.symm)) k v' hv'
        have := h.eq_of_ne j k w' w'' hji hw.symm
        exact (hj.ne ((φ j).injective ((hu'.trans hup).trans this.symm))).elim
    have hsub : (glue G φ).commonNeighbors (φ i u) (φ i v) ⊆
        φ i '' (G i).commonNeighbors u v := by
      rintro w ⟨hu, hv⟩
      obtain ⟨w₁, rfl, h₁⟩ := key u v hab w hu hv
      obtain ⟨w₂, hw, h₂⟩ := key v u hab.symm _ hv hu
      exact ⟨w₁, ⟨h₁, (φ i).injective hw ▸ h₂⟩, rfl⟩
    refine le_trans (Nat.cast_le.2 ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _)))) (hG i u v fun huv ↦ hab (huv ▸ rfl))
  · have hsub : (glue G φ).commonNeighbors a b ⊆ {p} := by
      rintro w ⟨hu, hv⟩
      obtain ⟨j, u', w', hj, rfl, rfl⟩ := glue_adj.1 hu
      obtain ⟨k, v', w'', hk, rfl, hw⟩ := glue_adj.1 hv
      obtain rfl | hjk := eq_or_ne j k
      · exact (hsame ⟨j, u', v', rfl, rfl⟩).elim
      · exact h.eq_of_ne j k w' w'' hjk hw.symm
    refine le_trans ?_ hc
    exact_mod_cast (Set.ncard_le_ncard hsub).trans (Set.ncard_singleton p).le

open Classical in
/-- A complete minor of the glued graph gives a complete minor of one of the graphs. -/
theorem exists_isMinor (h : IsGluing φ root p) {t : ℕ} (ht : 2 ≤ t)
    (hG : IsMinor (⊤ : SimpleGraph (Fin t)) (glue G φ)) :
    ∃ i, IsMinor (⊤ : SimpleGraph (Fin t)) (G i) := by
  obtain ⟨B, hBn, hBc, hBd, hBa⟩ := isMinor_iff.1 hG
  -- an edge with an end in the copy of `G i` other than `p` lies in this copy
  have hedge : ∀ i u y, φ i u ≠ p → (glue G φ).Adj (φ i u) y →
      ∃ v, φ i v = y ∧ (G i).Adj u v := by
    intro i u y hu hy
    obtain ⟨j, u', v, huv, hu', rfl⟩ := glue_adj.1 hy
    obtain rfl := h.ne_root hu j u' hu'
    exact ⟨v, rfl, (φ j).injective hu' ▸ huv⟩
  have hsub : ∀ i k, p ∉ B k → (∃ x ∈ B k, x ∈ Set.range (φ i)) → B k ⊆ Set.range (φ i) := by
    refine fun i k hk hx ↦ hBc k _ hx ?_
    rintro _ hx ⟨u, rfl⟩ y - hxy
    obtain ⟨v, hv, -⟩ := hedge i u y (fun hu ↦ hk (hu ▸ hx)) hxy
    exact ⟨v, hv⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k, p ∉ B k := by
    by_contra! hall
    exact Set.disjoint_left.1 (hBd (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp))
      (hall _) (hall _)
  obtain ⟨x₀, hx₀⟩ := hBn k₀
  obtain ⟨i, v₀, rfl⟩ := h.cover x₀
  have hall : ∀ k, p ∉ B k → B k ⊆ Set.range (φ i) := by
    intro k hk
    obtain rfl | hne := eq_or_ne k₀ k
    · exact hsub i k₀ hk ⟨_, hx₀, v₀, rfl⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hBa k₀ k hne
      obtain ⟨u, rfl⟩ := hsub i k₀ hk₀ ⟨_, hx₀, v₀, rfl⟩ hx
      obtain ⟨v, rfl, -⟩ := hedge i u y (fun hu ↦ hk₀ (hu ▸ hx)) hxy
      exact hsub i k hk ⟨_, hy, v, rfl⟩
  -- the retraction to the copy of `G i`
  let r : W → V i := Function.extend (φ i) id fun _ ↦ root i
  have hr : ∀ v, r (φ i v) = v := fun v ↦ (φ i).injective.extend_apply _ _ _
  have hr' : ∀ w, w ∉ Set.range (φ i) → r w = root i := fun w hw ↦
    Function.extend_apply' _ _ _ hw
  have hrp : r p = root i := h.map_root i ▸ hr (root i)
  have hrj : ∀ j v, j ≠ i → r (φ j v) = root i := by
    intro j v hji
    by_cases hv : φ j v ∈ Set.range (φ i)
    · obtain ⟨w, hw⟩ := hv
      rw [h.eq_of_ne j i v w hji hw.symm, hrp]
    · exact hr' _ hv
  refine ⟨i, isMinor_iff.2 ⟨fun k ↦ r '' B k, fun k ↦ (hBn k).image r, fun k ↦
    (hBc k).image r fun x y hxy ↦ ?_, fun k l hkl ↦ ?_, fun k l hkl ↦ ?_⟩⟩
  · obtain ⟨j, u, v, huv, rfl, rfl⟩ := glue_adj.1 hxy
    obtain rfl | hji := eq_or_ne j i
    · exact .inr (by rwa [hr, hr])
    · exact .inl (by rw [hrj j u hji, hrj j v hji])
  · have key : ∀ k l, k ≠ l → p ∉ B k → Disjoint (r '' B k) (r '' B l) := by
      intro k l hkl hk
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      obtain ⟨u, rfl⟩ := hall k hk hx
      rw [hr] at hyx
      by_cases hyi : y ∈ Set.range (φ i)
      · obtain ⟨v, rfl⟩ := hyi
        rw [hr] at hyx
        exact Set.disjoint_left.1 (hBd hkl) hx (hyx ▸ hy)
      · rw [hr' y hyi] at hyx
        exact hk (h.map_root i ▸ hyx ▸ hx)
    by_cases hk : p ∈ B k
    · exact (key l k hkl.symm fun hl ↦ Set.disjoint_left.1 (hBd hkl) hk hl).symm
    · exact key k l hkl hk
  · have key : ∀ k l, k ≠ l → p ∉ B k → ∃ x ∈ r '' B k, ∃ y ∈ r '' B l, (G i).Adj x y := by
      intro k l hkl hk
      obtain ⟨x, hx, y, hy, hxy⟩ := hBa k l hkl
      obtain ⟨u, rfl⟩ := hall k hk hx
      obtain ⟨v, rfl, huv⟩ := hedge i u y (fun hu ↦ hk (hu ▸ hx)) hxy
      exact ⟨u, ⟨_, hx, hr u⟩, v, ⟨_, hy, hr v⟩, huv⟩
    by_cases hk : p ∈ B k
    · obtain ⟨x, hx, y, hy, hxy⟩ := key l k (SimpleGraph.Adj.ne hkl).symm fun hl ↦
        Set.disjoint_left.1 (hBd (SimpleGraph.Adj.ne hkl)) hk hl
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · exact key k l (SimpleGraph.Adj.ne hkl) hk

end IsGluing

open Classical in
/-- The gluing of any family of types with base points. -/
theorem exists_isGluing [Nonempty ι] (root : ∀ i, V i) :
    ∃ φ : ∀ i, V i ↪ Option (Σ i, {v : V i // v ≠ root i}), IsGluing φ root none := by
  refine ⟨fun i ↦ ⟨fun v ↦ if hv : v = root i then none else some ⟨i, v, hv⟩, fun v w hvw ↦ ?_⟩,
    fun i ↦ by simp, fun i j v w hij hvw ↦ ?_, fun w ↦ ?_⟩
  · dsimp only at hvw
    split_ifs at hvw with hv hw hw
    · exact hv.trans hw.symm
    · simpa using hvw
  · by_cases hv : v = root i
    · simp [hv]
    · by_cases hw : w = root j
      · simp [hv, hw] at hvw
      · simp [hv, hw, hij] at hvw
  · obtain _ | ⟨i, v, hv⟩ := w
    · exact ⟨Classical.arbitrary ι, root _, by simp⟩
    · exact ⟨i, v, by simp [hv]⟩

end LittleGrasshopper.Gracious
