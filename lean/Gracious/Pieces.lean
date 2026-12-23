/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Glue
import Gracious.Placement
import Gracious.Separator

/-!
# Random positions for all pieces

The pieces of a graph `G` are the components of `G` without the set `H` of hubs. We apply
`exists_placement` to every piece. A piece with `a + b` vertices, `e` inner edges and `s + s'` edges
to the hubs satisfies `a + b ≤ e + 1` since it is connected, and `1 ≤ s + s'` since `G` is
connected. The bounds for the single pieces add up to bounds in terms of the number of edges of `G`.
-/

open Finset

namespace LittleGrasshopper.Gracious

open Classical in
/-- A sum over the values of a function `p`. -/
theorem sum_comp_eq {α β : Type*} [Fintype β] (s : Finset α) (p : α → β) (h : β → ℝ) :
    ∑ e ∈ s, h (p e) = ∑ P, (#{e ∈ s | p e = P} : ℝ) * h P := by
  rw [← sum_fiberwise s p]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun e he ↦ by rw [(mem_filter.1 he).2]

/-- **The pieces.** There is a representative `pc v` for the component of `v` in the graph without
the vertices in `H`. -/
theorem exists_pieces {V : Type*} (G : SimpleGraph V) (H : Set V) : ∃ pc : V → V,
    (∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y) ∧ ∀ P, ConnOn G {v | v ∉ H ∧ pc v = P} := by
  let G₀ : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ x ∉ H ∧ y ∉ H
      symm := ⟨fun x y h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h ↦ h.1.ne rfl⟩ }
  have hpc : ∀ x y, G₀.Adj x y →
      (G₀.connectedComponentMk x).out = (G₀.connectedComponentMk y).out := fun x y h ↦ by
    rw [SimpleGraph.ConnectedComponent.sound h.reachable]
  refine ⟨fun v ↦ (G₀.connectedComponentMk v).out, fun x y hxy hx hy ↦ hpc x y ⟨hxy, hx, hy⟩,
    fun P T ⟨x, hx, hxT⟩ hT y hy ↦ ?_⟩
  have hxy : G₀.Reachable x y := by
    have := congrArg (Quot.mk G₀.Reachable) (hx.2.trans hy.2.symm)
    exact SimpleGraph.ConnectedComponent.exact
      ((Quot.out_eq _).symm.trans (this.trans (Quot.out_eq _)))
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
  have key : ∀ z, Relation.ReflTransGen G₀.Adj x z →
      z ∈ {v | v ∉ H ∧ (G₀.connectedComponentMk v).out = P} ∧ z ∈ T := by
    intro z hz
    induction hz with
    | refl => exact ⟨hx, hxT⟩
    | tail _ h ih =>
      have := (⟨h.2.2, (hpc _ _ h).symm.trans ih.1.2⟩ : _ ∉ H ∧ _ = P)
      exact ⟨this, hT _ ih.1 ih.2 _ this h.1⟩
  exact (key y hxy).2

section Count

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V}

open Classical in
/-- Every edge has only one end in `A`. -/
theorem card_pairs_le (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) :
    #{e : V × V | e.1 ∈ A ∧ G.Adj e.1 e.2} ≤ G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun e ↦ s(e.1, e.2)) (fun e he ↦ ?_) ?_ (Set.toFinite _)
  · exact (mem_filter.1 he).2.2
  · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
    have h1 := (mem_filter.1 hxy).2
    have h2 := (mem_filter.1 hxy').2
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
    · rfl
    · exact absurd h2.1 ((hG _ _ h1.2).1 h1.1)

open Classical in
/-- A connected set `S` spans at least `#S - 1` edges. -/
theorem ConnOn.card_le {S : Finset V} (hS : ConnOn G (S : Set V)) (hne : S.Nonempty)
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) :
    #S ≤ #{e : V × V | e.1 ∈ A ∧ G.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S} + 1 := by
  have hc : (G.induce (S : Set V)).Connected := connected_induce_iff.2 ⟨hne, hS⟩
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
  refine h1.trans (Nat.add_le_add_right ?_ 1)
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  refine le_trans (Set.ncard_le_ncard (t := (fun e : V × V ↦ s(e.1, e.2)) ''
    ({e : V × V | e.1 ∈ A ∧ G.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S} : Finset (V × V))) ?_
    (Set.toFinite _)) ((Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_coe_finset _).le)
  rintro _ ⟨e, he, rfl⟩
  induction e with
  | _ x y =>
    have hxy : G.Adj x y := he
    by_cases hx : (x : V) ∈ A
    · exact ⟨(x, y), by simp [hx, hxy], rfl⟩
    · have hy : (y : V) ∈ A := by_contra fun hy ↦ hx ((hG x y hxy).2 hy)
      exact ⟨(y, x), by simp [hy, hxy.symm], Sym2.eq_swap⟩

end Count

open Classical in
/-- The pieces of a graph without the hubs `H`, with random positions for every piece. Here `pc v`
is the piece of the vertex `v`, and `m` is the number of edges. -/
theorem exists_placements {ε : ℝ} (hε : 0 < ε) : ∃ lam₀ > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam₀ →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (A : Set V) (H : Finset V)
      (K : ℕ), G.Connected → (∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) → H.Nonempty →
      (∀ S : Finset V, Disjoint S H → (G.induce (S : Set V)).Connected → #S ≤ K) →
      ∃ (pc : V → V) (π : V → Fin 3 × Fin N → ℝ) (X Y : V → Fin 3 × Fin N → ℤ)
        (gX gY gD : V → ℤ → ℝ),
        (∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y) ∧
        (∀ P, #{v | v ∉ H ∧ pc v = P} ≤ K) ∧
        (∀ P ω, 0 ≤ π P ω) ∧ (∀ P, ∑ ω, π P ω = 1) ∧
        (∀ P ω, π P ω ≠ 0 → 10 * lam * N ≤ X P ω ∧ X P ω + 10 * lam * N ≤ Y P ω ∧
          Y P ω ≤ (1 - 10 * lam) * N) ∧
        (∀ P z, 0 ≤ gX P z) ∧ (∀ P z, 0 ≤ gY P z) ∧ (∀ P z, 0 ≤ gD P z) ∧
        (∀ P (z z' : ℤ), |(z - z' : ℝ)| ≤ 5 * lam * N →
          N * ∑ ω with X P ω ≤ z ∧ z < X P ω + ⌊lam * N⌋₊, π P ω ≤ ⌊lam * N⌋₊ * gX P z') ∧
        (∀ P (z z' : ℤ), |(z - z' : ℝ)| ≤ 5 * lam * N →
          N * ∑ ω with Y P ω ≤ z ∧ z < Y P ω + ⌊lam * N⌋₊, π P ω ≤ ⌊lam * N⌋₊ * gY P z') ∧
        (∀ P (z z' : ℤ), |(z - z' : ℝ)| ≤ 5 * lam * N →
          N * ∑ ω with z - ⌊lam * N⌋₊ < Y P ω - X P ω ∧ Y P ω - X P ω ≤ z, π P ω ≤
            ⌊lam * N⌋₊ * gD P z') ∧
        (∀ z : ℤ, ∑ w with w ∉ H, (if w ∈ A then gX (pc w) z else gY (pc w) z) ≤
          (1 + ε) * G.edgeSet.ncard) ∧
        ∀ z : ℤ, ∑ e : V × V with e.1 ∈ A ∧ G.Adj e.1 e.2 ∧ ¬ (e.1 ∈ H ∧ e.2 ∈ H),
          (if e.1 ∈ H then gY (pc e.2) z else if e.2 ∈ H then gX (pc e.1) (N - z)
            else gD (pc e.1) z) ≤ (1 + ε) * G.edgeSet.ncard := by
  obtain ⟨lam₀, hlam₀, hpl⟩ := exists_placement hε
  refine ⟨lam₀, hlam₀, fun lam hlam hlam' ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hpl lam hlam hlam'
  refine ⟨N₀, fun N hN V _ G A H K hc hG hH hK ↦ ?_⟩
  obtain ⟨pc, hpc, hconn⟩ := exists_pieces G (H : Set V)
  simp only [mem_coe] at hpc hconn
  -- the inner edges, and the edges from the pieces to the hubs on the two sides
  let E : Finset (V × V) := {e | e.1 ∈ A ∧ G.Adj e.1 e.2 ∧ e.1 ∉ H ∧ e.2 ∉ H}
  let S : Finset (V × V) := {e | e.1 ∈ A ∧ G.Adj e.1 e.2 ∧ e.1 ∈ H ∧ e.2 ∉ H}
  let S' : Finset (V × V) := {e | e.1 ∈ A ∧ G.Adj e.1 e.2 ∧ e.1 ∉ H ∧ e.2 ∈ H}
  let VA : Finset V := {w | w ∉ H ∧ w ∈ A}
  let VB : Finset V := {w | w ∉ H ∧ w ∉ A}
  have hle : #E + #S + #S' ≤ G.edgeSet.ncard := by
    refine le_trans ?_ (card_pairs_le hG)
    simp only [E, S, S', card_filter, ← sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    by_cases h1 : e.1 ∈ H <;> by_cases h2 : e.2 ∈ H <;> simp [h1, h2]
  have hfib : ∀ P, #{v | v ∉ H ∧ pc v = P} = #{w ∈ VA | pc w = P} + #{w ∈ VB | pc w = P} := by
    intro P
    simp only [VA, VB, filter_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases h1 : v ∈ H <;> by_cases h2 : v ∈ A <;> simp [h1, h2]
  have hcoe : ∀ P, (({v | v ∉ H ∧ pc v = P} : Finset V) : Set V) = {v | v ∉ H ∧ pc v = P} :=
    fun P ↦ by simp
  have hcard : ∀ P, #{v | v ∉ H ∧ pc v = P} ≤ K := by
    intro P
    obtain h | h := ({v | v ∉ H ∧ pc v = P} : Finset V).eq_empty_or_nonempty
    · simp [h]
    · exact hK _ (disjoint_left.2 fun v hv ↦ (mem_filter.1 hv).2.1)
        (connected_induce_iff.2 ⟨h, hcoe P ▸ hconn P⟩)
  -- the numbers for a piece
  have hnum : ∀ P, ({v | v ∉ H ∧ pc v = P} : Finset V).Nonempty →
      #{w ∈ VA | pc w = P} + #{w ∈ VB | pc w = P} ≤ #{e ∈ E | pc e.1 = P} + 1 ∧
        1 ≤ #{e ∈ S | pc e.2 = P} + #{e ∈ S' | pc e.1 = P} := by
    intro P hne
    constructor
    · rw [← hfib]
      refine (ConnOn.card_le (hcoe P ▸ hconn P) hne hG).trans (Nat.add_le_add_right ?_ 1)
      refine card_le_card fun e he ↦ ?_
      simp only [E, mem_filter, mem_univ, true_and] at he ⊢
      exact ⟨⟨he.1, he.2.1, he.2.2.1.1, he.2.2.2.1⟩, he.2.2.1.2⟩
    · by_contra! h0
      obtain ⟨h1, h2⟩ : #{e ∈ S | pc e.2 = P} = 0 ∧ #{e ∈ S' | pc e.1 = P} = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at h1 h2
      obtain ⟨v, hv⟩ := hne
      obtain ⟨h, hh⟩ := hH
      have := (connected_iff_connOn.1 hc).2 {v | v ∉ H ∧ pc v = P} ⟨v, trivial, by simpa using hv⟩
        fun x _ hx y _ hxy ↦ by
          by_cases hy : y ∈ H
          · by_cases hxA : x ∈ A
            · exact (h2 (x := (x, y)) (by simp [S', hxA, hxy, hx.1, hy]) hx.2).elim
            · have hyA : y ∈ A := by_contra fun hyA ↦ hxA ((hG x y hxy).2 hyA)
              exact (h1 (x := (y, x)) (by simp [S, hyA, hxy.symm, hx.1, hy]) hx.2).elim
          · exact ⟨hy, (hpc x y hxy hx.1 hy).symm.trans hx.2⟩
      exact (this (Set.mem_univ h)).1 hh
  -- a placement for every piece
  have key : ∀ P, ∃ (π : Fin 3 × Fin N → ℝ) (X Y : Fin 3 × Fin N → ℤ) (gX gY gD : ℤ → ℝ),
      (∀ ω, 0 ≤ π ω) ∧ ∑ ω, π ω = 1 ∧
      (∀ ω, π ω ≠ 0 → 10 * lam * N ≤ X ω ∧ X ω + 10 * lam * N ≤ Y ω ∧
        Y ω ≤ (1 - 10 * lam) * N) ∧
      (∀ z, 0 ≤ gX z) ∧ (∀ z, 0 ≤ gY z) ∧ (∀ z, 0 ≤ gD z) ∧
      (∀ z, #{w ∈ VA | pc w = P} * gX z + #{w ∈ VB | pc w = P} * gY z ≤
        (1 + ε) * (#{e ∈ E | pc e.1 = P} + #{e ∈ S | pc e.2 = P} + #{e ∈ S' | pc e.1 = P})) ∧
      (∀ z, #{e ∈ E | pc e.1 = P} * gD z + #{e ∈ S | pc e.2 = P} * gY z +
          #{e ∈ S' | pc e.1 = P} * gX (N - z) ≤
        (1 + ε) * (#{e ∈ E | pc e.1 = P} + #{e ∈ S | pc e.2 = P} + #{e ∈ S' | pc e.1 = P})) ∧
      (∀ z z' : ℤ, |(z - z' : ℝ)| ≤ 5 * lam * N →
        N * ∑ ω with X ω ≤ z ∧ z < X ω + ⌊lam * N⌋₊, π ω ≤ ⌊lam * N⌋₊ * gX z') ∧
      (∀ z z' : ℤ, |(z - z' : ℝ)| ≤ 5 * lam * N →
        N * ∑ ω with Y ω ≤ z ∧ z < Y ω + ⌊lam * N⌋₊, π ω ≤ ⌊lam * N⌋₊ * gY z') ∧
      (∀ z z' : ℤ, |(z - z' : ℝ)| ≤ 5 * lam * N →
        N * ∑ ω with z - ⌊lam * N⌋₊ < Y ω - X ω ∧ Y ω - X ω ≤ z, π ω ≤
          ⌊lam * N⌋₊ * gD z') := by
    intro P
    obtain h | h := ({v | v ∉ H ∧ pc v = P} : Finset V).eq_empty_or_nonempty
    · -- there is no such piece
      rw [filter_eq_empty_iff] at h
      have h0 : ∀ v, v ∉ H → pc v ≠ P := fun v hv hP ↦ h (mem_univ v) ⟨hv, hP⟩
      have hVA : #{w ∈ VA | pc w = P} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun w hw ↦ h0 w (mem_filter.1 hw).2.1
      have hVB : #{w ∈ VB | pc w = P} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun w hw ↦ h0 w (mem_filter.1 hw).2.1
      have hE : #{e ∈ E | pc e.1 = P} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun e he ↦ h0 _ (mem_filter.1 he).2.2.2.1
      have hS : #{e ∈ S | pc e.2 = P} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun e he ↦ h0 _ (mem_filter.1 he).2.2.2.2
      have hS' : #{e ∈ S' | pc e.1 = P} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun e he ↦ h0 _ (mem_filter.1 he).2.2.2.1
      obtain ⟨π, X, Y, gX, gY, gD, h1, h2, h3, h4, h5, h6, -, -, h7⟩ :=
        hN₀ N hN 0 0 1 0 0 (by simp) (by simp) (by simp)
      exact ⟨π, X, Y, gX, gY, gD, h1, h2, h3, h4, h5, h6, by simp [hVA, hVB, hE, hS, hS'],
        by simp [hE, hS, hS'], h7⟩
    · obtain ⟨h1, h2⟩ := hnum P h
      refine hN₀ N hN _ _ _ _ _ (by omega) (by omega) (or_iff_not_imp_left.2 fun h3 ↦ ?_)
      by_contra! h4
      refine h3 ?_
      have h5 : #{e ∈ S | pc e.2 = P} + #{e ∈ S' | pc e.1 = P} ≤ #{e ∈ E | pc e.1 = P} := by omega
      exact Nat.mul_le_mul (by omega) (by omega)
  choose π X Y gX gY gD h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 using key
  have hsum : ∑ P, (1 + ε) * (#{e ∈ E | pc e.1 = P} + #{e ∈ S | pc e.2 = P} +
      #{e ∈ S' | pc e.1 = P} : ℝ) ≤ (1 + ε) * G.edgeSet.ncard := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hE := card_eq_sum_card_fiberwise (f := fun e ↦ pc e.1) (s := E) (t := univ) (by simp)
    have hS := card_eq_sum_card_fiberwise (f := fun e ↦ pc e.2) (s := S) (t := univ) (by simp)
    have hS' := card_eq_sum_card_fiberwise (f := fun e ↦ pc e.1) (s := S') (t := univ) (by simp)
    rw [hE, hS, hS', ← sum_add_distrib, ← sum_add_distrib] at hle
    exact_mod_cast hle
  refine ⟨pc, π, X, Y, gX, gY, gD, hpc, hcard, h1, h2, h3, h4, h5, h6, h9, h10, h11, fun z ↦ ?_,
    fun z ↦ ?_⟩
  · refine le_trans (le_of_eq ?_) ((sum_le_sum fun P _ ↦ h7 P z).trans hsum)
    rw [sum_add_distrib, ← sum_comp_eq VA pc fun P ↦ gX P z, ← sum_comp_eq VB pc fun P ↦ gY P z]
    simp only [VA, VB, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases h1 : v ∈ H <;> by_cases h2 : v ∈ A <;> simp [h1, h2]
  · refine le_trans (le_of_eq ?_) ((sum_le_sum fun P _ ↦ h8 P z).trans hsum)
    rw [sum_add_distrib, sum_add_distrib, ← sum_comp_eq E (fun e ↦ pc e.1) fun P ↦ gD P z,
      ← sum_comp_eq S (fun e ↦ pc e.2) fun P ↦ gY P z,
      ← sum_comp_eq S' (fun e ↦ pc e.1) fun P ↦ gX P (N - z)]
    simp only [E, S, S', sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : e.1 ∈ H <;> by_cases h2 : e.2 ∈ H <;> simp [h1, h2]

end LittleGrasshopper.Gracious
