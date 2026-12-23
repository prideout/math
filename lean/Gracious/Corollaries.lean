/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Glue
import Gracious.Packing

/-!
# Corollaries of Theorem 1

Corollaries 2, 3 and 4 of Note 0014, with Theorem 1 as a hypothesis.

* `graciousTrees`, `graciousOuterplanar`, `graciousPlanarGirth`, `graciousPlanarDegree`: these
  graphs have an excluded complete minor, and few common neighbors.
* `cyclicPackings`: Theorem 1 is applied to the graph that is glued from the given graphs. Its
  labeling gives the base copies of a cyclic packing.
* `oddGracefulAndBigraceful`: simple changes of a gracious labeling.
-/

namespace LittleGrasshopper.Gracious

/-- Planar graphs, by Wagner's theorem: neither `K₅` nor `K₃,₃` is a minor. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧ ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- Outerplanar graphs, by their excluded minors `K₄` and `K₂,₃`. -/
def IsOuterplanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (⊤ : SimpleGraph (Fin 4)) G ∧ ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G

/-- **Corollary 2** for trees, without any restriction on the degrees. -/
def GraciousTrees : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ (V : Type) [Finite V] (T : SimpleGraph V) (A B : Set V),
    T.IsTree → T.IsBipartiteWith A B → m₀ ≤ T.edgeSet.ncard → HasLabelings ε T A B

/-- **Corollary 2** for outerplanar graphs. -/
def GraciousOuterplanar : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V) (A B : Set V),
    G.Connected → G.IsBipartiteWith A B → IsOuterplanar G → m₀ ≤ G.edgeSet.ncard →
    HasLabelings ε G A B

/-- **Corollary 2** for planar graphs of girth at least six. -/
def GraciousPlanarGirth : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V) (A B : Set V),
    G.Connected → G.IsBipartiteWith A B → IsPlanar G → 6 ≤ G.egirth → m₀ ≤ G.edgeSet.ncard →
    HasLabelings ε G A B

/-- **Corollary 2** for planar graphs with bounds on the degrees. -/
def GraciousPlanarDegree : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (A B : Set V),
      G.Connected → G.IsBipartiteWith A B → IsPlanar G →
      (∀ v, ((G.neighborSet v).ncard : ℝ) ≤ η * G.edgeSet.ncard) → m₀ ≤ G.edgeSet.ncard →
      HasLabelings ε G A B

/-- **Corollary 3**: simultaneous cyclic packings. The copies of `G i` in the complete graph on
`ZMod (2 * x * N + 1)` are the translates of `x` base copies `f i j`, and similarly in the complete
bipartite graph on `ZMod (x * N) ⊕ ZMod (x * N)`. Graphs are disjoint if they have no common
edge. -/
def CyclicPackings : Prop :=
  ∀ (t : ℕ) (ε : ℝ), 3 ≤ t → 0 < ε → ∃ η > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (r : ℕ) (V : Fin r → Type) [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i)),
      (∀ i, (G i).Connected) → (∀ i, (G i).IsBipartite) → (∀ i, (G i).edgeSet.Nonempty) →
      (∀ i, ¬ IsMinor (⊤ : SimpleGraph (Fin t)) (G i)) → m₀ ≤ ∑ i, (G i).edgeSet.ncard →
      (∀ i, CommonNeighborsLE (η * ∑ i, (G i).edgeSet.ncard) (G i)) →
      ∀ N x : ℕ, (1 + ε) * ∑ i, (G i).edgeSet.ncard ≤ N → 1 ≤ x →
      (∃ f : (i : Fin r) → Fin x → V i ↪ ZMod (2 * x * N + 1),
        Pairwise fun c c' : (_ : Fin r) × Fin x × ZMod (2 * x * N + 1) ↦
          Disjoint ((G c.1).map ((f c.1 c.2.1).trans (Equiv.addRight c.2.2).toEmbedding))
            ((G c'.1).map ((f c'.1 c'.2.1).trans (Equiv.addRight c'.2.2).toEmbedding))) ∧
      ∃ f : (i : Fin r) → Fin x → V i ↪ ZMod (x * N) ⊕ ZMod (x * N),
        (∀ i j, (G i).map (f i j) ≤ completeBipartiteGraph (ZMod (x * N)) (ZMod (x * N))) ∧
        Pairwise fun c c' : (_ : Fin r) × Fin x × ZMod (x * N) ↦
          Disjoint
            ((G c.1).map ((f c.1 c.2.1).trans
              (Equiv.sumCongr (Equiv.addRight c.2.2) (Equiv.addRight c.2.2)).toEmbedding))
            ((G c'.1).map ((f c'.1 c'.2.1).trans
              (Equiv.sumCongr (Equiv.addRight c'.2.2) (Equiv.addRight c'.2.2)).toEmbedding))

/-- **Corollary 4**: odd-graceful and bigraceful labelings. -/
def OddGracefulAndBigraceful : Prop :=
  ∀ (t : ℕ) (ε : ℝ), 0 < ε → ∃ η > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (A B : Set V),
      G.Connected → G.IsBipartiteWith A B → ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      m₀ ≤ G.edgeSet.ncard → CommonNeighborsLE (η * G.edgeSet.ncard) G →
      (∃ f : V → ℕ, f.Injective ∧ (∀ v, (f v : ℝ) ≤ (2 + ε) * G.edgeSet.ncard) ∧
        (∀ e ∈ G.edgeSet, Odd (length f e)) ∧ Set.InjOn (length f) G.edgeSet) ∧
      (∃ f : V → ℕ, f.Injective ∧ (∀ v, f v ≤ 2 * G.edgeSet.ncard - 1) ∧
        (∀ e ∈ G.edgeSet, Odd (length f e)) ∧
        (1 - ε) * G.edgeSet.ncard ≤ (length f '' G.edgeSet).ncard) ∧
      (∃ g : V → ℕ, Set.InjOn g A ∧ Set.InjOn g B ∧
        (∀ v, 1 ≤ g v ∧ (g v : ℝ) ≤ (1 + ε) * G.edgeSet.ncard) ∧
        (∀ x ∈ A, ∀ y, G.Adj x y → g x ≤ g y) ∧ Set.InjOn (length g) G.edgeSet) ∧
      ∃ g : V → ℕ, Set.InjOn g A ∧ Set.InjOn g B ∧
        (∀ v, 1 ≤ g v ∧ g v ≤ G.edgeSet.ncard) ∧ (∀ x ∈ A, ∀ y, G.Adj x y → g x ≤ g y) ∧
        (1 - ε) * G.edgeSet.ncard ≤ (length g '' G.edgeSet).ncard

/-! ### Corollary 2 -/

section Minors

variable {V : Type*} {G H : SimpleGraph V} {S : Set V}

theorem ConnOn.of_adj (hS : ConnOn G S) (h : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) :
    ConnOn H S :=
  fun T hT hc ↦ hS T hT fun x hx hxT y hy hxy ↦ hc x hx hxT y hy (h x hx y hy hxy)

theorem ConnOn.reachable (hS : ConnOn G S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    G.Reachable x y :=
  hS {z | G.Reachable x z} ⟨x, hx, .rfl⟩ (fun _ _ hz _ _ hzw ↦ hz.trans hzw.reachable) hy

/-- A forest has no triangle as a minor: the edge between two branch sets would not be a bridge. -/
theorem not_isMinor_of_isAcyclic (hG : G.IsAcyclic) : ¬ IsMinor (⊤ : SimpleGraph (Fin 3)) G := by
  intro hm
  obtain ⟨B, -, hBc, hBd, hBa⟩ := isMinor_iff.1 hm
  obtain ⟨x, hx, y, hy, hxy⟩ := hBa 0 1 (by simp)
  obtain ⟨a, ha, b, hb, hab⟩ := hBa 0 2 (by simp)
  obtain ⟨c, hc, d, hd, hcd⟩ := hBa 2 1 (by simp)
  have h01 : ∀ z ∈ B 0, z ∉ B 1 := fun z hz ↦
    Set.disjoint_left.1 (hBd (show (0 : Fin 3) ≠ 1 by decide)) hz
  have h02 : ∀ z ∈ B 0, z ∉ B 2 := fun z hz ↦
    Set.disjoint_left.1 (hBd (show (0 : Fin 3) ≠ 2 by decide)) hz
  have h12 : ∀ z ∈ B 1, z ∉ B 2 := fun z hz ↦
    Set.disjoint_left.1 (hBd (show (1 : Fin 3) ≠ 2 by decide)) hz
  have hadj : ∀ u v, G.Adj u v → ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) →
      (G.deleteEdges {s(x, y)}).Adj u v := by
    intro u v huv h1 h2
    simp [SimpleGraph.deleteEdges_adj, huv, h1, h2]
  have hB0 : ConnOn (G.deleteEdges {s(x, y)}) (B 0) := (hBc 0).of_adj fun u hu v hv huv ↦
    hadj u v huv (fun h ↦ h01 v hv (h.2 ▸ hy)) fun h ↦ h01 u hu (h.1 ▸ hy)
  have hB1 : ConnOn (G.deleteEdges {s(x, y)}) (B 1) := (hBc 1).of_adj fun u hu v hv huv ↦
    hadj u v huv (fun h ↦ h01 u (h.1 ▸ hx) hu) fun h ↦ h01 v (h.2 ▸ hx) hv
  have hB2 : ConnOn (G.deleteEdges {s(x, y)}) (B 2) := (hBc 2).of_adj fun u hu v hv huv ↦
    hadj u v huv (fun h ↦ h02 u (h.1 ▸ hx) hu) fun h ↦ h02 v (h.2 ▸ hx) hv
  have h1 := hB0.union hB2 ha hb (hadj a b hab (fun h ↦ h12 b (h.2 ▸ hy) hb)
    fun h ↦ h02 b (h.2 ▸ hx) hb)
  have h2 := h1.union hB1 (.inr hc) hd (hadj c d hcd (fun h ↦ h02 c (h.1 ▸ hx) hc)
    fun h ↦ h12 c (h.1 ▸ hy) hc)
  exact SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG hxy)
    (h2.reachable (.inl (.inl hx)) (.inr hy))

theorem commonNeighborsLE_one [Finite V]
    (h : ∀ u v a b, u ≠ v → a ≠ b → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → False) :
    CommonNeighborsLE 1 G := by
  intro u v huv
  by_contra! hlt
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (Set.one_lt_ncard).1 (by exact_mod_cast hlt : 1 < (G.commonNeighbors u v).ncard)
  exact h u v a b huv hab ha.1 ha.2 hb.1 hb.2

/-- Two vertices with two common neighbors lie on a cycle of length four. -/
theorem egirth_le_four {u v a b : V} (huv : u ≠ v) (hab : a ≠ b) (hua : G.Adj u a)
    (hva : G.Adj v a) (hub : G.Adj u b) (hvb : G.Adj v b) : G.egirth ≤ 4 := by
  let w : G.Walk u u := .cons hua (.cons hva.symm (.cons hvb (.cons hub.symm .nil)))
  have hw : w.IsCycle := by
    have := hua.ne
    have := hva.ne
    have := hub.ne
    have := hvb.ne
    simp only [w, SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    simp
    grind
  exact hw.egirth_le_length

theorem egirth_eq_top (hG : G.IsAcyclic) : G.egirth = ⊤ := by
  simpa using hG

/-- Three common neighbors of two vertices give a minor `K₂,₃`. -/
theorem commonNeighborsLE_two [Finite V]
    (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) : CommonNeighborsLE 2 G := by
  intro u v huv
  by_contra! hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff).1 (by exact_mod_cast hlt : 2 < (G.commonNeighbors u v).ncard)
  have hne := ha.1.ne
  have hne := ha.2.ne
  have hne := hb.1.ne
  have hne := hb.2.ne
  have hne := hc.1.ne
  have hne := hc.2.ne
  refine hG (.of_injective (Sum.elim ![u, v] ![a, b, c]) ?_ ?_)
  · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · have hadj : ∀ (i : Fin 2) (j : Fin 3), G.Adj (![u, v] i) (![a, b, c] j) := by
      have := ha.1
      have := ha.2
      have := hb.1
      have := hb.2
      have := hc.1
      have := hc.2
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
    rintro (i | i) (j | j) hij
    · simp at hij
    · exact hadj i j
    · exact (hadj j i).symm
    · simp at hij

end Minors

/-- Theorem 1 for graphs with a constant bound on the number of common neighbors. -/
theorem AsymptoticGraciousLabelings.of_commonNeighborsLE (h : AsymptoticGraciousLabelings) (t : ℕ)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V)
      (A B : Set V), G.Connected → G.IsBipartiteWith A B →
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → CommonNeighborsLE c G → m₀ ≤ G.edgeSet.ncard →
      HasLabelings ε G A B := by
  obtain ⟨η, hη, m₀, H⟩ := h t ε hε
  refine ⟨max m₀ ⌈c / η⌉₊, fun V _ G A B hG hAB hm hc hm₀ ↦
    H V G A B hG hAB hm ((le_max_left _ _).trans hm₀) fun u v huv ↦ (hc u v huv).trans ?_⟩
  have := (Nat.le_ceil (c / η)).trans (Nat.cast_le.2 ((le_max_right _ _).trans hm₀))
  rwa [div_le_iff₀' hη] at this

theorem graciousTrees (h : AsymptoticGraciousLabelings) : GraciousTrees := by
  intro ε hε
  obtain ⟨m₀, H⟩ := h.of_commonNeighborsLE 3 1 hε
  refine ⟨m₀, fun V _ T A B hT hAB hm ↦ H V T A B hT.connected hAB
    (not_isMinor_of_isAcyclic hT.isAcyclic)
    (commonNeighborsLE_one fun u v a b huv hab hua hva hub hvb ↦ ?_) hm⟩
  have := egirth_le_four huv hab hua hva hub hvb
  rw [egirth_eq_top hT.isAcyclic] at this
  simp at this

theorem graciousOuterplanar (h : AsymptoticGraciousLabelings) : GraciousOuterplanar := by
  intro ε hε
  obtain ⟨m₀, H⟩ := h.of_commonNeighborsLE 4 2 hε
  exact ⟨m₀, fun V _ G A B hG hAB hO hm ↦
    H V G A B hG hAB hO.1 (commonNeighborsLE_two hO.2) hm⟩

theorem graciousPlanarGirth (h : AsymptoticGraciousLabelings) : GraciousPlanarGirth := by
  intro ε hε
  obtain ⟨m₀, H⟩ := h.of_commonNeighborsLE 5 1 hε
  refine ⟨m₀, fun V _ G A B hG hAB hP hg hm ↦ H V G A B hG hAB hP.1
    (commonNeighborsLE_one fun u v a b huv hab hua hva hub hvb ↦ ?_) hm⟩
  have := hg.trans (egirth_le_four huv hab hua hva hub hvb)
  exact absurd this (by decide)

theorem graciousPlanarDegree (h : AsymptoticGraciousLabelings) : GraciousPlanarDegree := by
  intro ε hε
  obtain ⟨η, hη, m₀, H⟩ := h 5 ε hε
  exact ⟨η, hη, m₀, fun V _ G A B hG hAB hP hd hm ↦ H V G A B hG hAB hP.1 hm fun u v _ ↦
    (Nat.cast_le.2 (Set.ncard_le_ncard Set.inter_subset_left)).trans (hd u)⟩

/-! ### Corollary 3 -/

theorem exists_adj_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (he : G.edgeSet.Nonempty) (v : V) : ∃ w, G.Adj v w := by
  by_contra! hv
  have := (connected_iff_connOn.1 hG).2 {v} ⟨v, trivial, rfl⟩ fun x _ hx y _ hxy ↦
    (hv y (hx ▸ hxy)).elim
  obtain ⟨e, he⟩ := he
  induction e with
  | _ x y => exact G.ne_of_adj he ((this trivial).trans (this trivial).symm)

theorem mem_iff_notMem_of_adj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (v w : V) (hvw : G.Adj v w) : v ∈ A ↔ w ∉ A := by
  have hd := Set.disjoint_left.1 hAB.disjoint
  obtain h | h := hAB.mem_of_adj hvw
  · exact ⟨fun _ hw ↦ hd hw h.2, fun _ ↦ h.1⟩
  · exact ⟨fun hv ↦ (hd hv h.1).elim, fun hw ↦ (hw h.2).elim⟩

theorem cyclicPackings (h : AsymptoticGraciousLabelings) : CyclicPackings := by
  intro t ε ht hε
  obtain ⟨η, hη, m₀, H⟩ := h t ε hε
  refine ⟨η, hη, max m₀ (max 1 ⌈1 / η⌉₊), ?_⟩
  intro r V _ G hc hb he hmin hm hcn N x hN hx
  have hm1 : 1 ≤ ∑ i, (G i).edgeSet.ncard := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmη : (1 : ℝ) ≤ η * ∑ i, (G i).edgeSet.ncard := by
    have := (Nat.le_ceil (1 / η)).trans
      (Nat.cast_le.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))
    rwa [div_le_iff₀' hη] at this
  have : Nonempty (Fin r) := by
    by_contra hr
    rw [not_nonempty_iff] at hr
    simp at hm1
  choose A B hAB using fun i ↦ SimpleGraph.isBipartite_iff_exists_isBipartiteWith.1 (hb i)
  have hroot : ∀ i, ∃ a, a ∈ A i := fun i ↦ by
    obtain ⟨e, he⟩ := he i
    induction e with
    | _ x y =>
      obtain h | h := (hAB i).mem_of_adj he
      exacts [⟨x, h.1⟩, ⟨y, h.2⟩]
  choose root hrA using hroot
  obtain ⟨φ, hφ⟩ := exists_isGluing root
  have hG' := hφ.connected hc
  have hAB' := hφ.isBipartiteWith hAB hrA
  have hE := hφ.ncard_edgeSet (G := G)
  have hside := fun i ↦ mem_iff_notMem_of_adj (hAB i)
  have hadj := fun i ↦ exists_adj_of_connected (hc i) (he i)
  obtain ⟨i₀⟩ := id this
  obtain ⟨w₀, hw₀⟩ := hadj i₀ (root i₀)
  obtain ⟨⟨N', f, hN', hf, -, -, hfi⟩, -⟩ := H _ (glue G φ) _ _ hG' hAB'
    (fun h ↦ by
      obtain ⟨i, hi⟩ := hφ.exists_isMinor (by omega) h
      exact hmin i hi)
    (hE ▸ (le_max_left _ _).trans hm)
    (by
      rw [hE]
      exact hφ.commonNeighborsLE hmη hcn) none
    (Set.mem_iUnion.2 ⟨i₀, root i₀, hrA i₀, hφ.map_root i₀⟩) (φ i₀ w₀)
    (Set.mem_iUnion.2 ⟨i₀, w₀, (hAB i₀).mem_of_mem_adj (hrA i₀) hw₀, rfl⟩)
  have hNN : N' ≤ N := by
    rw [hE] at hN'
    exact_mod_cast hN'.trans hN
  have hP : PackingLabels G A (fun i v ↦ f (φ i v)) N :=
    { inj := fun i ↦ hf.injective.comp (φ i).injective
      le := fun i v ↦ (hf.le _).trans hNN
      side := hside
      exists_adj := hadj
      lt := fun i v hv w hvw ↦ hf.lt _ (Set.mem_iUnion.2 ⟨i, v, hv, rfl⟩) _
        (glue_adj.2 ⟨i, v, w, hvw, rfl, rfl⟩)
      length_inj := fun i j v hv w hvw v' hv' w' hvw' hl ↦ by
        have h1 := hf.lt _ (Set.mem_iUnion.2 ⟨i, v, hv, rfl⟩) _
          (glue_adj.2 ⟨i, v, w, hvw, rfl, rfl⟩)
        have h2 := hf.lt _ (Set.mem_iUnion.2 ⟨j, v', hv', rfl⟩) _
          (glue_adj.2 ⟨j, v', w', hvw', rfl, rfl⟩)
        have h3 : s(φ i v, φ i w) = s(φ j v', φ j w') := by
          refine hfi (glue_adj.2 ⟨i, v, w, hvw, rfl, rfl⟩)
            (glue_adj.2 ⟨j, v', w', hvw', rfl, rfl⟩) ?_
          simp only [length_mk]
          omega
        obtain rfl := hφ.edge_inj hvw h3
        obtain ⟨h4, -⟩ | ⟨h4, -⟩ := Sym2.eq_iff.1 h3
        · rw [(φ i).injective h4]
        · exact ((hside i v' w' hvw').1 hv' ((φ i).injective h4 ▸ hv)).elim }
  exact ⟨hP.exists_cyclic x, hP.exists_bipartite x⟩

/-! ### Corollary 4 -/

section Shift

variable {V : Type*} {G : SimpleGraph V} {A : Set V} {f f' : V → ℕ} {R : ℕ}

/-- If all lengths change by the same injective function, then the number of distinct lengths is the
same. -/
theorem lengths_congr (k : ℕ → ℕ) (hk : ∀ d d', 1 ≤ d → 1 ≤ d' → k d = k d' → d = d')
    (hl : ∀ e ∈ G.edgeSet, 1 ≤ length f e ∧ length f' e = k (length f e)) :
    (Set.InjOn (length f) G.edgeSet → Set.InjOn (length f') G.edgeSet) ∧
      (length f' '' G.edgeSet).ncard = (length f '' G.edgeSet).ncard := by
  constructor
  · intro hf e he e' he' hee'
    rw [(hl e he).2, (hl e' he').2] at hee'
    exact hf he he' (hk _ _ (hl e he).1 (hl e' he').1 hee')
  · have : length f' '' G.edgeSet = k '' (length f '' G.edgeSet) := by
      rw [Set.image_image]
      exact Set.image_congr fun e he ↦ (hl e he).2
    rw [this, Set.InjOn.ncard_image]
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ h
    exact hk _ _ (hl e he).1 (hl e' he').1 h

variable (hf : IsGracious G A f R) (hG : ∀ v w, G.Adj v w → (v ∈ A ↔ w ∉ A))
  (hn : ∀ v, ∃ w, G.Adj v w)

include hf hG hn

theorem IsGracious.bounds (v : V) : (v ∈ A → f v + 1 ≤ R) ∧ (v ∉ A → 1 ≤ f v) := by
  obtain ⟨w, hw⟩ := hn v
  constructor
  · intro hv
    have := hf.lt v hv w hw
    have := hf.le w
    omega
  · intro hv
    have := hf.lt w (by_contra fun h ↦ hv ((hG v w hw).2 h)) v hw.symm
    omega

omit hn in
/-- To check a property of the lengths, consider the edges `xy` with `x ∈ A`. -/
theorem forall_edges {P : Sym2 V → Prop}
    (h : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → f x < f y → P s(x, y)) : ∀ e ∈ G.edgeSet, P e := by
  intro e he
  induction e with
  | _ x y =>
    have he : G.Adj x y := he
    by_cases hx : x ∈ A
    · exact h x hx y ((hG x y he).1 hx) he (hf.lt x hx y he)
    · have hy : y ∈ A := by_contra fun hy ↦ hx ((hG x y he).2 hy)
      rw [Sym2.eq_swap]
      exact h y hy x hx he.symm (hf.lt y hy x he.symm)

open Classical in
/-- A gracious labeling gives an odd-graceful one. -/
theorem IsGracious.exists_odd : ∃ f' : V → ℕ, f'.Injective ∧ (∀ v, f' v ≤ 2 * R - 1) ∧
    (∀ e ∈ G.edgeSet, Odd (length f' e)) ∧
    (Set.InjOn (length f) G.edgeSet → Set.InjOn (length f') G.edgeSet) ∧
    (length f' '' G.edgeSet).ncard = (length f '' G.edgeSet).ncard := by
  have hb := hf.bounds hG hn
  refine ⟨fun v ↦ if v ∈ A then 2 * f v else 2 * f v - 1, fun v w hvw ↦ ?_, fun v ↦ ?_,
    forall_edges hf hG fun x hx y hy hxy hlt ↦ ?_,
    lengths_congr (fun d ↦ 2 * d - 1) (fun d d' hd hd' h ↦ by omega)
      (forall_edges hf hG fun x hx y hy hxy hlt ↦ ?_)⟩
  · have hv := hb v
    have hw := hb w
    dsimp only at hvw
    split_ifs at hvw with h1 h2 h2
    · exact hf.injective (by omega)
    · have := hw.2 h2
      omega
    · have := hv.2 h1
      omega
    · have := hw.2 h2
      have := hv.2 h1
      exact hf.injective (by omega)
  · have hv := hb v
    have := hf.le v
    dsimp only
    split_ifs with h1
    · have := hv.1 h1
      omega
    · omega
  · simp only [length_mk, hx, hy, ite_true, ite_false]
    rw [Nat.odd_iff]
    omega
  · simp only [length_mk, hx, hy, ite_true, ite_false]
    omega

open Classical in
/-- A gracious labeling gives a bigraceful one. -/
theorem IsGracious.exists_bigraceful {B : Set V} (hB : Disjoint A B) :
    ∃ g : V → ℕ, Set.InjOn g A ∧ Set.InjOn g B ∧ (∀ v, 1 ≤ g v ∧ g v ≤ R) ∧
    (∀ x ∈ A, ∀ y, G.Adj x y → g x ≤ g y) ∧
    (Set.InjOn (length f) G.edgeSet → Set.InjOn (length g) G.edgeSet) ∧
    (length g '' G.edgeSet).ncard = (length f '' G.edgeSet).ncard := by
  have hb := hf.bounds hG hn
  refine ⟨fun v ↦ if v ∈ A then f v + 1 else f v, fun v hv w hw hvw ↦ ?_, fun v hv w hw hvw ↦ ?_,
    fun v ↦ ?_, fun x hx y hxy ↦ ?_,
    lengths_congr (fun d ↦ d - 1) (fun d d' hd hd' h ↦ by omega)
      (forall_edges hf hG fun x hx y hy hxy hlt ↦ ?_)⟩
  · exact hf.injective (by simpa [hv, hw] using hvw)
  · have hv := Set.disjoint_right.1 hB hv
    have hw := Set.disjoint_right.1 hB hw
    exact hf.injective (by simpa [hv, hw] using hvw)
  · have hv := hb v
    have := hf.le v
    dsimp only
    split_ifs with h1
    · have := hv.1 h1
      omega
    · have := hv.2 h1
      omega
  · have := hf.lt x hx y hxy
    have hy := (hG x y hxy).1 hx
    simp only [hx, hy, ite_true, ite_false]
    omega
  · simp only [length_mk, hx, hy, ite_true, ite_false]
    omega

end Shift

theorem oddGracefulAndBigraceful (h : AsymptoticGraciousLabelings) :
    OddGracefulAndBigraceful := by
  intro t ε hε
  obtain ⟨η, hη, m₀, H⟩ := h t (ε / 2) (by positivity)
  refine ⟨η, hη, max m₀ 1, fun V _ G A B hc hAB hmin hm hcn ↦ ?_⟩
  have hm1 : 1 ≤ G.edgeSet.ncard := (le_max_right _ _).trans hm
  have he : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hn := exists_adj_of_connected hc he
  have hG := mem_iff_notMem_of_adj hAB
  obtain ⟨a₀, ha₀, b₀, hb₀⟩ : ∃ a ∈ A, ∃ b, b ∈ B := by
    obtain ⟨e, he⟩ := id he
    induction e with
    | _ x y =>
      obtain h | h := hAB.mem_of_adj he
      exacts [⟨x, h.1, y, h.2⟩, ⟨y, h.2, x, h.1⟩]
  obtain ⟨⟨N, f, hN, hf, -, -, hfi⟩, f₂, hf₂, -, -, hf₂l⟩ :=
    H V G A B hc hAB hmin ((le_max_left _ _).trans hm) hcn a₀ ha₀ b₀ hb₀
  have hm0 : (0 : ℝ) ≤ G.edgeSet.ncard := Nat.cast_nonneg _
  have hl : (1 - ε) * G.edgeSet.ncard ≤ (length f₂ '' G.edgeSet).ncard :=
    le_trans (by nlinarith) hf₂l
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, hgN, hgo, hgi, -⟩ := hf.exists_odd hG hn
    refine ⟨g, hg, fun v ↦ ?_, hgo, hgi hfi⟩
    have : (g v : ℝ) ≤ 2 * N := by exact_mod_cast (hgN v).trans (Nat.sub_le _ _)
    linarith
  · obtain ⟨g, hg, hgN, hgo, -, hgl⟩ := hf₂.exists_odd hG hn
    exact ⟨g, hg, hgN, hgo, hgl ▸ hl⟩
  · obtain ⟨g, hgA, hgB, hgN, hgl, hgi, -⟩ := hf.exists_bigraceful hG hn hAB.disjoint
    refine ⟨g, hgA, hgB, fun v ↦ ⟨(hgN v).1, ?_⟩, hgl, hgi hfi⟩
    have : (g v : ℝ) ≤ N := by exact_mod_cast (hgN v).2
    nlinarith
  · obtain ⟨g, hgA, hgB, hgN, hgl, -, hgc⟩ := hf₂.exists_bigraceful hG hn hAB.disjoint
    exact ⟨g, hgA, hgB, hgN, hgl, hgc ▸ hl⟩

end LittleGrasshopper.Gracious
