/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Basic

/-!
# Graph minors: basic facts and sparsity

* `ConnOn G S`: the set `S` is empty or connected in `G`, stated by a closure property, so that no
  walks or induced subgraphs are needed. See `connected_induce_iff`.
* `IsMinor.trans`, `IsMinor.mono`, `IsMinor.of_embedding`: minors compose, and they are inherited
  by supergraphs.
* `CliqueOn G S t`: disjoint connected subsets of `S` that show a complete minor with `t` vertices.
* `sparse_of_not_isMinor`: Mader's theorem. A graph without the minor `K_t` satisfies (P1). An edge
  with few common neighbors is contracted. If there is none, then the neighborhood of a vertex has a
  large minimum degree, so by induction it has the minor `K_{t-1}`.
-/

open Finset

namespace LittleGrasshopper.Gracious

variable {U V W : Type*} {F G H : SimpleGraph V} {S T : Set V}

/-! ### Connected sets -/

/-- The set `S` is empty or connected in `G`: a set that meets `S`, and that no edge inside `S`
leaves, contains `S`. -/
def ConnOn (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ T : Set V, (∃ x ∈ S, x ∈ T) → (∀ x ∈ S, x ∈ T → ∀ y ∈ S, G.Adj x y → y ∈ T) → S ⊆ T

theorem connected_induce_iff : (G.induce S).Connected ↔ S.Nonempty ∧ ConnOn G S := by
  constructor
  · intro h
    refine ⟨Set.nonempty_coe_sort.1 h.nonempty, fun T ⟨x, hx, hxT⟩ hT y hy ↦ ?_⟩
    obtain ⟨p⟩ := h.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have key : ∀ (a b : S), (G.induce S).Walk a b → (a : V) ∈ T → (b : V) ∈ T := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hab _ ih => exact fun ha ↦ ih (hT _ (Subtype.prop _) ha _ (Subtype.prop _) hab)
    exact key _ _ p hxT
  · rintro ⟨⟨x, hx⟩, h⟩
    have : Nonempty S := ⟨⟨x, hx⟩⟩
    have key : ∀ y (hy : y ∈ S), (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      have := h {y | ∃ hy : y ∈ S, (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩} ⟨x, hx, hx, .rfl⟩
        fun y _ ⟨hy, hr⟩ z hz hyz ↦ ⟨hz, hr.trans (SimpleGraph.Adj.reachable hyz)⟩
      exact fun y hy ↦ (this hy).2
    exact ⟨fun a b ↦ (key a a.prop).symm.trans (key b b.prop)⟩

theorem ConnOn.mono (h : ConnOn G S) (hGH : G ≤ H) : ConnOn H S :=
  fun T hT hc ↦ h T hT fun x hx hxT y hy hxy ↦ hc x hx hxT y hy (hGH hxy)

theorem connOn_singleton (G : SimpleGraph V) (v : V) : ConnOn G {v} := by
  rintro T ⟨x, rfl, hx⟩ - y rfl
  exact hx

/-- A union of connected sets, indexed by the vertices of a connected set, is connected if the sets
of adjacent vertices are joined by an edge. -/
theorem ConnOn.biUnion {K : SimpleGraph W} {R : Set W} (hR : ConnOn K R) {B : W → Set V}
    (hB : ∀ w ∈ R, ConnOn G (B w))
    (hadj : ∀ w ∈ R, ∀ w' ∈ R, K.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y) :
    ConnOn G (⋃ w ∈ R, B w) := by
  intro T ⟨x, hx, hxT⟩ hT
  simp only [Set.mem_iUnion, exists_prop] at hx hT
  obtain ⟨w, hw, hxw⟩ := hx
  have hsub : ∀ w ∈ R, (∃ x ∈ B w, x ∈ T) → B w ⊆ T := fun w hw h ↦
    hB w hw T h fun x hx hxT y hy hxy ↦ hT x ⟨w, hw, hx⟩ hxT y ⟨w, hw, hy⟩ hxy
  have := hR {w | ∃ x ∈ B w, x ∈ T} ⟨w, hw, x, hxw, hxT⟩ fun w hw hwT w' hw' hww' ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj w hw w' hw' hww'
    exact ⟨y, hy, hT x ⟨w, hw, hx⟩ (hsub w hw hwT hx) y ⟨w', hw', hy⟩ hxy⟩
  exact Set.iUnion₂_subset fun w hw ↦ hsub w hw (this hw)

/-- Two connected sets that are joined by an edge have a connected union. -/
theorem ConnOn.union (hS : ConnOn G S) (hT : ConnOn G T) {x y : V} (hx : x ∈ S) (hy : y ∈ T)
    (hxy : G.Adj x y) : ConnOn G (S ∪ T) := by
  intro Z hZ hc
  have hS' : (∃ z ∈ S, z ∈ Z) → S ⊆ Z := fun h ↦
    hS Z h fun a ha haZ b hb hab ↦ hc a (.inl ha) haZ b (.inl hb) hab
  have hT' : (∃ z ∈ T, z ∈ Z) → T ⊆ Z := fun h ↦
    hT Z h fun a ha haZ b hb hab ↦ hc a (.inr ha) haZ b (.inr hb) hab
  obtain ⟨z, hz | hz, hzZ⟩ := hZ
  · have h := hS' ⟨z, hz, hzZ⟩
    exact Set.union_subset h (hT' ⟨y, hy, hc x (.inl hx) (h hx) y (.inr hy) hxy⟩)
  · have h := hT' ⟨z, hz, hzZ⟩
    exact Set.union_subset (hS' ⟨x, hx, hc y (.inr hy) (h hy) x (.inl hx) hxy.symm⟩) h

theorem ConnOn.insert_of_adj (hS : ConnOn G S) {x y : V} (hx : x ∈ S) (hxy : G.Adj x y) :
    ConnOn G (insert y S) := by
  rw [Set.insert_eq, Set.union_comm]
  exact hS.union (connOn_singleton G y) hx rfl hxy

/-- Connected sets with a common vertex have a connected union. -/
theorem ConnOn.sUnion {𝒞 : Set (Set V)} (h : ∀ S ∈ 𝒞, ConnOn G S) {x : V} (hx : ∀ S ∈ 𝒞, x ∈ S) :
    ConnOn G (⋃₀ 𝒞) := by
  rintro T ⟨y, ⟨S, hS, hyS⟩, hyT⟩ hT
  have hsub : ∀ S ∈ 𝒞, (∃ z ∈ S, z ∈ T) → S ⊆ T := fun S hS hz ↦
    h S hS T hz fun a ha haT b hb hab ↦ hT a ⟨S, hS, ha⟩ haT b ⟨S, hS, hb⟩ hab
  have hxT : x ∈ T := hsub S hS ⟨y, hyS, hyT⟩ (hx S hS)
  exact Set.sUnion_subset fun S' hS' ↦ hsub S' hS' ⟨x, hx S' hS', hxT⟩

/-- A nonempty connected subset `D` of `T` lies in a component of `T`. -/
theorem ConnOn.exists_component {D : Set V} (hD : ConnOn G D) (hne : D.Nonempty) (hDT : D ⊆ T) :
    ∃ B, D ⊆ B ∧ B ⊆ T ∧ ConnOn G B ∧ ∀ x ∈ B, ∀ y ∈ T, G.Adj x y → y ∈ B := by
  obtain ⟨d, hd⟩ := hne
  refine ⟨⋃₀ {S | d ∈ S ∧ S ⊆ T ∧ ConnOn G S}, Set.subset_sUnion_of_mem ⟨hd, hDT, hD⟩,
    Set.sUnion_subset fun S hS ↦ hS.2.1, .sUnion (fun S hS ↦ hS.2.2) fun S hS ↦ hS.1, ?_⟩
  rintro x ⟨S, hS, hx⟩ y hy hxy
  exact ⟨insert y S, ⟨Set.mem_insert_of_mem y hS.1, Set.insert_subset hy hS.2.1,
    hS.2.2.insert_of_adj hx hxy⟩, Set.mem_insert y S⟩

/-! ### Minors -/

/-- The definition of a minor in terms of `ConnOn`. -/
theorem isMinor_iff {H : SimpleGraph W} : IsMinor H G ↔ ∃ B : W → Set V,
    (∀ w, (B w).Nonempty) ∧ (∀ w, ConnOn G (B w)) ∧ Pairwise (fun w w' ↦ Disjoint (B w) (B w')) ∧
      ∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y := by
  simp only [IsMinor, connected_induce_iff, forall_and, and_assoc]

theorem IsMinor.trans {F : SimpleGraph U} {H : SimpleGraph W} (h₁ : IsMinor F H)
    (h₂ : IsMinor H G) : IsMinor F G := by
  rw [isMinor_iff] at *
  obtain ⟨B, hBn, hBc, hBd, hBa⟩ := h₁
  obtain ⟨C, hCn, hCc, hCd, hCa⟩ := h₂
  refine ⟨fun u ↦ ⋃ w ∈ B u, C w, fun u ↦ ?_, fun u ↦ ?_, fun u u' huu' ↦ ?_, fun u u' huu' ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hBn u
    obtain ⟨x, hx⟩ := hCn w
    exact ⟨x, Set.mem_biUnion hw hx⟩
  · exact (hBc u).biUnion (fun w _ ↦ hCc w) fun w _ w' _ ↦ hCa w w'
  · simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    exact fun w hw w' hw' ↦ hCd (Set.disjoint_iff_forall_ne.1 (hBd huu') hw' hw)
  · obtain ⟨w, hw, w', hw', hww'⟩ := hBa u u' huu'
    obtain ⟨x, hx, y, hy, hxy⟩ := hCa w w' hww'
    exact ⟨x, Set.mem_biUnion hw hx, y, Set.mem_biUnion hw' hy, hxy⟩

/-- If the vertices of `H` can be mapped injectively to vertices of `G` so that edges go to edges,
then `H` is a minor of `G`. -/
theorem IsMinor.of_injective {H : SimpleGraph W} (f : W → V) (hf : Function.Injective f)
    (hadj : ∀ w w', H.Adj w w' → G.Adj (f w) (f w')) : IsMinor H G :=
  isMinor_iff.2 ⟨fun w ↦ {f w}, fun _ ↦ Set.singleton_nonempty _, fun _ ↦ connOn_singleton _ _,
    fun _ _ h ↦ Set.disjoint_singleton.2 (hf.ne h), fun w w' h ↦ ⟨_, rfl, _, rfl, hadj w w' h⟩⟩

theorem IsMinor.of_embedding {H : SimpleGraph W} (f : H ↪g G) : IsMinor H G :=
  .of_injective f f.injective fun _ _ ↦ f.map_adj_iff.2

theorem isMinor_of_le (h : F ≤ G) : IsMinor F G :=
  .of_injective id Function.injective_id fun _ _ hxy ↦ h hxy

theorem isMinor_refl (G : SimpleGraph V) : IsMinor G G := isMinor_of_le le_rfl

theorem isMinor_induce (G : SimpleGraph V) (S : Set V) : IsMinor (G.induce S) G :=
  .of_embedding (SimpleGraph.Embedding.induce S)

/-- Minors of a graph are minors of its supergraphs. -/
theorem IsMinor.mono {H : SimpleGraph W} (h : IsMinor H F) (hFG : F ≤ G) : IsMinor H G :=
  h.trans (isMinor_of_le hFG)

/-- Minors of an induced subgraph are minors of the graph. -/
theorem IsMinor.of_induce {H : SimpleGraph W} (h : IsMinor H (G.induce S)) : IsMinor H G :=
  h.trans (isMinor_induce G S)

theorem IsMinor.top_mono {s t : ℕ} (hst : s ≤ t) (h : IsMinor (⊤ : SimpleGraph (Fin t)) G) :
    IsMinor (⊤ : SimpleGraph (Fin s)) G :=
  IsMinor.trans (.of_injective (Fin.castLE hst) (Fin.castLE_injective hst) fun _ _ h ↦
    (Fin.castLE_injective hst).ne h) h

/-! ### Complete minors inside a set -/

/-- There are `t` disjoint nonempty connected subsets of `S`, any two of them joined by an edge. -/
def CliqueOn (G : SimpleGraph V) (S : Set V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V, (∀ i, B i ⊆ S) ∧ (∀ i, (B i).Nonempty) ∧ (∀ i, ConnOn G (B i)) ∧
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

theorem CliqueOn.isMinor {t : ℕ} (h : CliqueOn G S t) : IsMinor (⊤ : SimpleGraph (Fin t)) G := by
  obtain ⟨B, -, hn, hc, hd, ha⟩ := h
  exact isMinor_iff.2 ⟨B, hn, hc, hd, fun i j hij ↦ ha i j hij⟩

/-- A clique minor in the neighborhood of `v` can be extended by `v`. -/
theorem CliqueOn.succ {t : ℕ} (h : CliqueOn G S t) {v : V} (hS : ∀ x ∈ S, G.Adj v x) :
    CliqueOn G (insert v S) (t + 1) := by
  obtain ⟨B, hs, hn, hc, hd, ha⟩ := h
  have hv : ∀ i, v ∉ B i := fun i hi ↦ G.loopless.irrefl v (hS v (hs i hi))
  refine ⟨Fin.cons {v} B, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.cases (by simp) fun i ↦ by simpa using (hs i).trans (Set.subset_insert v S)
  · exact Fin.cases (by simp) fun i ↦ by simpa using hn i
  · exact Fin.cases (by simpa using connOn_singleton G v) fun i ↦ by simpa using hc i
  · intro i j
    refine Fin.cases (Fin.cases (by simp) fun j _ ↦ ?_) (fun i ↦ Fin.cases (fun _ ↦ ?_)
      fun j hij ↦ ?_) i j
    · simpa using hv j
    · simpa using hv i
    · simpa using hd fun h ↦ hij (by rw [h])
  · intro i j
    refine Fin.cases (Fin.cases (by simp) fun j _ ↦ ?_) (fun i ↦ Fin.cases (fun _ ↦ ?_)
      fun j hij ↦ ?_) i j
    · obtain ⟨x, hx⟩ := hn j
      exact ⟨v, by simp, x, by simpa using hx, hS x (hs j hx)⟩
    · obtain ⟨x, hx⟩ := hn i
      exact ⟨x, by simpa using hx, v, by simp, (hS x (hs i hx)).symm⟩
    · simpa using ha i j fun h ↦ hij (by rw [h])

/-! ### Contraction of an edge -/

/-- The graph `G` with the edge `uv` contracted to `u`; the vertex `v` becomes isolated. -/
def contract (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (x = u ∧ G.Adj v y) ∨ (y = u ∧ G.Adj v x))
  symm.symm x y h := ⟨h.1.symm, h.2.2.1, h.2.1, by
    obtain h | h | h := h.2.2.2
    exacts [.inl h.symm, .inr (.inr h), .inr (.inl h)]⟩
  loopless.irrefl x h := h.1 rfl

/-- A clique minor of the graph with the edge `uv` contracted gives one of the graph itself. -/
theorem CliqueOn.of_contract {t : ℕ} {u v : V} (huv : G.Adj u v) (hv : v ∈ S)
    (h : CliqueOn (contract G u v) (S \ {v}) t) : CliqueOn G S t := by
  classical
  obtain ⟨B, hs, hn, hc, hd, ha⟩ := h
  have hvB : ∀ i, v ∉ B i := fun i hi ↦ (hs i hi).2 rfl
  have hsub : ∀ i, B i ⊆ if u ∈ B i then insert v (B i) else B i := fun i ↦ by
    split_ifs
    exacts [Set.subset_insert _ _, subset_rfl]
  refine ⟨fun i ↦ if u ∈ B i then insert v (B i) else B i, fun i ↦ ?_, fun i ↦ (hn i).mono (hsub i),
    fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only
    have := (hs i).trans Set.sdiff_subset
    split_ifs
    exacts [Set.insert_subset hv this, this]
  · dsimp only
    split_ifs with hu
    · rintro T ⟨x, hx, hxT⟩ hT
      have huT : u ∈ T ↔ v ∈ T := ⟨fun h ↦ hT u (.inr hu) h v (.inl rfl) huv,
        fun h ↦ hT v (.inl rfl) h u (.inr hu) huv.symm⟩
      have : B i ⊆ T := by
        refine hc i T ?_ ?_
        · obtain rfl | hx := hx
          exacts [⟨u, hu, huT.2 hxT⟩, ⟨x, hx, hxT⟩]
        · rintro x hx hxT y hy ⟨-, -, -, hxy | ⟨rfl, hxy⟩ | ⟨rfl, hxy⟩⟩
          · exact hT x (.inr hx) hxT y (.inr hy) hxy
          · exact hT v (.inl rfl) (huT.1 hxT) y (.inr hy) hxy
          · exact huT.2 (hT x (.inr hx) hxT v (.inl rfl) hxy.symm)
      exact Set.insert_subset (huT.1 (this hu)) this
    · refine fun T hTn hT ↦ hc i T hTn ?_
      rintro x hx hxT y hy ⟨-, -, -, hxy | ⟨rfl, hxy⟩ | ⟨rfl, hxy⟩⟩
      exacts [hT x hx hxT y hy hxy, (hu hx).elim, (hu hy).elim]
  · have h : Disjoint (B i) (B j) := hd hij
    have h1 := hvB i
    have h2 := hvB j
    dsimp only
    rw [Set.disjoint_left] at h ⊢
    intro x
    split_ifs with hi hj hj
    · exact (h hi hj).elim
    all_goals grind
  · obtain ⟨x, hx, y, hy, -, -, -, hxy | ⟨rfl, hxy⟩ | ⟨rfl, hxy⟩⟩ := ha i j hij
    · exact ⟨x, hsub i hx, y, hsub j hy, hxy⟩
    · exact ⟨v, by simp [hx], y, hsub j hy, hxy⟩
    · exact ⟨x, hsub i hx, v, by simp [hy], hxy.symm⟩

open Classical in
/-- The ordered pairs of adjacent vertices in `S`. -/
noncomputable def adjPairs (G : SimpleGraph V) (S : Finset V) : Finset (V × V) :=
  {p ∈ S ×ˢ S | G.Adj p.1 p.2}

@[simp]
theorem mem_adjPairs {S : Finset V} {p : V × V} :
    p ∈ adjPairs G S ↔ (p.1 ∈ S ∧ p.2 ∈ S) ∧ G.Adj p.1 p.2 := by
  simp [adjPairs]

open Classical in
/-- The contraction of an edge `uv` loses at most `1 + c` edges, if `u` and `v` have `c` common
neighbors in `S`. -/
theorem card_adjPairs_le_contract {S : Finset V} {u v : V} (hu : u ∈ S) (huv : G.Adj u v) :
    #(adjPairs G S) ≤ #(adjPairs (contract G u v) (S.erase v)) +
      2 * (#{y ∈ S | G.Adj u y ∧ G.Adj v y} + 1) := by
  set L := insert u {y ∈ S | G.Adj u y ∧ G.Adj v y} with hL
  have hLc : #L ≤ #{y ∈ S | G.Adj u y ∧ G.Adj v y} + 1 := card_insert_le _ _
  set Q := L.image (fun y ↦ (v, y)) ∪ L.image (fun y ↦ (y, v)) with hQ
  have hQc : #Q ≤ 2 * #L := by
    refine (card_union_le _ _).trans ?_
    have := card_image_le (s := L) (f := fun y ↦ (v, y))
    have := card_image_le (s := L) (f := fun y ↦ (y, v))
    omega
  have huv' := huv.ne
  have hmap : #(adjPairs G S \ Q) ≤ #(adjPairs (contract G u v) (S.erase v)) := by
    refine card_le_card_of_injOn
      (fun p ↦ (if p.1 = v then u else p.1, if p.2 = v then u else p.2)) ?_ ?_
    · rintro ⟨x, y⟩ hp
      have hvv := G.loopless.irrefl v
      have hxy := G.symm.symm x y
      simp only [hQ, hL, coe_sdiff, Set.mem_sdiff, mem_coe, mem_adjPairs, mem_union, mem_image,
        mem_insert, mem_filter, Prod.mk.injEq, mem_erase, contract] at hp ⊢
      grind
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
      have hvv := G.loopless.irrefl v
      have h1 := G.symm.symm
      simp only [hQ, hL, coe_sdiff, Set.mem_sdiff, mem_coe, mem_adjPairs, mem_union, mem_image,
        mem_insert, mem_filter, Prod.mk.injEq] at hp hp' h ⊢
      grind
  have := card_le_card_sdiff_add_card (s := adjPairs G S) (t := Q)
  omega

/-- **Mader's theorem**, inside a set: if `S` spans at least `2 ^ t * #S` edges, then it contains a
complete minor with `t` vertices. -/
theorem cliqueOn_of_card_le (t : ℕ) : ∀ (n : ℕ) (G : SimpleGraph V) (S : Finset V), #S = n →
    S.Nonempty → 2 * (2 ^ t * #S) ≤ #(adjPairs G S) → CliqueOn G S t := by
  classical
  induction t with
  | zero => exact fun _ _ _ _ _ _ ↦ ⟨fun _ ↦ ∅, by simp, by simp, by simp, by simp [Pairwise],
      by simp⟩
  | succ t iht =>
    intro n
    induction n with
    | zero => exact fun G S hS hne ↦ absurd (card_eq_zero.1 hS) hne.ne_empty
    | succ n ihn =>
      intro G S hS hne hcard
      by_cases hedge : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧
          #{y ∈ S | G.Adj u y ∧ G.Adj v y} + 1 ≤ 2 ^ (t + 1)
      · obtain ⟨u, hu, v, hv, huv, hle⟩ := hedge
        have hS' : #(S.erase v) = n := by rw [card_erase_of_mem hv, hS, Nat.add_sub_cancel]
        have h := card_adjPairs_le_contract hu huv
        have := ihn (contract G u v) (S.erase v) hS' ⟨u, mem_erase.2 ⟨huv.ne, hu⟩⟩ (by
          rw [hS] at hcard
          rw [hS']
          rw [mul_add] at hcard
          omega)
        rw [coe_erase] at this
        exact this.of_contract huv hv
      · push Not at hedge
        have : 0 < #(adjPairs G S) := lt_of_lt_of_le (by have := hne.card_pos; positivity) hcard
        obtain ⟨⟨v, w⟩, hvw⟩ := card_pos.1 this
        obtain ⟨⟨hv, hw⟩, hvw⟩ := mem_adjPairs.1 hvw
        set N := {y ∈ S | G.Adj v y} with hN
        have hdeg : ∀ u ∈ N, 2 ^ (t + 1) ≤ #{y ∈ N | G.Adj u y} := fun u hu ↦ by
          obtain ⟨huS, hvu⟩ := mem_filter.1 hu
          have := hedge v hv u huS hvu
          rw [hN, filter_filter]
          omega
        have h := iht _ G N rfl ⟨w, mem_filter.2 ⟨hw, hvw⟩⟩ (by
          calc 2 * (2 ^ t * #N) = ∑ u ∈ N, 2 ^ (t + 1) := by rw [sum_const, smul_eq_mul]; ring
            _ ≤ ∑ u ∈ N, #{y ∈ N | G.Adj u y} := sum_le_sum hdeg
            _ = #(adjPairs G N) := by simp only [adjPairs, card_filter, sum_product])
        obtain ⟨B, hs, hB⟩ := h.succ (v := v) fun x hx ↦ (mem_filter.1 hx).2
        exact ⟨B, fun i ↦ (hs i).trans (Set.insert_subset hv fun x hx ↦ (mem_filter.1 hx).1), hB⟩

/-- **Property (P1).** A graph without the minor `K_t` has at most `2 ^ t * #S` edges in any set `S`
of vertices. -/
theorem sparse_of_not_isMinor (t : ℕ) : ∃ C : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → Sparse C G := by
  refine ⟨2 ^ t, fun {V} _ G hG S ↦ ?_⟩
  by_contra! h
  obtain rfl | hne := S.eq_empty_or_nonempty
  · simp at h
  · exact hG (cliqueOn_of_card_le t _ G S rfl hne (by simpa [adjPairs] using h.le)).isMinor

end LittleGrasshopper.Gracious
