/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Tutte.Cycles

/-!
# Lemma 3 (Necessity)

A connected cycle matroid on `n ≥ 6` vertices without a cycle of length at least `6` has at
least `2n - 5` edges and at least `n - 4` disjoint series pairs (`necessity`).

Cycles are handled as vertex lists (`CycL`). Fix a longest cycle `C`, of length `h ≤ 5`.

- No edge joins two vertices off `C` (`no_outside_edge`): otherwise the component of such
  vertices off `C` has two disjoint edges to `C`, and a path through it would replace the
  shorter arc of `C` between their ends.
- A vertex off `C` has no two neighbors that are consecutive on `C` (`CycL.not_adj_consec`)
  and therefore at most two neighbors; it has at least two since the matroid is connected.
  So it has degree exactly `2` (`out_deg`).
- When `h = 5`, a vertex `x` off `C` is adjacent to `c₀` and `c₂` for a labeling
  `c₀, …, c₄` of `C`. Then `c₀ x c₂ c₃ c₄` is another longest cycle, and `c₁` lies off it, so
  `c₁` has degree `2` as well (`exists_deg_two_on_cycle`).

The two edges at a vertex of degree `2` are in series.
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open Finset SimpleGraph

/-! ### Cycles as vertex lists -/

section CycL

variable {W : Type*} {G : SimpleGraph W}

variable (G) in
/-- `a :: l` lists the distinct vertices of a cycle of `G`, in order. -/
def CycL (a : W) (l : List W) : Prop :=
  (a :: l).Nodup ∧ 2 ≤ l.length ∧ (a :: (l ++ [a])).IsChain G.Adj

theorem CycL.rotate {a b : W} {l₁ l₂ : List W} (h : CycL G a (l₁ ++ b :: l₂)) :
    CycL G b (l₂ ++ a :: l₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by simp at h2 ⊢; omega, ?_⟩
  · have hp : (a :: (l₁ ++ b :: l₂)).Perm (b :: (l₂ ++ a :: l₁)) := by
      have := List.perm_append_comm (l₁ := a :: l₁) (l₂ := b :: l₂)
      simpa using this
    exact hp.nodup_iff.1 h1
  · have e1 : a :: (l₁ ++ b :: l₂ ++ [a]) = a :: (l₁ ++ b :: (l₂ ++ [a])) := by simp
    rw [e1, List.isChain_cons_split] at h3
    have e2 : b :: (l₂ ++ a :: l₁ ++ [b]) = b :: (l₂ ++ a :: (l₁ ++ [b])) := by simp
    rw [e2, List.isChain_cons_split]
    exact ⟨h3.2, h3.1⟩

/-- Replace the arc `mid` of a cycle by the path `dp`. -/
theorem CycL.ear {a b : W} {mid rest dp : List W} (h : CycL G a (mid ++ b :: rest))
    (hdp : dp ≠ []) (hnd : dp.Nodup) (hout : ∀ x ∈ dp, x ∉ a :: (mid ++ b :: rest))
    (hch : (a :: (dp ++ [b])).IsChain G.Adj) : CycL G a (dp ++ b :: rest) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have hbr : (a :: b :: rest).Nodup :=
      h1.sublist (List.Sublist.cons_cons a (List.sublist_append_right mid (b :: rest)))
    rw [List.nodup_cons] at hbr ⊢
    rw [List.nodup_append]
    refine ⟨?_, hnd, hbr.2, ?_⟩
    · simp only [List.mem_append, not_or]
      exact ⟨fun h ↦ hout a h (List.mem_cons_self), hbr.1⟩
    · rintro x hx y hy rfl
      exact hout x hx (List.mem_cons_of_mem _ (List.mem_append_right _ hy))
  · have : 1 ≤ dp.length := List.length_pos_iff.2 hdp
    simp; omega
  · have e1 : a :: (mid ++ b :: rest ++ [a]) = a :: (mid ++ b :: (rest ++ [a])) := by simp
    rw [e1, List.isChain_cons_split] at h3
    have e2 : a :: (dp ++ b :: rest ++ [a]) = a :: (dp ++ b :: (rest ++ [a])) := by simp
    rw [e2, List.isChain_cons_split]
    exact ⟨hch, h3.2⟩

theorem CycL.exists_walk {a : W} {l : List W} (h : CycL G a l) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = l.length + 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hne : a :: (l ++ [a]) ≠ [] := List.cons_ne_nil _ _
  have hlast : (a :: (l ++ [a])).getLast hne = a := by simp
  have hhead : (a :: (l ++ [a])).head hne = a := rfl
  have hlen : ((Walk.ofSupport _ hne h3).copy hhead hlast : G.Walk a a).length =
      l.length + 1 := by
    rw [Walk.length_copy, Walk.length_ofSupport]; simp
  refine ⟨_, ?_, hlen⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by omega⟩
  have hnil : ¬((Walk.ofSupport _ hne h3).copy hhead hlast : G.Walk a a).Nil := by
    rw [← Walk.length_eq_zero_iff]; omega
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hnil, Walk.support_copy,
    Walk.support_ofSupport, List.tail_cons]
  exact List.nodup_append_comm.1 (show ([a] ++ l).Nodup from h1)

theorem exists_cycL_of_isCycle {v : W} {c : G.Walk v v} (hc : c.IsCycle) :
    ∃ l, CycL G v l ∧ l.length + 1 = c.length ∧ c.support = v :: (l ++ [v]) := by
  have hsupp : ∃ l, c.support = v :: (l ++ [v]) := by
    cases c with
    | nil => exact absurd hc Walk.not_isCycle_nil
    | cons h p =>
      refine ⟨p.support.dropLast, ?_⟩
      rw [Walk.support_cons]
      congr 1
      conv_lhs => rw [← List.dropLast_append_getLast p.support_ne_nil]
      rw [Walk.getLast_support]
  obtain ⟨l, hl⟩ := hsupp
  have hlen := c.length_support
  rw [hl] at hlen
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen
  have h3 := hc.isCircuit.three_le_length
  have hnd := hc.support_nodup
  rw [hl, List.tail_cons] at hnd
  refine ⟨l, ⟨List.nodup_append_comm.1 hnd, by omega, ?_⟩, by omega, hl⟩
  rw [← hl]
  exact c.isChain_adj_support

theorem CycL.exists_adj {a : W} {l : List W} (h : CycL G a l) {z : W} (hz : z ∈ a :: l) :
    ∃ w, G.Adj z w := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem hz
  have hch := h.2.2
  have e : a :: (l ++ [a]) = s ++ z :: (t ++ [a]) := by
    rw [← List.cons_append, hst]; simp
  rw [e] at hch
  cases ht : t ++ [a] with
  | nil => simp at ht
  | cons w t' =>
    rw [ht, List.isChain_append_cons_cons] at hch
    exact ⟨w, hch.2.1⟩

/-- A vertex off a longest cycle is not adjacent to two consecutive vertices of it. -/
theorem CycL.not_adj_consec {N : ℕ} (hlong : ∀ a' l', CycL G a' l' → l'.length ≤ N)
    {a b x : W} {rest : List W} (hC : CycL G a (b :: rest)) (hN : (b :: rest).length = N)
    (hx : x ∉ a :: b :: rest) (ha : G.Adj a x) (hb : G.Adj x b) : False := by
  have h := hlong _ _ (hC.ear (mid := []) (dp := [x]) (by simp) (by simp)
    (by simpa using hx) (by simp [ha, hb]))
  simp at h hN
  omega

/-- Two vertices of a cycle of length at most `5` are joined by an arc with at most one
inner vertex. -/
theorem CycL.exists_decomp {a : W} {l : List W} (hC : CycL G a l) (hl : l.length ≤ 4)
    {b₁ b₂ : W} (h₁ : b₁ ∈ a :: l) (h₂ : b₂ ∈ a :: l) (hne : b₁ ≠ b₂) :
    ∃ u v mid rest, ((u = b₁ ∧ v = b₂) ∨ (u = b₂ ∧ v = b₁)) ∧ mid.length ≤ 1 ∧
      CycL G u (mid ++ v :: rest) ∧ (∀ z, z ∈ u :: (mid ++ v :: rest) ↔ z ∈ a :: l) ∧
      (mid ++ v :: rest).length = l.length := by
  obtain ⟨l', hC', hm', hlen'⟩ : ∃ l', CycL G b₁ l' ∧ (∀ z, z ∈ b₁ :: l' ↔ z ∈ a :: l) ∧
      l'.length = l.length := by
    rcases List.mem_cons.1 h₁ with rfl | h
    · exact ⟨l, hC, fun _ ↦ Iff.rfl, rfl⟩
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem h
      refine ⟨t ++ a :: s, hC.rotate, fun z ↦ ?_, by simp; omega⟩
      simp only [List.mem_cons, List.mem_append]
      tauto
  have hb₂ : b₂ ∈ l' := by
    rcases List.mem_cons.1 ((hm' b₂).2 h₂) with h | h
    · exact absurd h.symm hne
    · exact h
  obtain ⟨mid, rest, rfl⟩ := List.append_of_mem hb₂
  by_cases hmid : mid.length ≤ 1
  · exact ⟨b₁, b₂, mid, rest, Or.inl ⟨rfl, rfl⟩, hmid, hC', hm', hlen'⟩
  · refine ⟨b₂, b₁, rest, mid, Or.inr ⟨rfl, rfl⟩, ?_, hC'.rotate, fun z ↦ ?_, ?_⟩
    · simp at hlen'; omega
    · rw [← hm' z]
      simp only [List.mem_cons, List.mem_append]
      tauto
    · simp at hlen' ⊢; omega

/-- A vertex off a longest cycle of length at most `5` has at most two neighbors on it. -/
theorem CycL.three_nbrs {a : W} {l : List W} (hlong : ∀ a' l', CycL G a' l' → l'.length ≤ l.length)
    (hC : CycL G a l) (hl : l.length ≤ 4) {x : W} (hx : x ∉ a :: l) {y₁ y₂ y₃ : W}
    (h₁ : y₁ ∈ a :: l) (h₂ : y₂ ∈ a :: l) (h₃ : y₃ ∈ a :: l) (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃)
    (h23 : y₂ ≠ y₃) (a₁ : G.Adj x y₁) (a₂ : G.Adj x y₂) (a₃ : G.Adj x y₃) : False := by
  obtain ⟨u, v, mid, rest, huv, hmid, hC', hm, hlen⟩ := hC.exists_decomp hl h₁ h₂ h12
  have hxu : G.Adj x u := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hxv : G.Adj x v := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hy₃ : y₃ ≠ u ∧ y₃ ≠ v := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Ne.symm h13, Ne.symm h23⟩
    · exact ⟨Ne.symm h23, Ne.symm h13⟩
  have hx' : x ∉ u :: (mid ++ v :: rest) := by rw [hm]; exact hx
  have h3' : y₃ ∈ u :: (mid ++ v :: rest) := by rw [hm]; exact h₃
  match mid, hmid, hC', hx', h3', hlen with
  | [], _, hC', hx', _, hlen => exact hC'.not_adj_consec hlong hlen hx' hxu.symm hxv
  | [m], _, hC', hx', h3', hlen =>
    simp only [List.cons_append, List.nil_append, List.mem_cons] at h3'
    rcases h3' with h | h | h | h
    · exact hy₃.1 h
    · subst h
      exact hC'.not_adj_consec hlong hlen hx' hxu.symm a₃
    · exact hy₃.2 h
    · match rest, hC', hx', h, hlen with
      | [r₁], hC', hx', h, hlen =>
        simp only [List.mem_singleton] at h
        subst h
        have := hC'.rotate
        exact this.not_adj_consec hlong (by simp at hlen ⊢; omega)
          (by simp at hx' ⊢; tauto) hxv.symm a₃
      | [r₁, r₂], hC', hx', h, hlen =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · have := hC'.rotate
          exact this.not_adj_consec hlong (by simp at hlen ⊢; omega)
            (by simp at hx' ⊢; tauto) hxv.symm a₃
        · have := (show CycL G u ([m, v, r₁] ++ y₃ :: []) from hC').rotate
          exact this.not_adj_consec hlong (by simp at hlen ⊢; omega)
            (by simp at hx' ⊢; tauto) a₃.symm hxu
      | _ :: _ :: _ :: _, _, _, _, hlen => simp at hlen; omega
  | _ :: _ :: _, hmid, _, _, _, _ => simp at hmid

end CycL

/-! ### Longest cycles of a connected cycle matroid -/

variable {V : Type} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)}

omit [Fintype V] [DecidableEq V] in
/-- The graph with edge set `E`. -/
abbrev gr (E : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))

omit [Fintype V] [DecidableEq V] in
theorem gr_adj {u v : V} : (gr E).Adj u v ↔ s(u, v) ∈ E ∧ u ≠ v := by
  simp [gr]

/-- A set of vertices meeting some but not all edges has two neighbors outside it. -/
theorem exists_nbr (hE : NoLoops E) (hc : Conn E grank) (S : Finset V)
    (hS : ∃ e ∈ E, ∃ s ∈ S, s ∈ e) (hS' : ∃ e ∈ E, ∀ s ∈ S, s ∉ e) (w : V) :
    ∃ v, v ∉ S ∧ v ≠ w ∧ ∃ u ∈ S, s(u, v) ∈ E := by
  set A := E.filter fun e ↦ ∃ s ∈ S, s ∈ e
  have hA : A ⊆ E := filter_subset _ _
  have hne : A.Nonempty := by
    obtain ⟨e, he, s, hs, hse⟩ := hS
    exact ⟨e, mem_filter.2 ⟨he, s, hs, hse⟩⟩
  have hne' : A ≠ E := by
    obtain ⟨e, he, hn⟩ := hS'
    intro h
    have : e ∈ A := h ▸ he
    obtain ⟨s, hs, hse⟩ := (mem_filter.1 this).2
    exact hn s hs hse
  obtain ⟨v, hvw, ⟨e, he, hve⟩, ⟨e', he', hve'⟩⟩ := exists_two_shared hE hc hA hne hne' w
  have hvS : v ∉ S := by
    intro hvS
    rw [mem_sdiff] at he'
    exact he'.2 (mem_filter.2 ⟨he'.1, v, hvS, hve'⟩)
  obtain ⟨heE, u, hu, hue⟩ := mem_filter.1 he
  have huv : u ≠ v := fun h ↦ hvS (h ▸ hu)
  refine ⟨v, hvS, hvw, u, hu, ?_⟩
  rwa [← (Sym2.mem_and_mem_iff huv).1 ⟨hue, hve⟩]

theorem support_outside {K : List V} {x y : V}
    (p : (gr (E.filter fun e ↦ ∀ z ∈ e, z ∉ K)).Walk x y) :
    x ∉ K → ∀ v ∈ p.support, v ∉ K := by
  induction p with
  | nil => intro hx v hv; rw [Walk.support_nil, List.mem_singleton] at hv; exact hv ▸ hx
  | cons h q ih =>
    intro hx v hv
    rw [gr_adj] at h
    have hw := (mem_filter.1 h.1).2 _ (Sym2.mem_mk_right _ _)
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hx
    · exact ih hw v hv

/-- A path off a longest cycle, of length at least `1`, joining the ends of an arc with at
most one inner vertex, gives a longer cycle. -/
theorem ear_contra (hlong : ∀ a' l', CycL (gr E) a' l' → l'.length ≤ N) {K : List V}
    {u v : V} {mid rest : List V} (hC : CycL (gr E) u (mid ++ v :: rest))
    (hK : ∀ z, z ∈ u :: (mid ++ v :: rest) ↔ z ∈ K)
    (hN : (mid ++ v :: rest).length = N) (hmid : mid.length ≤ 1) {y₁ y₂ : V} (hy : y₁ ≠ y₂)
    (hreach : (gr (E.filter fun e ↦ ∀ z ∈ e, z ∉ K)).Reachable y₁ y₂) (hy₁ : y₁ ∉ K)
    (h₁ : (gr E).Adj u y₁) (h₂ : (gr E).Adj y₂ v) : False := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hout := support_outside p hy₁
  have hle : gr (E.filter fun e ↦ ∀ z ∈ e, z ∉ K) ≤ gr E :=
    fromEdgeSet_mono (coe_subset.2 (filter_subset _ _))
  have htr : ∀ e ∈ p.edges, e ∈ (gr E).edgeSet :=
    fun e he ↦ edgeSet_mono hle (p.edges_subset_edgeSet he)
  set W := Walk.cons h₁ ((p.transfer (gr E) htr).concat h₂)
  have hW : W.support = u :: (p.support ++ [v]) := by
    simp [W, Walk.support_concat, Walk.support_transfer]
  have hch : (u :: (p.support ++ [v])).IsChain (gr E).Adj := hW ▸ W.isChain_adj_support
  have hlen : p.length ≠ 0 := fun h ↦ hy (Walk.eq_of_length_eq_zero h)
  have hcyc := hC.ear p.support_ne_nil hp.support_nodup
    (fun x hx ↦ by rw [hK]; exact hout x hx) hch
  have := hlong _ _ hcyc
  simp at this hN
  omega

omit [Fintype V] [DecidableEq V] in
theorem CycL.exists_edge {a : V} {l : List V} (hC : CycL (gr E) a l) :
    ∃ e ∈ E, ∀ z ∈ e, z ∈ a :: l := by
  obtain ⟨-, h2, hch⟩ := hC
  obtain ⟨c, t, rfl⟩ : ∃ c t, l = c :: t := by
    cases l with
    | nil => simp at h2
    | cons c t => exact ⟨c, t, rfl⟩
  have hac : (gr E).Adj a c := by
    simp only [List.cons_append, List.isChain_cons_cons] at hch
    exact hch.1
  refine ⟨_, (gr_adj.1 hac).1, fun z hz ↦ ?_⟩
  rw [Sym2.mem_iff] at hz
  rcases hz with rfl | rfl <;> simp

/-- No edge joins two vertices off a longest cycle (of length at most `5`). -/
theorem no_outside_edge (hE : NoLoops E) (hc : Conn E grank) {a : V} {l : List V}
    (hC : CycL (gr E) a l) (hlong : ∀ a' l', CycL (gr E) a' l' → l'.length ≤ l.length)
    (hl : l.length ≤ 4) {x y : V} (hxy : s(x, y) ∈ E) (hx : x ∉ a :: l) (hy : y ∉ a :: l) :
    False := by
  classical
  set K := a :: l
  set GO := gr (E.filter fun e ↦ ∀ z ∈ e, z ∉ K)
  set D := univ.filter fun v ↦ GO.Reachable x v
  have hD1 : ∀ v ∈ D, v ∉ K := by
    intro v hv
    obtain ⟨p⟩ := (mem_filter.1 hv).2
    exact support_outside p hx v p.end_mem_support
  have hD2 : ∀ u ∈ D, ∀ v, s(u, v) ∈ E → v ∉ K → v ∈ D := by
    intro u hu v huv hv
    have hadj : GO.Adj u v := by
      rw [gr_adj]
      refine ⟨mem_filter.2 ⟨huv, fun z hz ↦ ?_⟩, hE.ne huv⟩
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hD1 _ hu
      · exact hv
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.trans hadj.reachable⟩
  have hxD : x ∈ D := mem_filter.2 ⟨mem_univ _, Reachable.refl _⟩
  have hyD : y ∈ D := hD2 x hxD y hxy hy
  have hxy' : x ≠ y := hE.ne hxy
  have hcyc : ∃ e ∈ E, ∀ s ∈ D, s ∉ e := by
    obtain ⟨e, he, hK⟩ := hC.exists_edge
    exact ⟨e, he, fun s hs hse ↦ hD1 s hs (hK s hse)⟩
  have hatt : ∀ S ⊆ D, (∃ e ∈ E, ∃ s ∈ S, s ∈ e) → ∀ w,
      ∃ v, v ∉ S ∧ v ≠ w ∧ ∃ u ∈ S, s(u, v) ∈ E := by
    intro S hS h w
    obtain ⟨e, he, h'⟩ := hcyc
    exact exists_nbr hE hc S h ⟨e, he, fun s hs ↦ h' s (hS hs)⟩ w
  have hxe : ∃ e ∈ E, ∃ s ∈ D, s ∈ e := ⟨_, hxy, x, hxD, Sym2.mem_mk_left _ _⟩
  have hK : ∀ u ∈ D, ∀ v, v ∉ D → s(u, v) ∈ E → v ∈ K := by
    intro u hu v hv he
    by_contra h
    exact hv (hD2 u hu v he h)
  obtain ⟨v₁, hv₁D, -, u₁, hu₁, he₁⟩ := hatt D subset_rfl hxe x
  obtain ⟨v₂, hv₂D, hv₂₁, u₂, hu₂, he₂⟩ := hatt D subset_rfl hxe v₁
  obtain ⟨x₁, x₂, b₁, b₂, hx₁, hx₂, hxx, hbb, hb₁, hb₂, he₁', he₂'⟩ :
      ∃ x₁ x₂ b₁ b₂, x₁ ∈ D ∧ x₂ ∈ D ∧ x₁ ≠ x₂ ∧ b₁ ≠ b₂ ∧ b₁ ∈ K ∧ b₂ ∈ K ∧
        s(x₁, b₁) ∈ E ∧ s(x₂, b₂) ∈ E := by
    by_cases hu : u₁ = u₂
    · subst hu
      have ht : ∃ e ∈ E, ∃ s ∈ D.erase u₁, s ∈ e := by
        by_cases hxu : x = u₁
        · exact ⟨_, hxy, y, mem_erase.2 ⟨fun h ↦ hxy' (hxu.trans h.symm), hyD⟩,
            Sym2.mem_mk_right _ _⟩
        · exact ⟨_, hxy, x, mem_erase.2 ⟨hxu, hxD⟩, Sym2.mem_mk_left _ _⟩
      obtain ⟨v₃, hv₃S, hv₃u, u₃, hu₃, he₃⟩ := hatt (D.erase u₁) (erase_subset _ _) ht u₁
      have hv₃D : v₃ ∉ D := fun h ↦ hv₃S (mem_erase.2 ⟨hv₃u, h⟩)
      obtain ⟨hu₃u, hu₃D⟩ := mem_erase.1 hu₃
      have hv₃K := hK u₃ hu₃D v₃ hv₃D he₃
      by_cases h31 : v₃ = v₁
      · subst h31
        exact ⟨u₃, u₁, v₃, v₂, hu₃D, hu₁, hu₃u, hv₂₁.symm, hv₃K, hK u₁ hu₁ v₂ hv₂D he₂,
          he₃, he₂⟩
      · exact ⟨u₃, u₁, v₃, v₁, hu₃D, hu₁, hu₃u, h31, hv₃K, hK u₁ hu₁ v₁ hv₁D he₁, he₃, he₁⟩
    · exact ⟨u₁, u₂, v₁, v₂, hu₁, hu₂, hu, hv₂₁.symm, hK u₁ hu₁ v₁ hv₁D he₁,
        hK u₂ hu₂ v₂ hv₂D he₂, he₁, he₂⟩
  have hreach : GO.Reachable x₁ x₂ := (mem_filter.1 hx₁).2.symm.trans (mem_filter.1 hx₂).2
  have hadj : ∀ z ∈ D, ∀ b ∈ K, s(z, b) ∈ E → (gr E).Adj b z := by
    intro z hz b hb he
    refine gr_adj.2 ⟨by rwa [Sym2.eq_swap], ?_⟩
    rintro rfl
    exact hD1 _ hz hb
  obtain ⟨u, v, mid, rest, huv, hmid, hC', hm, hlen⟩ := hC.exists_decomp hl hb₁ hb₂ hbb
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ear_contra hlong hC' hm hlen hmid hxx hreach (hD1 _ hx₁) (hadj _ hx₁ _ hb₁ he₁')
      (hadj _ hx₂ _ hb₂ he₂').symm
  · exact ear_contra hlong hC' hm hlen hmid (Ne.symm hxx) hreach.symm (hD1 _ hx₂)
      (hadj _ hx₂ _ hb₂ he₂') (hadj _ hx₁ _ hb₁ he₁').symm

/-- A vertex off a longest cycle (of length at most `5`) has degree `2`, and all its
neighbors lie on the cycle. -/
theorem out_deg (hE : NoLoops E) (hc : Conn E grank) {a : V} {l : List V}
    (hC : CycL (gr E) a l) (hlong : ∀ a' l', CycL (gr E) a' l' → l'.length ≤ l.length)
    (hl : l.length ≤ 4) {x : V} (hx : x ∉ a :: l) (hxs : ∃ e ∈ E, x ∈ e) :
    deg E x = 2 ∧ ∀ e ∈ E, x ∈ e → ∃ y ∈ a :: l, e = s(x, y) := by
  have hnb : ∀ e ∈ E, x ∈ e → ∃ y ∈ a :: l, e = s(x, y) := by
    intro e he hxe
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
    refine ⟨y, ?_, rfl⟩
    by_contra hy
    exact no_outside_edge hE hc hC hlong hl he hx hy
  refine ⟨le_antisymm ?_ ?_, hnb⟩
  · by_contra h
    push Not at h
    obtain ⟨e₁, e₂, e₃, h₁, h₂, h₃, h12, h13, h23⟩ := two_lt_card_iff.1 h
    rw [mem_filter] at h₁ h₂ h₃
    obtain ⟨y₁, hy₁, rfl⟩ := hnb _ h₁.1 h₁.2
    obtain ⟨y₂, hy₂, rfl⟩ := hnb _ h₂.1 h₂.2
    obtain ⟨y₃, hy₃, rfl⟩ := hnb _ h₃.1 h₃.2
    rw [Ne, Sym2.congr_right] at h12 h13 h23
    exact hC.three_nbrs hlong hl hx hy₁ hy₂ hy₃ h12 h13 h23 (gr_adj.2 ⟨h₁.1, hE.ne h₁.1⟩)
      (gr_adj.2 ⟨h₂.1, hE.ne h₂.1⟩) (gr_adj.2 ⟨h₃.1, hE.ne h₃.1⟩)
  · obtain ⟨e, he, hK⟩ := hC.exists_edge
    have hS' : ∃ e ∈ E, ∀ s ∈ ({x} : Finset V), s ∉ e :=
      ⟨e, he, fun s hs hse ↦ by rw [mem_singleton] at hs; subst hs; exact hx (hK _ hse)⟩
    have hS : ∃ e ∈ E, ∃ s ∈ ({x} : Finset V), s ∈ e := by
      obtain ⟨e, he, hxe⟩ := hxs
      exact ⟨e, he, x, mem_singleton_self x, hxe⟩
    obtain ⟨v₁, -, -, u₁, hu₁, he₁⟩ := exists_nbr hE hc {x} hS hS' x
    obtain ⟨v₂, -, hv₂₁, u₂, hu₂, he₂⟩ := exists_nbr hE hc {x} hS hS' v₁
    rw [mem_singleton] at hu₁ hu₂
    subst hu₁ hu₂
    exact one_lt_card.2 ⟨_, mem_filter.2 ⟨he₁, Sym2.mem_mk_left _ _⟩, _,
      mem_filter.2 ⟨he₂, Sym2.mem_mk_left _ _⟩, by rw [Ne, Sym2.congr_right]; exact hv₂₁.symm⟩

/-- On a longest cycle of length `5`, some vertex has degree `2`. -/
theorem exists_deg_two_on_cycle (hE : NoLoops E) (hc : Conn E grank) {a : V} {l : List V}
    (hC : CycL (gr E) a l) (hlong : ∀ a' l', CycL (gr E) a' l' → l'.length ≤ l.length)
    (hl : l.length = 4) {x : V} (hx : x ∉ a :: l) (hxs : ∃ e ∈ E, x ∈ e) :
    ∃ m ∈ a :: l, deg E m = 2 ∧ ∀ e ∈ E, m ∈ e → ∀ z ∈ e, z ∈ a :: l := by
  obtain ⟨hdeg, hnb⟩ := out_deg hE hc hC hlong hl.le hx hxs
  obtain ⟨e₁, e₂, he12, hst⟩ := card_eq_two.1 hdeg
  have hm₁ : e₁ ∈ E.filter (x ∈ ·) := hst ▸ mem_insert_self _ _
  have hm₂ : e₂ ∈ E.filter (x ∈ ·) := hst ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [mem_filter] at hm₁ hm₂
  obtain ⟨y₁, hy₁, rfl⟩ := hnb _ hm₁.1 hm₁.2
  obtain ⟨y₂, hy₂, rfl⟩ := hnb _ hm₂.1 hm₂.2
  rw [Ne, Sym2.congr_right] at he12
  obtain ⟨u, v, mid, rest, huv, hmid, hC', hm, hlen⟩ := hC.exists_decomp hl.le hy₁ hy₂ he12
  have hxu : s(x, u) ∈ E := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hxv : s(x, v) ∈ E := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hx' : x ∉ u :: (mid ++ v :: rest) := by rw [hm]; exact hx
  have hxa : ∀ w, s(x, w) ∈ E → w = u ∨ w = v := by
    intro w hw
    have : s(x, w) ∈ E.filter (x ∈ ·) := mem_filter.2 ⟨hw, Sym2.mem_mk_left _ _⟩
    rw [hst, mem_insert, mem_singleton, Sym2.congr_right, Sym2.congr_right] at this
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  match mid, hmid, hC', hm, hlen, hx' with
  | [], _, hC', _, hlen, hx' =>
    exact (hC'.not_adj_consec hlong hlen hx' (gr_adj.2 ⟨by rwa [Sym2.eq_swap], fun h ↦
      hx' (h ▸ List.mem_cons_self)⟩) (gr_adj.2 ⟨hxv, fun h ↦ hx' (h ▸ by simp)⟩)).elim
  | [m], _, hC', hm, hlen, hx' =>
    have hnd := hC'.1
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      not_or] at hnd
    have hxu' : u ≠ x := fun h ↦ hx' (h ▸ List.mem_cons_self)
    have hxv' : x ≠ v := fun h ↦ hx' (h ▸ by simp)
    have hC'' : CycL (gr E) u ([x] ++ v :: rest) :=
      hC'.ear (by simp) (by simp) (fun z hz ↦ by
          rw [List.mem_singleton] at hz; subst hz; exact hx')
        (by
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨gr_adj.2 ⟨by rwa [Sym2.eq_swap], hxu'⟩, gr_adj.2 ⟨hxv, hxv'⟩⟩)
    have hmK : m ∈ a :: l := (hm m).1 (by simp)
    have hmx : m ≠ x := fun h ↦ hx (h ▸ hmK)
    have hm' : m ∉ u :: ([x] ++ v :: rest) := by
      simp only [List.cons_append, List.nil_append, List.mem_cons, not_or]
      exact ⟨fun h ↦ hnd.1.1 h.symm, hmx, hnd.2.1.1, hnd.2.1.2⟩
    have hum : s(u, m) ∈ E := by
      have hch := hC'.2.2
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
      exact (gr_adj.1 hch.1).1
    have hlong' : ∀ a' l', CycL (gr E) a' l' → l'.length ≤ ([x] ++ v :: rest).length :=
      fun a' l' h ↦ (hlong a' l' h).trans (by simp at hlen ⊢; omega)
    obtain ⟨hdm, hnbm⟩ := out_deg hE hc hC'' hlong' (by simp at hlen ⊢; omega) hm'
      ⟨_, hum, Sym2.mem_mk_right _ _⟩
    refine ⟨m, hmK, hdm, fun e he hme z hz ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := hnbm e he hme
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hmK
    · by_cases hyx : z = x
      · subst hyx
        rcases hxa m (by rwa [Sym2.eq_swap]) with h | h
        · exact absurd h.symm hnd.1.1
        · exact absurd h hnd.2.1.1
      · apply (hm z).1
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hy ⊢
        tauto
  | _ :: _ :: _, hmid, _, _, _, _ => simp at hmid

omit [DecidableEq V] in
theorem card_supp_le [DecidableEq V] (E : Finset (Sym2 V)) : #(supp E) ≤ 2 * #E := by
  induction E using Finset.induction_on with
  | empty => simp [supp]
  | insert e E he ih =>
    obtain ⟨u, v, rfl⟩ := sym2_cases e
    have hsub : supp (insert s(u, v) E) ⊆ supp E ∪ {u, v} := by
      intro z hz
      obtain ⟨e', he', hz'⟩ := mem_supp.1 hz
      rw [mem_insert] at he'
      rcases he' with rfl | he'
      · rw [Sym2.mem_iff] at hz'
        rcases hz' with rfl | rfl <;> simp
      · exact mem_union_left _ (mem_supp.2 ⟨e', he', hz'⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (supp E) {u, v}
    have h3 : #({u, v} : Finset V) ≤ 2 := card_le_two
    rw [card_insert_of_notMem he]
    omega

omit [Fintype V] in
theorem exists_circuit_subset {D : Finset (Sym2 V)} (hev : IsEven D) (hne : D.Nonempty) :
    ∃ C ⊆ D, IsCircuit IsEven C := by
  classical
  set T := D.powerset.filter fun C ↦ IsEven C ∧ C.Nonempty
  have hT : T.Nonempty := ⟨D, mem_filter.2 ⟨mem_powerset_self _, hev, hne⟩⟩
  obtain ⟨C, hC, hmin⟩ := exists_min_image T card hT
  rw [mem_filter, mem_powerset] at hC
  obtain ⟨hCD, hCev, hCne⟩ := hC
  refine ⟨C, hCD, hCev, hCne, fun C' hC' hev' hne' ↦ ?_⟩
  have hC'sub := mem_powerset.1 hC'
  exact eq_of_subset_of_card_le hC'sub
    (hmin C' (mem_filter.2 ⟨mem_powerset.2 (hC'sub.trans hCD), hev', hne'⟩))

/-- **Lemma 3.** A connected cycle matroid on at least `6` vertices without a circuit of size
at least `6` has at least `2n - 5` elements and at least `n - 4` disjoint series pairs. -/
theorem necessity (hE : NoLoops E) (hc : Conn E grank) (h6 : 6 ≤ #(supp E))
    (hno : ∀ D ⊆ E, IsCircuit IsEven D → #D ≤ 5) :
    2 * #(supp E) ≤ #E + 5 ∧ #(supp E) ≤ pSeries E IsEven + 4 := by
  have hb := binary_grank hE
  have h2 : 2 ≤ #E := by have := card_supp_le E; omega
  -- a largest circuit, as a cycle `v :: l`
  obtain ⟨e0, he0⟩ : E.Nonempty := card_pos.1 (by omega)
  obtain ⟨D, hDE, hDev, he0D⟩ := hb.bridgeless hc h2 e0 he0
  obtain ⟨C, hCD, hCc⟩ := exists_circuit_subset hDev ⟨e0, he0D⟩
  set T := E.powerset.filter (IsCircuit IsEven)
  have hT : T.Nonempty := ⟨C, mem_filter.2 ⟨mem_powerset.2 (hCD.trans hDE), hCc⟩⟩
  obtain ⟨D0, hD0T, hmax⟩ := exists_max_image T card hT
  rw [mem_filter, mem_powerset] at hD0T
  obtain ⟨hD0E, hD0c⟩ := hD0T
  have hD05 := hno D0 hD0E hD0c
  obtain ⟨v, c, hcyc, hcD0⟩ := exists_isCycle_of_isCircuit hE hD0E hD0c
  obtain ⟨-, hclen, -⟩ := isCircuit_of_isCycle hE hcyc
  rw [hcD0] at hclen
  obtain ⟨l, hC, hl1, hsupp⟩ := exists_cycL_of_isCycle hcyc
  have hlong : ∀ a' l', CycL (gr E) a' l' → l'.length ≤ l.length := by
    intro a' l' h
    obtain ⟨c', hc', hlen'⟩ := h.exists_walk
    obtain ⟨h1, h2, h3⟩ := isCircuit_of_isCycle hE hc'
    have := hmax _ (mem_filter.2 ⟨mem_powerset.2 h1, h3⟩)
    omega
  have hl : l.length ≤ 4 := by omega
  -- the vertices on and off the cycle
  set K := (v :: l).toFinset
  have hK : ∀ z, z ∈ K ↔ z ∈ v :: l := fun z ↦ List.mem_toFinset
  have hKcard : #K = l.length + 1 := by
    rw [List.toFinset_card_of_nodup hC.1]; simp
  have hKsupp : K ⊆ supp E := by
    intro z hz
    obtain ⟨w, hw⟩ := hC.exists_adj ((hK z).1 hz)
    exact mem_supp.2 ⟨_, (gr_adj.1 hw).1, Sym2.mem_mk_left _ _⟩
  set O := supp E \ K
  have hOcard : #O = #(supp E) - #K := card_sdiff_of_subset hKsupp
  have hKs := card_le_card hKsupp
  have hO : ∀ x ∈ O, x ∉ v :: l ∧ ∃ e ∈ E, x ∈ e := by
    intro x hx
    rw [mem_sdiff, hK] at hx
    exact ⟨hx.2, mem_supp.1 hx.1⟩
  have hOdeg : ∀ x ∈ O, deg E x = 2 := fun x hx ↦
    (out_deg hE hc hC hlong hl (hO x hx).1 (hO x hx).2).1
  have hOO : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → s(x, y) ∉ E := fun x hx y hy _ he ↦
    no_outside_edge hE hc hC hlong hl he (hO x hx).1 (hO y hy).1
  -- the edge count
  have hcount : 2 * #O + #D0 ≤ #E := by
    have hsum := sum_deg O E
    rw [sum_congr rfl hOdeg, sum_const, smul_eq_mul, ← sum_sdiff hD0E] at hsum
    have hzero : ∑ e ∈ D0, #(O.filter (· ∈ e)) = 0 := by
      refine sum_eq_zero fun e he ↦ ?_
      rw [card_eq_zero, filter_eq_empty_iff]
      intro z hz hze
      rw [← hcD0, List.mem_toFinset] at he
      obtain ⟨a', b', rfl⟩ := sym2_cases e
      have hzs : z ∈ c.support := by
        rw [Sym2.mem_iff] at hze
        rcases hze with rfl | rfl
        · exact c.fst_mem_support_of_mem_edges he
        · exact c.snd_mem_support_of_mem_edges he
      rw [hsupp] at hzs
      exact (hO z hz).1 (by simp at hzs ⊢; tauto)
    have hle : ∑ e ∈ E \ D0, #(O.filter (· ∈ e)) ≤ #(E \ D0) := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun e he ↦ card_le_one.2 fun x hx y hy ↦ ?_
      rw [mem_filter] at hx hy
      by_contra hxy
      have := (Sym2.mem_and_mem_iff hxy).1 ⟨hx.2, hy.2⟩
      exact hOO x hx.1 y hy.1 hxy (this ▸ (mem_sdiff.1 he).1)
    have := card_sdiff_add_card_eq_card hD0E
    omega
  refine ⟨by omega, ?_⟩
  -- the series pairs: the edges at the vertices off the cycle, and one more when `h = 5`
  obtain ⟨M, hMK, hM1, hMcard, hMdeg, hMedge⟩ : ∃ M : Finset V, M ⊆ K ∧ #M ≤ 1 ∧
      l.length ≤ 3 + #M ∧ (∀ m ∈ M, deg E m = 2) ∧
      ∀ m ∈ M, ∀ e ∈ E, m ∈ e → ∀ z ∈ e, z ∈ K := by
    by_cases h4 : l.length = 4
    · obtain ⟨x, hx⟩ : O.Nonempty := card_pos.1 (by omega)
      obtain ⟨m, hm, hmdeg, hmedge⟩ :=
        exists_deg_two_on_cycle hE hc hC hlong h4 (hO x hx).1 (hO x hx).2
      refine ⟨{m}, by simpa [hK] using hm, by simp, by simp; omega, by simpa using hmdeg, ?_⟩
      intro m' hm' e he hme z hz
      rw [mem_singleton] at hm'
      subst hm'
      exact (hK z).2 (hmedge e he hme z hz)
    · exact ⟨∅, empty_subset _, by simp, by simp; omega, by simp, by simp⟩
  set Z := O ∪ M
  have hOM : Disjoint O M := by
    rw [Finset.disjoint_left]
    intro x hx hxM
    exact (mem_sdiff.1 hx).2 (hMK hxM)
  have hZcard : #Z = #O + #M := card_union_of_disjoint hOM
  have hZdeg : ∀ p ∈ Z, deg E p = 2 := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · exact hOdeg p hp
    · exact hMdeg p hp
  have hZsep : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → ∀ e ∈ E, p ∈ e → q ∉ e := by
    have hOM' : ∀ p ∈ O, ∀ q ∈ M, ∀ e ∈ E, p ∈ e → q ∉ e := by
      intro p hp q hq e he hpe hqe
      exact (mem_sdiff.1 hp).2 (hMedge q hq e he hqe p hpe)
    intro p hp q hq hpq e he hpe hqe
    rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
    · exact hOO p hp q hq hpq ((Sym2.mem_and_mem_iff hpq).1 ⟨hpe, hqe⟩ ▸ he)
    · exact hOM' p hp q hq e he hpe hqe
    · exact hOM' q hq p hp e he hqe hpe
    · exact hpq (card_le_one.1 hM1 p hp q hq)
  set star : V → Finset (Sym2 V) := fun p ↦ E.filter (p ∈ ·)
  have hinj : Set.InjOn star Z := by
    intro p hp q hq h
    by_contra hpq
    obtain ⟨e, he⟩ : (star p).Nonempty := card_pos.1 (by rw [← deg, hZdeg p hp]; norm_num)
    have he' : e ∈ star q := h ▸ he
    rw [mem_filter] at he he'
    exact hZsep p hp q hq hpq e he.1 he.2 he'.2
  have hpair : IsPairing E IsEven (Z.image star) := by
    refine ⟨fun π hπ ↦ ?_, fun π hπ π' hπ' hne ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hπ
      refine ⟨filter_subset _ _, hZdeg p hp, fun e he f hf D hD hev ↦ ?_⟩
      rw [mem_filter] at he hf
      exact deg_eq_two_series (hZdeg p hp) (mem_powerset.1 hD) hev he.1 hf.1 he.2 hf.2
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hπ)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hπ')
      have hpq : p ≠ q := fun h ↦ hne (h ▸ rfl)
      rw [Function.onFun, id, id, Finset.disjoint_left]
      intro e he he'
      rw [mem_filter] at he he'
      exact hZsep p hp q hq hpq e he.1 he.2 he'.2
  have := hpair.card_le
  rw [card_image_of_injOn hinj] at this
  omega

end LittleGrasshopper.Tutte
