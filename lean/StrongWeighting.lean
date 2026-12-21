/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Hypergraph123
import StrongWeighting.Plane
import Mathlib.Algebra.IsPrimePow
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Strong List Weightings of Hypergraphs and Intersecting Set Families

Formalization of Note 0011.

* `strong_list_multi`: **Theorem 1**, for hypergraphs with repeated edges. The edges are indexed
  by a type `E`, with vertex sets `F e`, and each edge has its own label. The vertex sums are
  distinguished on every edge from lists of `r(r - 1) + 1` reals, with arbitrary offsets, if
  edges have at most `r` vertices and no edge contains twins.
* `distinguish_intersecting_sets`: **Corollary 1**, for a finite family of finite sets of any
  type, obtained from Theorem 1 by swapping the roles of elements and sets.
* `strong_list_sharp`: the bound is sharp when `r - 1` is a prime power, by the flag hypergraph
  of a projective plane of order `r - 1` (`StrongWeighting.Plane`).

The proofs of Theorem 1 rest on `Hypergraph123.distinguish_intersecting`, which in turn rests on
the affine forms lemma of `Antimagic`. `Hypergraph123.strong_list` is Theorem 1 for hypergraphs
without repeated edges.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.StrongWeighting

open Hypergraph123

/-- **Theorem 1.** Let the edges `e : E` of a hypergraph, possibly repeated, have vertex sets
`F e` of size at most `r`, and let no edge contain two vertices that lie in exactly the same
edges. Given lists of `r(r - 1) + 1` reals and arbitrary vertex offsets `b`, some choice of
labels gives distinct offset sums to any two distinct vertices that share an edge. -/
theorem strong_list_multi {V E : Type} [Fintype E] [DecidableEq V] {r : ℕ}
    (F : E → Finset V) (rank : ∀ e, #(F e) ≤ r)
    (noTwins : ∀ e, ∀ u ∈ F e, ∀ v ∈ F e, u ≠ v → ∃ f, ¬(u ∈ F f ↔ v ∈ F f))
    (b : V → ℝ) (L : E → Finset ℝ) (length : ∀ e, r * (r - 1) < #(L e)) :
    ∃ x : E → ℝ, (∀ e, x e ∈ L e) ∧ ∀ e, ∀ u ∈ F e, ∀ v ∈ F e, u ≠ v →
      b u + ∑ f with u ∈ F f, x f ≠ b v + ∑ f with v ∈ F f, x f := by
  classical
  -- The edges at a vertex. Two vertices with the same nonempty set of edges are equal.
  let S (v : V) : Finset E := {f | v ∈ F f}
  have memS (v : V) (f : E) : f ∈ S v ↔ v ∈ F f := by simp [S]
  have inj (u v : V) (hu : (S u).Nonempty) (huv : S u = S v) : u = v := by
    obtain ⟨f, hf⟩ := hu
    by_contra hne
    obtain ⟨g, hg⟩ := noTwins f u ((memS u f).mp hf) v ((memS v f).mp (huv ▸ hf)) hne
    exact hg ((memS u g).symm.trans ((congrArg (g ∈ ·) huv).to_iff.trans (memS v g)))
  -- The sets of edges at the vertices that lie in some edge.
  let 𝓕 : Finset (Finset E) := (univ.biUnion F).image S
  have mem𝓕 {e : E} {u : V} (hu : u ∈ F e) : S u ∈ 𝓕 :=
    mem_image_of_mem S (mem_biUnion.mpr ⟨e, mem_univ e, hu⟩)
  have degree (f : E) : #{s ∈ 𝓕 | f ∈ s} ≤ r := by
    refine le_trans (card_le_card (t := (F f).image S) fun s hs ↦ ?_)
      (card_image_le.trans (rank f))
    obtain ⟨hs, hf⟩ := mem_filter.mp hs
    obtain ⟨v, -, rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨v, (memS v f).mp hf, rfl⟩
  let b' (s : Finset E) : ℝ := if h : ∃ v, S v = s then b h.choose else 0
  have hb' (v : V) (hv : (S v).Nonempty) : b' (S v) = b v := by
    have h : ∃ w, S w = S v := ⟨v, rfl⟩
    simp only [b', dite_eq_left h]
    exact congrArg b (inj _ _ (by rw [h.choose_spec]; exact hv) h.choose_spec)
  obtain ⟨x, hx, h⟩ := distinguish_intersecting 𝓕 degree b' L length
  refine ⟨x, hx, fun e u hu v hv huv ↦ ?_⟩
  have heu : e ∈ S u := (memS u e).mpr hu
  have hev : e ∈ S v := (memS v e).mpr hv
  have := h (S u) (mem𝓕 hu) (S v) (mem𝓕 hv)
    ⟨e, mem_inter.mpr ⟨heu, hev⟩⟩ fun hs ↦ huv (inj u v ⟨e, heu⟩ hs)
  rwa [hb' u ⟨e, heu⟩, hb' v ⟨e, hev⟩] at this

/-- **Corollary 1.** Let every element belong to at most `r` sets of a finite family `𝓕` of
distinct finite sets. Given lists of `r(r - 1) + 1` reals for the elements and arbitrary
offsets `b` for the sets, some choice of labels gives distinct offset sums to any two distinct
sets of `𝓕` that intersect. -/
theorem distinguish_intersecting_sets {α : Type} [DecidableEq α] {r : ℕ}
    (𝓕 : Finset (Finset α)) (degree : ∀ a, #{s ∈ 𝓕 | a ∈ s} ≤ r)
    (b : Finset α → ℝ) (L : α → Finset ℝ) (length : ∀ a, r * (r - 1) < #(L a)) :
    ∃ x : α → ℝ, (∀ a, x a ∈ L a) ∧ ∀ s ∈ 𝓕, ∀ t ∈ 𝓕, (s ∩ t).Nonempty → s ≠ t →
      b s + ∑ a ∈ s, x a ≠ b t + ∑ a ∈ t, x a := by
  classical
  -- The edges are the elements of the sets, and the vertices are the sets.
  let U := 𝓕.sup id
  have hU {s : Finset α} (hs : s ∈ 𝓕) {a : α} (ha : a ∈ s) : a ∈ U :=
    le_sup (f := id) hs ha
  let F (a : U) : Finset 𝓕 := {s | a.val ∈ s.val}
  have memF (a : U) (s : 𝓕) : s ∈ F a ↔ a.val ∈ s.val := by simp [F]
  have rank (a : U) : #(F a) ≤ r := by
    refine le_trans (card_le_card_of_injOn Subtype.val (fun s hs ↦ ?_)
      Subtype.val_injective.injOn) (degree a)
    exact mem_filter.mpr ⟨s.property, (memF a s).mp hs⟩
  have noTwins (a : U) (s : 𝓕) (_ : s ∈ F a) (t : 𝓕) (_ : t ∈ F a) (hst : s ≠ t) :
      ∃ c, ¬(s ∈ F c ↔ t ∈ F c) := by
    obtain ⟨c, hc⟩ : ∃ c, ¬(c ∈ s.val ↔ c ∈ t.val) := by
      by_contra! h
      exact hst (Subtype.ext (Finset.ext h))
    have hcU : c ∈ U := by
      by_cases hcs : c ∈ s.val
      · exact hU s.property hcs
      · exact hU t.property (by tauto)
    exact ⟨⟨c, hcU⟩, by rwa [memF, memF]⟩
  have hL (a : α) : (L a).Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt (length a))
  obtain ⟨y, hy, h⟩ := strong_list_multi F rank noTwins (fun s ↦ b s.val) (fun a ↦ L a.val)
    fun a ↦ length a.val
  let x (a : α) : ℝ := if ha : a ∈ U then y ⟨a, ha⟩ else (L a).min' (hL a)
  have hsum (s : 𝓕) : ∑ c with s ∈ F c, y c = ∑ a ∈ s.val, x a := by
    have hfilter : ({c | s ∈ F c} : Finset U) = s.val.subtype (· ∈ U) := by
      ext c
      rw [mem_filter, mem_subtype, memF]
      simp
    rw [hfilter, ← sum_filter_of_ne (p := (· ∈ U)) fun a ha _ ↦ hU s.property ha,
      ← sum_subtype_eq_sum_filter]
    exact sum_congr rfl fun c _ ↦ by simp [x, c.property]
  refine ⟨x, fun a ↦ ?_, fun s hs t ht ⟨c, hc⟩ hst ↦ ?_⟩
  · by_cases ha : a ∈ U
    · simpa [x, ha] using hy ⟨a, ha⟩
    · simpa [x, ha] using min'_mem _ (hL a)
  · obtain ⟨hcs, hct⟩ := mem_inter.mp hc
    have := h ⟨c, hU hs hcs⟩ ⟨s, hs⟩ ((memF _ _).mpr hcs) ⟨t, ht⟩ ((memF _ _).mpr hct)
      fun e ↦ hst (congrArg Subtype.val e)
    rwa [hsum, hsum] at this

/-- **Sharpness.** If `r - 1` is a prime power, some `r`-uniform hypergraph with no twins in an
edge has no strong weighting from any common list of `r(r - 1)` reals, even with zero
offsets: the flag hypergraph of a projective plane of order `r - 1`. -/
theorem strong_list_sharp {r : ℕ} (hr : IsPrimePow (r - 1)) :
    ∃ (α : Type) (_ : Fintype α) (H : Hypergraph α),
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (∀ u v, H.Adj u v → u ≠ v → ∃ e ∈ H.edgeSet, ¬(u ∈ e ↔ v ∈ e)) ∧
      ∀ S : Finset ℝ, #S ≤ r * (r - 1) →
        ¬∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ S) ∧
          ∀ u v, H.Adj u v → u ≠ v → color H x u ≠ color H x v := by
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).mp hr
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  have hK : Nat.card K = r - 1 := by rw [GaloisField.card p k hk.ne', hpk]
  have hr1 : r = Nat.card K + 1 := by
    have := hp.one_lt.trans_le (Nat.le_self_pow hk.ne' p)
    omega
  let := Fintype.ofFinite (Flag K)
  refine ⟨Flag K, inferInstance, flags K, fun e he ↦ hr1 ▸ ncard_flags K he,
    fun u v _ huv ↦ flags_separated K huv, fun S hS ⟨x, hx, h⟩ ↦ ?_⟩
  obtain ⟨u, v, hadj, huv, heq⟩ := exists_eq_color K S (by rwa [hr1, Nat.add_sub_cancel] at hS)
    x hx
  exact h u v hadj huv heq

end LittleGrasshopper.StrongWeighting
