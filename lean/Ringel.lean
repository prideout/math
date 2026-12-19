/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Ringel's Conjecture for Large Trees

Ringel (1963) conjectured that the edges of `K₂ₙ₊₁` can be partitioned into `2n + 1` copies of any
tree `T` with `n` edges. Montgomery, Pokrovskiy, and Sudakov (2021) proved this for all large `n`.

This file states the theorem as `RingelForLargeTrees`, and proves the reduction to rainbow copies:
if the distance coloring of `K₂ₙ₊₁` has a rainbow copy of `T`, then the `2n + 1` cyclic translates
of that copy decompose `K₂ₙ₊₁`. The existence of rainbow copies is not formalized.
-/

@[expose] public section

open Finset SimpleGraph

namespace LittleGrasshopper

/-- The copies `T.map (f i)` of `T` decompose `G`: no two of them share an edge, and together they
have all edges of `G`. -/
def IsDecomposition {ι V W : Type*} (T : SimpleGraph V) (G : SimpleGraph W) (f : ι → V ↪ W) :
    Prop :=
  Pairwise (fun i j ↦ Disjoint (T.map (f i)) (T.map (f j))) ∧ ⨆ i, T.map (f i) = G

/-- **Ringel's conjecture for large trees** (Montgomery, Pokrovskiy, and Sudakov, 2021):
if `n` is large, then `2n + 1` copies of any tree with `n` edges decompose `K₂ₙ₊₁`. -/
def RingelForLargeTrees : Prop :=
  ∃ n₀, ∀ n ≥ n₀, ∀ T : SimpleGraph (Fin (n + 1)), T.IsTree →
    ∃ f : Fin (2 * n + 1) → Fin (n + 1) ↪ Fin (2 * n + 1), IsDecomposition T ⊤ f

/-- A copy of `T` in `ℤ/N` is rainbow if its edges have distinct cyclic lengths, i.e. if the
differences `f v - f u` over all ordered pairs of adjacent vertices are distinct. -/
def IsRainbow {V : Type*} {N : ℕ} (T : SimpleGraph V) (f : V ↪ ZMod N) : Prop :=
  ∀ ⦃u v u' v'⦄, T.Adj u v → T.Adj u' v' → f v - f u = f v' - f u' → u = u' ∧ v = v'

/-- The translates of a rainbow copy of a tree with `n` edges decompose `K₂ₙ₊₁`. -/
theorem IsRainbow.isDecomposition {n : ℕ} {T : SimpleGraph (Fin (n + 1))} (hT : T.IsTree)
    {f : Fin (n + 1) ↪ ZMod (2 * n + 1)} (hf : IsRainbow T f) :
    IsDecomposition T ⊤ fun i : ZMod (2 * n + 1) ↦ f.trans (Equiv.addRight i).toEmbedding := by
  classical
  constructor
  · intro i j hij
    rw [SimpleGraph.disjoint_left]
    intro x y hx hy
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hx
    obtain ⟨u', v', huv', hu, hv⟩ := (SimpleGraph.map_adj _ _ _ _).1 hy
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_addRight] at hu hv
    have h : f v - f u = f v' - f u' := by
      rw [← add_sub_add_right_eq_sub (f v) (f u) i, ← hu, ← hv, add_sub_add_right_eq_sub]
    obtain ⟨rfl, -⟩ := hf huv huv' h
    exact hij (add_left_cancel hu).symm
  · -- Each of the `2n` nonzero differences occurs at one of the `2n` ordered pairs.
    let g : T.Dart → {d : ZMod (2 * n + 1) // d ≠ 0} := fun d ↦
      ⟨f d.snd - f d.fst, sub_ne_zero.2 (f.injective.ne d.adj.ne')⟩
    have hg : Function.Injective g := fun a b hab ↦ by
      obtain ⟨h₁, h₂⟩ := hf a.adj b.adj (congrArg Subtype.val hab)
      exact SimpleGraph.Dart.ext _ _ (Prod.ext h₁ h₂)
    have hcard : Fintype.card T.Dart = Fintype.card {d : ZMod (2 * n + 1) // d ≠ 0} := by
      have h := hT.card_edgeFinset
      rw [Fintype.card_fin] at h
      rw [T.dart_card_eq_twice_card_edges, Fintype.card_subtype_compl, ZMod.card,
        Fintype.card_subtype_eq]
      lia
    have hsurj := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hcard⟩).2
    ext x y
    simp only [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    refine ⟨fun ⟨_, h⟩ ↦ h.ne, fun hxy ↦ ?_⟩
    obtain ⟨d, hd⟩ := hsurj ⟨y - x, sub_ne_zero.2 hxy.symm⟩
    have hd' : f d.snd - f d.fst = y - x := congrArg Subtype.val hd
    refine ⟨x - f d.fst, (SimpleGraph.map_adj _ _ _ _).2 ⟨d.fst, d.snd, d.adj, ?_, ?_⟩⟩
    · simp
    · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_addRight]
      linear_combination hd'

/-- Ringel's conjecture for large trees follows from the existence of rainbow copies. -/
theorem ringelForLargeTrees_of_rainbow
    (h : ∃ n₀, ∀ n ≥ n₀, ∀ T : SimpleGraph (Fin (n + 1)), T.IsTree →
      ∃ f : Fin (n + 1) ↪ ZMod (2 * n + 1), IsRainbow T f) :
    RingelForLargeTrees := by
  obtain ⟨n₀, h⟩ := h
  refine ⟨n₀, fun n hn T hT ↦ ?_⟩
  obtain ⟨f, hf⟩ := h n hn T hT
  exact ⟨_, hf.isDecomposition hT⟩

end LittleGrasshopper
