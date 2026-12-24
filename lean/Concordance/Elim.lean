/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Verified elimination for the lifted Wirtinger relations

A small elimination procedure, run by the kernel in Lemma 4. The `55` unknowns `Y_{j,k}` of
the lifted Wirtinger relations (strands `j < 12`, slots `k < 5`, with `Y_{11} = 0`) are
expressed, relation by relation, as linear forms in ten seed values (`Y_2` and `Y_6`). Nine
relations determine all other strands; the remaining two give a `10 × 10` linear system for
the seeds, which is then reduced by fraction-free elimination. If all pivots are nonzero, the
only solution is zero.

Linear forms are stored as lists of rows (one row of ten coefficients per slot `k`), so that
the kernel can evaluate the procedure quickly. Each relation may carry a source term
`σ w_{i,k}`, with `σ` the seed value `0`; this is used when one column of the Fox matrix is
replaced.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance.Elim

open Finset

variable {R : Type*} [CommRing R]

/-! ### Rows and forms -/

/-- Entrywise combination of two rows, padding the shorter one with zeros. -/
def zw (f : R → R → R) : List R → List R → List R
  | [], l => l.map (f 0 ·)
  | a :: l, [] => f a 0 :: zw f l []
  | a :: l, b :: l' => f a b :: zw f l l'

theorem getD_zw (f : R → R → R) (hf : f 0 0 = 0) (l₁ l₂ : List R) (n : ℕ) :
    (zw f l₁ l₂).getD n 0 = f (l₁.getD n 0) (l₂.getD n 0) := by
  induction l₁ generalizing l₂ n with
  | nil =>
    simp only [zw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_nil,
      Option.getD_none]
    cases l₂[n]? <;> simp [hf]
  | cons a l ih =>
    cases l₂ with
    | nil => cases n <;> simp only [zw, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, ih]
    | cons b l' =>
      cases n <;> simp only [zw, List.getD_cons_zero, List.getD_cons_succ, ih]

/-- Row addition. -/
def vadd : List R → List R → List R := zw (· + ·)

/-- Row subtraction. -/
def vsub : List R → List R → List R := zw (· - ·)

/-- Scalar multiple of a row. -/
def vsmul (c : R) (l : List R) : List R := l.map (c * ·)

@[simp] theorem getD_vadd (l₁ l₂ : List R) (n : ℕ) :
    (vadd l₁ l₂).getD n 0 = l₁.getD n 0 + l₂.getD n 0 := getD_zw _ (add_zero 0) _ _ _

@[simp] theorem getD_vsub (l₁ l₂ : List R) (n : ℕ) :
    (vsub l₁ l₂).getD n 0 = l₁.getD n 0 - l₂.getD n 0 := getD_zw _ (sub_zero 0) _ _ _

@[simp] theorem getD_vsmul (c : R) (l : List R) (n : ℕ) :
    (vsmul c l).getD n 0 = c * l.getD n 0 := by
  simp only [vsmul, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> simp

/-- Row `k` of a form. -/
def row (x : List (List R)) (k : ℕ) : List R := x.getD k []

/-- Entry `(k, n)` of a form. -/
def ent (x : List (List R)) (k n : ℕ) : R := (row x k).getD n 0

/-- Entry `(j, k)` of a coefficient table. -/
def cf (cs : List (List R)) (j k : ℕ) : R := (cs.getD j []).getD k 0

/-- Value of a form at the seed vector `s`, in slot `k`. -/
def ev (x : List (List R)) (s : ℕ → R) (k : ℕ) : R := ∑ n ∈ range 10, ent x k n * s n

theorem ent_map_range (f : ℕ → List R) (k n : ℕ) (hk : k < 5) :
    ent ((List.range 5).map f) k n = (f k).getD n 0 := by
  simp [ent, row, List.getD_eq_getElem?_getD, List.getElem?_range hk]

@[simp] theorem ent_nil (k n : ℕ) : ent ([] : List (List R)) k n = 0 := by simp [ent, row]

@[simp] theorem ev_nil (s : ℕ → R) (k : ℕ) : ev [] s k = 0 := by simp [ev]

theorem getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) (d : β) (d' : α) {i : ℕ}
    (hi : i < l.length) : (l.map f).getD i d = f (l.getD i d') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem headD_eq_getD (l : List R) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

theorem getD_tail (l : List R) (j : ℕ) : l.tail.getD j 0 = l.getD (j + 1) 0 := by
  cases l <;> simp

/-! ### The relation steps -/

/-- The relation form `Y_a - X_g Y_a + X_a Y_b - Y_g + σ w` (one row per slot). -/
def relF (cs : List (List R)) (w : List R) (a g : ℕ) (xa xb xg : List (List R)) :
    List (List R) :=
  (List.range 5).map fun k ↦
    vadd (vsub (vadd (vsub (row xa k) (vsmul (cf cs g k) (row xa ((k + 1) % 5))))
      (vsmul (cf cs a k) (row xb ((k + 1) % 5)))) (row xg k)) [w.getD k 0]

/-- A `g`-step: `Y_g = Y_a - X_g Y_a + X_a Y_b + σ w`. -/
def gstep (cs : List (List R)) (w : List R) (a g : ℕ) (xa xb : List (List R)) :
    List (List R) :=
  relF cs w a g xa xb []

/-- A `b`-step: `Y_b = -X_a⁻¹ (Y_a - X_g Y_a - Y_g + σ w)`, with `ci` the inverse coefficients. -/
def bstep (cs ci : List (List R)) (w : List R) (a g : ℕ) (xa xg : List (List R)) :
    List (List R) :=
  let q := relF cs w a g xa [] xg
  (List.range 5).map fun k ↦ vsmul (-cf ci a ((k + 4) % 5)) (row q ((k + 4) % 5))

theorem ev_relF (cs : List (List R)) (w : List R) (a g : ℕ) (xa xb xg : List (List R))
    (s : ℕ → R) (k : ℕ) (hk : k < 5) :
    ev (relF cs w a g xa xb xg) s k = ev xa s k - cf cs g k * ev xa s ((k + 1) % 5) +
      cf cs a k * ev xb s ((k + 1) % 5) - ev xg s k + w.getD k 0 * s 0 := by
  simp only [ev, relF, ent_map_range _ _ _ hk, getD_vadd, getD_vsub, getD_vsmul]
  simp only [ent, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    cases n with
    | zero => exact absurd rfl hn
    | succ n => simp
  · simp

/-- The `i`-th lifted relation `(a, b, g)` holds for the values `Y` (with source `σ = s₀`). -/
def RelHolds (cs W : List (List R)) (Y : ℕ → ℕ → R) (s : ℕ → R) (i a b g : ℕ) : Prop :=
  ∀ k < 5, Y a k - cf cs g k * Y a ((k + 1) % 5) + cf cs a k * Y b ((k + 1) % 5) - Y g k +
    (W.getD i []).getD k 0 * s 0 = 0

/-- The form `x` represents strand `j` of `Y`. -/
def Rep (x : List (List R)) (s : ℕ → R) (Y : ℕ → ℕ → R) (j : ℕ) : Prop :=
  ∀ k < 5, ev x s k = Y j k

theorem rep_gstep {cs W : List (List R)} {Y : ℕ → ℕ → R} {s : ℕ → R} {i a b g : ℕ}
    (h : RelHolds cs W Y s i a b g) {xa xb : List (List R)} (ha : Rep xa s Y a)
    (hb : Rep xb s Y b) : Rep (gstep cs (W.getD i []) a g xa xb) s Y g := by
  intro k hk
  rw [gstep, ev_relF _ _ _ _ _ _ _ _ _ hk, ev_nil, ha k hk, ha _ (Nat.mod_lt _ (by norm_num)),
    hb _ (Nat.mod_lt _ (by norm_num))]
  linear_combination h k hk

theorem ev_bstep (cs ci : List (List R)) (w : List R) (a g : ℕ) (xa xg : List (List R))
    (s : ℕ → R) (k : ℕ) (hk : k < 5) :
    ev (bstep cs ci w a g xa xg) s k =
      -cf ci a ((k + 4) % 5) * ev (relF cs w a g xa [] xg) s ((k + 4) % 5) := by
  simp only [ev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [bstep]
  rw [ent_map_range _ _ _ hk, getD_vsmul, ent, mul_assoc]

theorem rep_bstep {cs ci W : List (List R)} {Y : ℕ → ℕ → R} {s : ℕ → R} {i a b g : ℕ}
    (h : RelHolds cs W Y s i a b g) (hinv : ∀ k < 5, cf ci a k * cf cs a k = 1)
    {xa xg : List (List R)} (ha : Rep xa s Y a) (hg : Rep xg s Y g) :
    Rep (bstep cs ci (W.getD i []) a g xa xg) s Y b := by
  intro k hk
  have hm : (k + 4) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hk' : ((k + 4) % 5 + 1) % 5 = k := by omega
  rw [ev_bstep _ _ _ _ _ _ _ _ _ hk, ev_relF _ _ _ _ _ _ _ _ _ hm, ev_nil, hk',
    ha _ hm, ha _ hk, hg _ hm]
  have hr := h _ hm
  rw [hk'] at hr
  linear_combination (-cf ci a ((k + 4) % 5)) * hr + Y b k * hinv _ hm

/-! ### Propagation through the eleven relations -/

/-- The forms of the strands `0, …, 10`. -/
structure Forms (R : Type*) where
  x0 : List (List R)
  x1 : List (List R)
  x2 : List (List R)
  x3 : List (List R)
  x4 : List (List R)
  x5 : List (List R)
  x6 : List (List R)
  x7 : List (List R)
  x8 : List (List R)
  x9 : List (List R)
  x10 : List (List R)

/-- Propagation from the seed forms `x₂`, `x₆` (and `x₁₁ = 0`) through relations
`0, 2, 7, 8, 1, 3, 6, 5, 10` (Wirtinger triples `(2,0,11)`, `(2,6,7)`, `(11,7,8)`, `(8,0,1)`,
`(1,6,5)`, `(8,2,3)`, `(6,8,9)`, `(5,10,9)`, `(10,5,4)`). -/
def forms (cs ci W x2 x6 : List (List R)) : Forms R :=
  let w := fun i ↦ W.getD i []
  let x0 := bstep cs ci (w 0) 2 11 x2 []
  let x7 := gstep cs (w 2) 2 7 x2 x6
  let x8 := gstep cs (w 7) 11 8 [] x7
  let x1 := gstep cs (w 8) 8 1 x8 x0
  let x5 := gstep cs (w 1) 1 5 x1 x6
  let x3 := gstep cs (w 3) 8 3 x8 x2
  let x9 := gstep cs (w 6) 6 9 x6 x8
  let x10 := bstep cs ci (w 5) 5 9 x5 x9
  let x4 := gstep cs (w 10) 10 4 x10 x5
  ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩

/-- The `10 × 10` residual system from relations `4` and `9` (triples `(4,11,10)`, `(9,2,1)`),
after the propagation of `forms` (written out again, which the kernel evaluates faster). -/
def resid (cs ci W x2 x6 : List (List R)) : List (List R) :=
  let w := fun i ↦ W.getD i []
  let x0 := bstep cs ci (w 0) 2 11 x2 []
  let x7 := gstep cs (w 2) 2 7 x2 x6
  let x8 := gstep cs (w 7) 11 8 [] x7
  let x1 := gstep cs (w 8) 8 1 x8 x0
  let x5 := gstep cs (w 1) 1 5 x1 x6
  let x9 := gstep cs (w 6) 6 9 x6 x8
  let x10 := bstep cs ci (w 5) 5 9 x5 x9
  let x4 := gstep cs (w 10) 10 4 x10 x5
  relF cs (w 4) 4 10 x4 [] x10 ++ relF cs (w 9) 9 1 x9 x2 x1

theorem resid_eq (cs ci W x2 x6 : List (List R)) :
    resid cs ci W x2 x6 = relF cs (W.getD 4 []) 4 10 (forms cs ci W x2 x6).x4 []
      (forms cs ci W x2 x6).x10 ++
      relF cs (W.getD 9 []) 9 1 (forms cs ci W x2 x6).x9 (forms cs ci W x2 x6).x2
      (forms cs ci W x2 x6).x1 := rfl

@[simp] theorem forms_x2 (cs ci W x2 x6 : List (List R)) : (forms cs ci W x2 x6).x2 = x2 := rfl

@[simp] theorem forms_x6 (cs ci W x2 x6 : List (List R)) : (forms cs ci W x2 x6).x6 = x6 := rfl

section Sound

variable {cs ci W : List (List R)} {Y : ℕ → ℕ → R} {s : ℕ → R}

/-- All eleven lifted relations hold. -/
structure AllRel (cs W : List (List R)) (Y : ℕ → ℕ → R) (s : ℕ → R) : Prop where
  h0 : RelHolds cs W Y s 0 2 0 11
  h1 : RelHolds cs W Y s 1 1 6 5
  h2 : RelHolds cs W Y s 2 2 6 7
  h3 : RelHolds cs W Y s 3 8 2 3
  h4 : RelHolds cs W Y s 4 4 11 10
  h5 : RelHolds cs W Y s 5 5 10 9
  h6 : RelHolds cs W Y s 6 6 8 9
  h7 : RelHolds cs W Y s 7 11 7 8
  h8 : RelHolds cs W Y s 8 8 0 1
  h9 : RelHolds cs W Y s 9 9 2 1
  h10 : RelHolds cs W Y s 10 10 5 4

theorem rep_nil (h11 : ∀ k < 5, Y 11 k = 0) : Rep [] s Y 11 := fun k hk ↦ by
  rw [ev_nil, h11 k hk]

theorem forms_sound (h : AllRel cs W Y s) (h11 : ∀ k < 5, Y 11 k = 0)
    (hinv2 : ∀ k < 5, cf ci 2 k * cf cs 2 k = 1) (hinv5 : ∀ k < 5, cf ci 5 k * cf cs 5 k = 1)
    {x2 x6 : List (List R)} (hx2 : Rep x2 s Y 2) (hx6 : Rep x6 s Y 6) :
    let F := forms cs ci W x2 x6
    Rep F.x0 s Y 0 ∧ Rep F.x1 s Y 1 ∧ Rep F.x3 s Y 3 ∧ Rep F.x4 s Y 4 ∧ Rep F.x5 s Y 5 ∧
      Rep F.x7 s Y 7 ∧ Rep F.x8 s Y 8 ∧ Rep F.x9 s Y 9 ∧ Rep F.x10 s Y 10 := by
  have r11 := rep_nil (s := s) h11
  have r0 := rep_bstep h.h0 hinv2 hx2 r11
  have r7 := rep_gstep h.h2 hx2 hx6
  have r8 := rep_gstep h.h7 r11 r7
  have r1 := rep_gstep h.h8 r8 r0
  have r5 := rep_gstep h.h1 r1 hx6
  have r3 := rep_gstep h.h3 r8 hx2
  have r9 := rep_gstep h.h6 hx6 r8
  have r10 := rep_bstep h.h5 hinv5 r5 r9
  have r4 := rep_gstep h.h10 r10 r5
  exact ⟨r0, r1, r3, r4, r5, r7, r8, r9, r10⟩

theorem length_relF (cs : List (List R)) (w : List R) (a g : ℕ) (xa xb xg : List (List R)) :
    (relF cs w a g xa xb xg).length = 5 := by
  simp [relF]

theorem ent_append_left {x y : List (List R)} (hx : x.length = 5) {i : ℕ} (hi : i < 5)
    (n : ℕ) : ent (x ++ y) i n = ent x i n := by
  simp only [ent, row, List.getD_eq_getElem?_getD, List.getElem?_append_left (hx ▸ hi)]

theorem ent_append_right {x y : List (List R)} (hx : x.length = 5) {i : ℕ} (hi : 5 ≤ i)
    (n : ℕ) : ent (x ++ y) i n = ent y (i - 5) n := by
  simp only [ent, row, List.getD_eq_getElem?_getD, List.getElem?_append_right (hx ▸ hi), hx]

theorem ev_append_left {x y : List (List R)} (hx : x.length = 5) {i : ℕ} (hi : i < 5)
    (s : ℕ → R) : ev (x ++ y) s i = ev x s i := by
  simp only [ev, ent_append_left hx hi]

theorem ev_append_right {x y : List (List R)} (hx : x.length = 5) {i : ℕ} (hi : 5 ≤ i)
    (s : ℕ → R) : ev (x ++ y) s i = ev y s (i - 5) := by
  simp only [ev, ent_append_right hx hi]

theorem resid_sound (h : AllRel cs W Y s) (h11 : ∀ k < 5, Y 11 k = 0)
    (hinv2 : ∀ k < 5, cf ci 2 k * cf cs 2 k = 1) (hinv5 : ∀ k < 5, cf ci 5 k * cf cs 5 k = 1)
    {x2 x6 : List (List R)} (hx2 : Rep x2 s Y 2) (hx6 : Rep x6 s Y 6) :
    ∀ i < 10, ev (resid cs ci W x2 x6) s i = 0 := by
  obtain ⟨-, r1, -, r4, -, -, -, r9, r10⟩ := forms_sound h h11 hinv2 hinv5 hx2 hx6
  intro i hi
  by_cases hi5 : i < 5
  · rw [resid_eq, ev_append_left (length_relF _ _ _ _ _ _ _) hi5,
      ev_relF _ _ _ _ _ _ _ _ _ hi5, r4 _ hi5, r4 _ (Nat.mod_lt _ (by norm_num)), ev_nil,
      r10 _ hi5]
    have := h.h4 i hi5
    rw [h11 _ (Nat.mod_lt _ (by norm_num))] at this
    linear_combination this
  · have hi' : i - 5 < 5 := by omega
    rw [resid_eq, ev_append_right (length_relF _ _ _ _ _ _ _) (not_lt.mp hi5),
      ev_relF _ _ _ _ _ _ _ _ _ hi', forms_x2, r9 _ hi', r9 _ (Nat.mod_lt _ (by norm_num)),
      hx2 _ (Nat.mod_lt _ (by norm_num)), r1 _ hi']
    linear_combination h.h9 _ hi'

end Sound

/-! ### Fraction-free elimination -/

/-- One step of fraction-free elimination: `M'_{ij} = M₀₀ M_{i+1,j+1} - M_{i+1,0} M_{0,j+1}`. -/
def elim : List (List R) → List (List R)
  | [] => []
  | r₀ :: rest => rest.map fun rᵢ ↦ vsub (vsmul (r₀.headD 0) rᵢ.tail) (vsmul (rᵢ.headD 0) r₀.tail)

/-- The pivots of fraction-free elimination on an `n × n` system. -/
def pivots : ℕ → List (List R) → List R
  | 0, _ => []
  | n + 1, M => ent M 0 0 :: pivots n (elim M)

theorem ent_elim (M : List (List R)) (i j : ℕ) :
    ent (elim M) i j = ent M 0 0 * ent M (i + 1) (j + 1) - ent M (i + 1) 0 * ent M 0 (j + 1) := by
  cases M with
  | nil => simp [elim]
  | cons r₀ rest =>
    simp only [elim, ent, row, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hi : i < rest.length
    · rw [getD_map_of_lt _ _ _ [] hi, getD_vsub, getD_vsmul, getD_vsmul, headD_eq_getD,
        headD_eq_getD, getD_tail, getD_tail]
    · have : rest.length ≤ i := not_lt.mp hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none this,
        Option.map_none, Option.getD_none, List.getElem?_nil]
      simp

theorem pivots_sound [IsDomain R] (N : ℕ) (M : List (List R)) (s : ℕ → R)
    (hM : ∀ i < N, ∑ n ∈ range N, ent M i n * s n = 0) (hp : ∀ p ∈ pivots N M, p ≠ 0) :
    ∀ n < N, s n = 0 := by
  induction N generalizing M s with
  | zero => intro n hn; omega
  | succ N ih =>
    have hp0 : ent M 0 0 ≠ 0 := hp _ (List.mem_cons_self ..)
    have hrow : ∀ i < N + 1, ∑ j ∈ range N, ent M i (j + 1) * s (j + 1) = -(ent M i 0 * s 0) :=
      fun i hi ↦ by
        have := hM i hi
        rw [Finset.sum_range_succ'] at this
        linear_combination this
    have hs : ∀ n < N, s (n + 1) = 0 := by
      refine ih (elim M) (fun n ↦ s (n + 1)) (fun i hi ↦ ?_)
        (fun p hp' ↦ hp p (List.mem_cons_of_mem _ hp'))
      simp only [ent_elim, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hrow (i + 1) (by omega), hrow 0 (by omega)]
      ring
    intro n hn
    cases n with
    | zero =>
      have h0 := hrow 0 (by omega)
      rw [Finset.sum_eq_zero fun j hj ↦ by rw [hs j (Finset.mem_range.mp hj), mul_zero]] at h0
      exact (mul_eq_zero.mp (neg_eq_zero.mp h0.symm)).resolve_left hp0
    | succ n => exact hs n (by omega)

end LittleGrasshopper.Concordance.Elim
