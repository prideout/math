/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Elim
public import Concordance.Fox
public import Concordance.Reduction
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Running the elimination on the Fox matrix over `L`

The checker `check ex W x₂` runs the elimination of `Concordance.Elim` on the Fox matrix
`F(φ, r)` over `L`, with phases `φ_{j,k} = z^{ex(j,k)}`. If it succeeds, the only solution of
`F(φ, r) y + σ w = 0` with `y_{(2,0)}` either free (`x₂ = X2`, `w = 0`) or replaced by `σ`
(`x₂ = X2'`) is zero (`fox_mulVec_eq_zero`).
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

open Matrix Elim

/-- `x ^ e` by repeated squaring, with `f` rounds of fuel. -/
def bpow {R : Type*} [CommRing R] (x : R) : ℕ → ℕ → R
  | 0, _ => 1
  | f + 1, e => if e = 0 then 1 else
      let y := bpow (x * x) f (e / 2)
      if e % 2 = 0 then y else x * y

theorem bpow_eq {R : Type*} [CommRing R] (x : R) (f e : ℕ) (he : e < 2 ^ f) :
    bpow x f e = x ^ e := by
  induction f generalizing x e with
  | zero => simp at he; simp [bpow, he]
  | succ f ih =>
    simp only [bpow]
    split_ifs with h0 h2
    · simp [h0]
    · rw [ih _ _ (by rw [pow_succ] at he; omega), ← pow_two, ← pow_mul]
      congr 1
      omega
    · rw [ih _ _ (by rw [pow_succ] at he; omega), ← pow_two, ← pow_mul, ← pow_succ']
      congr 1
      omega

/-- `r⁻¹ = 1344 + 40ι`. -/
def rinv : L := ⟨1344, 40⟩

theorem rinv_mul_r : rinv * r = 1 := by decide +kernel

/-- A table from a function. -/
def tab {R : Type*} (m n : ℕ) (f : ℕ → ℕ → R) : List (List R) :=
  (List.range m).map fun i ↦ (List.range n).map (f i)

theorem cf_tab {R : Type*} [CommRing R] (m n : ℕ) (f : ℕ → ℕ → R) {i k : ℕ} (hi : i < m)
    (hk : k < n) : cf (tab m n f) i k = f i k := by
  simp [cf, tab, List.getD_eq_getElem?_getD, List.getElem?_range hi, List.getElem?_range hk]

/-- The coefficients `z^{ex(j,k)}` times the factor of `S` (`r` in row `4`). -/
def coeffs (ex : ℕ → ℕ → ℕ) : List (List L) :=
  tab 12 5 fun j k ↦ bpow z 10 (ex j k) * (if k = 4 then r else 1)

/-- Their inverses. -/
def coeffsInv (ex : ℕ → ℕ → ℕ) : List (List L) :=
  tab 12 5 fun j k ↦ bpow z 10 (701 - ex j k) * (if k = 4 then rinv else 1)

/-- Seed form of strand `2`. -/
def X2 : List (List L) := tab 5 10 fun k n ↦ if n = k then 1 else 0

/-- Seed form of strand `2` with entry `(2, 0)` replaced by the source coefficient `σ`. -/
def X2' : List (List L) := tab 5 10 fun k n ↦ if n = k ∧ k ≠ 0 then 1 else 0

/-- Seed form of strand `6`. -/
def X6 : List (List L) := tab 5 10 fun k n ↦ if n = k + 5 then 1 else 0

/-- The checker: all pivots of the residual system are nonzero. -/
def check (ex : ℕ → ℕ → ℕ) (W x2 : List (List L)) : Bool :=
  (pivots 10 (resid (coeffs ex) (coeffsInv ex) W x2 X6)).all (· ≠ 0)

/-- A vector on `Fin 11 × Fin 5`, read with natural-number indices. -/
def Yof (y : Fin 11 × Fin 5 → L) (j k : ℕ) : L :=
  if h : j < 11 ∧ k < 5 then y (⟨j, h.1⟩, ⟨k, h.2⟩) else 0

theorem ev_tab (f : ℕ → ℕ → L) (s : ℕ → L) {k : ℕ} (hk : k < 5) :
    ev (tab 5 10 f) s k = ∑ n ∈ Finset.range 10, f k n * s n := by
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  change cf (tab 5 10 f) k n * s n = _
  rw [cf_tab _ _ _ hk (Finset.mem_range.mp hn)]

section Bridge

variable (ex : ℕ → ℕ → ℕ) (φ : Fin 12 → Fin 5 → L) (hφ : ∀ j k, φ j k = z ^ ex j k)
  (hex : ∀ j < 12, ∀ k < 5, ex j k ≤ 701)

include hφ hex in
theorem cf_coeffs (j : Fin 12) (k : Fin 5) : cf (coeffs ex) j k = φ j k * sfac r k := by
  rw [coeffs, cf_tab _ _ _ j.isLt k.isLt,
    bpow_eq _ _ _ (by have := hex j j.isLt k k.isLt; omega), hφ]
  congr 1
  simp [sfac, Fin.ext_iff]

include hex in
theorem cf_inv (j : ℕ) (hj : j < 12) (k : ℕ) (hk : k < 5) :
    cf (coeffsInv ex) j k * cf (coeffs ex) j k = 1 := by
  have h7 : 701 < 2 ^ 10 := by norm_num
  rw [coeffs, coeffsInv, cf_tab _ _ _ hj hk, cf_tab _ _ _ hj hk, bpow_eq _ _ _ (by omega),
    bpow_eq _ _ _ (by have := hex j hj k hk; omega)]
  have h := hex j hj k hk
  have hz : z ^ (701 - ex j k) * z ^ ex j k = 1 := by
    rw [← pow_add, Nat.sub_add_cancel h, z_pow]
  split_ifs
  · rw [mul_mul_mul_comm, hz, rinv_mul_r, one_mul]
  · rw [mul_one, mul_one, hz]

theorem Yof_eq (y : Fin 11 × Fin 5 → L) (j : Fin 12) (k : Fin 5) :
    Yof y j k = extend y j k := by
  simp only [Yof, extend, k.isLt, and_true]

theorem Yof_succ (y : Fin 11 × Fin 5 → L) (j : Fin 12) (k : Fin 5) :
    Yof y j (((k : ℕ) + 1) % 5) = extend y j (k + 1) := by
  rw [← Yof_eq, Fin.val_add]
  simp

theorem ev_eq_zero {x : List (List L)} {s : ℕ → L} (hs : ∀ n < 10, s n = 0) (k : ℕ) :
    ev x s k = 0 :=
  Finset.sum_eq_zero fun n hn ↦ by rw [hs n (Finset.mem_range.mp hn), mul_zero]

include hφ hex in
/-- The bridge: a solution of `F(φ, r) y + σ w = 0` satisfies the eleven relations of the
elimination, and the checker forces it to vanish. -/
theorem core (W x2 : List (List L)) (hchk : check ex W x2 = true) (y : Fin 11 × Fin 5 → L)
    (σ : L) (wv : Fin 11 × Fin 5 → L) (h : fox φ r *ᵥ y + σ • wv = 0) (s : ℕ → L)
    (hW : ∀ (i : Fin 11) (k : Fin 5), (W.getD i []).getD k 0 * s 0 = σ * wv (i, k))
    (hx2 : Rep x2 s (Yof y) 2) (hx6 : ∀ k < 5, s (k + 5) = Yof y 6 k) :
    (∀ n < 10, s n = 0) ∧ y = 0 := by
  have hrel : ∀ i : Fin 11, RelHolds (coeffs ex) W (Yof y) s i (ta i) (tb i) (tg i) := by
    intro i k hk
    have := congrFun h (i, ⟨k, hk⟩)
    rw [Pi.add_apply, fox_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have hk' : (k : ℕ) = ((⟨k, hk⟩ : Fin 5) : ℕ) := rfl
    rw [hk', cf_coeffs ex φ hφ hex, cf_coeffs ex φ hφ hex, Yof_eq, Yof_eq, Yof_succ, Yof_succ,
      hW]
    rw [relV] at this
    linear_combination this
  have hall : AllRel (coeffs ex) W (Yof y) s :=
    ⟨hrel 0, hrel 1, hrel 2, hrel 3, hrel 4, hrel 5, hrel 6, hrel 7, hrel 8, hrel 9, hrel 10⟩
  have h11 : ∀ k < 5, Yof y 11 k = 0 := fun k _ ↦ by simp [Yof]
  have hi2 := fun k hk ↦ cf_inv ex hex 2 (by norm_num) k hk
  have hi5 := fun k hk ↦ cf_inv ex hex 5 (by norm_num) k hk
  have hx6' : Rep X6 s (Yof y) 6 := fun k hk ↦ by
    rw [X6, ev_tab _ _ hk, ← hx6 k hk]
    simp [Finset.sum_ite_eq', show k + 5 < 10 by omega]
  have hres := resid_sound hall h11 hi2 hi5 hx2 hx6'
  have hs : ∀ n < 10, s n = 0 := by
    refine pivots_sound 10 _ s hres fun p hp ↦ ?_
    have := List.all_eq_true.mp hchk p hp
    simpa using this
  refine ⟨hs, ?_⟩
  obtain ⟨r0, r1, r3, r4, r5, r7, r8, r9, r10⟩ := forms_sound hall h11 hi2 hi5 hx2 hx6'
  funext ⟨j, k⟩
  have e : y (j, k) = Yof y j k := by simp [Yof, j.isLt, k.isLt]
  rw [e, Pi.zero_apply]
  fin_cases j
  · rw [← r0 _ k.isLt, ev_eq_zero hs]
  · rw [← r1 _ k.isLt, ev_eq_zero hs]
  · rw [← hx2 _ k.isLt, ev_eq_zero hs]
  · rw [← r3 _ k.isLt, ev_eq_zero hs]
  · rw [← r4 _ k.isLt, ev_eq_zero hs]
  · rw [← r5 _ k.isLt, ev_eq_zero hs]
  · rw [← hx6 _ k.isLt, hs _ (by omega)]
  · rw [← r7 _ k.isLt, ev_eq_zero hs]
  · rw [← r8 _ k.isLt, ev_eq_zero hs]
  · rw [← r9 _ k.isLt, ev_eq_zero hs]
  · rw [← r10 _ k.isLt, ev_eq_zero hs]

include hφ hex in
/-- If the checker succeeds with seeds `X2`, `X6`, then `det F(φ, r) ≠ 0`. -/
theorem det_fox_ne_zero (hchk : check ex [] X2 = true) : (fox φ r).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hFv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let s : ℕ → L := fun n ↦ if n < 5 then Yof v 2 n else Yof v 6 (n - 5)
  refine hv (core ex φ hφ hex [] X2 hchk v 0 0 (by simpa using hFv) s (fun i k ↦ by simp)
    (fun k hk ↦ ?_) (fun k hk ↦ ?_)).2
  · rw [X2, ev_tab _ _ hk, Finset.sum_eq_single k (fun n _ hn ↦ by simp [hn])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    simp [s, hk]
  · simp [s]

/-- The column of the Fox matrix that is replaced: strand `2`, slot `0`. -/
def j0 : Fin 11 × Fin 5 := (2, 0)

include hφ hex in
/-- If the checker succeeds with seeds `X2'`, `X6` and source `W = w`, then the Fox matrix with
column `(2, 0)` replaced by `w` is nonsingular. -/
theorem det_updateCol_ne_zero (W : List (List L)) (wv : Fin 11 × Fin 5 → L)
    (hW : ∀ (i : Fin 11) (k : Fin 5), cf W i k = wv (i, k)) (hchk : check ex W X2' = true) :
    ((fox φ r).updateCol j0 wv).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hFv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [updateCol_mulVec] at hFv
  set v' := Function.update v j0 0 with hv'
  let s : ℕ → L := fun n ↦ if n = 0 then v j0 else if n < 5 then Yof v' 2 n else Yof v' 6 (n - 5)
  have hv'0 : Yof v' 2 0 = 0 := by simp [Yof, hv', j0]
  have hx2 : Rep X2' s (Yof v') 2 := fun k hk ↦ by
    rw [X2', ev_tab _ _ hk]
    by_cases hk0 : k = 0
    · subst hk0
      simp [hv'0]
    · rw [Finset.sum_eq_single k (fun n _ hn ↦ by simp [hn])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      simp [s, hk, hk0]
  obtain ⟨hs, hy⟩ := core ex φ hφ hex W X2' hchk v' (v j0) wv hFv s
    (fun i k ↦ by rw [show (W.getD i []).getD k 0 = cf W i k from rfl, hW]; simp [s, mul_comm])
    hx2 (fun k hk ↦ by simp [s])
  apply hv
  funext q
  by_cases hq : q = j0
  · rw [hq]
    simpa [s] using hs 0 (by norm_num)
  · have := congrFun hy q
    simpa [hv', Function.update_apply, hq] using this

end Bridge

/-- The strand vector `u` of `U₀`. -/
def uL : List ℕ := [116, 674, 566, 539, 540, 541, 650, 681, 6, 2, 1, 0]

/-- The strand vector `v` of `V₀`. -/
def vL : List ℕ := [526, 26, 135, 161, 162, 163, 55, 168, 141, 2, 1, 0]

/-- Exponents of the character `s · U₀`: `s u_j α^k mod 701`. -/
def exU (s j k : ℕ) : ℕ := s * uL.getD j 0 * 210 ^ k % 701

/-- Exponents of the character `s · V₀`: `s v_j β^k mod 701`. -/
def exV (s j k : ℕ) : ℕ := s * vL.getD j 0 * 464 ^ k % 701

/-- The least positive representatives of the cosets of `H = ⟨210⟩` in `𝔽₇₀₁ˣ`, other than `1`:
first part. -/
def reps1 : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29,
   30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 58,
   60, 61, 63, 64, 69, 70, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 90]

/-- Second part. -/
def reps2 : List ℕ :=
  [91, 92, 93, 94, 96, 98, 101, 102, 104, 105, 106, 108, 113, 116, 120, 123, 125, 126, 128, 129,
   131, 138, 140, 141, 145, 146, 148, 149, 152, 153, 156, 160, 161, 163, 169, 170, 172, 173, 179,
   185, 193, 196, 202, 203, 208, 212, 216, 219, 225, 226, 235, 240, 247, 249, 250, 256, 259, 273,
   279, 282, 290, 303, 306, 312, 359, 370, 423, 447, 480]

/-- All `140` least positive coset representatives. -/
def reps : List ℕ := 1 :: (reps1 ++ reps2)

section Poly

open Polynomial

/-- The polynomial Fox determinant evaluated at `r` is the determinant at `t = r`. -/
theorem eval_det_fox (φ : Fin 12 → Fin 5 → L) :
    (fox (fun j k ↦ C (φ j k)) X).det.eval r = (fox φ r).det := by
  rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, fox_map]
  simp

theorem bpow_ex (ex : ℕ → ℕ → ℕ) (hex : ∀ j < 12, ∀ k < 5, ex j k ≤ 701) :
    (fun (j : Fin 12) (k : Fin 5) ↦ bpow z 10 (ex j k)) =
      fun (j : Fin 12) (k : Fin 5) ↦ z ^ ex j k := by
  funext j k
  exact bpow_eq _ _ _ (by have := hex j j.isLt k k.isLt; omega)

/-- If the checker succeeds, `t = r` is not a root of the polynomial Fox determinant. -/
theorem mult_zero_of_check (ex : ℕ → ℕ → ℕ) (hex : ∀ j < 12, ∀ k < 5, ex j k ≤ 701)
    (hchk : check ex [] X2 = true) :
    (fox (fun (j : Fin 12) (k : Fin 5) ↦ C (z ^ ex j k)) X).det ≠ 0 ∧
      rootMultiplicity r (fox (fun (j : Fin 12) (k : Fin 5) ↦ C (z ^ ex j k)) X).det = 0 := by
  have h := det_fox_ne_zero ex (fun (j : Fin 12) (k : Fin 5) ↦ z ^ ex j k) (fun _ _ ↦ rfl) hex
    hchk
  rw [← eval_det_fox] at h
  exact ⟨fun h0 ↦ h (by rw [h0, eval_zero]), rootMultiplicity_eq_zero h⟩

/-- If `y₀` spans the kernel at `t = r` (normalised at `(2, 0)`) and the checker succeeds with
column `(2, 0)` replaced, then `t = r` is a simple root of the polynomial Fox determinant. -/
theorem mult_one_of_check (ex : ℕ → ℕ → ℕ) (hex : ∀ j < 12, ∀ k < 5, ex j k ≤ 701)
    (y0 : Fin 11 × Fin 5 → L)
    (hy0 : ∀ (i : Fin 11) (k : Fin 5),
      relV (fun (j : Fin 12) (k : Fin 5) ↦ bpow z 10 (ex j k)) r (extend y0) i k = 0)
    (hj0 : y0 j0 = 1) (W : List (List L))
    (hW : ∀ (i : Fin 11) (k : Fin 5),
      cf W i k = dRelV (fun (j : Fin 12) (k : Fin 5) ↦ bpow z 10 (ex j k)) (extend y0) i k)
    (hchk : check ex W X2' = true) :
    (fox (fun (j : Fin 12) (k : Fin 5) ↦ C (z ^ ex j k)) X).det ≠ 0 ∧
      rootMultiplicity r (fox (fun (j : Fin 12) (k : Fin 5) ↦ C (z ^ ex j k)) X).det = 1 := by
  rw [bpow_ex ex hex] at hy0 hW
  set φ : Fin 12 → Fin 5 → L := fun j k ↦ z ^ ex j k
  set A := fox (fun j k ↦ C (φ j k)) X
  set x : Fin 11 × Fin 5 → L[X] := fun q ↦ C (y0 q)
  set wv : Fin 11 × Fin 5 → L := fun q ↦ dRelV φ (extend y0) q.1 q.2
  set w : Fin 11 × Fin 5 → L[X] := fun q ↦ C (wv q)
  have hA : A *ᵥ x = (X - C r) • w := by
    funext ⟨i, k⟩
    rw [fox_mulVec, Pi.smul_apply, smul_eq_mul]
    have e1 : extend x = fun j l ↦ C (extend y0 j l) := funext₂ (extend_map C y0)
    have h0 := relV_eq φ r (extend y0) i k
    rw [hy0 i k] at h0
    rw [e1, relV_eq, show (0 : L[X]) = C 0 from (map_zero C).symm, relV_map, dRelV_map]
    simp only [w, wv]
    rw [show relV φ 0 (extend y0) i k = -(r * dRelV φ (extend y0) i k) by
      linear_combination -h0]
    simp only [map_neg, map_mul]
    ring
  have hx : x j0 = 1 := by simp [x, hj0]
  have hdet := det_eq_mul_det_updateCol A j0 x w hx (X - C r) hA
  set Q := (A.updateCol j0 w).det
  have hQ : ¬ IsRoot Q r := by
    have : Q.eval r = ((fox φ r).updateCol j0 wv).det := by
      rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_updateCol,
        fox_map]
      simp [w, Function.comp_def]
    rw [IsRoot, this]
    exact det_updateCol_ne_zero ex φ (fun _ _ ↦ rfl) hex W wv (fun i k ↦ hW i k) hchk
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQ (by rw [h0]; simp)
  have hp : A.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (X_sub_C_ne_zero r) hQ0
  refine ⟨hp, ?_⟩
  rw [hdet, rootMultiplicity_mul (hdet ▸ hp), rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero hQ]

end Poly

end LittleGrasshopper.Concordance
