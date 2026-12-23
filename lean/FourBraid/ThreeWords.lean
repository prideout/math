/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Basic
import Mathlib.Tactic.Group

/-!
# Three-braid normal forms for the second derivative test

We need only existence up to conjugacy. Take the group of words modulo the braid
relations, retaining precisely the data needed to transport a closed braid through
the computation. Write a word in the half twist and the rotation, extract the
central full twists and choose a shortest cyclic representative.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

abbrev Word (n : ℕ) := List (Fin n × Bool)

namespace Word

variable {n : ℕ}

def back (u : Word n) : Word n := u.reverse.map fun g ↦ (g.1, !g.2)

def copies (u : Word n) (m : ℕ) : Word n := (List.replicate m u).flatten

def power (u : Word n) : ℤ → Word n
  | .ofNat m => copies u m
  | .negSucc m => copies (back u) (m + 1)

def exp (u : Word n) : ℤ := writhe ⟨n, u⟩

def perm (u : Word n) : Equiv.Perm (Fin (n + 1)) := braidPerm ⟨n, u⟩

@[simp] theorem back_append (u v : Word n) : back (u ++ v) = back v ++ back u := by
  simp [back]

@[simp] theorem back_back (u : Word n) : back (back u) = u := by
  simp [back, List.map_reverse, Function.comp_def]

@[simp] theorem copies_zero (u : Word n) : copies u 0 = [] := rfl

@[simp] theorem copies_succ (u : Word n) (m : ℕ) :
    copies u (m + 1) = u ++ copies u m := by simp [copies, List.replicate_succ]

@[simp] theorem exp_nil : exp ([] : Word n) = 0 := rfl

@[simp] theorem exp_append (u v : Word n) : exp (u ++ v) = exp u + exp v := writhe_append u v

@[simp] theorem exp_back (u : Word n) : exp (back u) = -exp u := by
  induction u with
  | nil => simp [back]
  | cons g u ih =>
    change exp (back ([g] ++ u)) = -exp ([g] ++ u)
    rw [back_append, exp_append, exp_append, ih]
    obtain ⟨i, s⟩ := g
    cases s <;> simp [back, exp, writhe]

@[simp] theorem exp_copies (u : Word n) (m : ℕ) : exp (copies u m) = m * exp u := by
  induction m with
  | zero => simp
  | succ m ih => rw [copies_succ, exp_append, ih]; push_cast; ring

@[simp] theorem exp_power (u : Word n) (k : ℤ) : exp (power u k) = k * exp u := by
  cases k <;> simp [power, Int.negSucc_eq]; ring

@[simp] theorem perm_nil : perm ([] : Word n) = 1 := rfl

@[simp] theorem perm_append (u v : Word n) : perm (u ++ v) = perm u * perm v := by
  simp [perm, braidPerm]

@[simp] theorem perm_back (u : Word n) : perm (back u) = (perm u)⁻¹ := by
  induction u with
  | nil => simp [back]
  | cons g u ih =>
    change perm (back ([g] ++ u)) = (perm ([g] ++ u))⁻¹
    rw [back_append, perm_append, perm_append, ih]
    simp [back, perm, braidPerm]

@[simp] theorem perm_copies (u : Word n) (m : ℕ) : perm (copies u m) = perm u ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [copies_succ, perm_append, ih, pow_succ']

@[simp] theorem perm_power (u : Word n) (k : ℤ) : perm (power u k) = perm u ^ k := by
  cases k with
  | ofNat m => simp [power]
  | negSucc m =>
    rw [power, perm_copies, perm_back, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast,
      inv_pow]

theorem rotate (u v : Word n) : MarkovEquiv ⟨n, u ++ v⟩ ⟨n, v ++ u⟩ := by
  induction u generalizing v with
  | nil => simp only [List.nil_append, List.append_nil]; exact .refl _
  | cons g u ih =>
    refine .trans _ _ _ (.rel _ _ (.conjugate g (u ++ v))) ?_
    simpa only [MarkovEquiv, List.append_assoc, List.singleton_append] using ih (v ++ [g])

end Word

namespace Three

open Word

abbrev W := Word 2

/-- Equality in every braid context preserves the permutation and the closed link.
This suffices for using the group laws without a separate presentation theorem. -/
def ctx : Con (FreeMonoid (Fin 2 × Bool)) where
  r u v := perm u.toList = perm v.toList ∧ ∀ a b : W,
    MarkovEquiv ⟨2, a ++ u.toList ++ b⟩ ⟨2, a ++ v.toList ++ b⟩
  iseqv := {
    refl := fun _ ↦ ⟨rfl, fun _ _ ↦ .refl _⟩
    symm := fun h ↦ ⟨h.1.symm, fun a b ↦ .symm _ _ (h.2 a b)⟩
    trans := fun h g ↦ ⟨h.1.trans g.1, fun a b ↦ .trans _ _ _ (h.2 a b) (g.2 a b)⟩
  }
  mul' := by
    intro u v s t h g
    constructor
    · simp only [FreeMonoid.toList_mul, perm_append, h.1, g.1]
    · intro a b
      have h₁ := h.2 a (s.toList ++ b)
      have h₂ := g.2 (a ++ v.toList) b
      simp only [FreeMonoid.toList_mul, List.append_assoc] at h₁ h₂ ⊢
      exact .trans _ _ _ h₁ h₂

abbrev G := ctx.Quotientˣ

def cl (u : W) : ctx.Quotient := ctx.mk' (FreeMonoid.ofList u)

theorem cl_eq {u v : W} : cl u = cl v ↔ perm u = perm v ∧ ∀ a b : W,
    MarkovEquiv ⟨2, a ++ u ++ b⟩ ⟨2, a ++ v ++ b⟩ :=
  ctx.eq (a := FreeMonoid.ofList u) (b := FreeMonoid.ofList v)

@[simp] theorem cl_append (u v : W) : cl (u ++ v) = cl u * cl v := by
  rw [cl, FreeMonoid.ofList_append, map_mul]; rfl

@[simp] theorem cl_nil : cl [] = 1 := rfl

theorem cl_cancel (i : Fin 2) (s : Bool) : cl [(i, s)] * cl [(i, !s)] = 1 := by
  rw [← cl_append, ← cl_nil, cl_eq]
  constructor
  · simp [perm, braidPerm]
  · intro a b
    simpa using (show MarkovEquiv ⟨2, a ++ (i, s) :: (i, !s) :: b⟩ ⟨2, a ++ b⟩ from
      .rel _ _ (.cancel a b i s))

theorem cl_back (u : W) : cl u * cl (back u) = 1 := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    obtain ⟨i, s⟩ := g
    change cl ([(i, s)] ++ u) * cl (back ([(i, s)] ++ u)) = 1
    rw [back_append, cl_append, cl_append, ← mul_assoc, mul_assoc _ (cl u), ih, mul_one]
    exact cl_cancel i s

def rep (u : W) : G := ⟨cl u, cl (back u), cl_back u, by simpa using cl_back (back u)⟩

@[simp] theorem rep_nil : rep [] = 1 := by apply Units.ext; exact cl_nil

@[simp] theorem rep_append (u v : W) : rep (u ++ v) = rep u * rep v := by
  apply Units.ext; exact cl_append u v

@[simp] theorem rep_back (u : W) : rep (back u) = (rep u)⁻¹ := by apply Units.ext; rfl

@[simp] theorem rep_copies (u : W) (m : ℕ) : rep (copies u m) = rep u ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [copies_succ, rep_append, ih, pow_succ']

@[simp] theorem rep_power (u : W) (k : ℤ) : rep (power u k) = rep u ^ k := by
  cases k with
  | ofNat m => simp [power]
  | negSucc m =>
    rw [power, rep_copies, rep_back, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast,
      inv_pow]

theorem rep_surjective (g : G) : ∃ u, rep u = g := by
  obtain ⟨u, hu⟩ := ctx.mk'_surjective g.val
  exact ⟨u.toList, Units.ext hu⟩

theorem rep_equal {u v : W} (h : rep u = rep v) :
    perm u = perm v ∧ MarkovEquiv ⟨2, u⟩ ⟨2, v⟩ := by
  obtain ⟨e, m⟩ := cl_eq.mp (show cl u = cl v from congrArg Units.val h)
  exact ⟨e, by simpa using m [] []⟩

theorem close_conj {u v : W} (h : IsConj (rep u) (rep v)) (hk : IsKnot ⟨2, u⟩) :
    MarkovEquiv ⟨2, u⟩ ⟨2, v⟩ ∧ IsKnot ⟨2, v⟩ := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  obtain ⟨a, rfl⟩ := rep_surjective g
  obtain ⟨e, m⟩ := rep_equal (show rep (a ++ u ++ back a) = rep v by simpa [mul_assoc] using hg)
  constructor
  · have h₁ : rep (u ++ (back a ++ a)) = rep u := by simp
    have h₂ := rotate a (u ++ back a)
    simp only [List.append_assoc] at h₂ m
    exact .trans _ _ _ (.symm _ _ (rep_equal h₁).2) (.trans _ _ _ (.symm _ _ h₂) m)
  · simp only [perm_append, perm_back] at e
    change ∀ i j, ∃ k : ℕ, (perm v ^ k) i = j
    rw [← e]
    intro i j
    obtain ⟨k, hk'⟩ := hk ((perm a)⁻¹ i) ((perm a)⁻¹ j)
    refine ⟨k, ?_⟩
    rw [conj_pow]
    change perm a ((perm u ^ k) ((perm a)⁻¹ i)) = j
    rw [show (perm u ^ k) ((perm a)⁻¹ i) = (perm a)⁻¹ j from hk']
    simp

def rot : W := [(0, true), (1, true)]
def half : W := rot ++ [(0, true)]
def full : W := rot ++ rot ++ rot
def lr (s : Bool) : W := if s then [(0, true)] else [(1, false)]
def letters (v : List Bool) : W := v.flatMap lr

def c : G := rep rot
def h : G := rep half
def z : G := rep full

theorem h_eq : h = rep ([(1, true)] ++ rot) := by
  apply Units.ext
  apply cl_eq.mpr
  constructor
  · decide
  · intro a b
    simpa [half, rot, MarkovEquiv] using
      (Relation.EqvGen.rel _ _ (MarkovStep.braid a b 0 1 rfl))

theorem c_cube : c ^ 3 = z := by
  simp only [c, z, full, rep_append, pow_succ, pow_zero, one_mul]

theorem h_sq : h ^ 2 = z := by
  rw [sq, h_eq]
  have e : rep ([(1, true)] ++ rot) = rep (rot ++ [(0, true)]) := h_eq.symm
  rw [e, ← show h = rep (rot ++ [(0, true)]) from rfl]
  conv => lhs; rhs; rw [h_eq]
  rw [show h = rep half from rfl, ← rep_append]
  rfl

theorem zh : Commute z h := h_sq ▸ (Commute.refl h).pow_left 2
theorem zc : Commute z c := c_cube ▸ (Commute.refl c).pow_left 3

theorem lr_true : rep (lr true) = c⁻¹ * h := by
  change rep [(0, true)] = c⁻¹ * rep (rot ++ [(0, true)])
  rw [rep_append, ← show c = rep rot from rfl, inv_mul_cancel_left]

theorem lr_false : rep (lr false) = c * h⁻¹ := by
  rw [h_eq, rep_append, mul_inv_rev, ← show c = rep rot from rfl, mul_inv_cancel_left]
  exact rep_back [(1, true)]

theorem letter_pair (s : Bool) :
    (if s then c⁻¹ else c) * h = z ^ (if s then (0 : ℤ) else 1) * rep (lr s) := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, lr_false, zpow_one]
    rw [← mul_assoc, zc.eq, mul_assoc, ← h_sq]
    group
  · simp [lr_true]

theorem z_all (g : G) : Commute z g := by
  obtain ⟨u, rfl⟩ := rep_surjective g
  induction u with
  | nil => simp
  | cons a u ih =>
    change Commute z (rep ([a] ++ u))
    rw [rep_append]
    refine Commute.mul_right ?_ ih
    obtain ⟨i, s⟩ := a
    have l : Commute z (rep (lr true)) := lr_true.symm ▸ zc.inv_right.mul_right zh
    have r : Commute z (rep (lr false)) := lr_false.symm ▸ zc.mul_right zh.inv_right
    fin_cases i <;> cases s
    · exact (rep_back (lr true)).symm ▸ l.inv_right
    · exact l
    · exact r
    · exact (rep_back (lr false)).symm ▸ r.inv_right

/-- A half twist or a rotation with either exponent. -/
inductive Token
  | H
  | C (left : Bool)

open Token

def token : Token → G
  | H => h
  | C b => if b then c⁻¹ else c

def ev (l : List Token) : G := (l.map token).prod

@[simp] theorem ev_nil : ev [] = 1 := rfl

@[simp] theorem ev_cons (a : Token) (l : List Token) : ev (a :: l) = token a * ev l := rfl

@[simp] theorem ev_append (u v : List Token) : ev (u ++ v) = ev u * ev v := by
  simp [ev]

theorem tokens (u : W) : ∃ k : ℤ, ∃ v, rep u = z ^ k * ev v := by
  induction u with
  | nil => exact ⟨0, [], by simp⟩
  | cons a u ih =>
    have atom : ∃ k : ℤ, ∃ v, rep [a] = z ^ k * ev v := by
      obtain ⟨i, s⟩ := a
      fin_cases i <;> cases s
      · refine ⟨-1, [H, C false], ?_⟩
        change rep (back (lr true)) = _
        rw [rep_back, lr_true]
        simp only [token, ev_cons, ev_nil, Bool.false_eq_true, ↓reduceIte, mul_one, ← h_sq]
        group
      · exact ⟨0, [C true, H], by simpa [token, lr] using lr_true⟩
      · refine ⟨-1, [C false, H], ?_⟩
        change rep (lr false) = _
        simp only [token, ev_cons, ev_nil, Bool.false_eq_true, ↓reduceIte, mul_one, lr_false]
        rw [← mul_assoc, (zc.zpow_left (-1)).eq, mul_assoc, ← h_sq]; group
      · refine ⟨0, [H, C true], ?_⟩
        change rep (back (lr false)) = _
        simp [rep_back, lr_false, token]
    obtain ⟨j, v, hv⟩ := atom
    obtain ⟨k, w, hw⟩ := ih
    refine ⟨j + k, v ++ w, ?_⟩
    change rep ([a] ++ u) = _
    rw [rep_append, hv, hw, zpow_add, ev_append, mul_assoc, ← mul_assoc (ev v),
      ((z_all (ev v)).zpow_left k).symm.eq, mul_assoc, mul_assoc]

/-- Minimal token count after taking out powers of the full twist. -/
def Minimal (a : G) (v : List Token) : Prop :=
  ∀ (k : ℤ) l, IsConj a (z ^ k * ev l) → v.length ≤ l.length

def Changes : List Token → Prop
  | [] | [_] => True
  | H :: H :: _ | C _ :: C _ :: _ => False
  | _ :: y :: l => Changes (y :: l)

theorem changes_of_min {a : G} {v : List Token} (hm : Minimal a v)
    {k : ℤ} (hv : IsConj a (z ^ k * ev v)) : Changes v := by
  have aux : ∀ (l p : List Token), v = p ++ l → Changes l := by
    intro l
    induction l with
    | nil => exact fun _ _ ↦ trivial
    | cons b l ih =>
      intro p he
      cases l with
      | nil => cases b <;> trivial
      | cons d t =>
        have ht : Changes (d :: t) := ih (p ++ [b]) (by simp [he])
        have step (r : List Token) (m : ℤ)
            (e : token b * token d = z ^ m * ev r) (le : r.length < 2) : False := by
          have hv' : IsConj a (z ^ (k + m) * ev (p ++ r ++ t)) := by
            rw [he, ev_append, ev_cons, ev_cons, ← mul_assoc (token b), e] at hv
            rw [zpow_add, ev_append, ev_append, mul_assoc, ← mul_assoc (z ^ m),
              ← mul_assoc (z ^ m), ((z_all (ev p)).zpow_left m).eq]
            simpa only [mul_assoc] using hv
          have hl := hm _ _ hv'
          rw [he] at hl
          simp only [List.length_append, List.length_cons] at hl
          omega
        cases b <;> cases d
        · exact step [] 1 (by simp [token, ← h_sq, sq]) (by decide)
        · exact ht
        · exact ht
        · rename_i b d
          cases b <;> cases d
          · refine step [C true] 1 ?_ (by decide)
            simp [token, ← c_cube]
            group
            rw [show (2 : ℤ) = ↑(2 : ℕ) by rfl, zpow_natCast, sq]
          · exact step [] 0 (by simp [token]) (by decide)
          · exact step [] 0 (by simp [token]) (by decide)
          · exact step [C false] (-1) (by simp [token, ← c_cube]; group) (by decide)
  exact aux v [] rfl

theorem rotate_min {a : G} {k : ℤ} {b : Token} {t : List Token}
    (hv : IsConj a (z ^ k * ev (b :: t))) :
    IsConj a (z ^ k * ev (t ++ [b])) := by
  apply hv.trans
  refine isConj_iff.mpr ⟨(token b)⁻¹, ?_⟩
  rw [ev_cons, ev_append, ev_cons, ev_nil, mul_one, ← mul_assoc, ← mul_assoc,
    ((z_all (token b)⁻¹).zpow_left k).symm.eq]
  group

def pairs (v : List Bool) : List Token := v.flatMap fun s ↦ [C s, H]

theorem read_pairs (b : Bool) (v : List Token)
    (ht : Changes (H :: (v ++ [C b]))) : ∃ w, v = pairs w := by
  match v with
  | [] => exact ⟨[], rfl⟩
  | H :: _ => exact False.elim ht
  | C _ :: [] => exact False.elim ht
  | C _ :: C _ :: _ => exact False.elim ht
  | C s :: H :: t =>
    obtain ⟨w, hw⟩ := read_pairs b t ht
    exact ⟨s :: w, by rw [hw]; rfl⟩

theorem ev_pairs (v : List Bool) : ∃ k : ℤ, ev (pairs v) = z ^ k * rep (letters v) := by
  induction v with
  | nil => exact ⟨0, by simp [pairs, letters]⟩
  | cons s v ih =>
    obtain ⟨k, e⟩ := ih
    refine ⟨(if s then 0 else 1) + k, ?_⟩
    change token (C s) * (h * ev (pairs v)) = _ * rep (lr s ++ letters v)
    rw [← mul_assoc, show token (C s) * h = _ from letter_pair s, e, zpow_add, rep_append,
      mul_assoc, ← mul_assoc (rep (lr s)), ((z_all (rep (lr s))).zpow_left k).symm.eq,
      mul_assoc, mul_assoc]

/-- The two possible shapes of a word closing to a knot on three strands. -/
def Normal (u : W) : Prop :=
  (∃ (k : ℤ) (s : Bool), MarkovEquiv ⟨2, u⟩
    ⟨2, power full k ++ if s then rot else back rot⟩) ∨
  (∃ (k : ℤ) (v : List Bool), v ≠ [] ∧ Even v.length ∧
    MarkovEquiv ⟨2, u⟩ ⟨2, power full k ++ letters v⟩)

theorem even_word (v : W) (hk : IsKnot ⟨2, v⟩) : Even v.length := by
  obtain ⟨k, e⟩ := odd_length_of_isKnot (hk.stabilize true)
  simp [addStrand] at e
  exact ⟨k, by omega⟩

theorem even_exp (v : W) (hk : IsKnot ⟨2, v⟩) : Even (exp v) := by
  have e := even_writhe_sub_length v
  have h := e.add (show Even (v.length : ℤ) by exact_mod_cast even_word v hk)
  simpa [exp] using h

@[simp] theorem length_letters (v : List Bool) : (letters v).length = v.length := by
  induction v with
  | nil => rfl
  | cons s v ih =>
    change (lr s ++ letters v).length = _
    cases s <;> simp [lr, ih]

theorem paired_normal {u : W} (hk : IsKnot ⟨2, u⟩) {k : ℤ} {s : Bool} {a : Token}
    {t : List Token} (hm : Minimal (rep u) (C s :: a :: t))
    (hv : IsConj (rep u) (z ^ k * ev (C s :: a :: t))) : Normal u := by
  have e := changes_of_min hm hv
  have hm' : Minimal (rep u) ((a :: t) ++ [C s]) := by
    intro m l hl
    simpa [List.length_append] using hm m l hl
  have e' := changes_of_min hm' (rotate_min hv)
  obtain ⟨v, eq⟩ := read_pairs s (C s :: a :: t) (by
    cases a
    · exact e'
    · exact False.elim e)
  have ne : v ≠ [] := by rintro rfl; contradiction
  obtain ⟨j, hj⟩ := ev_pairs v
  rw [eq, hj, ← mul_assoc, ← zpow_add, show z = rep full from rfl, ← rep_power,
    ← rep_append] at hv
  obtain ⟨he, hw⟩ := close_conj hv hk
  refine Or.inr ⟨k+j, v, ne, ?_, he⟩
  have hw' := even_word _ hw
  have len : (power full (k + j)).length = (k + j).natAbs * 6 := by
    generalize k + j = m
    cases m <;> simp [power, copies, List.length_flatten, back, full, rot]
  rw [List.length_append, len, length_letters] at hw'
  obtain ⟨b, hb⟩ := hw'
  exact ⟨b - (k+j).natAbs * 3, by omega⟩

theorem normal (u : W) (hk : IsKnot ⟨2, u⟩) : Normal u := by
  classical
  let p := fun n : ℕ ↦ ∃ (k : ℤ) (v : List Token), IsConj (rep u) (z ^ k * ev v) ∧ v.length = n
  have hp : ∃ n, p n := by
    obtain ⟨k,v,he⟩ := tokens u
    exact ⟨v.length, k, v, he ▸ IsConj.refl _, rfl⟩
  obtain ⟨k, v, hv, hl⟩ := Nat.find_spec hp
  have hm : Minimal (rep u) v := by
    intro m l h
    rw [hl]
    exact Nat.find_min' hp ⟨m, l, h, rfl⟩
  have hf : perm full = 1 := by decide
  have bad (a : W) (ha : perm a 1 = 1) (h : IsConj (rep u) (z ^ k * rep a)) : False := by
    rw [show z = rep full from rfl, ← rep_power, ← rep_append] at h
    have hw := (close_conj h hk).2
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (perm (power full k ++ a) ^ i) 1 = 0 := hw 1 0
    simp only [perm_append, perm_power, hf, one_zpow, one_mul] at hi
    have hold (m : ℕ) : (perm a ^ m) 1 = 1 := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, ha, ih]
    rw [hold] at hi
    contradiction
  match v with
  | [] => exact (bad [] rfl (by simpa using hv)).elim
  | [H] => exact (bad half (by decide) (by simpa [token, h] using hv)).elim
  | [C s] =>
    refine Or.inl ⟨k, !s, (close_conj ?_ hk).1⟩
    cases s <;> simpa [token, z, c] using hv
  | C _ :: _ :: _ => exact paired_normal hk hm hv
  | H :: H :: _ => exact False.elim (changes_of_min hm hv)
  | H :: C s :: t =>
    have hm' : Minimal (rep u) ((C s :: t) ++ [H]) := by
      intro m l h
      simpa using hm m l h
    have hr := rotate_min hv
    cases t with
    | nil => exact paired_normal hk (k := k) (s := s) (a := H) (t := []) hm' hr
    | cons a t => exact paired_normal hk (k := k) (s := s) (a := a) (t := t ++ [H]) hm' hr

end Three

end LittleGrasshopper.FourBraid
