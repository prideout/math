import Saxton.Directional

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

def meter (L : List I) : I →₀ ℕ := (L.map fun i => Finsupp.single i (1:ℕ)).sum

@[simp] theorem meter_cons (i : I) (L : List I) :
    meter (i::L) = Finsupp.single i 1 + meter L := by simp [meter]

theorem meter_map [DecidableEq I] (hn : L.Nodup) :
    meter L = target (fun _ => 1) L.toFinset := by
  induction L with
  | nil => simp [meter,target]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    rw [meter_cons,ih hL,target,target,List.toFinset_cons,sum_insert (by simpa using hi)]

theorem meter_erase [DecidableEq I] (hi : i ∈ L) :
    meter L = Finsupp.single i 1 + meter (L.erase i) := by
  have he := List.perm_cons_erase hi
  exact (he.map fun j => Finsupp.single j (1:ℕ)).sum_eq.trans (meter_cons i _)

variable [Infinite K]

omit [Infinite K] in
theorem stock_eval (L : List I) (f : Ω K (I →₀ K)) (l : List (Pt K (I →₀ K)))
    (P : MvPolynomial I K) (hp : ∀ y, f (atPoint y) l = eval y P) :
    ∃ Q : MvPolynomial I K, (∀ y, stock (axes K L) f (atPoint y) l = eval y Q) ∧
      ∀ m, Q.coeff (meter L + m) = P.coeff m := by
  induction L with
  | nil => exact ⟨P,hp,fun _ => by rw [show meter ([]:List I) = 0 from rfl,zero_add]⟩
  | cons i L ih =>
    obtain ⟨Q,hQ,he⟩ := ih
    refine ⟨X i * Q,?_,?_⟩
    · intro y
      rw [axes_cons,stock_cons,tens_apply,unit_eq,hQ,map_mul,eval_X]
    intro m
    rw [meter_cons,add_assoc,coeff_X_mul,he]

theorem stock_coeff (L : List I) (f : Ω K (I →₀ K)) (l : List (Pt K (I →₀ K)))
    (P : MvPolynomial I K) (hp : ∀ y, f (atPoint y) l = eval y P) (m : I →₀ ℕ) :
    (readPoly l (stock (axes K L) f)).coeff (meter L + m) = P.coeff m := by
  obtain ⟨Q,hQ,he⟩ := stock_eval L f l P hp
  rw [read_eq _ _ hQ,he]
end
end Saxton.Log
