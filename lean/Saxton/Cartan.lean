import Saxton.Multiplier
import Saxton.Complex

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

variable {w : V → ℕ} {k : ℕ}

def mass (w : V → ℕ) (F : Submodule K V) (L : List V) :=
  (L.map fun x => w x * wt F x).sum

omit [Infinite K] in
theorem mass_cons (w : V → ℕ) (F : Submodule K V) (L : List V) (x : V) :
    mass w F (x::L) = w x * wt F x + mass w F L := by simp [mass]

def action (w : V → ℕ) (k : ℕ) (L : List V) (P : V →ₗ[K] V) : Ω K V →ₗ[K] Ω K V :=
  (diff w k L).comp (interior P) + (interior P).comp (diff w k L)

theorem action_def (w : V → ℕ) (k : ℕ) (L : List V) (P : V →ₗ[K] V) (f : Ω K V) :
    action w k L P f = diff w k L (interior P f) + interior P (diff w k L f) := rfl

theorem action_cons (w : V → ℕ) (k : ℕ) (L : List V) (x : V)
    (P : V →ₗ[K] V) (f : Ω K V) :
    action w k (x::L) P f = tens x (action w k L P f) -
      (↑(w x+k):K) • tens (P x) (stock L f) := by
  rw [action_def,diff_cons,diff_cons,stock_interior,map_sub,int_tens,map_smul,
    int_wedge,smul_sub,action_def,map_add]
  abel

theorem Fit.action_error (w : V → ℕ) (k : ℕ) (L : List V)
    (hp : Projection F P) (h : Fit F N p q f) :
    Fit F (N+L.length) p (q+occ F L+1) (action w k L P f -
      ((↑q:K) - ↑(mass w F L + k * occ F L)) • stock L f) := by
  induction L with
  | nil =>
    change Fit F N p (q+0+1) (euler P f - ((↑q:K)-↑(0 + k*0)) • f)
    simpa using h.euler_error hp
  | cons x L i =>
    rw [action_cons,stock_cons,occ_cons,List.length_cons,← Nat.add_assoc,mass_cons]
    have ha := i.factor x (r:=q + (wt F x + occ F L) + 1) (by omega)
    have hb := (h.stock' L).scale_error hp x
    rw [map_sub,map_smul] at ha
    have hc := ha.sub (Fit.scale (↑(w x+k):K) (hb.relax (by omega)))
    rw [smul_sub,smul_smul] at hc
    rw [sub_sub_sub_comm] at hc
    have he : (↑q:K) - ↑(w x * wt F x + mass w F L + k * (wt F x + occ F L)) =
      (↑q:K) - ↑(mass w F L + k * occ F L) - ↑(w x+k) * (↑(wt F x):K) := by push_cast;ring
    rwa [he,sub_smul]
end
end Saxton.Log
