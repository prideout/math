import Saxton.Twist

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

def euler (P : V →ₗ[K] V) : Ω K V →ₗ[K] Ω K V :=
  exterior.comp (interior P) + (interior P).comp exterior

theorem euler_def (P : V →ₗ[K] V) (f : Ω K V) :
    euler P f = exterior (interior P f) + interior P (exterior f) := rfl

theorem euler_tens (P : V →ₗ[K] V) (x : V) (h : Degree N p f) :
    euler P (tens x f) = tens (P x) f + tens x (euler P f) := by
  have hi := h.contract (P:=P) (by simp)
  rw [euler_def,int_tens,exterior_tens _ hi.line,exterior_tens _ h.line,
    map_add,int_wedge,int_tens,euler_def,map_add]
  abel

theorem euler_wedge (P : V →ₗ[K] V) (x : V) (h : Degree N p f) :
    euler P (wedge x f) = wedge (P x) f + wedge x (euler P f) := by
  rw [euler_def,int_wedge,map_sub,exterior_tens _ h.line,exterior_wedge,
    exterior_wedge,map_neg,int_wedge,euler_def,map_add]
  abel

structure Projection (F : Submodule K V) (P : V →ₗ[K] V) : Prop where
  into : ∀ x, P x ∈ F
  fixes : ∀ x ∈ F, P x = x

omit [Infinite K] in
theorem Projection.preserve (hp : Projection F P) (h : G ≤ F ∨ F ≤ G) :
    ∀ x ∈ G, P x ∈ G := by
  intro x hx
  rcases h with h|h
  · rwa [hp.fixes x (h hx)]
  exact h (hp.into x)


end
end Saxton.Log
