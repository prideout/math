import Saxton.Step

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [Infinite K]

abbrev Co (K V E : Type) [Field K] [AddCommGroup V] [Module K V] :=
  List (Finset E) → Ω K V

omit [Infinite K] in
def push (T : Ω K V →ₗ[K] Ω K V) (u : Co K V E) : Co K V E := fun l => T (u l)

omit [Infinite K] in
theorem push_cob (T : Ω K V →ₗ[K] Ω K V) (u : Co K V E) (l) :
    cob (push T u) l = T (cob u l) := cob_map _ T.toAddMonoidHom _

omit [Infinite K] in
theorem push_sub (T : Ω K V →ₗ[K] Ω K V) (u v : Co K V E) (l) :
    push T (u-v) l = T (u l) - T (v l) := map_sub _ _ _

omit [Infinite K] in
theorem On.up (h : On (d.slab k p) n u) : On (d.slab (k+1) p) n (push d.up u) :=
  fun _ h' => slab_up (h _ h')

theorem On.D (h : On (d.slab k p) n u) : On (d.slab (k+1) (p+1)) n (push (d.D k) u) :=
  fun _ h' => slab_D (h _ h')

def Agree (d : Arrangement K V E) (r : Finset E → ℕ) (k p n : ℕ) (u v : Co K V E) :=
  ∀ l, Flag (n+1) l → d.up (cob u l) - d.D k (v l) ∈ ideal (d.wall r (k+1) p) l

/-- A finite sequence of successive corrections. The flag length
increases at each stage and the differential degree decreases. -/
inductive Tower (d : Arrangement K V E) (r : Finset E → ℕ) (k : ℕ) :
    ℕ → ℕ → Co K V E → Prop
  | base {n : ℕ} {u : Co K V E} :
      On (d.slab k 0) n u → Local (d.wall r k 0) (n+1) (cob u) → Tower d r k 0 n u
  | next {p n : ℕ} {u v : Co K V E} :
      On (d.slab k (p+1)) n u → Tower d r k p (n+1) v →
      Agree d r k (p+1) n u v → Tower d r k (p+1) n u

theorem Tower.on (h : Tower d r k p n u) : On (d.slab k p) n u := by
  cases h with
  | base h | next h => exact h

theorem Agree.up (hv : On (d.slab k p) (n+1) v)
    (h : Agree d r k (p+1) n u v) :
    Agree d r (k+1) (p+1) n (push d.up u) (push d.up v) := by
  intro l hl
  rw [push_cob,push,D_up (hv _ hl),← map_sub]
  exact ideal_up (h _ hl)

theorem Tower.up (h : Tower d r k p n u) :
    Tower d r (k+1) p n (push d.up u) := by
  induction h with
  | base h hc =>
    apply Tower.base h.up
    intro l hl
    rw [push_cob]
    exact ideal_up (hc _ hl)
  | next h v h' i => exact .next h.up i (h'.up v.on)
end
end Saxton.Log
