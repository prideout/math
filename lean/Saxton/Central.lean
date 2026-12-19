import Saxton.Volume

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

def central (L A : List V) : Ω K V := interior LinearMap.id (stock A (volume L))

theorem central_closed (w : V → ℕ) (hs : A ⊆ L)
    (hw : mass w (⊤ : Submodule K V) L = L.length + A.length) :
    diff w 0 L (central L A : Ω K V) = 0 := by
  let T : Submodule K V := ⊤
  have hp : Projection T LinearMap.id := ⟨fun _ => Submodule.mem_top,fun _ _ => rfl⟩
  have hf := (volume_fit (⊤:Submodule K V) L).stock' A
  rw [occ_top,occ_top] at hf
  have he := hf.action_error w 0 L hp
  rw [hw,zero_mul,add_zero,sub_self,zero_smul,sub_zero,action_def,volume_closed w 0 hs
    (List.Subset.refl _),map_zero,add_zero,occ_top] at he
  exact he.none (Or.inr (by omega))

omit [Infinite K] in
theorem central_order (h : Fit F L.length L.length q (volume L)) :
    Fit F (L.length + A.length) (L.length - 1) (q + occ F A) (central L A) :=
  (h.stock' A).contract (P:=LinearMap.id) (fun _ h => h)
end
end Saxton.Log
