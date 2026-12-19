import Saxton.Filtered

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def cut (x : V) (b : Pt K V) : V →ₗ[K] V := LinearMap.id - b.smulRight x

theorem cut_apply (x : V) (b : Pt K V) (y : V) : cut x b y = y - b y • x := rfl

theorem cut_self (h : b x = 1) : cut x b x = 0 := by simp [cut_apply,h]

theorem cut_comp (b : Pt K V) (ht : b x = 1) (t : Pt K V) : (cut x b).comp (cut x t) = cut x b := by
  ext v
  change cut x b (v - t v • x) = _
  rw [map_sub,map_smul,cut_self ht,smul_zero,sub_zero]

theorem cut_diff (x y : V) (b : Pt K V) (f : Ω K V) :
    tens y f = tens (cut x b y) f + b y • tens x f := by
  conv_lhs => rw [show y = cut x b y + b y • x by rw [cut_apply,sub_add_cancel]]
  rw [tens_add,tens_smul]

theorem cut_wedge (x y : V) (b : Pt K V) (f : Ω K V) :
    wedge y f = wedge (cut x b y) f + b y • wedge x f := by
  conv_lhs => rw [show y = cut x b y + b y • x by rw [cut_apply,sub_add_cancel]]
  rw [wedge_add,wedge_smul]

def Adapt (x : V) (b : Pt K V) (F : Submodule K V) :=
  ∀ v ∈ F, b v ≠ 0 → x ∈ F

theorem Adapt.preserves (h : Adapt x b F) (v : V) (hv : v ∈ F) : cut x b v ∈ F := by
  rw [cut_apply]
  apply F.sub_mem hv
  by_cases hh : b v = 0
  · simp [hh]
  exact F.smul_mem _ (h v hv hh)

theorem Adapt.count (h : Adapt x b F) {v : V} (hv : b v ≠ 0) : wt F v ≤ wt F x :=
  wt_mono fun h' => h v h' hv

theorem adapt_bot (x : V) (b : Pt K V) : Adapt x b ⊥ := by simp [Adapt]
end
end Saxton.Log
