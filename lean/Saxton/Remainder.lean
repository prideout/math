import Saxton.Removal

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def extra (x : V) (b : Pt K V) : Ω K V →ₗ[K] Ω K V :=
  LinearMap.id - project (cut x b) - (wedge x).comp (residue x b)

theorem extra_def (x : V) (b : Pt K V) (f : Ω K V) :
    extra x b f = f - project (cut x b) f - wedge x (residue x b f) := rfl

theorem extra_tens (x y : V) (b : Pt K V) (f : Ω K V) :
    extra x b (tens y f) = tens (cut x b y) (extra x b f) + b y • tens x f := by
  simp only [extra_def,residue_def,rem_tens,project_tens,wedge_tens,map_sub]
  conv_lhs => lhs;lhs;rw [cut_diff x y b]
  abel

theorem extra_wedge (x y : V) (b : Pt K V) (f : Ω K V) :
    extra x b (wedge y f) = wedge y (extra x b f) := by
  simp only [extra_def,residue_def,rem_wedge,project_wedge,map_sub,map_smul]
  rw [wedge_swap x (cut x b y)]
  rw [cut_wedge x y b (project (cut x b) f),cut_wedge x y b (wedge x _),
    wedge_twice,smul_zero]
  abel

theorem extra_un (x : V) (b : Pt K V) : extra x b un = 0 := by
  rw [extra_def,project_un,residue_def,rem_un,map_zero,map_zero,sub_self,sub_zero]

theorem kill_tens (h : b x = 1) (f : Ω K V) : project (cut x b) (tens x f) = 0 := by
  rw [project_tens,cut_self h,tens_zero]

theorem kill_wedge (h : b x = 1) (f : Ω K V) : project (cut x b) (wedge x f) = 0 := by
  rw [project_wedge,cut_self h,wedge_zero]

theorem res_tens (h : b x = 1) (f : Ω K V) : residue x b (tens x f) = 0 := by
  rw [residue_def,rem_tens,kill_tens h]

theorem res_wedge (h : b x = 1) (f : Ω K V) :
    residue x b (wedge x f) = project (cut x b) f := by
  rw [residue_def,rem_wedge,h,one_smul,map_sub,kill_wedge h,sub_zero]

theorem extra_self (h : b x = 1) (f : Ω K V) : extra x b (tens x f) = tens x f := by
  rw [extra_def,kill_tens h,res_tens h,map_zero,sub_zero,sub_zero]
end
end Saxton.Log
