import Saxton.Locations

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem project_test (hi : a i = x) (hb : b x = 1) (s : Finset E) (v : V) :
    v ∈ flat K a (insert i s) ↔ cut x b v ∈ flat K (cut x b ∘ a) s := by
  rw [← projected_flat hi hb]
  refine ⟨fun hv => Submodule.mem_map_of_mem hv,?_⟩
  rintro ⟨w,hw,he⟩
  have hx : x ∈ flat K a (insert i s) := hi ▸ mem_flat K (mem_insert_self i s) a
  rw [cut_apply,cut_apply] at he
  have h := (flat K a (insert i s)).sub_mem hw ((flat K a _).smul_mem (b w) hx)
  rw [he] at h
  simpa using (flat K a _).add_mem h ((flat K a _).smul_mem (b v) hx)

theorem project_count (hi : a i = x) (hb : b x = 1) (s : Finset E) (L : List V) :
    occ (flat K (cut x b ∘ a) s) (L.map (cut x b)) = occ (flat K a (insert i s)) L :=
  occ_map _ (project_test hi hb s) _

omit [DecidableEq E] in
theorem project_valid (hi : a i = x) (b : Pt K V) (h : valid a L)
    (h₀ : occ (flat K a {i}) L = 0) :
    valid (cut x b ∘ a) (L.map (cut x b)) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨_,j,rfl⟩ := h _ hv
  refine ⟨fun he => occ_ne h₀ hv ?_,j,rfl⟩
  rw [cut_apply,sub_eq_zero] at he
  rw [he]
  exact (flat K a _).smul_mem _ (hi ▸ mem_flat K (mem_singleton_self i) a)

theorem single_adapt (hx : x ≠ 0) (F : Submodule K V) :
    ∃ b : Pt K V, b x = 1 ∧ Adapt x b F := by
  by_cases h : x ∈ F
  · obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
    exact ⟨b,hb,fun _ _ _ => h⟩
  obtain ⟨b,hb,h₀⟩ := separate h
  exact ⟨b,hb,fun y hy hn => (hn (h₀ y hy)).elim⟩
end
end Saxton.Log
