import Saxton.Divide
import Saxton.Lines
import Saxton.Cone

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

def flat (K : Type) [Field K] [Module K V] (a : E → V) (s : Finset E) :=
  Submodule.span K (a '' (s : Set E))

def regularAt (K : Type) [Field K] [Module K V] (a : E → V) (L : List V) (p : ℕ)
    (s : Finset E) := forms (flat K a s) L.length p (occ (flat K a s) L)

def valid (a : E → V) (L : List V) : Prop :=
  ∀ v ∈ L, v ≠ 0 ∧ v ∈ Set.range a

omit [DecidableEq E] in
theorem mem_flat (K : Type) [Field K] [Module K V] (h : i ∈ s) (a : E → V) :
    a i ∈ flat K a s := Submodule.subset_span ⟨i,h,rfl⟩

omit [DecidableEq E] in
theorem flat_mono {r : Finset E} (h : r ⊆ s) : flat K a r ≤ flat K a s :=
  Submodule.span_mono (Set.image_mono (show (r:Set E) ⊆ s from h))

theorem flat_insert (v : V) (hv : v ∈ flat K a (insert i s))
    (hi : a i = x) (b : Pt K V) (hb : b x = 1) (ha : Adapt x b (flat K a s)) :
    cut x b v ∈ flat K a s := by
  have hl : flat K a (insert i s) ≤ (flat K a s).comap (cut x b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change j ∈ insert i s at hj
    change cut x b (a j) ∈ flat K a s
    rcases mem_insert.mp hj with rfl|h
    · rw [hi,cut_self hb];exact Submodule.zero_mem _
    exact ha.preserves _ (mem_flat K h _)
  exact hl hv

omit [DecidableEq E] in
theorem adapt_flag (a : E → V) (h : l.Pairwise (· ≤ ·)) (hx : x ≠ 0) :
    ∃ b : Pt K V, b x = 1 ∧ ∀ s ∈ l, Adapt x b (flat K a s) := by
  induction l with
  | nil =>
    obtain ⟨b,hb,_⟩ := separate (F:=(⊥:Submodule K V)) (x:=x) (by simpa using hx)
    exact ⟨b,hb,by simp⟩
  | cons s l ih =>
    obtain ⟨hs,hl⟩ := List.pairwise_cons.mp h
    by_cases hall : ∀ r ∈ l, x ∈ flat K a r
    · by_cases he : x ∈ flat K a s
      · obtain ⟨b,hb,_⟩ := ih hl
        refine ⟨b,hb,?_⟩
        intro r hr _ _ _
        rcases List.mem_cons.mp hr with rfl|hr
        · exact he
        exact hall _ hr
      obtain ⟨b,hb,h₀⟩ := separate he
      refine ⟨b,hb,?_⟩
      intro r hr v hv hn
      rcases List.mem_cons.mp hr with rfl|hr
      · exact (hn (h₀ v hv)).elim
      exact hall _ hr
    push Not at hall
    obtain ⟨r,hr,he⟩ := hall
    obtain ⟨b,hb,ha⟩ := ih hl
    refine ⟨b,hb,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact fun v hv hn => (he (ha _ hr v (flat_mono (hs _ hr) hv) hn)).elim
    exact ha _ hw
end
end Saxton.Log
