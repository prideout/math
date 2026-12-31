import Antimagic
import Mathlib.Combinatorics.Hypergraph.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# List weightings of hypergraphs

This is the Lean companion to `workbook/list-1-2-3-extensions/hypergraphs.md`. It proves two list
versions of Bennett, Dudek, Frieze and Helenius, arXiv:1511.04569v2, Conjectures 1.6 and 1.5.

* `weak_list123` gives a nonconstant sum on every edge of a uniform hypergraph without isolated
  edges from three positive options per edge.
* `strong_list` distinguishes all pairs in each edge using r(r−1)+1 arbitrary reals per edge,
  with offsets, when edges have size at most r and adjacent vertices are never twins.
* `distinguish_intersecting` gives the dual result for families of sets (Grytczuk, Conjecture 14).

We use the affine forms lemma `LittleGrasshopper.exists_choice` from `Antimagic`. The strong
version uses `exists_choice_of_dense` below to restrict the count to families of forms in
which every participating variable occurs at least r(r−1)+1 times.
-/

noncomputable section

open Finset Saxton

namespace LittleGrasshopper.Hypergraph123

section Reduction

variable {I J : Type} [Fintype J] {c : ℕ} {R : Finset I}
  {A : I → J → ℝ} {b : I → ℝ} {L : J → Finset ℝ}

private def feasible (A : I → J → ℝ) (b : I → ℝ) (L : J → Finset ℝ) (R : Finset I) :=
  ∃ x : J → ℝ, (∀ j, x j ∈ L j) ∧ ∀ i ∈ R, ∑ j, A i j * x j + b i ≠ 0

private theorem label_last (hL : ∀ j, c < #(L j))
    (hmin : ∀ T ⊂ R, feasible A b L T)
    (j : J) (hj : j ∈ hits A univ R) (hc : #{i ∈ R | A i j ≠ 0} ≤ c) :
    feasible A b L R := by
  classical
  obtain ⟨-, i, hi, hij⟩ := in_hits.mp hj
  have sub : {a ∈ R | A a j = 0} ⊂ R :=
    (ssubset_iff_of_subset (filter_subset ..)).mpr ⟨i, hi, by simp [hij]⟩
  obtain ⟨x, hx, h⟩ := hmin _ sub
  let C := fun i ↦ (∑ k ∈ univ.erase j, A i k * x k) + b i
  let B := (R.filter fun i ↦ A i j ≠ 0).image fun i ↦ -C i / A i j
  have hB : #B < #(L j) := (card_image_le.trans hc).trans_lt (hL j)
  obtain ⟨t, ht, hnt⟩ := exists_mem_notMem_of_card_lt_card hB
  refine ⟨Function.update x j t, fun k ↦ ?_, fun a ha hz ↦ ?_⟩
  · by_cases hkj : k = j
    · subst k; simpa
    · rw [Function.update_of_ne hkj]
      exact hx k
  · rw [← sum_erase_add _ _ (mem_univ j), Function.update_self,
      sum_congr rfl (fun k hk ↦ by rw [Function.update_of_ne (mem_erase.mp hk).1])] at hz
    by_cases haj : A a j = 0
    · specialize h a (mem_filter.mpr ⟨ha, haj⟩)
      rw [← sum_erase_add _ _ (mem_univ j), haj, zero_mul] at h
      exact h (by simpa only [haj, zero_mul] using hz)
    · apply hnt
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, haj⟩,
        (eq_div_iff haj |>.mpr (by unfold C; linarith)).symm⟩

open scoped Classical in
/-- A proper family maximizing the excess can be solved first. After its variables
are fixed, the other forms satisfy the ordinary affine forms lemma. -/
private theorem freeze (hL : ∀ j, c < #(L j)) (S : Finset I) (hs : feasible A b L S)
    (hm : ∀ T ⊆ R \ S, 2 * #T ≤ c * #(hits A (univ \ hits A univ S) T)) :
    feasible A b L R := by
  classical
  obtain ⟨x, hx, h⟩ := hs
  let D := hits A univ S
  let M := fun i j ↦ if j ∈ D then (0 : ℝ) else A i j
  let d := fun i ↦ (∑ j ∈ D, A i j * x j) + b i
  have hM (T : Finset I) (ht : T ⊆ R \ S) : 2 * #T ≤ c * #(hits M univ T) := by
    have eq : hits M univ T = hits A (univ \ D) T := by
      ext j
      by_cases hj : j ∈ D <;> simp [in_hits, M, hj]
    rw [eq]
    exact hm _ ht
  obtain ⟨y, hy, hy'⟩ := exists_choice M d (R \ S) c hM L hL
  refine ⟨fun j ↦ if j ∈ D then x j else y j, fun j ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp; split <;> [exact hx j; exact hy j]
  · by_cases his : i ∈ S
    · convert h i his using 2
      apply sum_congr rfl
      intro j hj
      by_cases hij : A i j = 0
      · simp [hij]
      · simp only [ite_eq_left (show j ∈ D from in_hits.mpr ⟨hj, i, his, hij⟩)]
    · have eq (j) : A i j * (if j ∈ D then x j else y j) =
          M i j * y j + (if j ∈ D then A i j * x j else 0) := by
        by_cases hj : j ∈ D <;> simp [M, hj]
      rw [sum_congr rfl fun j _ ↦ eq j, sum_add_distrib, sum_ite_mem, univ_inter, add_assoc]
      exact hy' i (mem_sdiff.mpr ⟨hi, his⟩)

open scoped Classical in
/-- It suffices to count subfamilies in which every variable occurs more than c times. -/
theorem exists_choice_of_dense (A : I → J → ℝ) (b : I → ℝ) (R : Finset I) (c : ℕ)
    (bound : ∀ S ⊆ R, (∀ j ∈ hits A univ S, c < #{i ∈ S | A i j ≠ 0}) →
      2 * #S ≤ c * #(hits A univ S)) (L : J → Finset ℝ) (hL : ∀ j, c < #(L j)) :
    ∃ x : J → ℝ, (∀ j, x j ∈ L j) ∧ ∀ i ∈ R, ∑ j, A i j * x j + b i ≠ 0 := by
  change feasible A b L R
  by_contra bad
  let B := R.powerset.filter (fun S ↦ ¬ feasible A b L S)
  obtain ⟨Q, hq, least⟩ := exists_min_image B card
    ⟨R, mem_filter.mpr ⟨mem_powerset_self _, bad⟩⟩
  obtain ⟨hQR, fail⟩ := mem_filter.mp hq
  have small (T : Finset I) (ht : T ⊂ Q) : feasible A b L T := by
    by_contra hn
    exact (card_lt_card ht).not_ge (least T (mem_filter.mpr
      ⟨mem_powerset.mpr (ht.1.trans (mem_powerset.mp hQR)), hn⟩))
  have full := bound Q (mem_powerset.mp hQR) fun j hj ↦
    lt_of_not_ge fun hc ↦ fail (label_last hL small j hj hc)
  let D := hits A univ
  let δ := fun T ↦ (↑(2 * #T) : ℤ) - ↑(c * #(D T))
  obtain ⟨S, hs, maximal⟩ := exists_max_image Q.powerset δ ⟨Q, mem_powerset_self _⟩
  have pos : 0 < δ S := by
    by_contra! np
    apply fail
    apply exists_choice A b Q c _ L hL
    intro T ht
    have h := (maximal T (mem_powerset.mpr ht)).trans np
    change 2 * #T ≤ c * #(D T)
    unfold δ at h
    omega
  have proper : S ⊂ Q := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, ?_⟩
    rintro rfl
    unfold δ D at pos
    omega
  apply fail
  refine freeze hL S (small _ proper) ?_
  intro T ht
  have h := maximal (S ∪ T) (mem_powerset.mpr
    (union_subset proper.1 (ht.trans sdiff_subset)))
  have dis : Disjoint S T := disjoint_left.mpr fun _ hs ht' ↦ (mem_sdiff.mp (ht ht')).2 hs
  unfold δ D at h
  rw [card_union_of_disjoint dis, split_support] at h
  have le := Nat.mul_le_mul_left c (card_union_le (hits A univ S)
    (hits A (univ \ hits A univ S) T))
  rw [Nat.mul_add] at le
  omega

end Reduction

variable {V E : Type} [DecidableEq V] {r : ℕ}

/-- Count incidences with edges from a specified subfamily. -/
private theorem count [Fintype V] (F : E → Finset V) (S : Finset E) :
    ∑ v : V, #{e ∈ S | v ∈ F e} = ∑ e ∈ S, #(F e) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := (univ : Finset V)) (fun e v ↦ v ∈ F e)
  simpa [bipartiteBelow, bipartiteAbove] using h.symm

section IncidentSums

variable [Fintype E]

/-- Sum of the labels of the edges containing a vertex. -/
def incidentSum (F : E → Finset V) (x : E → ℝ) (v : V) : ℝ :=
  ∑ e, if v ∈ F e then x e else 0

private theorem sum_lt {F : E → Finset V} {x : E → ℝ} (hx : ∀ e, 0 < x e)
    {u v : V} (sub : ∀ e, u ∈ F e → v ∈ F e) (strict : ∃ e, v ∈ F e ∧ u ∉ F e) :
    incidentSum F x u < incidentSum F x v := by
  obtain ⟨f, hf, hfu⟩ := strict
  apply sum_lt_sum
  · intro e _
    by_cases hu : u ∈ F e
    · simp [hu, sub e hu]
    · simp [hu]
      split <;> simp [le_of_lt (hx e)]
  · exact ⟨f, mem_univ _, by simp [hf, hfu, hx f]⟩

section Weak

/-- The coefficient of edge `f` in the sum over `e` minus `#(F e)` times the sum at `a e`. -/
private def weakCoeff (F : E → Finset V) (a : E → V) (e f : E) : ℝ :=
  (#(F e ∩ F f) : ℝ) - if a e ∈ F f then (#(F e) : ℝ) else 0

omit [Fintype E] in
private theorem weak_ne {F : E → Finset V} (inj : Function.Injective F)
    (size : ∀ e, #(F e) = r) (a : E → V) {e f : E} (hne : e ≠ f)
    {v : V} (he : v ∈ F e) (hf : v ∈ F f) : weakCoeff F a e f ≠ 0 := by
  have lo : 0 < #(F e ∩ F f) := card_pos.mpr ⟨v, mem_inter.mpr ⟨he, hf⟩⟩
  have hi : #(F e ∩ F f) < #(F e) := by
    by_contra! h
    have hsub := inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left h)
    exact hne (inj (eq_of_subset_of_card_le hsub (by rw [size, size])))
  rw [weakCoeff, sub_ne_zero]
  split
  · exact ne_of_lt (by exact_mod_cast hi)
  · exact ne_of_gt (by exact_mod_cast lo)

/-- A constant sum on an edge forces the corresponding linear form to vanish. -/
private theorem weak_zero (F : E → Finset V) (a : E → V) (x : E → ℝ) (e : E)
    (hc : ∀ v ∈ F e, incidentSum F x v = incidentSum F x (a e)) :
    ∑ f, weakCoeff F a e f * x f = 0 := by
  have he : ∑ v ∈ F e, incidentSum F x v = (#(F e) : ℝ) * incidentSum F x (a e) := by
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
  simp only [incidentSum] at he
  rw [sum_comm, mul_sum] at he
  simp only [weakCoeff, sub_mul, sum_sub_distrib, ite_mul, zero_mul]
  simp only [mul_ite, mul_zero] at he
  apply sub_eq_zero.mpr
  convert he using 2
  rename_i f _
  rw [← sum_filter, show F e ∩ F f = (F e).filter (· ∈ F f) by ext; simp, sum_const,
    nsmul_eq_mul]

/-- At each vertex the number of edges of S is at most the number of edges hit by S.
With two or more incidences, all of them count. With one, use another incident edge. -/
private theorem weak_count [Finite V] {F : E → Finset V} (inj : Function.Injective F)
    (hr : 0 < r) (size : ∀ e, #(F e) = r) (a : E → V) (S : Finset E)
    (hs : ∀ e ∈ S, ∀ v ∈ F e, ∃ f, e ≠ f ∧ v ∈ F f) :
    #S ≤ #(hits (weakCoeff F a) univ S) := by
  let := Fintype.ofFinite V
  let D := hits (weakCoeff F a) univ S
  have local_le (v : V) : #{e ∈ S | v ∈ F e} ≤ #{f ∈ D | v ∈ F f} := by
    by_cases h : #{e ∈ S | v ∈ F e} ≤ 1
    · by_cases hz : #{e ∈ S | v ∈ F e} = 0
      · exact hz.le.trans (Nat.zero_le _)
      obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
      obtain ⟨heS, hev⟩ := mem_filter.mp he
      obtain ⟨f, hne, hf⟩ := hs e heS v hev
      exact h.trans (card_pos.mpr ⟨f, mem_filter.mpr ⟨in_hits.mpr
        ⟨mem_univ _, e, heS, weak_ne inj size a hne hev hf⟩, hf⟩⟩)
    · refine card_le_card fun f hf ↦ ?_
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (lt_of_not_ge h)
      have hfv := (mem_filter.mp hf).2
      refine mem_filter.mpr ⟨in_hits.mpr ⟨mem_univ _, ?_⟩, hfv⟩
      by_cases hif : i = f
      · exact ⟨j, (mem_filter.mp hj).1, weak_ne inj size a
          (hif ▸ hij.symm) (mem_filter.mp hj).2 hfv⟩
      · exact ⟨i, (mem_filter.mp hi).1, weak_ne inj size a hif (mem_filter.mp hi).2 hfv⟩
  have h := sum_le_sum (s := univ) fun v _ ↦ local_le v
  rw [count, count] at h
  simp only [size, sum_const, smul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_right h hr

/-- Label the edges of an indexed uniform family. Positivity is used only for edges
with a private vertex. -/
private theorem weak_family [Finite V] (F : E → Finset V) (inj : Function.Injective F)
    (hr : 0 < r) (size : ∀ e, #(F e) = r)
    (meet : ∀ e, ∃ f, e ≠ f ∧ ∃ v ∈ F e, v ∈ F f)
    (L : E → Finset ℝ) (length : ∀ e, 2 < #(L e)) (pos : ∀ e, ∀ t ∈ L e, 0 < t) :
    ∃ x : E → ℝ, (∀ e, x e ∈ L e) ∧ ∀ e, ∃ u ∈ F e, ∃ v ∈ F e,
      incidentSum F x u ≠ incidentSum F x v := by
  classical
  have hne (e : E) : (F e).Nonempty := card_pos.mp (by rw [size]; exact hr)
  choose a ha using hne
  let R : Finset E := {e | ∀ v ∈ F e, ∃ f, e ≠ f ∧ v ∈ F f}
  have bound (S : Finset E) (hs : S ⊆ R) : 2 * #S ≤ 2 * #(hits (weakCoeff F a) univ S) :=
    Nat.mul_le_mul_left _ (weak_count inj hr size a S fun _ he ↦ (mem_filter.mp (hs he)).2)
  obtain ⟨x, hx, good⟩ := exists_choice (weakCoeff F a) 0 R 2 bound L length
  refine ⟨x, hx, fun e ↦ ?_⟩
  by_cases he : e ∈ R
  · by_contra! hc
    exact good e he (by simpa using weak_zero F a x e (fun v hv ↦ hc v hv _ (ha e)))
  · simp only [R, mem_filter, mem_univ, true_and] at he
    push Not at he
    obtain ⟨u, hu, priv⟩ := he
    obtain ⟨f, hef, v, hv, hf⟩ := meet e
    refine ⟨u, hu, v, hv, ne_of_lt (sum_lt (fun j ↦ pos j _ (hx j)) ?_ ⟨f, hf, priv f hef⟩)⟩
    intro j hj
    by_cases h : e = j
    · exact h ▸ hv
    · exact (priv j h hj).elim

end Weak

end IncidentSums

section Strong

/-- One row for each pair of vertices sharing an edge. -/
private def relevant (F : E → Finset V) (p : Sym2 V) : Prop :=
  ∀ u v, s(u, v) = p → u ≠ v ∧ ∃ f, u ∈ F f ∧ v ∈ F f

private def pairCoeff (F : E → Finset V) (p : Sym2 V) (f : E) : ℝ :=
  (if p.out.1 ∈ F f then 1 else 0) - (if p.out.2 ∈ F f then 1 else 0)

private theorem pair_ne {F : E → Finset V} {p : Sym2 V} {f : E} {u v : V}
    (hp : s(u, v) = p) (hu : u ∈ F f) (hv : v ∉ F f) : pairCoeff F p f ≠ 0 := by
  rcases Sym2.eq_iff.mp ((Sym2.mk_fst_out_snd_out p).trans hp.symm) with
    ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [pairCoeff, h, h', hu, hv]

private def internal (F : E → Finset V) (D : Finset E) (u : V) : Prop :=
  ∀ f, u ∈ F f → f ∈ D

private def missed (F : E → Finset V) (D : Finset E) (u : V) : Prop :=
  ∀ f ∈ D, u ∉ F f

variable [Fintype V] {F : E → Finset V} {S : Finset (Sym2 V)} {D : Finset E}

private def partners (S : Finset (Sym2 V)) (u : V) : Finset V := {v | s(u, v) ∈ S}

private theorem count_orientations (hs : ∀ p ∈ S, relevant F p) :
    2 * #S = #{z : V × V | s(z.1, z.2) ∈ S} := by
  let T : Finset (V × V) := {z | s(z.1, z.2) ∈ S}
  have h : Set.MapsTo (fun z ↦ s(z.1, z.2)) (↑T : Set (V × V)) ↑S :=
    fun z hz ↦ show s(z.1, z.2) ∈ S from (mem_filter.mp (show z ∈ T from hz)).2
  rw [card_eq_sum_card_fiberwise h, Nat.mul_comm]
  symm
  apply sum_const_nat
  intro p hp
  induction p with
  | _ u v =>
    have huv := (hs _ hp u v rfl).1
    apply card_eq_two.mpr
    refine ⟨(u,v), (v,u), fun he ↦ huv (congrArg Prod.fst he), ?_⟩
    ext ⟨a,b⟩
    simp only [mem_filter, T, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    rw [and_iff_right_of_imp (fun he ↦ he.symm ▸ hp), Sym2.eq_iff]

/-- The pair relation does not cross any edge outside D. -/
private def closedOutside (F : E → Finset V) (S : Finset (Sym2 V)) (D : Finset E) :=
  ∀ u v, s(u, v) ∈ S → ∀ f, f ∉ D → (u ∈ F f ↔ v ∈ F f)

private theorem partners_bound (size : ∀ f, #(F f) ≤ r) (hs : ∀ p ∈ S, relevant F p)
    (closed : closedOutside F S D) {u : V} (hu : ¬ internal F D u) :
    #(partners S u) ≤ r - 1 := by
  unfold internal at hu
  push Not at hu
  obtain ⟨f, hf, hfd⟩ := hu
  have sub : partners S u ⊆ (F f).erase u := by
    intro v hv
    have hp := (mem_filter.mp hv).2
    exact mem_erase.mpr ⟨(hs _ hp u v rfl).1.symm, (closed u v hp f hfd).mp hf⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem hf]
  exact Nat.sub_le_sub_right (size f) 1

omit [Fintype V] in
/-- If f has no internal vertex, it occurs in at most r(r−1) rows. -/
private theorem has_internal [Finite V] (size : ∀ f, #(F f) ≤ r) (hs : ∀ p ∈ S, relevant F p)
    (closed : closedOutside F S D) {f : E}
    (dense : r * (r - 1) < #{p ∈ S | pairCoeff F p f ≠ 0}) :
    ∃ u ∈ F f, internal F D u := by
  by_contra! none
  let := Fintype.ofFinite V
  let N := fun u ↦ (partners S u).image (fun v ↦ s(u, v))
  have sub : {p ∈ S | pairCoeff F p f ≠ 0} ⊆ (F f).biUnion N := by
    intro p hp
    obtain ⟨hpS, hn⟩ := mem_filter.mp hp
    have he := Sym2.mk_fst_out_snd_out p
    by_cases h : p.out.1 ∈ F f
    · exact mem_biUnion.mpr ⟨_, h, mem_image.mpr
        ⟨p.out.2, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hpS⟩, he⟩⟩
    · have h' : p.out.2 ∈ F f := by
        by_contra nh
        simp [pairCoeff, h, nh] at hn
      have eq : s(p.out.2,p.out.1) = p := Sym2.eq_swap.trans he
      exact mem_biUnion.mpr ⟨_, h', mem_image.mpr
        ⟨p.out.1, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hpS⟩, eq⟩⟩
  apply dense.not_ge
  calc
    _ ≤ ∑ u ∈ F f, #(N u) := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ F f, (r - 1) := sum_le_sum fun u hu ↦
      card_image_le.trans (partners_bound size hs closed (none u hu))
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (size f)

private def separated (F : E → Finset V) :=
  ∀ u v, (∃ f, u ∈ F f ∧ v ∈ F f) → (∀ f, u ∈ F f ↔ v ∈ F f) → u = v

open scoped Classical in
/-- Two partners missed by D would have identical incident edges. -/
private theorem missed_bound (notwins : separated F) (closed : closedOutside F S D)
    {u : V} (hu : ¬ internal F D u) :
    #((partners S u).filter (missed F D)) ≤ 1 := by
  apply card_le_one.mpr
  intro v hv w hw
  obtain ⟨h1,hv⟩ := mem_filter.mp hv
  obtain ⟨h2,hw⟩ := mem_filter.mp hw
  have h := closed u v (mem_filter.mp h1).2
  have h' := closed u w (mem_filter.mp h2).2
  unfold internal at hu
  push Not at hu
  obtain ⟨f, hf, hfd⟩ := hu
  apply notwins v w ⟨f, (h f hfd).mp hf, (h' f hfd).mp hf⟩
  intro j
  by_cases hj : j ∈ D
  · exact iff_of_false (hv j hj) (hw j hj)
  · exact (h j hj).symm.trans (h' j hj)

open scoped Classical in
/-- Account for an ordered pair at an incidence of f. At an internal endpoint,
count the other internal endpoints in f. Elsewhere include the reverse of a pair
whose other endpoint misses D. -/
private def coveredPairs (F : E → Finset V) (D : Finset E) (S : Finset (Sym2 V))
    (f : E) (u : V) : Finset (V × V) :=
  if internal F D u then
    (((F f).filter (internal F D)).erase u).image (fun v ↦ (u, v))
  else
    (partners S u).image (fun v ↦ (u, v)) ∪
      ((partners S u).filter (missed F D)).image (fun v ↦ (v, u))

private theorem covered (notwins : separated F) (hs : ∀ p ∈ S, relevant F p)
    (closed : closedOutside F S D) :
    ({z | s(z.1, z.2) ∈ S} : Finset (V × V)) ⊆ D.biUnion
      (fun f ↦ (F f).biUnion (coveredPairs F D S f)) := by
  classical
  rintro ⟨u, v⟩ hz
  have hp := (mem_filter.mp hz).2
  change s(u, v) ∈ S at hp
  obtain ⟨hne, adj⟩ := hs _ hp u v rfl
  have both : internal F D u ↔ internal F D v := by
    unfold internal
    constructor
    · exact fun h f hv ↦ by_contra fun hf ↦ hf (h f ((closed _ _ hp f hf).mpr hv))
    · exact fun h f hu ↦ by_contra fun hf ↦ hf (h f ((closed _ _ hp f hf).mp hu))
  by_cases hu : internal F D u
  · obtain ⟨f, hfu, hfv⟩ := adj
    refine mem_biUnion.mpr ⟨f, hu f hfu, mem_biUnion.mpr ⟨u, hfu, ?_⟩⟩
    rw [coveredPairs, ite_eq_left hu]
    exact mem_image.mpr ⟨v, mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hfv, both.mp hu⟩⟩, rfl⟩
  by_cases hm : missed F D u
  · have hit : ∃ f ∈ D, v ∈ F f := by
      by_contra! h
      apply hne
      apply notwins _ _ adj
      intro f
      by_cases hf : f ∈ D
      · exact iff_of_false (hm f hf) (h f hf)
      · exact closed u v hp f hf
    obtain ⟨f, hf, hv⟩ := hit
    refine mem_biUnion.mpr ⟨f, hf, mem_biUnion.mpr ⟨v, hv, ?_⟩⟩
    rw [coveredPairs, ite_eq_right (mt both.mpr hu)]
    apply mem_union_right
    exact mem_image.mpr ⟨u, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, Sym2.eq_swap.symm ▸ hp⟩, hm⟩, rfl⟩
  · unfold missed at hm
    push Not at hm
    obtain ⟨f, hf, hfu⟩ := hm
    refine mem_biUnion.mpr ⟨f, hf, mem_biUnion.mpr ⟨u, hfu, ?_⟩⟩
    rw [coveredPairs, ite_eq_right hu]
    exact mem_union_left _ (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩)

private theorem pair_arith {k n r : ℕ} (hk : 0 < k) (hn : k + n ≤ r) :
    k * (k - 1) + n * r ≤ r * (r - 1) := by
  have le := Nat.mul_le_mul_right (k - 1) (show k ≤ r by omega)
  have eq : k - 1 + n ≤ r - 1 := by omega
  calc
    _ ≤ r * (k - 1) + n * r := Nat.add_le_add_right le _
    _ = r * (k - 1 + n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ eq

private theorem covered_bound (size : ∀ f, #(F f) ≤ r) (notwins : separated F)
    (hs : ∀ p ∈ S, relevant F p) (closed : closedOutside F S D) {f : E}
    (dense : r * (r - 1) < #{p ∈ S | pairCoeff F p f ≠ 0}) :
    #((F f).biUnion (coveredPairs F D S f)) ≤ r * (r - 1) := by
  classical
  let U := (F f).filter (internal F D)
  obtain ⟨v, hfv, hv⟩ := has_internal size hs closed dense
  have hk : 0 < #U := card_pos.mpr ⟨v, mem_filter.mpr ⟨hfv, hv⟩⟩
  have bound (u : V) (hu : u ∈ F f) :
      #(coveredPairs F D S f u) ≤ if internal F D u then #U - 1 else r := by
    unfold coveredPairs
    split
    · rename_i h
      exact card_image_le.trans (card_erase_of_mem (show u ∈ U from mem_filter.mpr ⟨hu,h⟩)).le
    · rename_i h
      have h1 := partners_bound size hs closed h
      have h2 := missed_bound notwins closed h
      have h3 : 0 < r := (card_pos.mpr (show (F f).Nonempty from ⟨u, hu⟩)).trans_le (size f)
      exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans
        (show #(partners S u) + #((partners S u).filter (missed F D)) ≤ r by omega))
  refine card_biUnion_le.trans ((sum_le_sum bound).trans ?_)
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  exact pair_arith hk ((card_filter_add_card_filter_not (s := F f) (internal F D)).trans_le
    (size f))

omit [Fintype V] in
private theorem strong_count [Finite V] [Fintype E] (size : ∀ f, #(F f) ≤ r)
    (notwins : separated F) (hs : ∀ p ∈ S, relevant F p)
    (dense : ∀ f ∈ hits (pairCoeff F) univ S,
      r * (r - 1) < #{p ∈ S | pairCoeff F p f ≠ 0}) :
    2 * #S ≤ r * (r - 1) * #(hits (pairCoeff F) univ S) := by
  classical
  let := Fintype.ofFinite V
  let D := hits (pairCoeff F) univ S
  have closed : closedOutside F S D := by
    intro u v hp f hf
    constructor
    · exact fun hu ↦ by_contra fun hv ↦ hf
        (in_hits.mpr ⟨mem_univ _, _, hp, pair_ne rfl hu hv⟩)
    · exact fun hv ↦ by_contra fun hu ↦ hf
        (in_hits.mpr ⟨mem_univ _, _, hp, pair_ne Sym2.eq_swap hv hu⟩)
  rw [count_orientations hs, Nat.mul_comm (r * (r - 1)), ← smul_eq_mul]
  exact (card_le_card (covered notwins hs closed)).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ fun f hf ↦ covered_bound size notwins hs closed (dense f hf)))

omit [Fintype V] in
private theorem strong_family [Finite V] [Fintype E] (F : E → Finset V) (size : ∀ e, #(F e) ≤ r)
    (notwins : separated F) (b : V → ℝ) (L : E → Finset ℝ)
    (length : ∀ e, r * (r - 1) < #(L e)) :
    ∃ x : E → ℝ, (∀ e, x e ∈ L e) ∧ ∀ u v, (∃ e, u ∈ F e ∧ v ∈ F e) → u ≠ v →
      b u + incidentSum F x u ≠ b v + incidentSum F x v := by
  classical
  let := Fintype.ofFinite V
  let R : Finset (Sym2 V) := {p | relevant F p}
  let d := fun p : Sym2 V ↦ b p.out.1 - b p.out.2
  obtain ⟨x, hx, good⟩ := exists_choice_of_dense (pairCoeff F) d R (r * (r - 1))
    (fun S hs ↦ strong_count size notwins fun _ hp ↦ (mem_filter.mp (hs hp)).2) L length
  refine ⟨x, hx, fun u v hadj huv ↦ ?_⟩
  have hm : s(u, v) ∈ R := by
    refine mem_filter.mpr ⟨mem_univ _, fun a c he ↦ ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨huv, hadj⟩
    · exact ⟨huv.symm, by simpa only [and_comm] using hadj⟩
  have h := good _ hm
  simp only [pairCoeff, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib, d] at h
  let p := s(u, v)
  change incidentSum F x p.out.1 - incidentSum F x p.out.2 +
    (b p.out.1 - b p.out.2) ≠ 0 at h
  intro heq
  apply h
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out p) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> linarith

end Strong

section Statements

variable {α : Type} [Fintype α] (H : Hypergraph α)

open scoped Classical in
/-- The color of a vertex is the sum of its incident edge labels. -/
def color (x : H.edgeSet → ℝ) (v : α) : ℝ :=
  ∑ e : H.edgeSet, if v ∈ e.val then x e else 0

private def edges (e : H.edgeSet) : Finset α := e.val.toFinite.toFinset

@[simp] private theorem mem_edges {e : H.edgeSet} {v : α} :
    v ∈ edges H e ↔ v ∈ e.val := Set.Finite.mem_toFinset _

private theorem size_edges (e : H.edgeSet) : #(edges H e) = e.val.ncard :=
  (Set.ncard_eq_toFinset_card _).symm

open scoped Classical in
private theorem sum_eq (x : H.edgeSet → ℝ) (v : α) :
    incidentSum (edges H) x v = color H x v := by
  simp [incidentSum, color]

/-- The weak 1-2-3 conjecture for uniform hypergraphs with no isolated edge.
Every edge may have its own list of three distinct positive real numbers. -/
theorem weak_list123 (hr : 2 ≤ r)
    (uniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (notIsolated : ∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f)
    (L : H.edgeSet → Finset ℝ) (length : ∀ e, 2 < #(L e))
    (pos : ∀ e, ∀ t ∈ L e, 0 < t) :
    ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v := by
  classical
  have hinj : Function.Injective (edges H) :=
    fun _ _ h ↦ Subtype.ext (Set.Finite.toFinset_inj.mp h)
  have hm (e : H.edgeSet) : ∃ f, e ≠ f ∧ ∃ v ∈ edges H e, v ∈ edges H f := by
    obtain ⟨f, hne, -, hf, v, hv, hw⟩ := notIsolated e e.property
    exact ⟨⟨f, hf⟩, fun h ↦ hne (congrArg Subtype.val h), v, (mem_edges H).mpr hv,
      (mem_edges H).mpr hw⟩
  obtain ⟨x, hx, h⟩ := weak_family (edges H) hinj (show 0 < r by omega)
    (fun e ↦ (size_edges H e).trans (uniform _ e.property)) hm L length pos
  exact ⟨x, hx, fun e he ↦ by simpa only [mem_edges, sum_eq] using h ⟨e, he⟩⟩

/-- The strong weighting conjecture with lists of size r(r−1)+1 and vertex offsets.
No two distinct vertices in an edge may have the same set of incident edges. -/
theorem strong_list (rank : ∀ e ∈ H.edgeSet, e.ncard ≤ r)
    (noTwins : ∀ u v, H.Adj u v → u ≠ v → ∃ e ∈ H.edgeSet, ¬(u ∈ e ↔ v ∈ e))
    (b : α → ℝ) (L : H.edgeSet → Finset ℝ) (length : ∀ e, r * (r - 1) < #(L e)) :
    ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ u v, H.Adj u v → u ≠ v → b u + color H x u ≠ b v + color H x v := by
  classical
  have sep : separated (edges H) := by
    rintro u v ⟨f, hu, hv⟩ same
    by_contra ne
    obtain ⟨e, he, diff⟩ := noTwins u v
      ⟨f, f.property, (mem_edges H).mp hu, (mem_edges H).mp hv⟩ ne
    exact diff (by simpa only [mem_edges] using same ⟨e, he⟩)
  obtain ⟨x, hx, h⟩ := strong_family (edges H)
    (fun e ↦ (size_edges H e).trans_le (rank _ e.property)) sep b L length
  refine ⟨x, hx, ?_⟩
  rintro u v ⟨e, he, hu, hv⟩ huv
  simp only [sum_eq, mem_edges] at h
  exact h u v ⟨⟨e, he⟩, hu, hv⟩ huv

end Statements

/-- A list version of Grytczuk's Conjecture 14 (arXiv:2003.02887).
Any two distinct intersecting members of a family of sets must have different sums. -/
theorem distinguish_intersecting {α : Type} [Finite α] [DecidableEq α]
    (𝓕 : Finset (Finset α)) (degree : ∀ a, #{s ∈ 𝓕 | a ∈ s} ≤ r)
    (b : Finset α → ℝ) (L : α → Finset ℝ) (length : ∀ a, r * (r - 1) < #(L a)) :
    ∃ x : α → ℝ, (∀ a, x a ∈ L a) ∧ ∀ s ∈ 𝓕, ∀ t ∈ 𝓕, (s ∩ t).Nonempty → s ≠ t →
      b s + ∑ a ∈ s, x a ≠ b t + ∑ a ∈ t, x a := by
  classical
  let := Fintype.ofFinite α
  let F : α → Finset 𝓕 := fun a ↦ {s | a ∈ s.val}
  have mem (a : α) (s : 𝓕) : s ∈ F a ↔ a ∈ s.val := by simp [F]
  have size (a : α) : #(F a) ≤ r := by
    refine le_trans ?_ (degree a)
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    exact fun s hs ↦ mem_filter.mpr ⟨s.property, (mem _ _).mp hs⟩
  have sep : separated F := by
    intro s t _ h
    apply Subtype.ext
    exact Finset.ext fun a ↦ (mem a s).symm.trans ((h a).trans (mem a t))
  obtain ⟨x, hx, h⟩ := strong_family F size sep (fun s ↦ b s.val) L length
  have eq (s : 𝓕) : incidentSum F x s = ∑ a ∈ s.val, x a := by
    simp [incidentSum, mem, sum_ite_mem]
  refine ⟨x, hx, ?_⟩
  rintro s hs t ht ⟨a, ha⟩ hne
  obtain ⟨has, hat⟩ := mem_inter.mp ha
  simpa only [eq] using h ⟨s, hs⟩ ⟨t, ht⟩ ⟨a, (mem _ _).mpr has, (mem _ _).mpr hat⟩
    (fun e ↦ hne (congrArg Subtype.val e))

end LittleGrasshopper.Hypergraph123
