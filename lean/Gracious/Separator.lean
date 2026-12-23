/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Minor

/-!
# Separators and fragments of graphs without a complete minor

The separator theorem of Alon, Seymour and Thomas, and property (P2) as a consequence.

* `exists_hitting`: given sets `A i`, either a small connected set meets all of them, or a small
  set `Z` separates them, in the sense that no connected set that avoids `Z` meets all of them.
* `Model`: disjoint connected sets `C i`, some of them empty, any two of the others joined by an
  edge, with a small subset `X i` of each, and a component `B` of the rest of `U` without the sets
  `X i` that contains more than half of `U`.
* `Model.exists_smaller`: if small sets do not separate `U`, then `B` can be made smaller. A small
  connected set that has neighbors in all `C i` becomes a new `C i`. Otherwise a small set `Z`
  separates the neighborhoods of the sets `C i` in `B`, and one `C i` grows into `B`.
* `exists_separator`: hence a set of about `√(h n)` vertices halves a graph without the minor `K_h`.
* `fragments_of_not_isMinor`: repeated separation gives (P2).
-/

namespace LittleGrasshopper.Gracious

variable {V : Type*} {G : SimpleGraph V}

/-! ### Hitting sets -/

/-- Let `A i` be `h` sets, and let `r ≥ 1`. Either a connected subset of `B` with at most `r`
vertices meets all `A i`, or there is a set `Z ⊆ B` with at most `h * |B| / r` vertices such that no
connected subset of `B \ Z` meets all `A i`. -/
theorem exists_hitting [Finite V] (G : SimpleGraph V) {h r : ℕ} (hr : 1 ≤ r) (B : Set V)
    (A : Fin h → Set V) :
    (∃ T ⊆ B, T.Nonempty ∧ ConnOn G T ∧ T.ncard ≤ r ∧ ∀ i, ∃ x ∈ T, x ∈ A i) ∨
    ∃ Z ⊆ B, r * Z.ncard ≤ h * B.ncard ∧
      ∀ D ⊆ B \ Z, D.Nonempty → ConnOn G D → ∃ i, ∀ x ∈ D, x ∉ A i := by
  refine or_iff_not_imp_left.2 fun hT ↦ ?_
  -- `(v, i) ∈ R j`: some connected set of at most `j` vertices contains `v` and meets the first `i`
  -- of the sets `A i`
  let R : ℕ → Set (V × Fin (h + 1)) := fun j ↦ {p | p.1 ∈ B ∧ ∃ T ⊆ B, ConnOn G T ∧ p.1 ∈ T ∧
    T.ncard ≤ j ∧ ∀ l : Fin h, l.val < p.2.val → ∃ x ∈ T, x ∈ A l}
  have hmono : ∀ j, R j ⊆ R (j + 1) := fun j p ⟨hp, T, hTB, hTc, hpT, hTj, hTA⟩ ↦
    ⟨hp, T, hTB, hTc, hpT, hTj.trans j.le_succ, hTA⟩
  have hR1 : B.ncard ≤ (R 1).ncard := by
    rw [← Set.ncard_image_of_injective B (Prod.mk_left_injective (0 : Fin (h + 1)))]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hv, {v}, Set.singleton_subset_iff.2 hv, connOn_singleton G v, rfl, by simp, by simp⟩
  have hRB : ∀ j, (R j).ncard ≤ B.ncard * (h + 1) := fun j ↦ by
    calc (R j).ncard ≤ (B ×ˢ (Set.univ : Set (Fin (h + 1)))).ncard :=
          Set.ncard_le_ncard fun p hp ↦ ⟨hp.1, trivial⟩
      _ = B.ncard * (h + 1) := by simp [Set.ncard_prod, Set.ncard_univ]
  -- one of the `r` differences `R (j + 1) \ R j` is small
  obtain ⟨j, hj1, hjr, hj⟩ : ∃ j, 1 ≤ j ∧ j ≤ r ∧ r * (R (j + 1) \ R j).ncard ≤ h * B.ncard := by
    by_contra! hlt
    have key : ∀ m ≤ r, r * (R 1).ncard + m * (h * B.ncard + 1) ≤ r * (R (m + 1)).ncard := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hlt (m + 1) (by omega) hm
        have h3 := Set.ncard_sdiff_add_ncard_of_subset (hmono (m + 1))
        rw [← h3]
        linarith
    have h1 := key r le_rfl
    have h2 := Nat.mul_le_mul_left r (hRB (r + 1))
    have h3 := Nat.mul_le_mul_left r hR1
    nlinarith
  refine ⟨Prod.fst '' (R (j + 1) \ R j), ?_,
    (Nat.mul_le_mul_left r (Set.ncard_image_le)).trans hj, fun D hD ⟨d, hd⟩ hDc ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.1.1
  by_contra! hDA
  have hDR : ∀ v ∈ D, ∀ i, (v, i) ∈ R (j + 1) → (v, i) ∈ R j := fun v hv i hi ↦ by
    by_contra hi'
    exact (hD hv).2 ⟨(v, i), ⟨hi, hi'⟩, rfl⟩
  have key : ∀ (i : ℕ) (hi : i < h + 1), ∀ v ∈ D, (v, (⟨i, hi⟩ : Fin (h + 1))) ∈ R j := by
    intro i
    induction i with
    | zero =>
      exact fun hi v hv ↦ ⟨(hD hv).1, {v}, Set.singleton_subset_iff.2 (hD hv).1,
        connOn_singleton G v, rfl, by simpa using hj1, by simp⟩
    | succ i ih =>
      intro hi
      refine hDc {v | (v, (⟨i + 1, hi⟩ : Fin (h + 1))) ∈ R j} ?_ fun v hv hvR w hw hvw ↦ ?_
      · obtain ⟨x, hx, hxA⟩ := hDA ⟨i, by omega⟩
        obtain ⟨hxB, T, hTB, hTc, hxT, hTj, hTA⟩ := ih (by omega) x hx
        refine ⟨x, hx, hxB, T, hTB, hTc, hxT, hTj, fun l hl ↦ ?_⟩
        obtain hl | hl := (Nat.lt_succ_iff.1 hl).lt_or_eq
        · exact hTA l hl
        · exact ⟨x, hxT, by rwa [show l = ⟨i, by omega⟩ from Fin.ext hl]⟩
      · obtain ⟨-, T, hTB, hTc, hvT, hTj, hTA⟩ := hvR
        refine hDR w hw _ ⟨(hD hw).1, insert w T, Set.insert_subset (hD hw).1 hTB,
          hTc.insert_of_adj hvT hvw, .inl rfl, (Set.ncard_insert_le w T).trans (by omega),
          fun l hl ↦ ?_⟩
        obtain ⟨x, hx, hxA⟩ := hTA l hl
        exact ⟨x, .inr hx, hxA⟩
  obtain ⟨-, T, hTB, hTc, hdT, hTj, hTA⟩ := key h (by omega) d hd
  exact hT ⟨T, hTB, ⟨d, hdT⟩, hTc, hTj.trans hjr, fun i ↦ hTA i i.isLt⟩

/-! ### The separator theorem -/

/-- The data in the proof of the separator theorem. -/
structure Model (G : SimpleGraph V) (U : Set V) (s : ℕ) {h : ℕ} (C X : Fin h → Set V) (B : Set V) :
    Prop where
  sub : ∀ i, C i ⊆ U
  conn : ∀ i, ConnOn G (C i)
  disj : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  adj : ∀ i j, i ≠ j → (C i).Nonempty → (C j).Nonempty → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y
  subX : ∀ i, X i ⊆ C i
  cardX : ∀ i, (X i).ncard ≤ s
  subB : B ⊆ U
  connB : ConnOn G B
  large : U.ncard < 2 * B.ncard
  disjB : ∀ i, Disjoint (C i) B
  closed : ∀ x ∈ B, ∀ y ∈ U, G.Adj x y → y ∈ B ∨ ∃ i, y ∈ X i

variable {U B : Set V} {s h : ℕ} {C X : Fin h → Set V}

/-- The sets `C i` without a neighbor in `B` can be dropped. -/
theorem Model.normalize [Finite V] (M : Model G U s C X B) : ∃ C' X' : Fin h → Set V,
    Model G U s C' X' B ∧ ∀ i, (C' i).Nonempty → ∃ v ∈ B, ∃ w ∈ C' i, G.Adj v w := by
  have hsub : ∀ i, {x ∈ C i | ∃ v ∈ B, ∃ w ∈ C i, G.Adj v w} ⊆ C i := fun i x hx ↦ hx.1
  have heq : ∀ i, {x ∈ C i | ∃ v ∈ B, ∃ w ∈ C i, G.Adj v w}.Nonempty →
      {x ∈ C i | ∃ v ∈ B, ∃ w ∈ C i, G.Adj v w} = C i := fun i ⟨x, hx⟩ ↦
    (hsub i).antisymm fun y hy ↦ ⟨hy, hx.2⟩
  refine ⟨fun i ↦ {x ∈ C i | ∃ v ∈ B, ∃ w ∈ C i, G.Adj v w},
    fun i ↦ {x ∈ X i | ∃ v ∈ B, ∃ w ∈ C i, G.Adj v w}, ⟨fun i ↦ (hsub i).trans (M.sub i),
    fun i ↦ ?_, fun i j hij ↦ (M.disj i j hij).mono (hsub i) (hsub j), fun i j hij hi hj ↦ ?_,
    fun i x hx ↦ ⟨M.subX i hx.1, hx.2⟩,
    fun i ↦ (Set.ncard_le_ncard (Set.sep_subset _ _)).trans (M.cardX i), M.subB, M.connB, M.large,
    fun i ↦ (M.disjB i).mono_left (hsub i), fun x hx y hy hxy ↦ ?_⟩, fun i hi ↦ ?_⟩
  · intro T hT
    obtain ⟨x, hx, _⟩ := id hT
    rw [heq i ⟨x, hx⟩] at hT ⊢
    exact M.conn i T hT
  · have := M.adj i j hij (hi.mono (hsub i)) (hj.mono (hsub j))
    rwa [← heq i hi, ← heq j hj] at this
  · refine (M.closed x hx y hy hxy).imp_right fun ⟨i, hi⟩ ↦ ⟨i, hi, x, hx, y, M.subX i hi, hxy⟩
  · dsimp only at hi ⊢
    rw [heq i hi]
    exact hi.some_mem.2

/-- Replace one of the sets `C i`, together with `X i`, and shrink `B`. -/
theorem Model.update (M : Model G U s C X B) (i₀ : Fin h) {P Q B' : Set V} (hPU : P ⊆ U)
    (hP : ConnOn G P) (hPd : ∀ j ≠ i₀, Disjoint P (C j))
    (hPa : ∀ j ≠ i₀, (C j).Nonempty → ∃ x ∈ P, ∃ y ∈ C j, G.Adj x y) (hQP : Q ⊆ P)
    (hQ : Q.ncard ≤ s) (hB'B : B' ⊆ B) (hB' : ConnOn G B') (hl : U.ncard < 2 * B'.ncard)
    (hPB : Disjoint P B')
    (hc : ∀ x ∈ B', ∀ y ∈ U, G.Adj x y → y ∈ B' ∨ y ∈ Q ∨ ∃ j ≠ i₀, y ∈ X j) :
    Model G U s (Function.update C i₀ P) (Function.update X i₀ Q) B' where
  sub i := by
    obtain rfl | hi := eq_or_ne i i₀
    · simpa using hPU
    · simpa [hi] using M.sub i
  conn i := by
    obtain rfl | hi := eq_or_ne i i₀
    · simpa using hP
    · simpa [hi] using M.conn i
  disj i j hij := by
    obtain rfl | hi := eq_or_ne i i₀
    · simpa [hij.symm] using hPd j hij.symm
    · obtain rfl | hj := eq_or_ne j i₀
      · simpa [hi] using (hPd i hi).symm
      · simpa [hi, hj] using M.disj i j hij
  adj i j hij := by
    obtain rfl | hi := eq_or_ne i i₀
    · simpa [hij.symm] using fun _ ↦ hPa j hij.symm
    · obtain rfl | hj := eq_or_ne j i₀
      · intro hi' _
        simp only [ne_eq, hi, not_false_eq_true, Function.update_of_ne, Function.update_self]
          at hi' ⊢
        obtain ⟨x, hx, y, hy, hxy⟩ := hPa i hi hi'
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · simpa [hi, hj] using M.adj i j hij
  subX i := by
    obtain rfl | hi := eq_or_ne i i₀
    · simpa using hQP
    · simpa [hi] using M.subX i
  cardX i := by
    obtain rfl | hi := eq_or_ne i i₀
    · simpa using hQ
    · simpa [hi] using M.cardX i
  subB := hB'B.trans M.subB
  connB := hB'
  large := hl
  disjB i := by
    obtain rfl | hi := eq_or_ne i i₀
    · simpa using hPB
    · simpa [hi] using (M.disjB i).mono_right hB'B
  closed x hx y hy hxy := by
    refine (hc x hx y hy hxy).imp_right ?_
    rintro (h | ⟨j, hj, h⟩)
    · exact ⟨i₀, by simpa using h⟩
    · exact ⟨j, by simpa [hj] using h⟩

theorem Model.ncard_iUnion_le [Finite V] (M : Model G U s C X B) : (⋃ i, X i).ncard ≤ h * s := by
  classical
  have := Fintype.ofFinite V
  have h1 : (⋃ i, X i) = ((Finset.univ.biUnion fun i ↦ (X i).toFinset : Finset V) : Set V) := by
    ext; simp
  rw [h1, Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul _ _ s fun i _ ↦ ?_).trans (by simp)
  rw [← Set.ncard_eq_toFinset_card']
  exact M.cardX i

/-- A connected set in `U` with more than half of the vertices, and disjoint from the sets `X i`,
is contained in `B`. -/
theorem Model.subset [Finite V] (M : Model G U s C X B) {D : Set V} (hD : ConnOn G D) (hDU : D ⊆ U)
    (hl : U.ncard < 2 * D.ncard) (hDX : ∀ i, Disjoint (X i) D) : D ⊆ B := by
  refine hD B ?_ fun x _ hxB y hy hxy ↦ (M.closed x hxB y (hDU hy) hxy).resolve_right
    fun ⟨i, hi⟩ ↦ Set.disjoint_left.1 (hDX i) hi hy
  by_contra! hdis
  have h1 := Set.ncard_union_eq (Set.disjoint_left.2 hdis)
  have h2 := Set.ncard_le_ncard (Set.union_subset hDU M.subB)
  have := M.large
  omega

/-- If the removal of `(h + 1) * s` vertices never destroys the connected subsets of `U` with more
than half of the vertices, then the set `B` of a model can be made smaller. -/
theorem Model.exists_smaller [Finite V] (M : Model G U s C X B) (hs : 1 ≤ s)
    (hU : h * U.ncard ≤ s * s) (hG : ¬ CliqueOn G U h)
    (hbig : ∀ Y ⊆ U, Y.ncard ≤ (h + 1) * s → ∃ D ⊆ U \ Y, ConnOn G D ∧ U.ncard < 2 * D.ncard ∧
      ∀ x ∈ D, ∀ y ∈ U, G.Adj x y → y ∈ D ∨ y ∈ Y)
    (hN : ∀ i, (C i).Nonempty → ∃ v ∈ B, ∃ w ∈ C i, G.Adj v w) :
    ∃ (C' X' : Fin h → Set V) (B' : Set V), Model G U s C' X' B' ∧ B'.ncard < B.ncard := by
  have hXU : (⋃ i, X i) ⊆ U := Set.iUnion_subset fun i ↦ (M.subX i).trans (M.sub i)
  have hXB : ∀ i, Disjoint (X i) B := fun i ↦ (M.disjB i).mono_left (M.subX i)
  obtain ⟨T, hTB, hTn, hTc, hTs, hTA⟩ | ⟨Z, hZB, hZs, hZ⟩ :=
    exists_hitting G hs B fun i ↦ {v ∈ B | (C i).Nonempty → ∃ w ∈ C i, G.Adj v w}
  · -- `T` is a new branch set
    obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ (C i).Nonempty := by
      by_contra! hne
      exact hG ⟨C, M.sub, hne, M.conn, fun i j ↦ M.disj i j, fun i j hij ↦
        M.adj i j hij (hne i) (hne j)⟩
    have hTX : ((⋃ i, X i) ∪ T).ncard ≤ (h + 1) * s := by
      have := Set.ncard_union_le (⋃ i, X i) T
      have := M.ncard_iUnion_le
      rw [add_mul]
      omega
    obtain ⟨D, hDU, hDc, hDl, hD⟩ := hbig _ (Set.union_subset hXU (hTB.trans M.subB)) hTX
    have hDT : Disjoint T D := Set.disjoint_left.2 fun x hx hxD ↦ (hDU hxD).2 (.inr hx)
    have hDB : D ⊆ B := M.subset hDc (hDU.trans Set.sdiff_subset) hDl fun i ↦
      Set.disjoint_left.2 fun x hx hxD ↦ (hDU hxD).2 (.inl (Set.mem_iUnion.2 ⟨i, hx⟩))
    refine ⟨_, _, D, M.update i₀ (P := T) (Q := T) (hTB.trans M.subB) hTc
      (fun j _ ↦ ((M.disjB j).mono_right hTB).symm) (fun j _ hj ↦ ?_) subset_rfl hTs hDB hDc hDl
      hDT fun x hx y hy hxy ↦ ?_, Set.ncard_lt_ncard ⟨hDB, fun hBD ↦ ?_⟩⟩
    · obtain ⟨x, hx, -, hxA⟩ := hTA j
      exact ⟨x, hx, hxA hj⟩
    · obtain h | h | h := hD x hx y hy hxy
      · exact .inl h
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
        exact .inr (.inr ⟨j, fun h ↦ hi₀ ⟨y, h ▸ M.subX j hj⟩, hj⟩)
      · exact .inr (.inl h)
    · obtain ⟨x, hx⟩ := hTn
      exact Set.disjoint_left.1 hDT hx (hBD (hTB hx))
  · -- one of the branch sets grows
    have hZs' : Z.ncard ≤ s := by
      have := Nat.mul_le_mul_left h (Set.ncard_le_ncard M.subB)
      exact Nat.le_of_mul_le_mul_left (hZs.trans (this.trans hU)) hs
    have hZX : ((⋃ i, X i) ∪ Z).ncard ≤ (h + 1) * s := by
      have := Set.ncard_union_le (⋃ i, X i) Z
      have := M.ncard_iUnion_le
      rw [add_mul]
      omega
    obtain ⟨D, hDU, hDc, hDl, hD⟩ := hbig _ (Set.union_subset hXU (hZB.trans M.subB)) hZX
    have hDZ : Disjoint Z D := Set.disjoint_left.2 fun x hx hxD ↦ (hDU hxD).2 (.inr hx)
    have hDB : D ⊆ B := M.subset hDc (hDU.trans Set.sdiff_subset) hDl fun i ↦
      Set.disjoint_left.2 fun x hx hxD ↦ (hDU hxD).2 (.inl (Set.mem_iUnion.2 ⟨i, hx⟩))
    have hDn : D.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨i, hi⟩ := hZ D (fun x hx ↦ ⟨hDB hx, fun h ↦ Set.disjoint_left.1 hDZ h hx⟩) hDn hDc
    have hCi : (C i).Nonempty := by
      by_contra hne
      obtain ⟨x, hx⟩ := hDn
      exact hi x hx ⟨hDB hx, fun h ↦ (hne h).elim⟩
    replace hi : ∀ x ∈ D, ∀ w ∈ C i, ¬ G.Adj x w := fun x hx w hw hxw ↦
      hi x hx ⟨hDB hx, fun _ ↦ ⟨w, hw, hxw⟩⟩
    -- the components of `B \ D` with a neighbor in `C i`
    let R : Set V := {v | ∃ E ⊆ B \ D, ConnOn G E ∧ v ∈ E ∧ ∃ x ∈ E, ∃ w ∈ C i, G.Adj x w}
    have hRB : R ⊆ B \ D := by
      rintro v ⟨E, hE, -, hv, -⟩
      exact hE hv
    have hRc : ∀ x ∈ R, ∀ y ∈ B \ D, G.Adj x y → y ∈ R := by
      rintro x ⟨E, hE, hEc, hx, z, hz, hzC⟩ y hy hxy
      exact ⟨insert y E, Set.insert_subset hy hE, hEc.insert_of_adj hx hxy, .inl rfl, z, .inr hz,
        hzC⟩
    have hRC : ∀ x ∈ B, ∀ w ∈ C i, G.Adj x w → x ∈ R := fun x hx w hw hxw ↦
      ⟨{x}, Set.singleton_subset_iff.2 ⟨hx, fun h ↦ hi x h w hw hxw⟩, connOn_singleton G x, rfl, x,
        rfl, w, hw, hxw⟩
    have hDR : D ⊆ B \ R := fun x hx ↦ ⟨hDB hx, fun h ↦ (hRB h).2 hx⟩
    refine ⟨_, _, B \ R, M.update i (P := C i ∪ R) (Q := {y ∈ R | ∃ x ∈ D, G.Adj x y})
      (Set.union_subset (M.sub i) (hRB.trans (Set.sdiff_subset.trans M.subB))) ?_ (fun j hj ↦ ?_)
      (fun j hj hjn ↦ ?_) (fun y hy ↦ .inr hy.1) ?_ Set.sdiff_subset ?_
      (hDl.trans_le (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard hDR))) ?_ fun x hx y hy hxy ↦ ?_,
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hBR ↦ ?_⟩⟩
    · -- `C i ∪ R` is connected
      intro T hT hTc
      have hER : ∀ E ⊆ B \ D, ConnOn G E → (∃ x ∈ E, ∃ w ∈ C i, G.Adj x w) → (∃ x ∈ E, x ∈ T) →
          E ⊆ T := fun E hE hEc hEw hET ↦ by
        have hsub : E ⊆ R := fun v hv ↦ ⟨E, hE, hEc, hv, hEw⟩
        exact hEc T hET fun x hx hxT y hy hxy ↦ hTc x (.inr (hsub hx)) hxT y (.inr (hsub hy)) hxy
      have hCT : C i ⊆ T := by
        refine M.conn i T ?_ fun x hx hxT y hy hxy ↦ hTc x (.inl hx) hxT y (.inl hy) hxy
        obtain ⟨v, hv | hv, hvT⟩ := hT
        · exact ⟨v, hv, hvT⟩
        · obtain ⟨E, hE, hEc, hvE, x, hx, w, hw, hxw⟩ := id hv
          exact ⟨w, hw, hTc x (.inr ⟨E, hE, hEc, hx, x, hx, w, hw, hxw⟩)
            (hER E hE hEc ⟨x, hx, w, hw, hxw⟩ ⟨v, hvE, hvT⟩ hx) w (.inl hw) hxw⟩
      refine Set.union_subset hCT ?_
      rintro v ⟨E, hE, hEc, hv, x, hx, w, hw, hxw⟩
      exact hER E hE hEc ⟨x, hx, w, hw, hxw⟩ ⟨x, hx, hTc w (.inl hw) (hCT hw) x
        (.inr ⟨E, hE, hEc, hx, x, hx, w, hw, hxw⟩) hxw.symm⟩ hv
    · exact Set.disjoint_union_left.2 ⟨M.disj i j hj.symm,
        ((M.disjB j).mono_right (hRB.trans Set.sdiff_subset)).symm⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := M.adj i j hj.symm hCi hjn
      exact ⟨x, .inl hx, y, hy, hxy⟩
    · refine (Set.ncard_le_ncard ?_).trans hZs'
      rintro y ⟨hy, x, hx, hxy⟩
      obtain h | h | h := hD x hx y (M.subB (hRB hy).1) hxy
      · exact ((hRB hy).2 h).elim
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
        exact (Set.disjoint_left.1 (hXB j) hj (hRB hy).1).elim
      · exact h
    · -- `B \ R` is connected
      intro T hT hTc
      have key : ∀ T : Set V, (∃ x ∈ B \ R, x ∈ T) →
          (∀ x ∈ B \ R, x ∈ T → ∀ y ∈ B \ R, G.Adj x y → y ∈ T) → ∃ x ∈ D, x ∈ T := by
        intro T ⟨x, hx, hxT⟩ hTc
        by_contra! hDT
        obtain ⟨d, hd⟩ := hDn
        have := M.connB (T ∩ (B \ R)) ⟨x, hx.1, hxT, hx⟩ fun x _ hx y hy hxy ↦ by
          have hyR : y ∈ B \ R := ⟨hy, fun hyR ↦
            hx.2.2 (hRc y hyR x ⟨hx.2.1, fun h ↦ hDT x h hx.1⟩ hxy.symm)⟩
          exact ⟨hTc x hx.2 hx.1 y hyR hxy, hyR⟩
        exact hDT d hd (this (hDB hd)).1
      have hDT : D ⊆ T := hDc T (key T hT hTc) fun x hx hxT y hy hxy ↦
        hTc x (hDR hx) hxT y (hDR hy) hxy
      intro x hx
      by_contra hxT
      obtain ⟨d, hd, hdT⟩ := key Tᶜ ⟨x, hx, hxT⟩ fun x hx hxT y hy hxy hyT ↦
        hxT (hTc y hy hyT x hx hxy.symm)
      exact hdT (hDT hd)
    · rw [Set.disjoint_union_left]
      exact ⟨(M.disjB i).mono_right Set.sdiff_subset, Set.disjoint_sdiff_right⟩
    · obtain h | ⟨j, hj⟩ := M.closed x hx.1 y hy hxy
      · by_cases hyR : y ∈ R
        · refine .inr (.inl ⟨hyR, x, ?_, hxy⟩)
          by_contra hxD
          exact hx.2 (hRc y hyR x ⟨hx.1, hxD⟩ hxy.symm)
        · exact .inl ⟨h, hyR⟩
      · refine .inr (.inr ⟨j, ?_, hj⟩)
        rintro rfl
        exact hx.2 (hRC x hx.1 y (M.subX _ hj) hxy)
    · obtain ⟨v, hv, w, hw, hvw⟩ := hN i hCi
      exact (hBR hv).2 (hRC v hv w hw hvw)

/-- **The separator theorem.** Let `U` be a set of `n` vertices that contains no complete minor with
`h` vertices, and let `s ^ 2 ≥ h * n`. After the removal of at most `(h + 1) * s` vertices, all
connected subsets of `U` have at most `n / 2` vertices. -/
theorem exists_separator [Finite V] (hs : 1 ≤ s) (hU : h * U.ncard ≤ s * s)
    (hG : ¬ CliqueOn G U h) : ∃ X ⊆ U, X.ncard ≤ (h + 1) * s ∧
      ∀ D ⊆ U \ X, ConnOn G D → 2 * D.ncard ≤ U.ncard := by
  by_contra! hno
  have hbig : ∀ Y ⊆ U, Y.ncard ≤ (h + 1) * s → ∃ D ⊆ U \ Y, ConnOn G D ∧ U.ncard < 2 * D.ncard ∧
      ∀ x ∈ D, ∀ y ∈ U, G.Adj x y → y ∈ D ∨ y ∈ Y := by
    intro Y hYU hY
    obtain ⟨D, hD, hDc, hDl⟩ := hno Y hYU hY
    obtain ⟨E, hDE, hE, hEc, hEl⟩ := hDc.exists_component
      (Set.nonempty_of_ncard_ne_zero (by omega)) hD
    refine ⟨E, hE, hEc, hDl.trans_le (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard hDE)),
      fun x hx y hy hxy ↦ ?_⟩
    by_cases hyY : y ∈ Y
    exacts [.inr hyY, .inl (hEl x hx y ⟨hy, hyY⟩ hxy)]
  have key : ∀ n (C X : Fin h → Set V) (B : Set V), B.ncard = n → ¬ Model G U s C X B := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro C X B hB M
      obtain ⟨C', X', M', hN⟩ := M.normalize
      obtain ⟨C'', X'', B'', M'', hlt⟩ := M'.exists_smaller hs hU hG hbig hN
      exact ih _ (hB ▸ hlt) C'' X'' B'' rfl M''
  obtain ⟨D, hD, hDc, hDl, hDcl⟩ := hbig ∅ (Set.empty_subset U) (by simp)
  exact key _ (fun _ ↦ ∅) (fun _ ↦ ∅) D rfl
    { sub := by simp
      conn := fun i T hT ↦ by simp at hT
      disj := by simp
      adj := by simp
      subX := by simp
      cardX := by simp
      subB := hD.trans Set.sdiff_subset
      connB := hDc
      large := hDl
      disjB := by simp
      closed := fun x hx y hy hxy ↦ (hDcl x hx y hy hxy).imp_right fun h ↦ h.elim }

/-! ### Repeated separation -/

/-- The number `s` with which `exists_separator` is applied to a set of `b` vertices, for
`2 ^ j * K < b`. -/
theorem exists_separator_size {t j K b : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hK : 64 * (t + 1 : ℝ) ^ 3 ≤ κ ^ 2 * K) (hb : 2 ^ j * K < b) :
    ∃ s : ℕ, 1 ≤ s ∧ t * b ≤ s * s ∧ ((t + 1) * s : ℝ) ≤ κ * (3 / 4) ^ j / 4 * b := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (Nat.zero_le _).trans_lt hb
  have hb' : (2 : ℝ) ^ j * K ≤ b := by exact_mod_cast hb.le
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  set x : ℝ := κ * (3 / 4) ^ j * b / (4 * (t + 1)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hsq : 4 * ((t + 1) * b) ≤ x ^ 2 := by
    have h1 : (1 : ℝ) ≤ (9 / 8) ^ j := one_le_pow₀ (by norm_num)
    have h2 : (9 / 8 : ℝ) ^ j = ((3 / 4) ^ j) ^ 2 * 2 ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]; norm_num
    rw [hx, div_pow, le_div_iff₀ (by positivity)]
    calc 4 * ((t + 1) * b) * (4 * (t + 1)) ^ 2 = 64 * (t + 1 : ℝ) ^ 3 * b := by ring
      _ ≤ κ ^ 2 * K * b := by gcongr
      _ ≤ κ ^ 2 * K * b * (9 / 8) ^ j := le_mul_of_one_le_right (by positivity) h1
      _ = κ ^ 2 * ((3 / 4) ^ j) ^ 2 * b * (2 ^ j * K) := by rw [h2]; ring
      _ ≤ κ ^ 2 * ((3 / 4) ^ j) ^ 2 * b * b := by gcongr
      _ = (κ * (3 / 4) ^ j * b) ^ 2 := by ring
  have hx2 : 2 ≤ x := by nlinarith
  have hs1 : x / 2 ≤ ⌊x⌋₊ := by linarith [Nat.lt_floor_add_one x]
  have hs2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  refine ⟨⌊x⌋₊, Nat.le_floor (by push_cast; linarith), ?_, ?_⟩
  · have : (t * b : ℝ) ≤ ⌊x⌋₊ * ⌊x⌋₊ := by nlinarith
    exact_mod_cast this
  · calc ((t + 1) * ⌊x⌋₊ : ℝ) ≤ (t + 1) * x := by gcongr
      _ = κ * (3 / 4) ^ j / 4 * b := by rw [hx]; field_simp

/-- If all connected subsets of `U` have at most `2 ^ j * K` vertices, then a small set `F` breaks
`U` into connected sets with at most `K` vertices. The `i`-th round costs at most
`κ * (3 / 4) ^ i / 4 * |U|` vertices. -/
theorem exists_fragments [Finite V] {t K : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hK : 64 * (t + 1 : ℝ) ^ 3 ≤ κ ^ 2 * K) (hG : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G) (j : ℕ) :
    ∀ (n : ℕ) (U : Set V), U.ncard = n → (∀ D ⊆ U, ConnOn G D → D.ncard ≤ 2 ^ j * K) →
      ∃ F ⊆ U, (F.ncard : ℝ) ≤ κ * (1 - (3 / 4) ^ j) * U.ncard ∧
        ∀ D ⊆ U \ F, ConnOn G D → D.ncard ≤ K := by
  induction j with
  | zero => exact fun n U _ hU ↦ ⟨∅, Set.empty_subset U, by simp, by simpa using hU⟩
  | succ j ihj =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro U hUn hU
      have hq : (0 : ℝ) < (3 / 4) ^ j := by positivity
      have hq1 : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      obtain rfl | ⟨u, hu⟩ := U.eq_empty_or_nonempty
      · refine ⟨∅, subset_rfl, by simp, fun D hD _ ↦ ?_⟩
        simp [Set.subset_empty_iff.1 (hD.trans Set.sdiff_subset)]
      -- a component `B` of `U`
      obtain ⟨B, huB, hBU, hBc, hBcl⟩ := (connOn_singleton G u).exists_component
        (Set.singleton_nonempty u) (Set.singleton_subset_iff.2 hu)
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hBU
      have hB0 : 0 < B.ncard := (Set.ncard_pos).2 ⟨u, huB rfl⟩
      obtain ⟨F₁, hF₁U, hF₁c, hF₁⟩ := ihn (U \ B).ncard (by omega) (U \ B) rfl
        fun D hD ↦ hU D (hD.trans Set.sdiff_subset)
      obtain ⟨F₂, hF₂B, hF₂c, hF₂⟩ : ∃ F ⊆ B,
          (F.ncard : ℝ) ≤ κ * (1 - (3 / 4) ^ (j + 1)) * B.ncard ∧
            ∀ D ⊆ B \ F, ConnOn G D → D.ncard ≤ K := by
        obtain hle | hlt := le_or_gt B.ncard (2 ^ j * K)
        · obtain ⟨F, hFB, hFc, hF⟩ := ihj _ B rfl fun D hD _ ↦ (Set.ncard_le_ncard hD).trans hle
          refine ⟨F, hFB, hFc.trans ?_, hF⟩
          rw [pow_succ]
          gcongr
          linarith
        · obtain ⟨s, hs, hsB, hsc⟩ := exists_separator_size hκ hK hlt
          obtain ⟨X, hXB, hXc, hX⟩ := exists_separator hs hsB fun h ↦ hG h.isMinor
          have hBK := hU B hBU hBc
          obtain ⟨F, hFB, hFc, hF⟩ := ihj _ (B \ X) rfl fun D hD hDc ↦ by
            have := hX D hD hDc
            rw [pow_succ, mul_right_comm] at hBK
            omega
          refine ⟨X ∪ F, Set.union_subset hXB (hFB.trans Set.sdiff_subset), ?_, fun D hD ↦ hF D ?_⟩
          · have h1 : ((X ∪ F).ncard : ℝ) ≤ X.ncard + F.ncard := by
              exact_mod_cast Set.ncard_union_le X F
            have h2 : (X.ncard : ℝ) ≤ (t + 1) * s := by exact_mod_cast hXc
            have h3 : ((B \ X).ncard : ℝ) ≤ B.ncard := by
              exact_mod_cast Set.ncard_le_ncard Set.sdiff_subset
            have h4 := mul_le_mul_of_nonneg_left h3
              (mul_nonneg hκ.le (sub_nonneg.2 hq1))
            rw [pow_succ]
            linarith
          · rwa [Set.sdiff_sdiff]
      refine ⟨F₁ ∪ F₂, Set.union_subset (hF₁U.trans Set.sdiff_subset) (hF₂B.trans hBU), ?_,
        fun D hD hDc ↦ ?_⟩
      · have h1 : ((F₁ ∪ F₂).ncard : ℝ) ≤ F₁.ncard + F₂.ncard := by
          exact_mod_cast Set.ncard_union_le F₁ F₂
        have h2 : (U.ncard : ℝ) = (U \ B).ncard + B.ncard := by exact_mod_cast hadd.symm
        rw [h2, mul_add]
        linarith
      · by_cases hDB : ∃ x ∈ D, x ∈ B
        · have := hDc B hDB fun x _ hxB y hy hxy ↦ hBcl x hxB y (hD hy).1 hxy
          exact hF₂ D (fun x hx ↦ ⟨this hx, fun h ↦ (hD hx).2 (.inr h)⟩) hDc
        · push Not at hDB
          exact hF₁ D (fun x hx ↦ ⟨⟨(hD hx).1, hDB x hx⟩, fun h ↦ (hD hx).2 (.inl h)⟩) hDc

/-- **Property (P2).** A graph without the minor `K_t` has a set of at most `κ * n` vertices whose
removal leaves only connected sets of bounded size. -/
theorem fragments_of_not_isMinor (t : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∃ K : ℕ,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → Fragments κ K G := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_ge (64 * (t + 1 : ℝ) ^ 3 / κ ^ 2)
  rw [div_le_iff₀' (by positivity)] at hK
  have hK1 : 1 ≤ K := by
    by_contra! h
    obtain rfl : K = 0 := by omega
    have : (0 : ℝ) < 64 * (t + 1) ^ 3 := by positivity
    simp at hK
    linarith
  refine ⟨K, fun {V} _ G hG ↦ ?_⟩
  obtain ⟨F, -, hFc, hF⟩ := exists_fragments hκ hK hG (Fintype.card V) _ Set.univ rfl
    fun D _ _ ↦ by
      calc D.ncard ≤ Fintype.card V := by
            rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
            exact Set.ncard_le_ncard (Set.subset_univ D)
        _ ≤ 2 ^ Fintype.card V * K := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hK1)
  refine ⟨F.toFinset, ?_, fun S hS hSc ↦ ?_⟩
  · rw [← Set.ncard_eq_toFinset_card']
    refine hFc.trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have : (0 : ℝ) < (3 / 4) ^ Fintype.card V := by positivity
    gcongr
    nlinarith
  · have := hF S (fun x hx ↦ ⟨trivial, fun h ↦ Finset.disjoint_left.1 hS hx (by simpa using h)⟩)
      (connected_induce_iff.1 hSc).2
    rwa [Set.ncard_coe_finset] at this

end LittleGrasshopper.Gracious
