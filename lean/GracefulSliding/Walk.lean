/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Hook

/-!
# Changing the last hook

The pieces `1, …, i` are attached by the hooks `u 1, …, u i`, where `u m` leads from the label `y m`
to a tree with root `w m`. We show that the last hook `u i` can be exchanged with an older edge `e₁`
without changing the value. This is easy if the old edge leads to a tree with a different root. If
the root is the same, we first move some piece to a different root, and undo this afterwards. Only
two pieces are moved at any time.
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

/-- A short length that is not in use. -/
def Short (c : ℕ) (K₀ : Edges) (u : ℕ → ℕ × ℕ) (i : ℕ) (σ : ℕ × ℕ) (φ : ℕ) : Prop :=
  2 ≤ σ.1 ∧ σ.1 < c ∧ σ.1 ≠ φ ∧ (∀ e ∈ K₀, e.1 ≠ σ.1) ∧ ∀ m, 1 ≤ m → m ≤ i → (u m).1 ≠ σ.1

/-- Another way to attach the piece `m`, or a way that uses an earlier piece. -/
def Opt (c N : ℕ) (K₀ : Edges) (u : ℕ → ℕ × ℕ) (i : ℕ) (y w : ℕ → ℕ) (m φ : ℕ) : Prop :=
  (∃ e z w', Ends e z w' ∧ z ≤ N ∧ w' < c ∧ w' ≠ w m ∧ e.1 = (u m).1 ∧
    Join (spE K₀) z (y m)) ∨
  (∃ σ z p, Short c K₀ u i σ φ ∧ Ends σ (y m) z ∧ z ≤ N ∧ p < c ∧ p ≠ w m ∧
    Join (spE K₀) z p) ∨
  ∃ σ z m' F w', Short c K₀ u i σ φ ∧ Ends σ (y m) z ∧ z ≤ N ∧ 1 ≤ m' ∧ m' < m ∧
    Join (spE K₀) z (y m') ∧ Ends F z w' ∧ w' < c ∧ w' ≠ w m ∧ F.1 = (u m).1

/-- The situation in which the last hook is changed. -/
structure Sys (c N b : ℕ) (K₀ : Edges) (i : ℕ) (u : ℕ → ℕ × ℕ) (y β w : ℕ → ℕ) (e₁ : ℕ × ℕ)
    (a a' : ℕ) : Prop where
  i1 : 1 ≤ i
  hcN : 2 * c ≤ N
  H₁ : Hook c N b K₀ (Function.update u i e₁) i
  H₂ : Hook c N b K₀ u i
  sK : #{e ∈ K₀ | e.1 < c} + 5 ≤ b
  ends : ∀ m, 1 ≤ m → m ≤ i → Ends (u m) (y m) (β m)
  yN : ∀ m, 1 ≤ m → m ≤ i → y m ≤ N
  βN : ∀ m, 1 ≤ m → m ≤ i → β m ≤ N
  wc : ∀ m, 1 ≤ m → m ≤ i → w m < c
  βw : ∀ m, 1 ≤ m → m ≤ i → Join (spE K₀) (β m) (w m)
  long : ∀ m, 2 ≤ m → m ≤ i → c ≤ (u m).1
  nf : ∀ m, 1 ≤ m → m ≤ i → (u m).1 ≤ N - c
  e1 : c ≤ e₁.1
  e2 : e₁.1 ≤ N - c
  ea : Ends e₁ a a'
  aN : a ≤ N
  aN' : a' ≤ N
  ay : Join (spE K₀) a (y i)
  opt : ∀ m, 1 ≤ m → m ≤ i → ∀ φ, Opt c N K₀ u i y w m φ

/-- Hooks that give the same values as `u`, for both choices of the last hook. -/
structure Good' (c N b : ℕ) (K₀ : Edges) (i : ℕ) (u : ℕ → ℕ × ℕ) (e₁ : ℕ × ℕ) (v : Pos → Cls N)
    (h : ℕ → ℕ × ℕ) : Prop where
  H₁ : Hook c N b K₀ (Function.update h i e₁) i
  H₂ : Hook c N b K₀ (Function.update h i (u i)) i
  v₁ : valE v (hk K₀ (Function.update u i e₁) i) = valE v (hk K₀ (Function.update h i e₁) i)
  v₂ : valE v (hk K₀ u i) = valE v (hk K₀ (Function.update h i (u i)) i)

/-- The piece `m` has been moved to a different root, using at most one earlier piece. -/
def Conf (c N : ℕ) (K₀ : Edges) (u : ℕ → ℕ × ℕ) (i : ℕ) (y w : ℕ → ℕ) (h : ℕ → ℕ × ℕ)
    (m φ : ℕ) : Prop :=
  (∃ e y' z p, h = Function.update u m e ∧ Ends e y' z ∧ y' ≤ N ∧ z ≤ N ∧
    Join (spE K₀) y' (y m) ∧ p < c ∧ p ≠ w m ∧
    (Join (spE K₀) z p ∨ ∃ m₂, 1 ≤ m₂ ∧ m₂ < i ∧ m₂ ≠ m ∧ Join (spE K₀) z (y m₂) ∧ w m₂ = p) ∧
    (e.1 = (u m).1 ∨ Short c K₀ u i e φ)) ∨
  ∃ m' σ z F w', 1 ≤ m' ∧ m' < m ∧ w m' = w m ∧
    h = Function.update (Function.update u m σ) m' F ∧ Short c K₀ u i σ φ ∧ Ends σ (y m) z ∧
    z ≤ N ∧ Join (spE K₀) z (y m') ∧ Ends F z w' ∧ w' < c ∧ w' ≠ w m ∧ F.1 = (u m).1

namespace Sys

variable {c N b i a a' k b' : ℕ} {K₀ : Edges} {u : ℕ → ℕ × ℕ} {y β w : ℕ → ℕ} {e₁ : ℕ × ℕ}
  {v : Pos → Cls N} (S : Sys c N b K₀ i u y β w e₁ a a')

include S

theorem u_ne {m m' : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ i) (h3 : 1 ≤ m') (h4 : m' ≤ i) (h : m ≠ m') :
    (u m).1 ≠ (u m').1 := fun h' ↦ h (S.H₂.inj m m' h1 h2 h3 h4 h')

theorem u_ne_e₁ {m : ℕ} (h1 : 1 ≤ m) (h2 : m < i) : (u m).1 ≠ e₁.1 := by
  intro h
  have := S.H₁.inj m i h1 h2.le S.i1 le_rfl (by
    rw [Function.update_of_ne h2.ne, Function.update_self]; exact h)
  omega

theorem e₁_new : ∀ e ∈ K₀, e.1 ≠ e₁.1 := by
  have := S.H₁.new i S.i1 le_rfl
  rwa [Function.update_self] at this

theorem u_two {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ i) : 2 ≤ (u m).1 :=
  (S.H₂.bas.bd _ (mem_hk.2 (.inr ⟨m, h1, h2, rfl⟩))).1

theorem one_of_short {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ i) (h : (u m).1 < c) : m = 1 := by
  by_contra hm; have := S.long m (by omega) h2; omega

/-- A hook leads to its root. -/
theorem u_root {h : ℕ → ℕ × ℕ} {m j : ℕ} (h1 : 1 ≤ m) (h2 : m < i) (h3 : m ≠ j) (hm : h m = u m) :
    Join (spE (low K₀ h i j)) (y m) (w m) :=
  ((S.ends m h1 h2.le).join.1 (hm ▸ mem_spE (mem_low h1 h2 h3))).trans
    ((S.βw m h1 h2.le).mono K₀_le_low)

theorem good_self : Good' c N b K₀ i u e₁ v u :=
  ⟨S.H₁, by rw [Function.update_eq_self]; exact S.H₂, rfl, by rw [Function.update_eq_self]⟩

variable (hv : Val c N k b' v) (hk' : b ≤ k) (hb : b + 1 ≤ b')

include hv hk' hb

/-- Change a hook below the last one. -/
theorem rehang {h : ℕ → ℕ × ℕ} (G : Good' c N b K₀ i u e₁ v h) {j x x' z z' p p' : ℕ}
    {e' : ℕ × ℕ} (h1 : 1 ≤ j) (h2 : j < i) (hxy : Ends (h j) x x') (hzz : Ends e' z z')
    (hzN : z ≤ N) (hzN' : z' ≤ N) (j1 : Join (spE (low K₀ h i j)) x z)
    (j2 : Join (spE (low K₀ h i j)) x' p) (j3 : Join (spE (low K₀ h i j)) z' p') (hp : p < c)
    (hp' : p' < c) (n1 : ∀ e ∈ K₀, e.1 ≠ e'.1)
    (n2 : ∀ m, 1 ≤ m → m < i → m ≠ j → (h m).1 ≠ e'.1) (n3 : e₁.1 ≠ e'.1) (n4 : (u i).1 ≠ e'.1)
    (h2' : 2 ≤ e'.1) (he0 : (h j).1 ≤ N - c) (s : Finset ℕ) (hs : #s ≤ 4)
    (hs' : ∀ m, 1 ≤ m → m < i → (Function.update h j e' m).1 < c → m ∈ s)
    (hor : p ≠ p' ∨ e'.1 = (h j).1) : Good' c N b K₀ i u e₁ v (Function.update h j e') := by
  have hcN := S.hcN
  have key : ∀ e : ℕ × ℕ, e.1 ≠ e'.1 → Hook c N b K₀ (Function.update h i e) i →
      Hook c N b K₀ (Function.update (Function.update h j e') i e) i ∧
      valE v (hk K₀ (Function.update h i e) i) =
        valE v (hk K₀ (Function.update (Function.update h j e') i e) i) := by
    intro e he H
    have hle : spE (low K₀ h i j) ≤ spE ((K₀ : Set (ℕ × ℕ)) ∪
        Function.update h i e '' {m | 1 ≤ m ∧ m ≤ i ∧ m ≠ j}) := spE_mono low_sub
    have e1 : Function.update h i e j = h j := Function.update_of_ne h2.ne _ _
    rw [Function.update_comm h2.ne]
    refine H.rehang hv hk' hb h1 h2.le (by rw [e1]; exact hxy) hzz hzN hzN'
      (j1.mono hle) (j2.mono hle) (j3.mono hle) hp hp' n1 (fun m h3 h4 h5 ↦ ?_) h2'
      (by rwa [e1]) S.sK (insert i s) ((card_insert_le _ _).trans (by omega))
      (fun m h3 h4 h5 ↦ ?_) (by rwa [e1])
    · by_cases hm : m = i
      · subst hm; rwa [Function.update_self]
      · rw [Function.update_of_ne hm]; exact n2 m h3 (by omega) h5
    · by_cases hm : m = i
      · exact mem_insert.2 (.inl hm)
      · refine mem_insert_of_mem (hs' m h3 (by omega) ?_)
        rw [← Function.update_comm h2.ne, Function.update_of_ne hm] at h5
        exact h5
  obtain ⟨a1, a2⟩ := key e₁ n3 G.H₁
  obtain ⟨b1, b2⟩ := key (u i) n4 G.H₂
  exact ⟨a1, b1, G.v₁.trans a2, G.v₂.trans b2⟩

omit hv hk' hb in
/-- The moved piece has a different root. -/
theorem conf_root {h : ℕ → ℕ × ℕ} {m φ M : ℕ} (C : Conf c N K₀ u i y w h m φ) (h1 : 1 ≤ m)
    (hM : m < M) (hMi : M ≤ i) (hw : w M = w m) :
    ∃ p < c, p ≠ w m ∧ Join (spE (low K₀ h i M)) (y m) p := by
  rcases C with ⟨e, y', z, p, rfl, he, -, -, hy, hp, hpw, hz, -⟩ |
    ⟨m', σ, z, F, w', h2, h3, hw', rfl, -, hσ, -, hz, hF, hwc, hwne, -⟩
  · refine ⟨p, hp, hpw, (hy.symm.mono K₀_le_low).trans (Join.trans (y := z) ?_ ?_)⟩
    · refine he.join.1 ?_
      have := mem_spE (mem_low (K₀ := K₀) (h := Function.update u m e) h1
        (show m < i by omega) hM.ne)
      rwa [Function.update_self] at this
    · rcases hz with hz | ⟨m₂, a1, a2, a3, hz, a4⟩
      · exact hz.mono K₀_le_low
      · have h4 : m₂ ≠ M := by rintro rfl; exact hpw (a4.symm.trans hw)
        exact (hz.mono K₀_le_low).trans
          (a4 ▸ S.u_root a1 a2 h4 (Function.update_of_ne a3 _ _))
  · refine ⟨w', hwc, hwne, Join.trans (y := z) (hσ.join.1 ?_) (hF.join.1 ?_)⟩
    · have := mem_spE (mem_low (K₀ := K₀) (h := Function.update (Function.update u m σ) m' F) h1
        (show m < i by omega) hM.ne)
      rwa [Function.update_of_ne (by omega), Function.update_self] at this
    · have := mem_spE (mem_low (K₀ := K₀) (h := Function.update (Function.update u m σ) m' F) h2
        (show m' < i by omega) (show m' ≠ M by omega))
      rwa [Function.update_self] at this

omit S hv hk' hb in
theorem conf_other {h : ℕ → ℕ × ℕ} {m φ M : ℕ} (C : Conf c N K₀ u i y w h m φ) (hM : m < M) :
    h M = u M := by
  rcases C with ⟨e, y', z, p, rfl, -⟩ | ⟨m', σ, z, F, w', -, h3, -, rfl, -⟩
  · exact Function.update_of_ne (by omega) _ _
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

omit S hv hk' hb in
/-- The forbidden length is not used. -/
theorem conf_len {h : ℕ → ℕ × ℕ} {m : ℕ} {σ : ℕ × ℕ} (C : Conf c N K₀ u i y w h m σ.1)
    (h1 : 1 ≤ m) (hmi : m < i) {φ : ℕ} (hσ : Short c K₀ u i σ φ) :
    ∀ n, 1 ≤ n → n < i → (h n).1 ≠ σ.1 := by
  intro n h2 h3
  rcases C with ⟨e, y', z, p, rfl, -, -, -, -, -, -, -, hor⟩ |
    ⟨m', σ', z, F, w', h4, h5, -, rfl, hσ', -, -, -, -, -, -, hF⟩
  · by_cases hn : n = m
    · subst hn; rw [Function.update_self]
      rcases hor with h | h
      · rw [h]; exact hσ.2.2.2.2 n h2 h3.le
      · exact h.2.2.1
    · rw [Function.update_of_ne hn]; exact hσ.2.2.2.2 n h2 h3.le
  · by_cases hn : n = m'
    · subst hn; rw [Function.update_self, hF]; exact hσ.2.2.2.2 m h1 hmi.le
    · rw [Function.update_of_ne hn]
      by_cases hn' : n = m
      · subst hn'; rw [Function.update_self]; exact hσ'.2.2.1
      · rw [Function.update_of_ne hn']; exact hσ.2.2.2.2 n h2 h3.le

omit hv hk' hb in
theorem conf_short {h : ℕ → ℕ × ℕ} {m φ : ℕ} (C : Conf c N K₀ u i y w h m φ) :
    ∃ m', ∀ n, 1 ≤ n → n < i → (h n).1 < c → n ∈ ({1, m, m'} : Finset ℕ) := by
  rcases C with ⟨e, y', z, p, rfl, -⟩ | ⟨m', σ', z, F, w', h4, h5, -, rfl, -⟩
  · refine ⟨1, fun n h2 h3 h4 ↦ ?_⟩
    by_cases hn : n = m
    · simp [hn]
    · rw [Function.update_of_ne hn] at h4; simp [S.one_of_short h2 h3.le h4]
  · refine ⟨m', fun n h2 h3 h6 ↦ ?_⟩
    by_cases hn : n = m'
    · simp [hn]
    by_cases hn' : n = m
    · simp [hn']
    · rw [Function.update_of_ne hn, Function.update_of_ne hn'] at h6
      simp [S.one_of_short h2 h3.le h6]

/-- **Walk**: every piece can be moved to a different root. -/
theorem walk (m : ℕ) : 1 ≤ m → m < i → ∀ φ, ∃ h, Good' c N b K₀ i u e₁ v h ∧
    Conf c N K₀ u i y w h m φ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro h1 hmi φ
  have hcN := S.hcN
  have hG := S.good_self (v := v)
  have eu := S.ends m h1 hmi.le
  have eβ := (S.βw m h1 hmi.le)
  have ec := S.wc m h1 hmi.le
  have eN := S.yN m h1 hmi.le
  have e₁c := S.e1
  -- change only the hook of `m`
  have direct : ∀ (e : ℕ × ℕ) (y' z p : ℕ), Ends e y' z → y' ≤ N → z ≤ N →
      Join (spE K₀) y' (y m) → p < c → p ≠ w m →
      (Join (spE K₀) z p ∨ ∃ m₂, 1 ≤ m₂ ∧ m₂ < i ∧ m₂ ≠ m ∧ Join (spE K₀) z (y m₂) ∧ w m₂ = p) →
      (e.1 = (u m).1 ∨ Short c K₀ u i e φ) → ∃ h, Good' c N b K₀ i u e₁ v h ∧
        Conf c N K₀ u i y w h m φ := by
    intro e y' z p he hy hz hyy hp hpw hzp hor
    refine ⟨Function.update u m e, ?_, .inl ⟨e, y', z, p, rfl, he, hy, hz, hyy, hp, hpw, hzp, hor⟩⟩
    refine S.rehang hv hk' hb hG h1 hmi eu he hy hz (hyy.symm.mono K₀_le_low)
      (eβ.mono K₀_le_low) (p' := p) ?_ ec hp ?_ ?_ ?_ ?_ ?_ (S.nf m h1 hmi.le) {1, m}
      (card_le_two.trans (by norm_num)) ?_ (.inl hpw.symm)
    · rcases hzp with h | ⟨m₂, a1, a2, a3, h, a4⟩
      · exact h.mono K₀_le_low
      · exact (h.mono K₀_le_low).trans (a4 ▸ S.u_root a1 a2 a3 rfl)
    · rcases hor with h | h
      · rw [h]; exact S.H₂.new m h1 hmi.le
      · exact h.2.2.2.1
    · intro n h2 h3 h4
      rcases hor with h | h
      · rw [h]; exact S.u_ne h2 h3.le h1 hmi.le h4
      · exact h.2.2.2.2 n h2 h3.le
    · rcases hor with h | h
      · rw [h]; exact (S.u_ne_e₁ h1 hmi).symm
      · have := h.2.1; omega
    · rcases hor with h | h
      · rw [h]; exact S.u_ne S.i1 le_rfl h1 hmi.le hmi.ne'
      · exact h.2.2.2.2 i S.i1 le_rfl
    · rcases hor with h | h
      · rw [h]; exact S.u_two h1 hmi.le
      · exact h.1
    · intro n h2 h3 h4
      by_cases hn : n = m
      · simp [hn]
      · rw [Function.update_of_ne hn] at h4; simp [S.one_of_short h2 h3.le h4]
  rcases S.opt m h1 hmi.le φ with ⟨e, z, w', he, hz, hw, hwm, hl, hj⟩ |
    ⟨σ, z, p, hσ, he, hz, hp, hpw, hj⟩ |
    ⟨σ, z, m', F, w', hσ, he, hz, h2, h3, hj, hF, hw, hwm, hl⟩
  · exact direct e z w' w' he hz (by omega) hj hw hwm (.inl (.refl _)) (.inl hl)
  · exact direct σ (y m) z p he eN hz (.refl _) hp hpw (.inl hj) (.inr hσ)
  have hmi' : m' < i := by omega
  by_cases hww : w m' = w m
  swap
  · exact direct σ (y m) z (w m') he eN hz (.refl _) (S.wc m' h2 hmi'.le) hww
      (.inr ⟨m', h2, hmi', h3.ne, hj, rfl⟩) (.inr hσ)
  -- first move the piece `m'`
  obtain ⟨h₀, G₀, C₀⟩ := ih m' h3 h2 hmi' σ.1
  obtain ⟨p, hp, hpw, hpj⟩ := S.conf_root C₀ h2 h3 hmi.le hww.symm
  have hum : h₀ m = u m := conf_other C₀ h3
  have hln := conf_len C₀ h2 hmi' hσ
  obtain ⟨m₀, hsh⟩ := S.conf_short C₀
  have σ₁ : e₁.1 ≠ σ.1 := by have := hσ.2.1; omega
  have G₁ : Good' c N b K₀ i u e₁ v (Function.update h₀ m σ) := by
    refine S.rehang hv hk' hb G₀ h1 hmi (hum ▸ eu) he eN hz (.refl _) (eβ.mono K₀_le_low)
      ((hj.mono K₀_le_low).trans hpj) ec hp hσ.2.2.2.1 (fun n a1 a2 _ ↦ hln n a1 a2) σ₁
      (hσ.2.2.2.2 i S.i1 le_rfl) hσ.1 (hum ▸ S.nf m h1 hmi.le) {m, 1, m', m₀} card_le_four
      (fun n a1 a2 a3 ↦ ?_) (.inl fun h ↦ hpw (h.symm.trans hww.symm))
    by_cases hn : n = m
    · simp [hn]
    · rw [Function.update_of_ne hn] at a3; exact mem_insert_of_mem (hsh n a1 a2 a3)
  have eu' := S.ends m' h2 hmi'.le
  have eβ' := S.βw m' h2 hmi'.le
  have ec' := S.wc m' h2 hmi'.le
  have eN' := S.yN m' h2 hmi'.le
  have Fnew : ∀ e ∈ K₀, e.1 ≠ F.1 := by rw [hl]; exact S.H₂.new m h1 hmi.le
  have F₁ : e₁.1 ≠ F.1 := by rw [hl]; exact (S.u_ne_e₁ h1 hmi).symm
  have Fi : (u i).1 ≠ F.1 := by rw [hl]; exact S.u_ne S.i1 le_rfl h1 hmi.le hmi.ne'
  have F2 : 2 ≤ F.1 := by rw [hl]; exact S.u_two h1 hmi.le
  -- the new configuration
  have fin : Good' c N b K₀ i u e₁ v (Function.update (Function.update u m σ) m' F) →
      ∃ h, Good' c N b K₀ i u e₁ v h ∧ Conf c N K₀ u i y w h m φ := fun h ↦
    ⟨_, h, .inr ⟨m', σ, z, F, w', h2, h3, hww, rfl, hσ, he, hz, hj, hF, hw, hwm, hl⟩⟩
  have hs₂ : ∀ n, 1 ≤ n → n < i → (Function.update u m σ n).1 < c → n ∈ ({1, m} : Finset ℕ) := by
    intro n a1 a2 a3
    by_cases hn : n = m
    · simp [hn]
    · rw [Function.update_of_ne hn] at a3; simp [S.one_of_short a1 a2.le a3]
  have hFn : ∀ n, 1 ≤ n → n < i → (Function.update u m σ n).1 ≠ F.1 := by
    intro n a1 a2
    rw [hl]
    by_cases hn : n = m
    · subst hn; rw [Function.update_self]; exact (hσ.2.2.2.2 n a1 a2.le).symm
    · rw [Function.update_of_ne hn]; exact S.u_ne a1 a2.le h1 hmi.le hn
  rcases C₀ with ⟨e, y', z', p', rfl, he', hy', hz', hyy, hp', hpw', hzp, hor⟩ |
    ⟨m'', σ', z', F', w'', h4, h5, hww', rfl, hσ', he', hz', hj', hF', hw', hwm', hl'⟩
  · -- restore the hook of `m'`, then move it
    have G₂ : Good' c N b K₀ i u e₁ v (Function.update u m σ) := by
      have e2 : Function.update (Function.update (Function.update u m' e) m σ) m' (u m') =
          Function.update u m σ := by
        rw [Function.update_comm h3.ne, Function.update_idem]
        rw [show u m' = Function.update u m σ m' from (Function.update_of_ne h3.ne σ u).symm,
          Function.update_eq_self]
      rw [← e2]
      have e3 : Function.update (Function.update u m' e) m σ m' = e := by
        rw [Function.update_of_ne h3.ne, Function.update_self]
      refine S.rehang hv hk' hb G₁ h2 hmi' (e3 ▸ he') eu' eN' (S.βN m' h2 hmi'.le)
        (hyy.mono K₀_le_low) (p := p') ?_ (eβ'.mono K₀_le_low) hp' ec' (S.H₂.new m' h2 hmi'.le)
        (fun n a1 a2 a3 ↦ ?_) (S.u_ne_e₁ h2 hmi').symm (S.u_ne S.i1 le_rfl h2 hmi'.le hmi'.ne')
        (S.u_two h2 hmi'.le) ?_ {1, m} (card_le_two.trans (by norm_num)) ?_ (.inl hpw')
      · rcases hzp with h | ⟨m₂, a1, a2, a3, h, a4⟩
        · exact h.mono K₀_le_low
        · refine (h.mono K₀_le_low).trans (a4 ▸ S.u_root a1 a2 a3 ?_)
          have : m₂ ≠ m := by rintro rfl; exact hpw' (a4.symm.trans hww.symm)
          rw [Function.update_of_ne this, Function.update_of_ne a3]
      · by_cases hn : n = m
        · subst hn; rw [Function.update_self]; exact (hσ.2.2.2.2 m' h2 hmi'.le).symm
        · rw [Function.update_of_ne hn, Function.update_of_ne a3]
          exact S.u_ne a1 a2.le h2 hmi'.le a3
      · rw [e3]
        rcases hor with h | h
        · rw [h]; exact S.nf m' h2 hmi'.le
        · have := h.2.1; omega
      · rw [e2]; exact hs₂
    refine fin (S.rehang hv hk' hb G₂ h2 hmi' ?_ hF hz (by omega) (hj.symm.mono K₀_le_low)
      (eβ'.mono K₀_le_low) (.refl w') ec' hw Fnew (fun n a1 a2 _ ↦ hFn n a1 a2) F₁ Fi F2 ?_
      {1, m, m'} (card_le_three.trans (by norm_num)) (fun n a1 a2 a3 ↦ ?_)
      (.inl fun h ↦ hwm (h.symm.trans hww)))
    · rw [Function.update_of_ne h3.ne]; exact eu'
    · rw [Function.update_of_ne h3.ne]; exact S.nf m' h2 hmi'.le
    · by_cases hn : n = m'
      · simp [hn]
      · rw [Function.update_of_ne hn] at a3
        have := hs₂ n a1 a2 a3
        rw [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> simp
  · -- restore the hook of `m''`, then move the hook of `m'`
    have hmi'' : m'' < i := by omega
    have eu'' := S.ends m'' h4 hmi''.le
    have eβ'' := S.βw m'' h4 hmi''.le
    set h₂ := Function.update (Function.update u m' σ') m σ with hh₂
    have v1 : h₂ m = σ := Function.update_self _ _ _
    have v2 : h₂ m' = σ' := by rw [hh₂, Function.update_of_ne h3.ne, Function.update_self]
    have v3 : ∀ n, n ≠ m → n ≠ m' → h₂ n = u n := fun n a1 a2 ↦ by
      rw [hh₂, Function.update_of_ne a1, Function.update_of_ne a2]
    have G₂ : Good' c N b K₀ i u e₁ v h₂ := by
      have e1 : Function.update (Function.update (Function.update u m' σ') m'' F') m σ =
          Function.update h₂ m'' F' := Function.update_comm (by omega) _ _ _
      rw [e1] at G₁
      have e2 : Function.update (Function.update h₂ m'' F') m'' (u m'') = h₂ := by
        rw [Function.update_idem, ← v3 m'' (by omega) (by omega), Function.update_eq_self]
      rw [← e2]
      refine S.rehang hv hk' hb G₁ h4 hmi'' (by rw [Function.update_self]; exact hF') eu''
        (S.yN m'' h4 hmi''.le) (S.βN m'' h4 hmi''.le) (hj'.mono K₀_le_low) (.refl w'')
        (eβ''.mono K₀_le_low) hw' (S.wc m'' h4 hmi''.le) (S.H₂.new m'' h4 hmi''.le)
        (fun n a1 a2 a3 ↦ ?_) (S.u_ne_e₁ h4 hmi'').symm (S.u_ne S.i1 le_rfl h4 hmi''.le hmi''.ne')
        (S.u_two h4 hmi''.le) ?_ {1, m, m'} (card_le_three.trans (by norm_num))
        (fun n a1 a2 a3 ↦ ?_) (.inl fun h ↦ hwm' (h.trans hww'))
      · rw [Function.update_of_ne a3]
        by_cases hn : n = m
        · subst hn; rw [v1]; exact (hσ.2.2.2.2 m'' h4 hmi''.le).symm
        by_cases hn' : n = m'
        · subst hn'; rw [v2]; exact (hσ'.2.2.2.2 m'' h4 hmi''.le).symm
        · rw [v3 n hn hn']; exact S.u_ne a1 a2.le h4 hmi''.le a3
      · rw [Function.update_self, hl']; exact S.nf m' h2 hmi'.le
      · rw [e2] at a3
        by_cases hn : n = m
        · simp [hn]
        by_cases hn' : n = m'
        · simp [hn']
        · rw [v3 n hn hn'] at a3; simp [S.one_of_short a1 a2.le a3]
    have e3 : Function.update h₂ m' F = Function.update (Function.update u m σ) m' F := by
      rw [hh₂, Function.update_comm h3.ne, Function.update_idem]
    refine fin (e3 ▸ S.rehang hv hk' hb G₂ h2 hmi' (v2 ▸ he') hF hz (by omega)
      (hj.symm.mono K₀_le_low) (p := w m'') ?_ (.refl w') (S.wc m'' h4 hmi''.le) hw Fnew
      (fun n a1 a2 a3 ↦ ?_) F₁ Fi F2 (by rw [v2]; have := hσ'.2.1; omega) {1, m, m'}
      (card_le_three.trans (by norm_num)) (fun n a1 a2 a3 ↦ ?_)
      (.inl fun h ↦ hwm (h.symm.trans (hww'.trans hww))))
    · exact (hj'.mono K₀_le_low).trans (S.u_root h4 hmi'' h5.ne (v3 m'' (by omega) h5.ne))
    · have := hFn n a1 a2
      by_cases hn : n = m
      · subst hn; rw [v1]; rwa [Function.update_self] at this
      · rw [v3 n hn a3]; rwa [Function.update_of_ne hn] at this
    · by_cases hn' : n = m'
      · simp [hn']
      rw [Function.update_of_ne hn'] at a3
      by_cases hn : n = m
      · simp [hn]
      · rw [v3 n hn hn'] at a3; simp [S.one_of_short a1 a2.le a3]

omit hv hk' hb in
/-- The other end of the old edge has a root. -/
theorem root_a' {h : ℕ → ℕ × ℕ} (G : Good' c N b K₀ i u e₁ v h) :
    ∃ p < c, Join (spE (low K₀ h i i)) a' p := by
  obtain ⟨p, hp, h1⟩ := G.H₂.bas.top a' S.aN'
  have h2 : spE (hk K₀ (Function.update h i (u i)) i : Edges) ≤
      spE (low K₀ h i i) ⊔ span ℚ {δ (y i) - δ (β i)} := by
    refine spE_le fun e he ↦ ?_
    rcases mem_hk.1 (mem_coe.1 he) with he | ⟨m, a1, a2, rfl⟩
    · exact mem_sup_left (mem_spE (.inl he))
    · by_cases hm : m = i
      · subst hm; rw [Function.update_self]
        exact (S.ends m a1 a2).join.2 (mem_sup_right (mem_span_singleton_self _))
      · rw [Function.update_of_ne hm]
        exact mem_sup_left (mem_spE (mem_low a1 (by omega) hm))
  rcases join_sup_pair (graphic_spE _) (h1.mono h2) with h3 | h3 | h3
  · exact ⟨p, hp, h3⟩
  · exfalso
    have h4 := G.H₁.bas.indep (e := e₁)
      (mem_hk.2 (.inr ⟨i, S.i1, le_rfl, Function.update_self _ _ _⟩))
    have h5 := G.H₁.erase_eq S.i1 le_rfl
    rw [Function.update_self, low_eq] at h5
    rw [h5] at h4
    exact h4 (S.ea.join.2 ((S.ay.mono K₀_le_low).trans h3.1.symm))
  · exact ⟨w i, S.wc i S.i1 le_rfl, h3.1.trans ((S.βw i S.i1 le_rfl).mono K₀_le_low)⟩

/-- **The last hook can be changed.** -/
theorem step : valE v (hk K₀ (Function.update u i e₁) i) = valE v (hk K₀ u i) := by
  have hcN := S.hcN
  have hi := S.i1
  have eu := S.ends i hi le_rfl
  have eβ := S.βw i hi le_rfl
  have ec := S.wc i hi le_rfl
  have eN := S.yN i hi le_rfl
  have e₁c := S.e1
  -- change the last hook directly
  have direct : ∀ h, Good' c N b K₀ i u e₁ v h → ∀ m₁ m₂ : ℕ,
      (∀ n, 1 ≤ n → n < i → (h n).1 < c → n ∈ ({1, m₁, m₂} : Finset ℕ)) → ∀ p < c,
      Join (spE (low K₀ h i i)) a' p → p ≠ w i →
      valE v (hk K₀ (Function.update u i e₁) i) = valE v (hk K₀ u i) := by
    intro h G m₁ m₂ hs p hp hj hpw
    rw [G.v₁, G.v₂]
    have h1 := (G.H₁.rehang hv hk' hb hi le_rfl (e' := u i) (z := y i) (z' := β i)
      (p := p) (p' := w i) (by rw [Function.update_self]; exact S.ea) eu eN (S.βN i hi le_rfl)
      (by rw [low_eq]; exact S.ay.mono K₀_le_low) (by rw [low_eq]; exact hj)
      (by rw [low_eq]; exact eβ.mono K₀_le_low) hp ec (S.H₂.new i hi le_rfl)
      (fun m a1 a2 a3 ↦ by
        rw [Function.update_of_ne a3]
        intro h2
        refine a3 (G.H₂.inj m i a1 a2 hi le_rfl ?_)
        rw [Function.update_of_ne a3, Function.update_self]; exact h2)
      (S.u_two hi le_rfl) (by rw [Function.update_self]; exact S.e2) S.sK {i, 1, m₁, m₂}
      (card_le_four.trans (by norm_num)) (fun m a1 a2 a3 ↦ by
        by_cases hm : m = i
        · simp [hm]
        · rw [Function.update_of_ne hm, Function.update_of_ne hm] at a3
          exact mem_insert_of_mem (hs m a1 (by omega) a3)) (.inl hpw)).2
    rwa [Function.update_idem] at h1
  -- change it in two steps
  have via : ∀ h, Good' c N b K₀ i u e₁ v h → ∀ m₁ m₂ : ℕ,
      (∀ n, 1 ≤ n → n < i → (h n).1 < c → n ∈ ({1, m₁, m₂} : Finset ℕ)) →
      Join (spE (low K₀ h i i)) a' (w i) → ∀ (e : ℕ × ℕ) (z z' p' : ℕ), Ends e z z' → z ≤ N →
      z' ≤ N → Join (spE K₀) z (y i) → p' < c → p' ≠ w i → Join (spE (low K₀ h i i)) z' p' →
      (∀ f ∈ K₀, f.1 ≠ e.1) → (∀ m, 1 ≤ m → m < i → (h m).1 ≠ e.1) → 2 ≤ e.1 → e.1 ≤ N - c →
      valE v (hk K₀ (Function.update u i e₁) i) = valE v (hk K₀ u i) := by
    intro h G m₁ m₂ hs hj e z z' p' he hz hz' hzy hp' hpw hzp n1 n2 h2 hNc
    rw [G.v₁, G.v₂]
    obtain ⟨H, h1⟩ := G.H₁.rehang hv hk' hb hi le_rfl (e' := e) (z := z) (z' := z')
      (p := w i) (p' := p') (by rw [Function.update_self]; exact S.ea) he hz hz'
      (by rw [low_eq]; exact (S.ay.trans hzy.symm).mono K₀_le_low) (by rw [low_eq]; exact hj)
      (by rw [low_eq]; exact hzp) ec hp' n1
      (fun m a1 a2 a3 ↦ by rw [Function.update_of_ne a3]; exact n2 m a1 (by omega))
      h2 (by rw [Function.update_self]; exact S.e2) S.sK {i, 1, m₁, m₂}
      (card_le_four.trans (by norm_num)) (fun m a1 a2 a3 ↦ by
        by_cases hm : m = i
        · simp [hm]
        · rw [Function.update_of_ne hm, Function.update_of_ne hm] at a3
          exact mem_insert_of_mem (hs m a1 (by omega) a3)) (.inl hpw.symm)
    rw [Function.update_idem] at H h1
    have h3 := (H.rehang hv hk' hb hi le_rfl (e' := u i) (z := y i) (z' := β i)
      (p := p') (p' := w i) (by rw [Function.update_self]; exact he) eu eN (S.βN i hi le_rfl)
      (by rw [low_eq]; exact hzy.mono K₀_le_low) (by rw [low_eq]; exact hzp)
      (by rw [low_eq]; exact eβ.mono K₀_le_low) hp' ec (S.H₂.new i hi le_rfl)
      (fun m a1 a2 a3 ↦ by
        rw [Function.update_of_ne a3]
        intro h2
        refine a3 (G.H₂.inj m i a1 a2 hi le_rfl ?_)
        rw [Function.update_of_ne a3, Function.update_self]; exact h2)
      (S.u_two hi le_rfl) (by rw [Function.update_self]; exact hNc) S.sK {i, 1, m₁, m₂}
      (card_le_four.trans (by norm_num)) (fun m a1 a2 a3 ↦ by
        by_cases hm : m = i
        · simp [hm]
        · rw [Function.update_of_ne hm, Function.update_of_ne hm] at a3
          exact mem_insert_of_mem (hs m a1 (by omega) a3)) (.inl hpw)).2
    rw [Function.update_idem] at h3
    exact h1.trans h3
  have hG := S.good_self (v := v)
  have hs0 : ∀ n, 1 ≤ n → n < i → (u n).1 < c → n ∈ ({1, 1, 1} : Finset ℕ) := fun n a1 a2 a3 ↦ by
    simp [S.one_of_short a1 a2.le a3]
  obtain ⟨p, hp, hj⟩ := S.root_a' hG
  by_cases hpw : p = w i
  swap
  · exact direct u hG 1 1 hs0 p hp hj hpw
  subst hpw
  rcases S.opt i hi le_rfl 0 with ⟨e, z, w', he, hz, hw, hwm, hl, hj'⟩ |
    ⟨σ, z, p, hσ, he, hz, hp, hpw, hj'⟩ |
    ⟨σ, z, m', F, w', hσ, he, hz, h2, h3, hj', -⟩
  · refine via u hG 1 1 hs0 hj e z w' w' he hz (by omega) hj' hw hwm (.refl _) ?_ ?_ ?_ ?_
    · rw [hl]; exact S.H₂.new i hi le_rfl
    · intro m a1 a2; rw [hl]; exact S.u_ne a1 a2.le hi le_rfl a2.ne
    · rw [hl]; exact S.u_two hi le_rfl
    · rw [hl]; exact S.nf i hi le_rfl
  · exact via u hG 1 1 hs0 hj σ (y i) z p he eN hz (.refl _) hp hpw (hj'.mono K₀_le_low)
      hσ.2.2.2.1 (fun m a1 a2 ↦ hσ.2.2.2.2 m a1 a2.le) hσ.1 (by have := hσ.2.1; omega)
  by_cases hww : w m' = w i
  swap
  · exact via u hG 1 1 hs0 hj σ (y i) z (w m') he eN hz (.refl _) (S.wc m' h2 h3.le) hww
      ((hj'.mono K₀_le_low).trans (S.u_root h2 h3 h3.ne rfl))
      hσ.2.2.2.1 (fun m a1 a2 ↦ hσ.2.2.2.2 m a1 a2.le) hσ.1 (by have := hσ.2.1; omega)
  obtain ⟨h₀, G₀, C₀⟩ := S.walk hv hk' hb m' h2 h3 σ.1
  obtain ⟨m₀, hsh⟩ := S.conf_short C₀
  obtain ⟨p', hp', hj₀⟩ := S.root_a' G₀
  by_cases hpw' : p' = w i
  swap
  · exact direct h₀ G₀ m' m₀ hsh p' hp' hj₀ hpw'
  subst hpw'
  obtain ⟨p, hp₂, hpw₂, hpj⟩ := S.conf_root C₀ h2 h3 le_rfl hww.symm
  exact via h₀ G₀ m' m₀ hsh hj₀ σ (y i) z p he eN hz (.refl _) hp₂ (hww ▸ hpw₂)
    ((hj'.mono K₀_le_low).trans hpj) hσ.2.2.2.1 (conf_len C₀ h2 h3 hσ) hσ.1
    (by have := hσ.2.1; omega)

end Sys

end LittleGrasshopper.Sliding
