import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitPerturb

/-! The entries exactly at a given depth. The secondary integer measures
how far above the diagonal the first possible nonzero entries lie. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {q n : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {a : H}
  {x : Fin n → ℝ} {r : ℝ} {A C : Mat k n} {w : Equiv.Perm (Idx n)}
  {d z : ℤ} {i j : Idx n}

def Tight (ord : k → ℤ) (x : Fin n → ℝ) (r : ℝ) (A : Mat k n) (i j : Idx n) : Prop :=
  A i j ≠ 0 ∧ (ord (A i j) : ℝ) + wt x i - wt x j = r

structure Band (ord : k → ℤ) (x : Fin n → ℝ) (r : ℝ)
    (w : Equiv.Perm (Idx n)) (d : ℤ) (A : Mat k n) : Prop where
  within : Within ord x r A
  bound : ∀ i j, Tight ord x r A i j → d ≤ gap w i j

lemma Within.deep_of_no_tight (ha : Within ord x r A)
    (h : ∀ i j, ¬Tight ord x r A i j) : Deep ord x r A := by
  intro i j hn
  exact (ha i j hn).lt_of_ne (fun he => h i j ⟨hn, he.symm⟩)

lemma Tight.of_add (h : Tight ord x r (A+C) i j) (s : Scale k q ord π)
    (ha : Within ord x r A) (hc : Within ord x r C) :
    Tight ord x r A i j ∨ Tight ord x r C i j := by
  obtain ⟨hn, he⟩ := h
  rw [Matrix.add_apply] at hn he
  rcases ord_add_choice s hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨h₁, le_antisymm (by linarith) (ha i j h₁)⟩
  · exact .inr ⟨h₁, le_antisymm (by linarith) (hc i j h₁)⟩

lemma ord_neg_eq (s : Scale k q ord π) {a : k} (ha : a ≠ 0) : ord (-a) = ord a := by
  have he := s.hn _ (neg_ne_zero.mpr ha)
  rw [norm_neg, s.hn _ ha, zpow_right_inj₀ s.ds.pos s.ds.big.ne', neg_inj] at he
  exact he.symm

lemma Tight.neg (h : Tight ord x r A i j) (s : Scale k q ord π) :
    Tight ord x r (-A) i j := by
  rw [Tight, Matrix.neg_apply, ord_neg_eq s h.1]
  exact ⟨neg_ne_zero.mpr h.1, h.2⟩

lemma Band.mono (ha : Band ord x r w d A) (hz : z ≤ d) : Band ord x r w z A :=
  ⟨ha.within, fun i j h => hz.trans (ha.bound i j h)⟩

lemma Band.add (ha : Band ord x r w d A) (s : Scale k q ord π)
    (hc : Band ord x r w d C) : Band ord x r w d (A+C) :=
  ⟨ha.within.add s hc.within, fun i j h =>
    (h.of_add s ha.within hc.within).elim (ha.bound i j) (hc.bound i j)⟩

lemma Band.mul (ha : Band ord x r w d A) (s : Scale k q ord π)
    (hr : 0 ≤ r) (hc : Band ord x r w z C) : Band ord x r w (d+z) (A*C) := by
  refine ⟨(ha.within.mul s hc.within).mono (by linarith), ?_⟩
  intro i j h
  obtain ⟨l, h₁, h₂, he⟩ := ord_mul_entry s h.1
  have h₃ := ha.within i l h₁
  have h₄ := hc.within l j h₂
  have h₅ := h.2
  rw [← gap_add w i l j]
  exact add_le_add (ha.bound i l ⟨h₁, by linarith⟩) (hc.bound l j ⟨h₂, by linarith⟩)

lemma inv_diff (hg : model g) (a : H) (i j : Idx n) :
    (g a⁻¹ - 1) i j = (g a - 1) (opp j) (opp i) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, hg.inv_entry, Matrix.one_apply, Matrix.one_apply]
  have hi : i = j ↔ opp j = opp i := by
    constructor
    · rintro rfl
      rfl
    · exact fun h => by simpa using congrArg opp h.symm
  simp only [hi]

lemma Band.inv (ha : Band ord x r w d (g a - 1)) (hg : model g) (hw : Signed w) :
    Band ord x r w d (g a⁻¹ - 1) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    rw [inv_diff hg] at h ⊢
    have hh := ha.within _ _ h
    rw [wt_opp, wt_opp] at hh
    linarith
  intro i j h
  rw [← gap_opp hw]
  apply ha.bound
  rw [Tight, inv_diff hg] at h
  rw [Tight, wt_opp, wt_opp]
  exact ⟨h.1, by linarith [h.2]⟩

end LiuSplit
