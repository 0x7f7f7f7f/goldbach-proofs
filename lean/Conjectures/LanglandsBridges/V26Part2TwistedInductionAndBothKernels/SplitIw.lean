import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitCalc
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitOrthogonal

/-! The standard Iwahori subgroup as a weighted lattice stabilizer. -/

namespace LiuSplit

noncomputable section

open LiuInert.Inert (Scale)

variable {n q : ℕ}

def std (n : ℕ) (i : Fin n) : ℝ := ((n : ℝ) - i.val) / (2*(n : ℝ)+1)

lemma std_pos (i : Fin n) : 0 < std n i := by
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  exact div_pos (by linarith) (by positivity)

lemma std_bound (i : Fin n) : std n i < 1/2 := by
  rw [std, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

lemma std_anti : StrictAnti (std n) := by
  intro i j h
  have he : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from h)
  rw [std, std, div_lt_div_iff_of_pos_right (by positivity)]
  linarith

lemma std_wt_bound (i : Idx n) : -(1/2) < wt (std n) i ∧ wt (std n) i < 1/2 := by
  rcases i with i | i
  · rw [show Sum.inl i = e i from rfl, wt_e]
    exact ⟨by linarith [std_pos i], std_bound i⟩
  · rw [show Sum.inr i = f i from rfl, wt_f]
    constructor <;> linarith [std_pos i, std_bound i]

lemma std_wt_anti {i j : Idx n} (h : pos i < pos j) : wt (std n) j < wt (std n) i := by
  rcases i with i | i <;> rcases j with j | j
  · exact std_anti (show i < j from h)
  · change -std n j < std n i
    linarith [std_pos i, std_pos j]
  · change 2*n - 1 - i.val < j.val at h
    omega
  · change 2*n - 1 - i.val < 2*n - 1 - j.val at h
    exact neg_lt_neg (std_anti (show j < i by omega))

variable {k H : Type} [NontriviallyNormedField k] [Group H] {ord : k → ℤ} {π : k}
  {g : H →* Mat k n} {x : Fin n → ℝ} {r : ℝ}

lemma norm_le_one_iff (s : Scale k q ord π) {a : k} (ha : a ≠ 0) :
    ‖a‖ ≤ 1 ↔ 0 ≤ ord a := by
  rw [s.hn _ ha, ← zpow_zero (q : ℝ), zpow_le_zpow_iff_right₀ s.ds.big, neg_nonpos]

lemma norm_lt_one_iff (s : Scale k q ord π) {a : k} (ha : a ≠ 0) :
    ‖a‖ < 1 ↔ 0 < ord a := by
  rw [s.hn _ ha, ← zpow_zero (q : ℝ), zpow_lt_zpow_iff_right₀ s.ds.big, neg_lt_zero]

lemma model.within_inv (hg : model g) {a : H} (ha : Within ord x r (g a)) :
    Within ord x r (g a⁻¹) := by
  intro i j hn
  rw [hg.inv_entry] at hn ⊢
  have h := ha _ _ hn
  rw [wt_opp, wt_opp] at h
  linarith

lemma model.deep_inv (hg : model g) {a : H} (ha : Deep ord x r (g a - 1)) :
    Deep ord x r (g a⁻¹ - 1) := by
  intro i j hn
  have he : (g a⁻¹ - 1) i j = (g a - 1) (opp j) (opp i) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, hg.inv_entry, Matrix.one_apply, Matrix.one_apply]
    have hi : i = j ↔ opp j = opp i := by
      constructor
      · rintro rfl
        rfl
      · exact fun h => by simpa using congrArg opp h.symm
    simp only [hi]
  rw [he] at hn ⊢
  have h := ha _ _ hn
  rw [wt_opp, wt_opp] at h
  linarith

lemma iw_eq_level (s : Scale k q ord π) (hg : model g) (a : H) :
    Iw g a ↔ a ∈ level s g (std n) := by
  constructor
  · intro ha
    have h : Within ord (std n) 0 (g a) := by
      intro i j hn
      have ho := (norm_le_one_iff s hn).mp (ha.1 i j)
      rcases lt_trichotomy (pos i) (pos j) with h | h | h
      · linarith [std_wt_anti h, (show (0 : ℝ) ≤ ord (g a i j) by exact_mod_cast ho)]
      · obtain rfl := pos_inj h
        simpa using (show (0 : ℝ) ≤ ord (g a i i) by exact_mod_cast ho)
      · have hp := (norm_lt_one_iff s hn).mp (ha.2 i j h)
        have hp' : (1 : ℝ) ≤ ord (g a i j) := by exact_mod_cast (show 1 ≤ ord (g a i j) from hp)
        linarith [(std_wt_bound i).1, (std_wt_bound j).2]
    exact ⟨h, hg.within_inv h⟩
  · intro ha
    constructor
    · intro i j
      by_cases hn : g a i j = 0
      · simp [hn]
      rw [norm_le_one_iff s hn]
      by_contra! h
      have hp : (ord (g a i j) : ℝ) ≤ -1 := by
        exact_mod_cast (show ord (g a i j) ≤ -1 by omega)
      linarith [ha.1 i j hn, (std_wt_bound i).2, (std_wt_bound j).1]
    · intro i j h
      by_cases hn : g a i j = 0
      · simp [hn]
      rw [norm_lt_one_iff s hn]
      have hp : (0 : ℝ) < ord (g a i j) := by linarith [ha.1 i j hn, std_wt_anti h]
      exact_mod_cast hp

end

end LiuSplit
