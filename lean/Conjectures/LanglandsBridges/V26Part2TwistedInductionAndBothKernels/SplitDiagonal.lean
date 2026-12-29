import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitLeading
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitFrame
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitDiagDefs

/-! Extracting a compact diagonal factor from a triangular leading term. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {q n : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {a : H}
  {x : Fin n → ℝ} {r : ℝ} {w : Equiv.Perm (Idx n)}

lemma Band.entry_unit (ha : Band ord x r w 0 (g a - 1)) (s : Scale k q ord π)
    (hg : model g) (hw : Signed w) (hr : 0 ≤ r) (i : Idx n) : ‖g a i i‖ = 1 := by
  have hi : Within ord x 0 (g a) := by
    simpa only [sub_add_cancel] using (ha.within.mono hr).add s (within_one s x)
  have hd {b : H} (h : Within ord x 0 (g b)) : ‖g b i i‖ ≤ 1 := by
    by_cases hn : g b i i = 0
    · simp [hn]
    rw [norm_le_one_iff s hn]
    have he := h i i hn
    rw [add_sub_cancel_right] at he
    exact_mod_cast he
  have hp : ‖g a i i * g a⁻¹ i i‖ = 1 := by
    have hl : ‖g a i i * g a⁻¹ i i - 1‖ < ‖(1 : k)‖ := by
      rw [norm_one]
      by_cases hn : g a i i * g a⁻¹ i i - 1 = 0
      · simp [hn]
      rw [norm_lt_one_iff s hn]
      exact_mod_cast (hr.trans_lt (ha.diagonal s hg hw hr i hn))
    simpa only [add_sub_cancel, norm_one] using s.ds.small_shift hl
  rw [norm_mul] at hp
  exact le_antisymm (hd hi) (hp ▸ mul_le_of_le_one_right (norm_nonneg _) (hd (hg.within_inv hi)))

lemma Band.extract_diagonal (ha : Band ord x r w 0 (g a - 1)) (s : Scale k q ord π)
    (hg : model g) (hw : Signed w) (hr : 0 ≤ r) (hd : HasDiag g) :
    ∃ b : H, UnitUpper g w b ∧ Band ord x r w 1 (g (b⁻¹ * a) - 1) := by
  let t := fun i => g a (e i) (e i)
  have ht (i : Fin n) : ‖t i‖ = 1 := ha.entry_unit s hg hw hr _
  have hn (i : Fin n) : t i ≠ 0 := norm_pos_iff.mp (by rw [ht]; exact zero_lt_one)
  let d := Sum.elim t (fun i => (t i)⁻¹)
  have hu (l : Idx n) : ‖d l‖ = 1 := by
    rcases l with i | i
    · exact ht i
    · change ‖(t i)⁻¹‖ = 1
      rw [norm_inv, ht, inv_one]
  obtain ⟨b, hb⟩ := hd t hn
  change g b = Matrix.diagonal d at hb
  have hb' : g b⁻¹ = Matrix.diagonal (fun l => d (opp l)) := by
    apply Matrix.ext
    intro i j
    rw [hg.inv_entry, hb]
    by_cases he : i = j
    · subst j
      simp
    · have hh : opp j ≠ opp i := fun h => he (by simpa using congrArg opp h.symm)
      rw [Matrix.diagonal_apply_ne _ hh, Matrix.diagonal_apply_ne _ he]
  have hm (l j : Idx n) : (g (b⁻¹*a)-1) l j = d (opp l) * g a l j - (1 : Mat k n) l j := by
    rw [Matrix.sub_apply, map_mul, hb', Matrix.diagonal_mul]
  have hdiag (l : Idx n) (hl : (g (b⁻¹*a)-1) l l ≠ 0) :
      r < (ord ((g (b⁻¹*a)-1) l l) : ℝ) := by
    rw [hm, Matrix.one_apply_eq] at hl ⊢
    rcases l with i | i
    · change (t i)⁻¹ * t i - 1 ≠ 0 at hl
      exact (hl (by rw [inv_mul_cancel₀ (hn i), sub_self])).elim
    · change r < (ord (g a (e i) (e i) * g a (f i) (f i) - 1) : ℝ)
      rw [← show g a⁻¹ (e i) (e i) = g a (f i) (f i) from hg.inv_entry a _ _]
      apply ha.diagonal s hg hw hr
      rw [hg.inv_entry]
      exact hl
  have entry (i j : Idx n) (h : (g (b⁻¹*a)-1) i j ≠ 0) :
      r ≤ (ord ((g (b⁻¹*a)-1) i j) : ℝ) + wt x i - wt x j ∧
      ((ord ((g (b⁻¹*a)-1) i j) : ℝ) + wt x i - wt x j = r → 1 ≤ gap w i j) := by
    by_cases he : i = j
    · subst j
      rw [add_sub_cancel_right]
      exact ⟨(hdiag i h).le, fun h' => ((hdiag i h).ne' h').elim⟩
    have heq : (g (b⁻¹*a)-1) i j = d (opp i) * (g a - 1) i j := by
      rw [hm, Matrix.sub_apply, Matrix.one_apply_ne he, sub_zero, sub_zero]
    rw [heq] at h ⊢
    rw [s.ord_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      s.ord_norm (hu _), zero_add]
    refine ⟨ha.within i j (right_ne_zero_of_mul h), fun h' => ?_⟩
    have := ha.bound i j ⟨right_ne_zero_of_mul h, h'⟩
    have hne := (gap_zero (w := w) (i := i) (j := j)).not.mpr he
    omega
  refine ⟨b, ?_, fun i j h => (entry i j h).1, fun i j h => (entry i j h.1).2 h.2⟩
  rw [UnitUpper, hb]
  refine ⟨fun i j h => Matrix.diagonal_apply_ne _ (fun he => ?_), fun i => ?_⟩
  · subst j
    exact lt_irrefl _ h
  · rw [Matrix.diagonal_apply_eq, hu]

end LiuSplit
