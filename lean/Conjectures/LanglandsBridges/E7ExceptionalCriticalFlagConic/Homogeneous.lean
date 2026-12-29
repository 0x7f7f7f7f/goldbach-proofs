import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Direction

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] [CharP K 3] {n : Space K}

private theorem affine_chart (hn : top n) (s t : K) (hs : s ≠ 0) :
    (s ^ 2) • (-point n) + (s * t) • (-lin n) + (t ^ 2) • last K =
      (-(s ^ 2)) • point (n + (t / s) • dir K) := by
  have hst : s ^ 2 * (t / s) = s * t := by field_simp
  have htt : s ^ 2 * (t / s) ^ 2 = t ^ 2 := by field_simp
  rw [point_line hn, neg_smul, smul_add, smul_add, smul_smul, smul_smul, hst, htt]
  simp only [smul_neg]
  abel

theorem homogeneous (hn : top n) (v : Space K) :
    ((∃ r : K, r ≠ 0 ∧ v = r • last K) ∨
      (∃ r t : K, r ≠ 0 ∧ v = r • point (n + t • dir K))) ↔
      ∃ s t c : K, (s ≠ 0 ∨ t ≠ 0) ∧ c ≠ 0 ∧
        v = c • ((s ^ 2) • (-point n) + (s * t) • (-lin n) + (t ^ 2) • last K) := by
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨r, t, hr, rfl⟩)
    · exact ⟨0, 1, r, Or.inr one_ne_zero, hr, by simp⟩
    · refine ⟨1, t, -r, Or.inl one_ne_zero, neg_ne_zero.mpr hr, ?_⟩
      rw [affine_chart hn 1 t one_ne_zero, one_pow, div_one, neg_one_smul, neg_smul,
        smul_neg, neg_neg]
  · rintro ⟨s, t, c, hst, hc, rfl⟩
    by_cases hs : s = 0
    · subst s
      have ht : t ≠ 0 := hst.resolve_left (not_not.mpr rfl)
      left
      refine ⟨c * t ^ 2, mul_ne_zero hc (pow_ne_zero _ ht), ?_⟩
      simp [mul_smul]
    · right
      refine ⟨c * -(s ^ 2), t / s, mul_ne_zero hc (neg_ne_zero.mpr (pow_ne_zero _ hs)), ?_⟩
      rw [affine_chart hn s t hs, smul_smul]

end EFC
