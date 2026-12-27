import Conjectures.Goldbach.RoughShiftExceptionalSet.Spectrum3
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part017
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part022

/-! 用极化从自卷积反演推出两列不同的反演，只用于长度以内的系数。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.GeneralTargets
open scoped Classical
noncomputable section



theorem mixed_inversion {M R n : ℕ} (u v : ℕ → ℂ) (hM : 2*M < R) (hn : n ≤ M) :
    ∑ k ∈ range R, expSum u M ((k:ℝ)/R)*expSum v M ((k:ℝ)/R)*
        e (-((n:ℝ)*((k:ℝ)/R))) =
      (R:ℂ)*addCount u v M n := by
  have hnR : n < R := by omega
  have h := RoughShiftExceptionalLibrary.Goldbach.Fourier.addCount_inversion (u+v) M R n hM hnR
  have hsum (t : ℝ) : expSum (u+v) M t = expSum u M t + expSum v M t :=
    RoughShiftExceptionalLibrary.Goldbach.Fourier.expSum_add u v M t
  have hex (a b c : ℂ) : (a+b)^2*c = a^2*c + 2*(a*b*c) + b^2*c := by ring
  simp only [hsum,hex,sum_add_distrib,frontier_expand hn] at h
  rw [← mul_sum,RoughShiftExceptionalLibrary.Goldbach.Fourier.addCount_inversion u M R n hM hnR,
    RoughShiftExceptionalLibrary.Goldbach.Fourier.addCount_inversion v M R n hM hnR] at h
  linear_combination h/2

theorem mixed_transform {X : ℕ} {p : PSExponents} {A : Finset ℕ}
    (hA : GTargets X A p) (u : ℕ → ℂ) :
    (P X:ℂ) * (∑ n ∈ A, addCount u (f X) (Y X) n) =
      ∑ k ∈ grid (P X), expSum u (Y X) (α_k X k) * F X (α_k X k) *
        (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k) := by
  simp only [RoughShiftExceptionalLibrary.Goldbach.GeneralTargets.target_fourier_eq,map_sum,RoughShiftExceptionalLibrary.Goldbach.Fourier.conj_e,mul_sum]
  rw [sum_comm (s := grid (P X))]
  apply sum_congr rfl
  intro n hn
  exact (mixed_inversion u (f X) (PowerSavingShell.twice_Y_lt_P X)
    (show n ≤ Y X from (hA.1 n hn).2)).symm

theorem mixed_transform_le {X : ℕ} {p : PSExponents} {A : Finset ℕ}
    (hA : GTargets X A p) (u : ℕ → ℂ) :
    (P X:ℝ) * |∑ n ∈ A, (addCount u (f X) (Y X) n).re| ≤
      ∑ k ∈ grid (P X), ‖expSum u (Y X) (α_k X k)‖ *
        (‖F X (α_k X k)‖ * ‖gridFourier (Aℤ A) (P X) k‖) := by
  rw [← Complex.re_sum]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg (P X))).trans
  rw [← Complex.norm_natCast,← norm_mul,mixed_transform hA]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_assoc]

end
end ExceptionalSetResearch.RoughShift

/-!
目标集的傅里叶系数只需取绝对值。对任意权重 u 用一次柯西不等式，
将 u 的均方与 f 的大谱估计配合，全程只在 f 上使用秩论证。
-/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.GeneralTargets
open scoped Classical
noncomputable section



theorem spectrum_sum_le {X : ℕ} (A : Finset ℕ) (p : PSExponents) :
    ∑ k ∈ grid (P X), (‖F X (α_k X k)‖ * ‖gridFourier (Aℤ A) (P X) k‖)^2 ≤
      (P X:ℝ) * (m A)^2 * spectrumCost X A p := by
  let V := fun k => ‖F X (α_k X k)‖ ^ 2
  let W := fun k => ‖gridFourier (Aℤ A) (P X) k‖
  have hP : 0 < (P X:ℝ) := by unfold P; positivity
  have hη : 0 ≤ η X p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h : ∀ k, W k ≤ m A := RoughShiftExceptionalLibrary.Goldbach.GeneralTargets.target_fourier_le X A
  have hm : 0 ≤ m A := Nat.cast_nonneg _
  have h0 (k : ℕ) : 0 ≤ V k := sq_nonneg _
  have he : (P X:ℝ) * (m A)^2 * spectrumCost X A p =
      (m A)^2 * ∑ k ∈ Spec X A p, V k +
        (m A)^2 * η X p * ∑ k ∈ grid (P X), V k := by
    simp only [spectrumCost,gridMean,V,α_k]
    field_simp
  rw [he,Spec,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  change (‖F X (α_k X k)‖ * W k)^2 ≤ _
  rw [mul_pow]
  have hW : 0 ≤ W k := norm_nonneg _
  change V k * (W k)^2 ≤ (m A)^2 * (if η X p * m A ≤ W k then V k else 0) +
    (m A)^2 * η X p * V k
  split
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW (h k) 2) (h0 k)).trans
      ((mul_comm _ _).trans_le (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (sq_nonneg _) hη) (h0 k))))
  · rename_i hf
    rw [mul_zero,zero_add]
    have hw := mul_le_mul (h k) (not_le.mp hf).le hW hm
    rw [← pow_two] at hw
    apply (mul_le_mul_of_nonneg_left hw (h0 k)).trans_eq
    ring

theorem mixed_sum_sq {X : ℕ} {p : PSExponents} {A : Finset ℕ}
    (hA : GTargets X A p) (u : ℕ → ℂ) (hc : spectrumCost X A p ≤ gapSize X p) :
    (∑ n ∈ A, (addCount u (f X) (Y X) n).re)^2 ≤
      (m A)^2 * (∑ k ∈ Icc 1 (Y X), ‖u k‖^2) * gapSize X p := by
  have hP : 0 < (P X:ℝ) := by unfold P; positivity
  have hy := PowerSavingShell.twice_Y_lt_P X
  let V := fun k => ‖expSum u (Y X) (α_k X k)‖
  let W := fun k => ‖F X (α_k X k)‖ * ‖gridFourier (Aℤ A) (P X) k‖
  have h₁ : (∑ k ∈ grid (P X), V k ^ 2) =
      (P X:ℝ) * ∑ i ∈ Icc 1 (Y X), ‖u i‖^2 :=
    RoughShiftExceptionalLibrary.Goldbach.Fourier.parseval_expSum u (Y X) (P X) (by omega)
  have h₂ : (∑ k ∈ grid (P X), W k ^ 2) ≤ (P X:ℝ) * (m A)^2 * gapSize X p :=
    (spectrum_sum_le A p).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have h₃ := (pow_le_pow_left₀ (mul_nonneg hP.le (abs_nonneg _))
    (mixed_transform_le hA u) 2).trans (sum_mul_sq_le_sq_mul_sq (grid (P X)) V W)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left h₂
    (sum_nonneg (fun k _ => sq_nonneg (V k))))
  rw [h₁,mul_pow,sq_abs] at h₄
  apply (mul_le_mul_iff_right₀ (pow_pos hP 2)).mp
  exact h₄.trans_eq (by ring)

end
end ExceptionalSetResearch.RoughShift
