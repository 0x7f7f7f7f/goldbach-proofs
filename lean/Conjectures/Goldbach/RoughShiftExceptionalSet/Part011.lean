import Conjectures.Goldbach.RoughShiftExceptionalSet.Model6

/-!
当筛除数超过模型截断参数时，用被截掉的拉马努金和表示剩余误差。
模型展开改写自 Goldbach Frontier 作者的 ModelCount 与 PowerSavingGap。
所用研究台版本为 f2c997a6 的 Cuts.Taskd7633dd858178f9bdbc49612。
署名与 Apache License 2.0 见 tools/rough_shift/NOTICE-Frontier.txt 和 LICENSE-GOLDBACH.txt。
-/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.ModelCount RoughShiftExceptionalLibrary.Goldbach.Linnik
open scoped Classical ArithmeticFunction.Moebius
noncomputable section




def ramTerm (n q : ℕ) := (μ q : ℝ) / (q.totient:ℝ) * ram q n

def residualDensity (R d n : ℕ) :=
  (∑ q ∈ d.divisors.filter (R < ·), ramTerm n q) / (d:ℝ)

def partialDensity (R d n : ℕ) := ∑ t ∈ Icc 1 R, modelWeight R t * gterm t d n

theorem partial_density_sum (R t res : ℕ) (ht : 0 < t) :
    (t:ℝ) * partialDensity R t res =
      ∑ q ∈ t.divisors, if q ≤ R then ramTerm res q else 0 := by
  unfold partialDensity
  rw [mul_sum]
  calc
    _ = ∑ d ∈ Icc 1 R, ∑ q ∈ t.divisors.filter (fun q => q ∣ d),
        modelWeight R d / (d : ℝ) * ram q res := by
      refine sum_congr rfl fun d hd => ?_
      have hd₁ : 0 < d := (mem_Icc.mp hd).1
      have hd₀ : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
      have hg := Nat.gcd_pos_of_pos_left t hd₁
      have hdiv : (d.gcd t).divisors = t.divisors.filter (fun q => q ∣ d) := by
        ext q
        simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter]
        exact ⟨fun h => ⟨⟨h.1.2, ht.ne'⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, hg.ne'⟩⟩
      rw [gterm, ← sum_ram_divisors res _ hg, hdiv, ← mul_sum]
      field_simp
    _ = ∑ q ∈ t.divisors, ∑ d ∈ (Icc 1 R).filter (fun d => q ∣ d),
        modelWeight R d / (d : ℝ) * ram q res := by
      exact sum_comm' (h := by
        intro d q
        simp only [mem_filter]
        tauto)
    _ = _ := by
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_mul]
      have hqt := (Nat.mem_divisors.mp hq).1
      have hp := Nat.pos_of_dvd_of_pos hqt ht
      split
      next hr =>
        rw [weight_key R q (mem_Icc.mpr ⟨hp,hr⟩)]
        rfl
      next hr =>
        have he : (Icc 1 R).filter (fun d => q ∣ d) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro d hd
          obtain ⟨hi,hdiv⟩ := mem_filter.mp hd
          exact hr ((Nat.le_of_dvd (mem_Icc.mp hi).1 hdiv).trans (mem_Icc.mp hi).2)
        rw [he,sum_empty,zero_mul]

theorem partial_density_full (R t res : ℕ) (ht : 0 < t) :
    partialDensity R t res + residualDensity R t res =
      if res.Coprime t then 1 / (t.totient:ℝ) else 0 := by
  have ht₀ : (t:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  apply mul_left_cancel₀ ht₀
  rw [mul_add,partial_density_sum _ _ _ ht,residualDensity,mul_div_cancel₀ _ ht₀,
    sum_filter,← sum_add_distrib]
  calc
    _ = ∑ q ∈ t.divisors, (μ q : ℝ) / (q.totient:ℝ) * ram q res := by
      refine sum_congr rfl fun q _ => ?_
      rcases le_or_gt q R with h|h
      · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]; rfl
      rw [ite_eq_right (not_le.mpr h),ite_eq_left h,zero_add]; rfl
    _ = _ := by
      rw [RoughShiftExceptionalLibrary.Goldbach.PowerSavingGap.coprime_ram_sum]
      split
      · rw [mul_one_div]
      · rw [mul_zero]

theorem partial_density_norm (R t res lo hi : ℕ) (ht : 1 ≤ t) (hlo : lo ≤ hi) :
    ‖classSum (model R) lo hi t res - ((hi - lo : ℕ):ℂ) * (partialDensity R t res : ℂ)‖ ≤
      weightTotal R := by
  let T := (Ioc lo hi).filter (fun n => n ≡ res [MOD t])
  let count (d : ℕ) : ℝ := ((T.filter (fun n => n ≡ 0 [MOD d])).card : ℝ)
  let gap : ℝ := (hi : ℝ) - lo
  have hsum : classSum (model R) lo hi t res =
      ((∑ d ∈ Icc 1 R, modelWeight R d * count d : ℝ) : ℂ) := by
    change (∑ n ∈ T, model R n) = _
    simp only [model, ← Complex.ofReal_sum]
    congr 1
    simp only [modelR]
    rw [sum_comm' (t' := Icc 1 R) (s' := fun d => T.filter (fun n => n ≡ 0 [MOD d]))
      (h := by intro n d; simp only [mem_filter, Nat.modEq_zero_iff_dvd]; tauto)]
    refine sum_congr rfl fun d _ => ?_
    simp [count, sum_const, nsmul_eq_mul, mul_comm]
  have hmain : ((hi - lo : ℕ) : ℂ) * (partialDensity R t res : ℂ) =
      ((gap * ∑ d ∈ Icc 1 R, modelWeight R d * gterm d t res : ℝ) : ℂ) := by
    simp [gap,Nat.cast_sub hlo,partialDensity]
  rw [hsum, hmain, ← Complex.ofReal_sub, Complex.norm_real, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have herr : |count d - gap * gterm d t res| ≤ 1 := by
    simpa only [count, T, gap, filter_filter, and_comm] using
      card_pair_bound lo hi d t res (mem_Icc.mp hd).1 ht hlo
  rw [show modelWeight R d * count d - gap * (modelWeight R d * gterm d t res) =
    modelWeight R d * (count d - gap * gterm d t res) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) herr

end
end ExceptionalSetResearch.RoughShift

/-! 沿长筛除数求和。每个被截断的频率只付同一频率的奇异级数绝对值和一次调和和。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.ModelCount RoughShiftExceptionalLibrary.Goldbach.Linnik
open scoped Classical ArithmeticFunction.Moebius
noncomputable section


theorem ram_divisor_bound {q : ℕ} (hq : 0 < q) (n : ℕ) :
    |ramTerm n q| ≤ (q:ℝ) * ‖singularCoeff n q‖ := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hx : |((μ q : ℤ):ℝ)| ≤ |((μ q : ℤ):ℝ)| ^ 2 := by
    rcases eq_or_ne (μ q) 0 with h|h
    · simp [h]
    have hl : (1:ℝ) ≤ |((μ q : ℤ):ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |(μ q : ℤ)| by have := abs_pos.mpr h; omega)
    exact le_self_pow₀ hl (by decide)
  unfold ramTerm singularCoeff
  rw [GeneralTargets.ramanujanInt_cast_eq hq.ne',Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_pos (sq_pos_of_pos hp),abs_mul,abs_pow,abs_div,abs_of_pos hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity))
  calc
    _ ≤ |((μ q : ℤ):ℝ)|^2 / (q.totient:ℝ) * |ram q n| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx hp.le) (abs_nonneg _)
    _ = _ := by field_simp

theorem sum_residual_bound (D R n : ℕ) :
    (∑ d ∈ Icc 1 D, |residualDensity R d n|) ≤ (1+Real.log D) *
        ∑ q ∈ (Icc 1 D).filter (R < ·), ‖singularCoeff n q‖ := by
  calc
    _ ≤ ∑ d ∈ Icc 1 D, ∑ q ∈ d.divisors.filter (R < ·), |ramTerm n q| * (d:ℝ)⁻¹ := by
      apply sum_le_sum
      intro d _
      rw [residualDensity,abs_div,Nat.abs_cast,← sum_mul,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ q ∈ (Icc 1 D).filter (R < ·), ∑ d ∈ (Icc 1 D).filter (fun d => q ∣ d),
          |ramTerm n q| * (d:ℝ)⁻¹ := by
      apply sum_comm'
      intro d q
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd,hD⟩,⟨hq,_⟩,hr⟩
        exact ⟨⟨⟨hd,hD⟩,hq⟩,⟨Nat.pos_of_dvd_of_pos hq hd,(Nat.le_of_dvd hd hq).trans hD⟩,hr⟩
      rintro ⟨⟨⟨hd,hD⟩,hq⟩,_,hr⟩
      exact ⟨⟨hd,hD⟩,⟨hq,by omega⟩,hr⟩
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hp,hu⟩ := mem_Icc.mp (mem_filter.mp hq).1
      rw [← mul_sum]
      have h : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply le_trans (mul_le_mul (ram_divisor_bound hp n)
        (sum_inv_multiples_le D q hp hu) (sum_nonneg fun _ _ => by positivity)
        (by positivity))
      exact le_of_eq (by field_simp)

end
end ExceptionalSetResearch.RoughShift
