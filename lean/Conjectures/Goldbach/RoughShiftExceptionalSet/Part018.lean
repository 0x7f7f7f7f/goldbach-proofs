import Conjectures.Goldbach.RoughShiftExceptionalSet.Part011
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part017

/-! 统一估计超过模型截点的频率。误差留出一个区间长度和一次对数。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.ModelCount RoughShiftExceptionalLibrary.Goldbach.Linnik
open scoped Classical ArithmeticFunction.Moebius
noncomputable section




theorem ram_tail_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, 8 ≤ X → ∀ n : ℕ, 0 < n → n ≤ Y X → ∀ D : ℕ,
      ∑ q ∈ (Icc 1 D).filter (Q₀ X < ·), ‖singularCoeff n q‖ ≤
        K * x X ^ (-(1/24:ℝ)) := by
  let C := RoughShiftExceptionalLibrary.Goldbach.Linnik.seriesTailConstant
  have hC : 0 ≤ C := RoughShiftExceptionalLibrary.Goldbach.Linnik.tailConstant_nonneg
  obtain ⟨B,hB,hdiv⟩ := RoughShiftExceptionalLibrary.Goldbach.divisors_uniform_power
  refine ⟨2*C*B,by positivity,?_⟩
  intro X hx n hn hnX D
  let S := (Icc 1 D).filter (Q₀ X < ·)
  have hx₀ : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hQ := RoughShiftExceptionalLibrary.Goldbach.cutoff_power_lower hx
  have hW := RoughShiftExceptionalLibrary.Goldbach.Linnik.weighted_sums_le hn S
  have hR : 0 < x X ^ (1/12:ℝ) / 2 := by positivity
  have he : x X ^ (1/24:ℝ) / x X ^ (1/12:ℝ) = x X ^ (-(1/24:ℝ)) := by
    rw [← Real.rpow_sub hx₀]
    norm_num
  rw [← he,show 2*C*B*(x X^(1/24:ℝ)/x X^(1/12:ℝ)) =
    C*(B*x X^(1/24:ℝ))/(x X^(1/12:ℝ)/2) by ring,le_div_iff₀ hR,sum_mul]
  refine le_trans ?_ (hW.trans (mul_le_mul_of_nonneg_left (hdiv X n hn hnX) hC))
  refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hQ.2.trans ?_) (norm_nonneg _)
  exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (mem_filter.mp hq).2.le) (by norm_num)

theorem residual_eventually {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y X → ∀ D : ℕ, 1 ≤ D → D ≤ Y X →
      (2*x X*L X)*(∑ d ∈ Icc 1 D, |residualDensity (Q₀ X) d n|) ≤ u*x X := by
  obtain ⟨K,hK,hb⟩ := ram_tail_constant
  filter_upwards [frontier_log (K := 2*K) (a := 1/24) (by norm_num) hu 2,
    eventually_ge_atTop 8] with X hl hx n hn hnX D hd hdX
  have hx₁ : 1 ≤ X := by omega
  have hx₀ := zero_lt_one.trans_le (PowerSavingShell.one_le_x hx₁)
  have hL := zero_le_one.trans (PowerSavingShell.one_le_L hx₁)
  have hm : 1+Real.log D ≤ L X := PowerSavingShell.one_add_log_le_L hd
    (by rw [← PowerSavingGap.cast_Y]; exact Nat.cast_le.mpr hdX)
  have h := (sum_residual_bound D (Q₀ X) n).trans
    (mul_le_mul hm (hb X hx n hn hnX D) (sum_nonneg fun _ _ => norm_nonneg _) hL)
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*x X*L X by positivity)).trans
  rw [sub_eq_add_neg,Real.rpow_add hx₀,Real.rpow_one] at hl
  exact le_trans (le_of_eq (by ring)) hl

end
end ExceptionalSetResearch.RoughShift

/-!
把不依赖被表示数的除数权与任意序列卷积，右侧交换为等差数列上的区间和。
模型展开改写自 Goldbach Frontier 作者的 ModelCount 与 PowerSavingGap。
所用研究台版本为 f2c997a6 的 Cuts.Taskd7633dd858178f9bdbc49612。
署名与 Apache License 2.0 见 tools/rough_shift/NOTICE-Frontier.txt 和 LICENSE-GOLDBACH.txt。
-/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.ModelCount RoughShiftExceptionalLibrary.Goldbach.Linnik
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

open RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly

def rowValue (D : ℕ) (w : ℕ → ℝ) (m : ℕ) :=
  ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ m), w d

def rowCut (D U : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℂ :=
  if m ≤ U then (rowValue D w m:ℂ) else 0

def rowMain (D n : ℕ) (w : ℕ → ℝ) :=
  ∑ d ∈ Icc 1 D, w d * (if n.Coprime d then 1 / (d.totient:ℝ) else 0)

theorem row_formula {X n : ℕ} (hn : n ≤ X) (a : ℕ → ℂ) (D U : ℕ) (w : ℕ → ℝ) :
    addCount (rowCut D U w) a X n =
      ∑ d ∈ Icc 1 D, (w d : ℂ) * classSum a (n-1-U) (n-1) d n := by
  rw [addCount_comm hn,addCount_as_Icc hn]
  have h₁ (p : ℕ) : a p * rowCut D U w (n-p) =
      if n-p ≤ U then ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ n-p), (w d:ℂ) * a p else 0 := by
    rw [rowCut,rowValue]
    split
    · rw [Complex.ofReal_sum,mul_sum]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [mul_zero]
  simp_rw [h₁,← sum_filter]
  rw [sum_comm' (t' := Icc 1 D)
    (s' := fun d => (Ioc (n-1-U) (n-1)).filter (fun j => j ≡ n [MOD d])) (h := by
      intro p d
      simp only [mem_filter,mem_Icc,mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hp,hp'⟩,hu⟩,hd,hdiv⟩
        exact ⟨⟨⟨by omega,hp'⟩,(Nat.modEq_iff_dvd' (by omega : p ≤ n)).mpr hdiv⟩,hd⟩
      · rintro ⟨⟨⟨hp,hp'⟩,hmod⟩,hd⟩
        exact ⟨⟨⟨by omega,hp'⟩,by omega⟩,hd,hmod.dvd'⟩)]
  exact sum_congr rfl fun d _ => by rw [classSum,mul_sum]

theorem row_term_norm {D d : ℕ} (hd : d ∈ Icc 1 D) {w : ℕ → ℝ} (hw : |w d| ≤ 1)
    (R n U : ℕ) :
    ‖(w d:ℂ) * classSum (model R) (n-1-U) (n-1) d n -
      (min U (n-1):ℕ) * ((w d:ℂ) * dens d n)‖ ≤
      weightTotal R + (min U (n-1):ℕ) * |residualDensity R d n| := by
  have hl := partial_density_norm R d n (n-1-U) (n-1) (mem_Icc.mp hd).1 (Nat.sub_le ..)
  rw [show n-1-(n-1-U)=min U (n-1) by omega] at hl
  have hdens : dens d n = (partialDensity R d n : ℂ) + (residualDensity R d n : ℂ) := by
    rw [← Complex.ofReal_add, partial_density_full R d n (mem_Icc.mp hd).1]
    unfold RoughShiftExceptionalLibrary.Goldbach.dens
    split <;> simp
  rw [hdens,mul_left_comm ((min U (n-1):ℕ):ℂ),← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
  rw [mul_add,← sub_sub]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add_left hl _

theorem row_model_norm {X n : ℕ} (hn : n ≤ X) (D U R : ℕ)
    {w : ℕ → ℝ} (hw : ∀ d, |w d| ≤ 1) :
    ‖addCount (rowCut D U w) (model R) X n - (min U (n-1):ℕ) * (rowMain D n w : ℂ)‖ ≤
      (D:ℝ) * weightTotal R + (min U (n-1):ℕ) * (∑ d ∈ Icc 1 D, |residualDensity R d n|) := by
  have he : (rowMain D n w : ℂ) = ∑ d ∈ Icc 1 D, (w d:ℂ) * dens d n := by
    rw [rowMain,Complex.ofReal_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold RoughShiftExceptionalLibrary.Goldbach.dens
    split <;> simp
  rw [row_formula hn,he,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun d hd => row_term_norm hd (hw d) R n U).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,Nat.card_Icc,Nat.add_sub_cancel]

end
end ExceptionalSetResearch.RoughShift
