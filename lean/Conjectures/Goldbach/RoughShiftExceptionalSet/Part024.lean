import Conjectures.Goldbach.RoughShiftExceptionalSet.Part019
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part023

/-!
将前缀上的芒戈尔特权重与除数模型卷积。
先用模型在剩余类上的密度恒等式识别主项，再逐模应用研究台的误差定理。
-/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.Linnik RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly
noncomputable section



def primeCut (U k : ℕ) : ℂ := if k ≤ U then vM k else 0

def cutError (X U n : ℕ) : ℝ := (addCount (primeCut U) (f X) (Y X) n).re

theorem model_density_eq (R n : ℕ) :
    ∑ t ∈ Icc 1 R, (modelWeight R t:ℂ) * dens t n = (singularTrunc R n:ℂ) := by
  rw [← GeneralTargets.sing_eq_singularTrunc,ModelCount.sing,sum_comm,Complex.ofReal_sum]
  apply sum_congr rfl
  intro t ht
  have hd : ((∑ d ∈ Icc 1 R, modelWeight R d * ModelCount.gterm d t n : ℝ) : ℂ) =
      dens t n := by
    rw [RoughShiftExceptionalLibrary.Goldbach.PowerSavingGap.model_class_density R t n (mem_Icc.mp ht).1 (mem_Icc.mp ht).2]
    unfold RoughShiftExceptionalLibrary.Goldbach.dens
    split <;> simp
  rw [← hd,← Complex.ofReal_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem cut_class_eq (U V d n : ℕ) :
    classSum (primeCut U) 0 V d n = classSum vM 0 (min U V) d n := by
  rw [classSum,classSum]
  simp only [primeCut,← sum_filter]
  congr 1
  ext k
  simp only [mem_filter,mem_Ioc,le_min_iff]
  tauto

theorem cut_model_eq {M n : ℕ} (hn : n ≤ M) (U R : ℕ) :
    addCount (primeCut U) (model R) M n =
      ∑ d ∈ Icc 1 R, (modelWeight R d:ℂ) * classSum vM 0 (min U (n-1)) d n := by
  rw [RoughShiftExceptionalLibrary.Goldbach.PowerSavingGap.addCount_model_right hn]
  simp only [cut_class_eq]

theorem cut_prime_formula {M n : ℕ} (hn : n ≤ M) (U : ℕ) (hu : U ≤ n) :
    (addCount (primeCut U) vM M n).re = weightedPrefix n U := by
  rw [addCount_as_Icc hn,Complex.re_sum,weightedPrefix]
  have he (k : ℕ) : (primeCut U k*vM (n-k)).re =
      if k ≤ U then ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n-k)
      else 0 := by
    unfold primeCut
    split <;> simp [vM,← Complex.ofReal_mul]
  simp only [he,← sum_filter]
  apply sum_subset
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)
  · intro k hk hkn
    rw [mem_range] at hk
    simp only [mem_filter,mem_Icc] at hkn
    have h : k = 0 ∨ k = n := by omega
    rcases h with rfl|rfl <;> simp

theorem cut_prime_split {X n : ℕ} (hn : n ≤ Y X) (U : ℕ) (hu : U ≤ n) :
    weightedPrefix n U = cutError X U n + (addCount (primeCut U) (g X) (Y X) n).re := by
  rw [← cut_prime_formula hn U hu]
  simp only [cutError,addCount,f,mul_sub,sum_sub_distrib,Complex.sub_re,sub_add_cancel]

theorem frontier_cut_error {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, n ≤ Y X → ∀ U : ℕ,
      |(addCount (primeCut U) (g X) (Y X) n).re -
        (min U (n-1):ℕ)*singularTrunc (Q₀ X) n| ≤ u*x X := by
  obtain ⟨C,hc,hb⟩ := ps_prime_class_of LFunction_eq_zero_re
  have hl := frontier_log (K := C*3) (a := 1/6) (by norm_num) hu 4
  filter_upwards [hl,eventually_ge_atTop 3] with X h hx
  intro n hn U
  let V := min U (n-1)
  have hv : V ≤ Y X := (min_le_right _ _).trans ((Nat.sub_le _ _).trans hn)
  have hx₁ : 1 ≤ X := by omega
  have hx₀ := zero_lt_one.trans_le (PowerSavingShell.one_le_x hx₁)
  have hq : Q₀ X ≤ X := Nat.cast_le.mp ((PowerSavingShell.cutoff_le_sqrt hx₁).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr (PowerSavingShell.one_le_x hx₁))))
  let B := C * Real.sqrt (x X) * L X ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcost : weightTotal (Q₀ X) * B ≤ u*x X := by
    apply (mul_le_mul_of_nonneg_right (weightTotal_le hx₁) hB).trans
    apply le_trans _ h
    unfold B
    rw [Real.sqrt_eq_rpow,show (1:ℝ)-1/6=1/3+1/2 by norm_num,Real.rpow_add hx₀]
    exact le_of_eq (by ring)
  have hh : ‖addCount (primeCut U) (g X) (Y X) n -
      (V:ℂ)*(singularTrunc (Q₀ X) n:ℂ)‖ ≤ weightTotal (Q₀ X)*B := by
    rw [g,cut_model_eq hn,← model_density_eq,mul_sum,← sum_sub_distrib,weightTotal,sum_mul]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    have hc' := hb X d n 0 V hx hd₁ (hd₂.trans hq) (Nat.zero_le _) hv
    rw [Nat.sub_zero] at hc'
    rw [mul_left_comm (V:ℂ),← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
  have hf := (Complex.abs_re_le_norm _).trans (hh.trans hcost)
  simpa only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,zero_mul,sub_zero,V] using hf

end
end ExceptionalSetResearch.RoughShift

/-! 对卷积第一项任意固定地截短，第二项取中心化权重。例外数的常数与截点无关。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.GeneralTargets
open scoped Classical
noncomputable section

theorem cut_mean_le {X : ℕ} (hx : 1 ≤ X) (U : ℕ) :
    ∑ k ∈ Icc 1 (Y X), ‖primeCut U k‖^2 ≤ (2*x X)*(L X)^2 := by
  have ht : 1 ≤ Y X := by unfold Y; omega
  have hl := zero_le_one.trans (PowerSavingShell.one_le_L hx)
  have he : Real.log (Y X) ≤ L X := by
    rw [PowerSavingGap.cast_Y,L]
    exact le_add_of_nonneg_left zero_le_one
  calc
    _ ≤ ∑ _k ∈ Icc 1 (Y X), L X ^ 2 := by
      apply sum_le_sum
      intro k hk
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [primeCut]
      split
      · rw [vM,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (lambda_log ht (mem_Icc.mp hk).2).trans he
      · rwa [norm_zero]
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,PowerSavingGap.cast_Y]

theorem cut_mean_small (p : PSExponents) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ,
      (∑ k ∈ Icc 1 (Y X), ‖primeCut U k‖^2) * gapSize X p ≤ (b*x X)^2 := by
  have h := frontier_log (K := 2) (coefficientSaving_pos p) (sq_pos_of_pos hb) 2
  filter_upwards [h,eventually_ge_atTop 1] with X hl hx
  intro U
  have hx0 := zero_lt_one.trans_le (PowerSavingShell.one_le_x hx)
  apply (mul_le_mul_of_nonneg_right (cut_mean_le hx U) (gapSize_pos hx0 p).le).trans
  unfold gapSize
  linarith only [mul_le_mul_of_nonneg_right hl hx0.le]

theorem cuts_on_targets (p : PSExponents) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, ∀ A : Finset ℕ, GTargets X A p →
      |∑ n ∈ A, cutError X U n| ≤ m A * (b*x X) := by
  obtain ⟨M,_,hh⟩ := spectrum_cost_lt LFunction_eq_zero_re p
  filter_upwards [cut_mean_small p hb,eventually_ge_atTop M] with X hc hx
  intro U A hA
  have h := mixed_sum_sq hA (primeCut U) (hh X hx A hA).le
  rw [mul_assoc] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left (hc U) (sq_nonneg _))
  rw [← mul_pow] at ht
  have h0 : 0 ≤ m A * (b*x X) := by unfold m x; positivity
  exact (sq_le_sq.mp ht).trans (abs_of_nonneg h0).le

theorem signed_count {p : PSExponents} {X : ℕ} (hx : 0 < x X) {v : ℕ → ℝ} {t : ℝ}
    (h : ∀ A : Finset ℕ, GTargets X A p → |∑ n ∈ A, v n| ≤ m A*t) :
    (((Icc X (2*X)).filter fun n => t < v n).card:ℝ) < x X ^ a p := by
  apply Nat.lt_ceil.mp
  by_contra! hc
  obtain ⟨A,ha,hM⟩ := exists_subset_card_eq hc
  have hA : GTargets X A p :=
    ⟨fun n hn => mem_Icc.mp (mem_filter.mp (ha hn)).1,hM⟩
  have ha0 : 0 < x X ^ a p := Real.rpow_pos_of_pos hx _
  have hne : A.Nonempty := card_pos.mp (Nat.cast_pos.mp (ha0.trans_le (target_card_lower hA)))
  have hlt : ∑ _n ∈ A, t < ∑ n ∈ A, v n :=
    sum_lt_sum_of_nonempty hne fun n hn => (mem_filter.mp (ha hn)).2
  rw [sum_const,nsmul_eq_mul] at hlt
  exact (not_lt.mpr ((le_abs_self _).trans (h A hA))) hlt

theorem unsigned_count {p : PSExponents} {X : ℕ} (hx : 0 < x X) {v : ℕ → ℝ} {t : ℝ}
    (h : ∀ A : Finset ℕ, GTargets X A p → |∑ n ∈ A, v n| ≤ m A*t) :
    (((Icc X (2*X)).filter fun n => t < |v n|).card:ℝ) ≤ 2*x X ^ a p := by
  let I := Icc X (2*X)
  let E := I.filter fun n => t < v n
  let D := I.filter fun n => t < -v n
  have hE : (E.card:ℝ) < x X ^ a p := signed_count hx h
  have hD : (D.card:ℝ) < x X ^ a p := signed_count hx (v := fun n => -v n) (p := p)
    fun A hA => by simpa only [sum_neg_distrib,abs_neg] using h A hA
  have hsub : (I.filter fun n => t < |v n|) ⊆ E ∪ D := by
    intro n hn
    obtain ⟨hi,ht⟩ := mem_filter.mp hn
    rcases lt_abs.mp ht with h₁|h₁
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,h₁⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,by linarith⟩))
  apply le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le _ _)))
  rw [Nat.cast_add]
  linarith only [hE,hD]

theorem cut_count {θ b : ℝ} (hθ : 1/3 < θ) (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ,
      (((Icc X (2*X)).filter fun n => b*x X < |cutError X U n|).card:ℝ) ≤ 2*x X ^ θ := by
  let p := exponentsFor θ hθ
  have ha : a p ≤ θ := by
    change 1/2 - (1/2 - min θ (5/12)) ≤ θ
    linarith only [min_le_left θ (5/12)]
  filter_upwards [cuts_on_targets p hb,eventually_ge_atTop 1] with X hc hx
  intro U
  have h₁ := PowerSavingShell.one_le_x hx
  exact (unsigned_count (zero_lt_one.trans_le h₁) (hc U)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁ ha) zero_le_two)

end
end ExceptionalSetResearch.RoughShift

/-! 对任意有界除数系数，同时控制所有截点和所有筛层的平方范数。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.ModelCount RoughShiftExceptionalLibrary.Goldbach.Linnik
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

open RoughShiftExceptionalLibrary.Goldbach.GeneralTargets

theorem rowValue_bound {D m : ℕ} (hm : 0 < m) {w : ℕ → ℝ} (hw : ∀ d, |w d| ≤ 1) :
    |rowValue D w m| ≤ m.divisors.card := by
  have hs : (Icc 1 D).filter (fun d => d ∣ m) ⊆ m.divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hm.ne'⟩
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun d _ => hw d)).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card hs)

theorem divisor_square_small {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X → ∀ m : ℕ, 0 < m → m ≤ Y X →
      (m.divisors.card:ℝ)^2 ≤ K*x X ^ e := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/e)
  have hk₀ := (div_pos (by norm_num : (0:ℝ)<2) he).trans hk
  obtain ⟨C,hc,hb⟩ := card_divisors_pow_le k
  have h₁ : 2/(k:ℝ) ≤ e := (div_le_iff₀ hk₀).mpr (by
    linarith only [(div_lt_iff₀ he).mp hk])
  have hr : 0 < 2/(k:ℝ) := by positivity
  refine ⟨(2*C)^(2/(k:ℝ)),by positivity,?_⟩
  intro X hx m hm hX
  have hv := PowerSavingShell.one_le_x hx
  have hm' : (m:ℝ) ≤ 2*x X := by rw [← PowerSavingGap.cast_Y]; exact Nat.cast_le.mpr hX
  calc
    _ = ((m.divisors.card:ℝ)^k) ^ (2/(k:ℝ)) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_div_cancel₀ _ hk₀.ne',Real.rpow_two]
    _ ≤ ((2*C)*x X) ^ (2/(k:ℝ)) := by
      apply Real.rpow_le_rpow (by positivity) _ hr.le
      exact (hb m hm.ne').trans ((mul_le_mul_of_nonneg_left hm' hc.le).trans_eq (by ring))
    _ ≤ _ := by
      rw [Real.mul_rpow (by positivity) (zero_le_one.trans hv)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv h₁) (by positivity)

theorem row_energy (p : PSExponents) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ D U : ℕ, ∀ w : ℕ → ℝ, (∀ d, |w d| ≤ 1) →
      (∑ m ∈ Icc 1 (Y X), ‖rowCut D U w m‖^2)*gapSize X p * L X^2 ≤ (b*x X)^2 := by
  let e := coefficientSaving p/2
  have he : 0 < e := half_pos (coefficientSaving_pos p)
  obtain ⟨K,hk,hdiv⟩ := divisor_square_small he
  filter_upwards [frontier_log (K := 2*K) he (sq_pos_of_pos hb) 2,
    eventually_ge_atTop 1] with X hl hx D U w hw
  have hx₀ := zero_lt_one.trans_le (PowerSavingShell.one_le_x hx)
  have hs : (∑ m ∈ Icc 1 (Y X), ‖rowCut D U w m‖^2) ≤ 2*x X*(K*x X^e) := by
    apply le_trans (b := ∑ _m ∈ Icc 1 (Y X), K*x X^e)
    · refine sum_le_sum fun m hm => ?_
      obtain ⟨hm,hM⟩ := mem_Icc.mp hm
      apply le_trans _ (hdiv X hx m hm hM)
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [rowCut]
      split
      · rw [Complex.norm_real,Real.norm_eq_abs]
        exact rowValue_bound hm hw
      rw [norm_zero]
      exact Nat.cast_nonneg _
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,PowerSavingGap.cast_Y]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (gapSize_pos hx₀ p).le) (sq_nonneg _)).trans
  have heq : x X^e * gapSize X p = x X^(1-e) := by
    rw [gapSize,← Real.rpow_add hx₀]
    congr 1
    unfold e
    ring
  calc
    _ = x X * (2*K * x X^(1-e) * L X^2) := by rw [← heq]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl hx₀.le).trans_eq (by ring)

end
end ExceptionalSetResearch.RoughShift

/-! 允许任意固定上界权。例外集对截点、筛除数和权重分别一致，合并时只取有限多个截点。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.ModelCount RoughShiftExceptionalLibrary.Goldbach.Linnik
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

open RoughShiftExceptionalLibrary.Goldbach.GeneralTargets RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly

def rowDeviation (X D U : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  L X * (addCount (rowCut D U w) (f X) (Y X) n).re

def rowPrime (D U n : ℕ) (w : ℕ → ℝ) :=
  (addCount (rowCut D U w) vM n n).re

theorem row_targets (p : PSExponents) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ D U : ℕ, ∀ w : ℕ → ℝ, (∀ d, |w d| ≤ 1) →
      ∀ A : Finset ℕ, GTargets X A p →
      |∑ n ∈ A, rowDeviation X D U w n| ≤ m A * (b*x X) := by
  obtain ⟨M,_,hh⟩ := spectrum_cost_lt LFunction_eq_zero_re p
  filter_upwards [row_energy p hb,eventually_ge_atTop M] with X hc hx
  intro D U w hw A hA
  simp only [rowDeviation,← mul_sum]
  have h := mixed_sum_sq hA (rowCut D U w) (hh X hx A hA).le
  rw [mul_assoc] at h
  have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg (L X))
  rw [mul_assoc ((m A)^2)] at h₁
  have ht := h₁.trans (mul_le_mul_of_nonneg_left (hc D U w hw) (sq_nonneg _))
  rw [← mul_pow,← mul_pow,mul_comm _ (L X)] at ht
  have h0 : 0 ≤ m A * (b*x X) := by unfold m x; positivity
  exact (sq_le_sq.mp ht).trans (abs_of_nonneg h0).le

theorem row_rare {θ b : ℝ} (hθ : 1/3 < θ) (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ D U : ℕ, ∀ w : ℕ → ℝ, (∀ d, |w d| ≤ 1) →
      (((Icc X (2*X)).filter fun n => b*x X < |rowDeviation X D U w n|).card:ℝ) ≤
        2*x X^θ := by
  let p := exponentsFor θ hθ
  have ha : a p ≤ θ := by
    change 1/2 - (1/2 - min θ (5/12)) ≤ θ
    linarith only [min_le_left θ (5/12)]
  filter_upwards [row_targets p hb,eventually_ge_atTop 1] with X hc hx
  intro D U w hw
  have h₁ := PowerSavingShell.one_le_x hx
  exact (unsigned_count (zero_lt_one.trans_le h₁) (hc D U w hw)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁ ha) zero_le_two)

theorem row_split {X n : ℕ} (hn : n ≤ Y X) (U D : ℕ) (w : ℕ → ℝ) :
    L X * rowPrime D U n w =
      rowDeviation X D U w n + L X * (addCount (rowCut D U w) (g X) (Y X) n).re := by
  rw [rowPrime, rowDeviation,← mul_add,← Complex.add_re,addCount_as_Icc le_rfl,
    addCount_as_Icc hn,addCount_as_Icc hn,← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun p _ => by rw [← mul_add,f,sub_add_cancel]

theorem row_control {u : ℝ} (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ Y X → ∀ U : ℕ,
      ∀ w : ℕ → ℝ, (∀ d, |w d| ≤ 1) →
      |rowDeviation X (broadD X) U w n| ≤ u*x X →
      |L X * rowPrime (broadD X) U n w -
        L X * ((min U (n-1):ℕ) * rowMain (broadD X) n w)| ≤ 2*u*x X := by
  filter_upwards [broad_approximation hu,eventually_ge_atTop 1]
    with X ha hx n hn hN U w hw hd
  have hl := zero_le_one.trans (PowerSavingShell.one_le_L hx)
  have hh := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hl).trans (ha n hn hN U w hw)
  simp only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,zero_mul,sub_zero] at hh
  rw [row_split hN,add_sub_assoc,← mul_sub]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg hl]
  linarith only [hd,hh]

end
end ExceptionalSetResearch.RoughShift
