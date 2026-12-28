import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdRestore
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkInput
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdMean

section FileOrdShift

/-! The physical mean of translates and its exact Fourier energy. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

def poly (I : Finset ℤ) (f : ℤ → ℂ) (x : Torus) :=
  ∑ n ∈ I, f n * fourier n x

def translate (A : Finset ℤ) (f : ℤ → ℂ) (n : ℤ) :=
  (∑ d ∈ A, f (n-d)) / (A.card : ℂ)

def multiplier (A : Finset ℤ) (x : Torus) := targetSum ep A x / (A.card : ℂ)

def shifted (A : Finset ℤ) (F : Torus → ℂ) (x : Torus) := multiplier A x * F x

theorem poly_cont (I : Finset ℤ) (f : ℤ → ℂ) : Continuous (poly I f) :=
  continuous_finsetSum _ (f := fun n : ℤ => fun x => f n * fourier n x)
    fun _ _ => continuous_const.mul (fourier _).continuous

theorem multiplier_cont (A : Finset ℤ) : Continuous (multiplier A) :=
  (continuous_finsetSum A (f := ep) fun n _ => ep_continuous n).div_const _

theorem shifted_cont (A : Finset ℤ) {F : Torus → ℂ} (hf : Continuous F) :
    Continuous (shifted A F) := (multiplier_cont A).mul hf

theorem multiplier_le (A : Finset ℤ) (x : Torus) : ‖multiplier A x‖ ≤ 1 := by
  rw [multiplier, norm_div, Complex.norm_natCast]
  by_cases h : A.card = 0
  · simp [h]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)),one_mul]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [ep]

theorem multiplier_sq (A : Finset ℤ) (x : Torus) :
    ‖multiplier A x‖^2 = targetEnergy A x := by
  have he : targetSum em A x = conj (targetSum ep A x) := by
    simp only [targetSum, em, ep, fourier_neg, map_sum]
  rw [multiplier, norm_div, div_pow, Complex.norm_natCast,targetEnergy,he,Complex.norm_conj]

theorem mass_shifted_le (A : Finset ℤ) {F : Torus → ℂ} (hf : Continuous F) (E : Set Torus) :
    mass (shifted A F) E ≤ mass F E := by
  apply integral_mono (continuous_energy (shifted_cont A hf)).integrableOn
    (continuous_energy hf).integrableOn
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_mul _ _).trans_le
    (mul_le_of_le_one_left (norm_nonneg _) (multiplier_le _ _))) _

theorem poly_parseval (I : Finset ℤ) (f : ℤ → ℂ) :
    mass (poly I f) Set.univ = ∑ n ∈ I, ‖f n‖^2 := by
  rw [mass,setIntegral_univ]
  exact parseval_inj I f id Function.injective_id

theorem poly_translate (I J A : Finset ℤ) (f : ℤ → ℂ)
    (hf : ∀ n, n ∉ I → f n = 0)
    (hJ : ∀ n ∈ I, ∀ d ∈ A, n + d ∈ J) :
    poly J (translate A f) = shifted A (poly I f) := by
  funext x
  unfold shifted multiplier targetSum poly translate
  simp_rw [div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  have hp : J.filter (fun n => n-d ∈ I) ⊆ J := filter_subset _ _
  rw [← sum_subset hp (f := fun n => f (n-d) * fourier n x)
    (fun n hn h => by rw [hf _ (fun he => h (mem_filter.mpr ⟨hn,he⟩)),zero_mul])]
  symm
  refine sum_bij (fun n _ => n + d) ?_ ?_ ?_ ?_
  · exact fun n hn => mem_filter.mpr ⟨hJ n hn d hd, by simpa using hn⟩
  · intro i _ j _ he
    exact add_right_cancel he
  · exact fun n hn => ⟨n-d,(mem_filter.mp hn).2,sub_add_cancel _ _⟩
  · intro n _
    simp only [ep, add_sub_cancel_right, fourier_add]
    ring

theorem mass_translated (I J A : Finset ℤ) (f : ℤ → ℂ)
    (hf : ∀ n, n ∉ I → f n = 0)
    (hJ : ∀ n ∈ I, ∀ d ∈ A, n + d ∈ J) :
    mass (shifted A (poly I f)) Set.univ = ∑ n ∈ J, ‖translate A f n‖^2 := by
  rw [← poly_translate I J A f hf hJ,poly_parseval]

theorem mass_translated_real (I J A : Finset ℤ) (f : ℤ → ℝ)
    (hf : ∀ n, n ∉ I → f n = 0)
    (hJ : ∀ n ∈ I, ∀ d ∈ A, n + d ∈ J) :
    mass (shifted A (poly I (fun n => f n))) Set.univ =
      ∑ n ∈ J, (Walk.avg A (fun d => f (n-d)))^2 := by
  rw [mass_translated I J A _ (fun n hn => by simp [hf n hn]) hJ]
  refine sum_congr rfl fun n _ => ?_
  have he : translate A (fun i => f i) n = (Walk.avg A (fun d => f (n-d)) : ℂ) := by
    simp [translate,Walk.avg]
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def extend (a : ℕ → ℂ) (N : ℕ) (n : ℤ) : ℂ :=
  if 1 ≤ n ∧ n ≤ (N : ℤ) then a n.toNat else 0

theorem extend_series (a : ℕ → ℂ) (N : ℕ) :
    poly (Icc 1 (N : ℤ)) (extend a N) = series a N := by
  funext x
  symm
  refine sum_bij (fun i _ => (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Icc] at *
    omega
  · intro i _ j _ he
    exact_mod_cast he
  · intro n hn
    rw [mem_Icc] at hn
    exact ⟨n.toNat,mem_Icc.mpr ⟨by omega, by omega⟩,by omega⟩
  · intro i hi
    rw [mem_Icc] at hi
    have h : 1 ≤ (i : ℤ) ∧ (i : ℤ) ≤ N := by omega
    simp [extend,h]

theorem series_translated (a : ℕ → ℂ) (A J : Finset ℤ) (N : ℕ)
    (hJ : ∀ n ∈ Icc 1 (N : ℤ), ∀ d ∈ A, n + d ∈ J) :
    mass (shifted A (series a N)) Set.univ = ∑ n ∈ J, ‖translate A (extend a N) n‖^2 := by
  rw [← extend_series]
  refine mass_translated _ _ _ _ ?_ hJ
  intro n hn
  rw [mem_Icc] at hn
  simp [extend,hn]

theorem poly_sub (I : Finset ℤ) (f g : ℤ → ℂ) :
    poly I (fun n => f n - g n) = fun x => poly I f x - poly I g x := by
  funext x
  simp only [poly, sub_mul, sum_sub_distrib]

theorem shifted_sub (A : Finset ℤ) (F G : Torus → ℂ) :
    shifted A (fun x => F x - G x) = fun x => shifted A F x - shifted A G x := by
  funext x
  exact mul_sub _ _ _

theorem shift_mass_split {A : Finset ℤ} {E : Set Torus} (he : MeasurableSet E)
    {F G : Torus → ℂ} (hf : Continuous F) (hg : Continuous G) :
    mass (shifted A F) E ≤
      2 * (mass (shifted A (fun x => F x - G x)) Set.univ + mass G E) := by
  have h := shifted_cont A (hf.sub hg)
  refine (mass_linear (shifted_cont A hf) h (shifted_cont A hg) he ?_).trans ?_
  · intro x _
    have heq : shifted A F x = shifted A (F-G) x + shifted A G x := by
      simp [shifted,mul_sub]
    rw [heq]
    exact norm_add_le _ _
  · exact mul_le_mul_of_nonneg_left (add_le_add (mass_mono h (Set.subset_univ _))
      (mass_shifted_le A hg E)) (by norm_num)

end
end AdjacentPair.Ord

end FileOrdShift

section FileOrdDivisor

/-! The local unit density is expanded over the divisors of the step.
The short divisors are estimated by the cutoff and the large ones by Parseval. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
open scoped Classical
noncomputable section

theorem int_sum_energy {ι : Type*} (S : Finset ι) (F : ι → Torus → ℂ)
    (hf : ∀ i ∈ S, Continuous (F i)) :
    (∫ x, ‖∑ i ∈ S, F i x‖^2 ∂haar) ≤
      (S.card : ℝ) * ∑ i ∈ S, ∫ x, ‖F i x‖^2 ∂haar := by
  have hi (i) (h : i ∈ S) := continuous_energy (hf i h)
  rw [← integral_finsetSum _ (f := fun i x => ‖F i x‖^2) hi, ← integral_const_mul]
  apply integral_mono (continuous_energy (continuous_finsetSum _ hf))
    ((integrable_finsetSum _ (f := fun i x => ‖F i x‖^2) hi).const_mul _)
  exact fun x => norm_sum_sq_le _ _

theorem abel_complex (a c : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, a n * c n =
      a (N + 1) * (∑ m ∈ Icc 1 N, c m) -
        ∑ n ∈ Icc 1 N, (a (n + 1) - a n) * ∑ m ∈ Icc 1 n, c m := by
  have eq (n : ℕ) : Icc 1 n = Ioc 0 n := by ext i; simp; omega
  simp_rw [eq]
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih]
    ring

theorem abel_complex_le (a c : ℕ → ℂ) (N : ℕ) {A B : ℝ}
    (hb : 0 ≤ B) (h₁ : ‖a (N + 1)‖ ≤ A)
    (h₂ : ∑ n ∈ Icc 1 N, ‖a (n+1) - a n‖ ≤ A)
    (h₃ : ∀ n ≤ N, ‖∑ j ∈ Icc 1 n, c j‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, a n * c n‖ ≤ 2 * A * B := by
  have ha : 0 ≤ A := (norm_nonneg _).trans h₁
  rw [abel_complex]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, two_mul, add_mul]
  apply add_le_add (mul_le_mul h₁ (h₃ N le_rfl) (norm_nonneg _) ha)
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hb)
  rw [sum_mul]
  exact sum_le_sum fun n hn => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h₃ n (mem_Icc.mp hn).2) (norm_nonneg _)

theorem progress_sum {m : ℕ} (hm : 0 < m) (N : ℕ) (x : Torus) :
    (∑ j ∈ Icc 1 N, if m ∣ j then fourier (j : ℤ) x else 0) =
      fourier (m : ℤ) x * comb (N/m) m x := by
  rw [← sum_filter, comb, mul_sum]
  symm
  refine sum_bij (fun j _ => m * (j + 1)) ?_ ?_ ?_ ?_
  · intro j hj
    have h := (Nat.le_div_iff_mul_le hm).mp (show j + 1 ≤ N / m from mem_range.mp hj)
    rw [Nat.mul_comm] at h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm (by omega),h⟩,dvd_mul_right _ _⟩
  · intro i _ j _ h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hm h)
  · intro n hn
    obtain ⟨h, j, rfl⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    cases j with
    | zero => simp at h₁
    | succ j =>
      exact ⟨j,mem_range.mpr ((Nat.le_div_iff_mul_le hm).mpr (by rwa [Nat.mul_comm])), rfl⟩
  · intro j hj
    rw [← fourier_add]
    congr 2
    push_cast
    ring

def dvdSeq (a : ℕ → ℝ) (m n : ℕ) : ℂ := if m ∣ n then (a n : ℂ) else 0

theorem dvdSeq_gap {a : ℕ → ℝ} {N m : ℕ} {A : ℝ} (hm : 0 < m)
    (ha : ∀ n, |a n| ≤ A) (hv : ∑ n ∈ Icc 1 N, |a (n+1) - a n| ≤ A) (x : Torus) :
    ‖(1 - fourier (m : ℤ) x) * series (dvdSeq a m) N x‖ ≤ 4 * A := by
  let c (n : ℕ) : ℂ := (1 - fourier (m : ℤ) x) * (if m ∣ n then fourier (n : ℤ) x else 0)
  have hp (n : ℕ) : ‖∑ j ∈ Icc 1 n, c j‖ ≤ 2 := by
    unfold c
    rw [← mul_sum, progress_sum hm, norm_mul, norm_mul, fourier_norm, one_mul, mul_comm]
    exact comb_gap_le _ _ _
  have eq : (1 - fourier (m : ℤ) x) * series (dvdSeq a m) N x =
      ∑ n ∈ Icc 1 N, (a n : ℂ) * c n := by
    rw [series, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold dvdSeq c
    split <;> ring
  rw [eq, show 4 * A = 2 * A * 2 by ring]
  refine abel_complex_le _ c N (by norm_num) ?_ ?_ (fun n _ => hp n)
  · simpa using ha (N+1)
  · simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hv

theorem dvdSeq_parseval {a : ℕ → ℝ} {N m : ℕ} {A : ℝ}
    (ha : ∀ n, |a n| ≤ A) :
    (∫ x, ‖series (dvdSeq a m) N x‖ ^ 2 ∂haar) ≤ (N / m : ℕ) * A^2 := by
  rw [series_parseval, show Icc 1 N = Ioc 0 N by ext n; simp; omega]
  simp only [dvdSeq, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : (2:ℕ) ≠ 0),
    ← sum_filter]
  refine (sum_le_sum (g := fun _ => A^2) fun n _ =>
    pow_le_pow_left₀ (norm_nonneg _) (show ‖(a n : ℂ)‖ ≤ A by simpa using ha n) 2).trans_eq ?_
  rw [sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]

theorem screened_energy_le (M U : ℕ) {F : Torus → ℂ} (hf : Continuous F) :
    (∫ x, ‖screened M U F x‖^2 ∂haar) ≤ ∫ x, ‖F x‖^2 ∂haar := by
  apply integral_mono (continuous_energy (screened_cont M U hf)) (continuous_energy hf)
  exact fun x => pow_le_pow_left₀ (norm_nonneg _) (screened_le M U F x) _

theorem screened_dvdSeq {a : ℕ → ℝ} {M U N m : ℕ} {A : ℝ}
    (hM : 0 < M) (hU : 0 < U) (hm : 0 < m)
    (ha : ∀ n, |a n| ≤ A) (hv : ∑ n ∈ Icc 1 N, |a (n+1) - a n| ≤ A) :
    (∫ x, ‖screened M U (series (dvdSeq a m) N) x‖^2 ∂haar) ≤
      64 * A^2 * (M + (N : ℝ) / U) := by
  by_cases h : m ≤ U
  · refine (screen_tail hM (mem_Icc.mpr ⟨hm,h⟩) (series_cont _ _) (dvdSeq_gap hm ha hv)).trans ?_
    nlinarith [show 0 ≤ A^2 * ((N : ℝ) / U) by positivity]
  · refine (screened_energy_le _ _ (series_cont _ _)).trans ((dvdSeq_parseval ha).trans ?_)
    have he : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / U := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hU)]
      exact_mod_cast (Nat.mul_le_mul_left (N / m) (le_of_not_ge h)).trans (Nat.div_mul_le_self _ _)
    refine (mul_le_mul_of_nonneg_right he (sq_nonneg A)).trans ?_
    have h₀ : 0 ≤ A^2 * ((N : ℝ) / U) := by positivity
    have h₁ : 0 ≤ A^2 * (M : ℝ) := by positivity
    linarith

open ArithmeticFunction

theorem moebius_indicator (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ m ∈ d.divisors, if m ∣ n then (moebius m : ℂ) else 0) =
      if n.Coprime d then 1 else 0 := by
  have hg : (Nat.gcd n d) ≠ 0 := (Nat.gcd_pos_of_pos_right n hd).ne'
  have he : d.divisors.filter (fun m => m ∣ n) = (Nat.gcd n d).divisors := by
    ext m
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hg, hd.ne', and_comm]
  rw [← sum_filter, he]
  have h := congrArg (fun F : ArithmeticFunction ℂ => F (Nat.gcd n d))
    (coe_moebius_mul_coe_zeta (R := ℂ))
  simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply,
    Nat.coprime_iff_gcd_eq_one] using h

def densitySeq (a : ℕ → ℝ) (d n : ℕ) : ℂ := (a n : ℂ) * unitDensity d n

def mobWeight (d m : ℕ) : ℂ := (d : ℂ) / d.totient * moebius m

theorem density_expansion (a : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    densitySeq a d n = ∑ m ∈ d.divisors, mobWeight d m * dvdSeq a m n := by
  unfold densitySeq unitDensity
  have he := moebius_indicator n hd
  rw [show (if n.Coprime d then (d : ℂ) / d.totient else 0) =
      (d : ℂ) / d.totient * (if n.Coprime d then (1 : ℂ) else 0) by split <;> simp,
    ← he, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold dvdSeq mobWeight
  split <;> ring

theorem density_screened (a : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (M U N : ℕ) (x : Torus) :
    screened M U (series (densitySeq a d) N) x =
      ∑ m ∈ d.divisors, mobWeight d m * screened M U (series (dvdSeq a m) N) x := by
  unfold screened series
  simp_rw [density_expansion a hd, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [mul_assoc, ← mul_sum]
  ring

theorem mobWeight_bound (d m : ℕ) : ‖mobWeight d m‖ ≤ (d : ℝ) / d.totient := by
  rw [mobWeight, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_of_le_one_right (by positivity)
  rw [Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := m))

theorem density_tail {a : ℕ → ℝ} {M U N d : ℕ} {A : ℝ}
    (hM : 0 < M) (hU : 0 < U) (hd : 0 < d)
    (ha : ∀ n, |a n| ≤ A) (hv : ∑ n ∈ Icc 1 N, |a (n+1) - a n| ≤ A) :
    (∫ x, ‖screened M U (series (densitySeq a d) N) x‖^2 ∂haar) ≤
      (d.divisors.card : ℝ)^2 * ((d : ℝ) / d.totient)^2 *
        (64 * A^2 * (M + (N : ℝ) / U)) := by
  simp_rw [density_screened a hd M U N]
  let F (m : ℕ) (x : Torus) := mobWeight d m * screened M U (series (dvdSeq a m) N) x
  have hc (m : ℕ) (_ : m ∈ d.divisors) : Continuous (F m) :=
    continuous_const.mul (screened_cont _ _ (series_cont _ _))
  refine (int_sum_energy _ F hc).trans ?_
  let B : ℝ := ((d : ℝ) / d.totient)^2 * (64 * A^2 * (M + (N : ℝ) / U))
  have h (m : ℕ) (hm : m ∈ d.divisors) : (∫ x, ‖F m x‖^2 ∂haar) ≤ B := by
    have hp : 0 < m := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hm) hd
    simp only [F, norm_mul, mul_pow, integral_const_mul]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (mobWeight_bound d m) 2)
      (screened_dvdSeq hM hU hp ha hv) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (Nat.cast_nonneg _)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  unfold B
  ring

end
end AdjacentPair.Ord

end FileOrdDivisor

section FileOrdGap

/-! Estimates near a complete progression of rational frequencies.
One primitive for the periodic model suffices for every numerator. -/
namespace AdjacentPair.Ord
open Finset MeasureTheory
noncomputable section

theorem prefix_shift (F : ℕ → ℂ) (m d : ℕ) :
    (∑ j ∈ Icc 1 m, F (j+d)) + (∑ j ∈ Icc 1 d, F j) =
      ∑ j ∈ Icc 1 (m+d), F j := by
  have eq (n : ℕ) : Icc 1 n = Ioc 0 n := by ext i; simp; omega
  simp_rw [eq]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, sum_Ioc_succ_top (Nat.zero_le m), sum_Ioc_succ_top (Nat.zero_le (m+d))]
    rw [← ih, Nat.succ_add, add_right_comm]

theorem prefix_norm (F : ℕ → ℂ) (m : ℕ) {B : ℝ} (hF : ∀ i, ‖F i‖ ≤ B) :
    ‖∑ j ∈ Icc 1 m, F j‖ ≤ m * B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hF j).trans_eq ?_)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]

theorem diff_prefix (F : ℕ → ℂ) (m d : ℕ) {B : ℝ} (hF : ∀ i, ‖F i‖ ≤ B) (x : Torus) :
    ‖∑ j ∈ Icc 1 m, (F (j+d) - F j) * fourier (j : ℤ) x‖ ≤
      (2*d + (m : ℝ) * ‖1 - fourier (d : ℤ) x‖) * B := by
  let P (j : ℕ) := F j * fourier (j : ℤ) x
  have hP (j : ℕ) : ‖P j‖ ≤ B := by
    unfold P
    rw [norm_mul, fourier_norm, mul_one]
    exact hF j
  have he : (∑ j ∈ Icc 1 m, (F (j+d) - F j) * fourier (j : ℤ) x) * fourier (d : ℤ) x =
      ((∑ j ∈ Icc 1 d, P (j+m)) - (∑ j ∈ Icc 1 d, P j)) +
        (∑ j ∈ Icc 1 m, P j) * (1 - fourier (d : ℤ) x) := by
    have he' : (∑ j ∈ Icc 1 m, (F (j+d) - F j) * fourier (j : ℤ) x) * fourier (d : ℤ) x =
        (∑ j ∈ Icc 1 m, P (j+d)) - (∑ j ∈ Icc 1 m, P j) * fourier (d : ℤ) x := by
      rw [sum_mul,sum_mul,← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [P,Nat.cast_add,fourier_add]
      ring
    have hs := (prefix_shift P m d).trans ((congrArg (fun n => ∑ j ∈ Icc 1 n, P j)
      (Nat.add_comm m d)).trans (prefix_shift P d m).symm)
    rw [he', mul_sub, mul_one]
    linear_combination hs
  calc
    _ = ‖(∑ j ∈ Icc 1 m, (F (j+d) - F j) * fourier (j : ℤ) x) * fourier (d : ℤ) x‖ := by
      rw [norm_mul, fourier_norm, mul_one]
    _ ≤ _ := by
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
        (prefix_norm (fun j => P (j+m)) d (fun _ => hP _)) (prefix_norm P d hP)))
        (mul_le_mul_of_nonneg_right (prefix_norm P m hP) (norm_nonneg _))).trans_eq ?_
      ring

theorem diff_bv {a : ℕ → ℝ} {A B : ℝ} {N : ℕ}
    (D : ℕ → ℂ) (d : ℕ) (hD : ∀ n, ‖D n‖ ≤ B)
    (ha : ∀ n, |a n| ≤ A) (hv : ∑ n ∈ Icc 1 N, |a (n+1)-a n| ≤ A) (x : Torus) :
    ‖series (fun n => (a n : ℂ) * (D (n+d) - D n)) N x‖ ≤
      2 * A * ((2*d + (N : ℝ)*‖1 - fourier (d : ℤ) x‖) * B) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hD 0)
  unfold series
  simp only [mul_assoc (a _ : ℂ)]
  refine abel_complex_le _ _ N (A := A) (by positivity) ?_ ?_ ?_
  · simpa using ha (N+1)
  · simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hv
  · intro m hm
    refine (diff_prefix D m d hD x).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hm) (norm_nonneg _))) hb

def near (M d : ℕ) : Set Torus := {x | (M : ℝ) * ‖1 - fourier (d : ℤ) x‖ < 4}

theorem near_measurable (M d : ℕ) : MeasurableSet (near M d) :=
  measurableSet_lt (measurable_const.mul
    (continuous_const.sub (fourier _).continuous).norm.measurable) measurable_const

theorem near_gap {M d : ℕ} (hM : 0 < M) {x : Torus} (hx : x ∈ near M d) :
    ‖1 - fourier (d : ℤ) x‖ ≤ 4 / (M : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hM),mul_comm]
  exact le_of_lt hx

theorem near_comb {M d H : ℕ} (hH : 8 * H ≤ M) {x : Torus} (hx : x ∈ near M d) :
    (H : ℝ) / 2 ≤ ‖comb H d x‖ := by
  have h : (H : ℝ)*‖1 - fourier (d : ℤ) x‖ ≤ 1/2 := by
    have hh : 8 * (H : ℝ) ≤ M := by exact_mod_cast hH
    have he := mul_le_mul_of_nonneg_right hh (norm_nonneg (1 - fourier (d : ℤ) x))
    change (M : ℝ) * ‖1 - fourier (d : ℤ) x‖ < 4 at hx
    linarith
  have hc (j : ℕ) (hj : j ∈ range H) : ‖1 - fourier ((d : ℤ)*j) x‖ ≤ 1/2 := by
    rw [← comb_times_gap, norm_mul]
    exact (mul_le_mul_of_nonneg_right ((comb_trivial _ _ _).trans
      (Nat.cast_le.mpr (mem_range.mp hj).le)) (norm_nonneg _)).trans h
  have he : ‖(H : ℂ) - comb H d x‖ ≤ (H : ℝ) / 2 := by
    rw [comb, show (H : ℂ) = ∑ _j ∈ range H, (1 : ℂ) by simp, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hc).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
    ring
  have ht := norm_sub_norm_le (H : ℂ) (comb H d x)
  rw [Complex.norm_natCast] at ht
  linarith

theorem near_mass_le {F : Torus → ℂ} (hf : Continuous F) {M d H : ℕ}
    (hH : 0 < H) (hMH : 8 * H ≤ M) :
    mass F (near M d) ≤ 4 * combEnergy F H d / (H : ℝ)^2 := by
  have hi : Integrable (fun x => ‖F x‖^2 * ‖comb H d x‖^2) haar :=
    ((hf.norm.pow 2).mul ((comb_cont H d).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₀ : 0 < (H : ℝ) := by exact_mod_cast hH
  rw [le_div_iff₀ (by positivity), mass, combEnergy, ← integral_mul_const, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := near M d) (hi.const_mul 4)
    (Filter.Eventually.of_forall (fun _ => by dsimp; positivity)))
  apply setIntegral_mono_on ((continuous_energy hf).mul_const _).integrableOn
    (hi.const_mul _).integrableOn (near_measurable _ _)
  intro x hx
  have hh := pow_le_pow_left₀ (by positivity) (near_comb hMH hx) 2
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖F x‖)]

end
end AdjacentPair.Ord

end FileOrdGap

section FileOrdWords

/-
Adapted from PrimeWords.lean, BoxSupport.lean, BoxVariance.lean, CountingWindows.lean of Michał Wroński on the formal proof and exact computations
for the binary Goldbach exceptional set bound with exponent 0.1169,
HG-1169-Full, finite1169, https://doi.org/10.5281/zenodo.25476577.
Developed with ChatGPT (Codex, OpenAI). Licensed under CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/ .
Changes here: extended to nine factors and independent roughness threshold Z, used
interior support at both endpoints for direct application of the dyadic estimate.
-/
namespace AdjacentPair.Ord
open Finset Goldbach Goldbach.DSBox
noncomputable section

def words : List (ℝ × ℝ) → Finset (List ℕ)
  | [] => {[]}
  | w :: l => ((primesIn w.1 w.2) ×ˢ words l).image (fun x => x.1 :: x.2)

theorem mem_words_cons {e : ℝ × ℝ} {l : List (ℝ × ℝ)} {p : ℕ} {u : List ℕ} :
    p :: u ∈ words (e::l) ↔ p ∈ primesIn e.1 e.2 ∧ u ∈ words l := by
  simp [words]

theorem forall_words {l : List (ℝ × ℝ)} {u : List ℕ} :
    u ∈ words l ↔ List.Forall₂ (fun p e => p ∈ primesIn e.1 e.2) u l := by
  induction l generalizing u with
  | nil => cases u <;> simp [words]
  | cons e l ih =>
    cases u with
    | nil => simp [words]
    | cons p u => rw [mem_words_cons,List.forall₂_cons,ih]

theorem word_length {l : List (ℝ × ℝ)} {u : List ℕ} (h : u ∈ words l) :
    u.length = l.length := (forall_words.mp h).length_eq

theorem word_values {l : List (ℝ × ℝ)} {u : List ℕ} (h : u ∈ words l) :
    ∀ p ∈ u, p.Prime ∧ ∃ e ∈ l, e.1 < (p : ℝ) ∧ (p : ℝ) ≤ e.2 := by
  have hw := forall_words.mp h
  clear h
  induction hw with
  | nil => simp
  | @cons p e u l hp _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · have h := mem_primesIn.mp hp
      exact ⟨h.1,e,List.mem_cons_self,h.2⟩
    · obtain ⟨a,b,c,d⟩ := ih q hq
      exact ⟨a,b,List.mem_cons_of_mem _ c,d⟩

theorem word_perm {l : List (ℝ × ℝ)} {u : List ℕ} (h : u ∈ words l) :
    u.Perm u.prod.primeFactorsList :=
  Nat.primeFactorsList_unique rfl (fun p hp => (word_values h p hp).1)

theorem atom_words {d : ℕ} (χ : DirichletCharacter ℂ d) (l : List (ℝ × ℝ)) (y : ℝ) :
    Goldbach.DSBox.atom χ l y = ∑ u ∈ words l,
      if (u.prod : ℝ) ≤ y then χ (u.prod : ZMod d) else 0 := by
  induction l generalizing y with
  | nil => simp [atom_nil,words]
  | cons e l ih =>
    rw [atom_cons,words,sum_image, sum_product]
    · refine sum_congr rfl fun p hp => ?_
      rw [ih,mul_sum]
      refine sum_congr rfl fun u _ => ?_
      have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (mem_primesIn.mp hp).1.pos
      simp only [le_div_iff₀ hp0,List.prod_cons,Nat.cast_mul,map_mul,mul_ite,mul_zero,
        mul_comm (p:ℝ) (u.prod:ℝ)]
    · intro a _ b _ he
      simp only [List.cons.injEq] at he
      exact Prod.ext he.1 he.2

def countWords (l : List (ℝ × ℝ)) (n : ℕ) :=
  ((words l).filter (fun u => u.prod = n)).card

theorem word_bound (l : List (ℝ × ℝ)) (n : ℕ) :
    countWords l n ≤ l.length.factorial := by
  by_cases hx : ((words l).filter (fun u => u.prod = n)).Nonempty
  · obtain ⟨u,hu⟩ := hx
    obtain ⟨hu,hn⟩ := mem_filter.mp hu
    have hlen : n.primeFactorsList.length = l.length := by
      rw [← hn,← (word_perm hu).length_eq,word_length hu]
    refine le_trans (b := n.primeFactorsList.permutations.toFinset.card)
      (card_le_card ?_) ?_
    · intro v hv
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      rw [List.mem_toFinset,List.mem_permutations,← he]
      exact word_perm hv
    · exact (List.toFinset_card_le _).trans_eq (by rw [List.length_permutations,hlen])
  · rw [countWords,not_nonempty_iff_eq_empty.mp hx,card_empty]
    exact Nat.zero_le _

theorem atom_delta {d : ℕ} (χ : DirichletCharacter ℂ d) (l : List (ℝ × ℝ))
    {n : ℕ} (hn : 0 < n) :
    Goldbach.DSBox.atom χ l (n : ℝ) - Goldbach.DSBox.atom χ l ((n-1 : ℕ) : ℝ) =
      (countWords l n : ℂ) * χ (n : ZMod d) := by
  rw [atom_words,atom_words,← sum_sub_distrib,countWords,← nsmul_eq_mul,← sum_const, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  simp only [Nat.cast_le]
  split_ifs with h h' he he h' he he <;> first | omega | simp_all

abbrev Intervals := List (ℝ × ℝ)

def upperProduct (l : Intervals) : ℝ := (l.map Prod.snd).prod

structure Interior (X : ℕ) (Z : ℝ) (l : Intervals) : Prop where
  lower : 1 ≤ l.length
  upper : l.length ≤ 9
  dyadic : ∀ e ∈ l, max 2 Z ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1
  cutoff : ∀ e ∈ l, e.1 ≤ 4 * (X : ℝ)
  left : (X : ℝ) / 6 < aprod l
  right : upperProduct l ≤ (Y X : ℝ)

def discrepancy {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (l : Intervals) (n : ℕ) :=
  Wbox χ l (n : ℝ)

variable {X d : ℕ} {Z : ℝ} {l : Intervals}

theorem Interior.basic (h : Interior X Z l) :
    ∀ e ∈ l, 2 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 :=
  fun e he => ⟨(le_max_left _ _).trans (h.dyadic e he).1,(h.dyadic e he).2⟩

theorem Interior.valid (h : Interior X Z l) : ∀ e ∈ l, 0 < e.1 ∧ e.1 ≤ e.2 :=
  fun e he => ⟨lt_of_lt_of_le (by norm_num) (h.basic _ he).1,(h.basic _ he).2.1⟩

theorem above_box (χ : DirichletCharacter ℂ d)
    (hl : ∀ e ∈ l, 0 < e.1 ∧ e.1 ≤ e.2)
    {u v : ℝ} (hu : upperProduct l ≤ u) (hv : upperProduct l ≤ v) :
    Goldbach.DSBox.atom χ l u = Goldbach.DSBox.atom χ l v ∧ cont l u = cont l v := by
  induction l generalizing u v with
  | nil =>
    simp [upperProduct] at hu hv
    simp [atom_nil,cont_nil,hu,hv]
  | cons e l ih =>
    have h := hl e List.mem_cons_self
    have ht (w) (hw : w ∈ l) := hl w (List.mem_cons_of_mem _ hw)
    have hP : 0 ≤ upperProduct l := by
      unfold upperProduct
      refine List.prod_nonneg (fun a ha => ?_)
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      exact (ht w hw).1.le.trans (ht w hw).2
    have hb (s : ℝ) (hs : 0 < s) (hs' : s ≤ e.2) (z : ℝ) (hz : upperProduct (e::l) ≤ z) :
        upperProduct l ≤ z / s := by
      rw [le_div_iff₀ hs,mul_comm]
      rw [show upperProduct (e::l) = e.2 * upperProduct l by simp [upperProduct]] at hz
      exact (mul_le_mul_of_nonneg_right hs' hP).trans hz
    constructor
    · rw [atom_cons,atom_cons]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hp0,_,hp'⟩ := mem_primesIn.mp hp
      have hh := hb p (Nat.cast_pos.mpr hp0.pos) hp'
      rw [(ih ht (hh _ hu) (hh _ hv)).1]
    · rw [cont_cons,cont_cons]
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le h.2] at hs
      have hh := hb s (h.1.trans_le hs.1) hs.2
      rw [(ih ht (hh _ hu) (hh _ hv)).2]

theorem discrepancy_above [NeZero d] (χ : DirichletCharacter ℂ d)
    (hl : Interior X Z l) {u v : ℕ} (hu : Y X ≤ u) (hv : Y X ≤ v) :
    discrepancy χ l u = discrepancy χ l v := by
  obtain ⟨ha,hb⟩ := above_box χ hl.valid (hl.right.trans (Nat.cast_le.mpr hu))
    (hl.right.trans (Nat.cast_le.mpr hv))
  unfold discrepancy Wbox
  rw [ha,hb]

def density (l : Intervals) (n : ℕ) :=
  cont l (n : ℝ) - cont l ((n-1 : ℕ) : ℝ)

theorem density_support (hl : Interior X Z l) {n : ℕ} (hn : Y X < n) :
    density l n = 0 := by
  apply sub_eq_zero.mpr
  exact (above_box (1 : DirichletCharacter ℂ 1) hl.valid
    (hl.right.trans (Nat.cast_le.mpr hn.le))
    (hl.right.trans (Nat.cast_le.mpr (show Y X ≤ n-1 by omega)))).2

theorem density_bound (hl : Interior X Z l) (n : ℕ) :
    |density l n| ≤ (1 / Real.log 2)^9 := by
  have hne : l ≠ [] := by
    intro he
    have := hl.lower
    simp [he] at this
  have hn : ((n-1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have he := (cont_props (l := l) (fun e he =>
    ⟨lt_of_lt_of_le (by norm_num) (hl.basic e he).1,(hl.basic e he).2.1⟩)).1 hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (1:ℝ) ≤ 1 / Real.log 2 := (le_div_iff₀ hlog).mpr (by
    linarith [Real.log_two_lt_d9])
  rw [density,abs_of_nonneg (sub_nonneg.mpr he)]
  refine (cont_lipschitz hl.basic hne hn).trans ?_
  have h1 : (n:ℝ) - ((n-1:ℕ):ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ 1 + (n-1) by omega)
  exact (mul_le_of_le_one_right (by positivity) h1).trans (pow_le_pow_right₀ hp hl.upper)

variable [NeZero d]

def increment (χ : DirichletCharacter ℂ d) (l : Intervals) (n : ℕ) :=
  ((countWords l n : ℝ) : ℂ) * χ (n : ZMod d) -
    (if χ = 1 then (density l n : ℂ) else 0)

theorem increment_eq (χ : DirichletCharacter ℂ d) (l : Intervals) {n : ℕ} (hn : 0 < n) :
    increment χ l n = discrepancy χ l n - discrepancy χ l (n-1) := by
  unfold increment discrepancy Wbox density
  rw [Complex.ofReal_natCast,← atom_delta χ l hn,Complex.ofReal_sub]
  split_ifs <;> ring

theorem delta_sum (f : ℕ → ℂ) {a b : ℕ} (h : a ≤ b) :
    (∑ n ∈ Ioc a b, (f n - f (n-1))) = f b - f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [sum_Ioc_succ_top hb,ih]; simp

theorem clip_discrepancy (χ : DirichletCharacter ℂ d)
    (hl : Interior X Z l) (h s : ℕ) :
    (∑ n ∈ cWin (Y X) h s, increment χ l n) =
      discrepancy χ l s - discrepancy χ l (s-h) := by
  have he (v : ℕ) : discrepancy χ l (min (Y X) v) = discrepancy χ l v := by
    by_cases h : v ≤ Y X
    · rw [min_eq_right h]
    · apply discrepancy_above χ hl <;> unfold Y at * <;> omega
  rw [← he s,← he (s-h),← delta_sum _ (min_le_min_left (Y X) (Nat.sub_le s h))]
  refine sum_congr rfl fun n hn => increment_eq χ l ?_
  exact Nat.zero_lt_of_lt (mem_Ioc.mp hn).1

theorem countWords_support (hl : Interior X Z l) {n : ℕ} (hn : (countWords l n : ℝ) ≠ 0) :
    0 < n ∧ n ≤ Y X ∧ ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ (p : ℝ) := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < ((words l).filter (fun u => u.prod = n)).card by
    exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hn))
  obtain ⟨hw,rfl⟩ := mem_filter.mp hu
  have hpos : 0 < u.prod := List.prod_pos fun p h => (word_values hw p h).1.pos
  have hle : (u.prod : ℝ) ≤ upperProduct l := by
    have hw' := forall_words.mp hw
    clear hw hpos hl hn hu
    induction hw' with
    | nil => simp [upperProduct]
    | @cons p e u l hp hu ih =>
      simp only [List.prod_cons, Nat.cast_mul]
      rw [show upperProduct (e::l) = e.2 * upperProduct l by simp [upperProduct]]
      exact mul_le_mul (mem_primesIn.mp hp).2.2 ih (Nat.cast_nonneg _)
        ((Nat.cast_nonneg _).trans (mem_primesIn.mp hp).2.2)
  refine ⟨hpos, Nat.cast_le.mp (hle.trans hl.right), fun p hp hpn => ?_⟩
  have hm := (word_perm hw).mem_iff.mpr ((Nat.mem_primeFactorsList hpos.ne').mpr ⟨hp,hpn⟩)
  obtain ⟨_,e,he,hlt,_⟩ := word_values hw p hm
  exact (le_max_right _ _).trans ((hl.dyadic _ he).1.trans hlt.le)

theorem raw_windows {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    (hZ : 2 ≤ Z) (χ : DirichletCharacter ℂ d) (hX : 16 ≤ X) (hd : d ≤ X)
    {h : ℕ} (hh : 1 ≤ h) (hspan : 24 * h ≤ X) (hl : Interior X Z l) :
    (∑ s ∈ range (h + Y X), ‖∑ n ∈ cWin (Y X) h s, increment χ l n‖^2) ≤
      7 * windowConstant K * L X ^ 36 *
        ((X : ℝ) * h + (if χ = 1 then (X : ℝ) * (h : ℝ) ^ 2 / Z else 0)) := by
  simp_rw [clip_discrepancy χ hl]
  have hbox := dyadic_box_bound_le hK hT hZ χ hX hd hh (show h ≤ X by omega)
    hl.lower hl.upper (fun e he => by
      obtain ⟨h₁,h₂,h₃⟩ := hl.dyadic e he
      have hz := (le_max_right _ _).trans h₁
      exact ⟨by linarith,h₂,h₃,by linarith,hl.cutoff e he⟩) fun _ e he => (hl.basic _ he).1
  rw [← mul_assoc, ← mul_assoc] at hbox
  refine le_trans ?_ hbox
  let A := (range (h + Y X)).filter (fun s => X / 8 + h ≤ s)
  have cut (s : ℕ) (hsr : s ∈ range (h + Y X)) (hs : s ∉ A) :
      ‖discrepancy χ l s - discrepancy χ l (s-h)‖ ^ 2 = 0 := by
    have hs' : s < X / 8 + h := by
      exact lt_of_not_ge fun he => hs (mem_filter.mpr ⟨hsr,he⟩)
    have hs₀ : 6 * s ≤ X := by omega
    have hs₁ : (s : ℝ) < aprod l := lt_of_le_of_lt (by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6),mul_comm]
      exact_mod_cast hs₀) hl.left
    unfold discrepancy
    rw [Wbox_eq_zero_of_lt χ hl.valid hs₁, Wbox_eq_zero_of_lt χ hl.valid
      (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le s h)) hs₁)]
    simp
  rw [← sum_subset (show A ⊆ range (h + Y X) from filter_subset _ _) cut]
  have hi : Set.InjOn (fun s => s - h) A := by
    intro s hs t ht he
    have hs' := (mem_filter.mp hs).2
    have ht' := (mem_filter.mp ht).2
    dsimp at he
    omega
  have hs : A.image (fun s => s - h) ⊆ Icc (X / 8) (3 * X) := by
    intro t ht
    obtain ⟨s,hsa,rfl⟩ := mem_image.mp ht
    obtain ⟨hs₁,hs₂⟩ := mem_filter.mp hsa
    rw [mem_range,Y] at hs₁
    rw [mem_Icc]
    omega
  unfold Var
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun s hs => ?_)
  have hsh := (mem_filter.mp hs).2
  unfold discrepancy
  rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : h ≤ s)]

end
end AdjacentPair.Ord

end FileOrdWords

section FileOrdDensity

/-
Adapted from SingleVar.lean, VariationStep.lean and BoxVariation.lean of Michał Wroński on the formal proof and exact computations
for the binary Goldbach exceptional set bound with exponent 0.1169,
HG-1169-Full, finite1169, https://doi.org/10.5281/zenodo.25476577.
Developed with ChatGPT (Codex, OpenAI). Licensed under CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/ .
Changes here: raised the number of factors to nine and combined the variation estimate
with the progression bound.
-/

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
The variation estimates of this first section are adapted from
Goldbach.DoubleSieveProfileVar and Goldbach.DoubleSieveProfileLevels (v0.2.0),
Goldbach Proofs. Only the bounded rank and integral estimates are needed.
-/
namespace AdjacentPair.Ord
open MeasureTheory Goldbach Goldbach.DSBox
noncomputable section

namespace BV
open Set Finset
private theorem ii_of_bdd {A B : ℝ} {g : ℝ → ℝ} {M : ℝ} (hm : Measurable g) (hAB : A ≤ B)
    (hM : ∀ t ∈ Icc A B, |g t| ≤ M) : IntervalIntegrable g volume A B := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB]
  refine Measure.integrableOn_of_bounded (M := M) (by simp) hm.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun t ht => by
    rw [Real.norm_eq_abs]; exact hM t (Ioc_subset_Icc_self ht)

theorem step_le {q h : ℝ → ℝ} {r : ℝ → ℕ} {M H : ℝ} (hr : Monotone r)
    (hq : ∀ u v, r u = r v → q u = q v) (hqM : ∀ u, |q u| ≤ M) (hh : Antitone h)
    (hh0 : ∀ u, 0 ≤ h u) (hhH : ∀ u, h u ≤ H) {a b : ℝ} (hab : a ≤ b) :
    |q b * h b - q a * h a| ≤ 2 * M * H * ((r b : ℝ) - r a) + M * (h a - h b) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hqM 0)
  have hra : r a ≤ r b := hr hab
  have hhab : h b ≤ h a := hh hab
  have h1 : |q b - q a| ≤ 2 * M * ((r b : ℝ) - r a) := by
    rcases eq_or_lt_of_le hra with h | h
    · rw [hq a b h, sub_self, abs_zero, h, sub_self, mul_zero]
    · have : (1 : ℝ) ≤ (r b : ℝ) - r a := by
        have : r a + 1 ≤ r b := h
        have : ((r a : ℕ) : ℝ) + 1 ≤ r b := by exact_mod_cast this
        linarith
      calc |q b - q a| ≤ |q b| + |q a| := abs_sub _ _
        _ ≤ M + M := add_le_add (hqM b) (hqM a)
        _ = 2 * M * 1 := by ring
        _ ≤ _ := by gcongr
  have e : q b * h b - q a * h a = (q b - q a) * h b + q a * (h b - h a) := by ring
  rw [e]
  calc _ ≤ |(q b - q a) * h b| + |q a * (h b - h a)| := abs_add_le _ _
    _ = |q b - q a| * h b + |q a| * (h a - h b) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hh0 b), abs_of_nonpos (sub_nonpos.mpr hhab), neg_sub]
    _ ≤ (2 * M * ((r b : ℝ) - r a)) * H + M * (h a - h b) :=
        (add_le_add) (mul_le_mul h1 (hhH b) (hh0 b) ((abs_nonneg _).trans h1))
          (mul_le_mul_of_nonneg_right (hqM a) (sub_nonneg.mpr hhab))
    _ = _ := by ring

theorem bv_of_rank {q h : ℝ → ℝ} {r : ℝ → ℕ} {M H : ℝ} {R : ℕ} (hr : Monotone r)
    (hR : ∀ u, r u ≤ R) (hq : ∀ u v, r u = r v → q u = q v) (hqM : ∀ u, |q u| ≤ M)
    (hh : Antitone h) (hh0 : ∀ u, 0 ≤ h u) (hhH : ∀ u, h u ≤ H) (s : ℕ → ℝ) (hs : Monotone s)
    (N : ℕ) :
    ∑ n ∈ range N, |q (s (n + 1)) * h (s (n + 1)) - q (s n) * h (s n)| ≤
      (2 * M * R + M) * H := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hqM 0)
  have hH : 0 ≤ H := (hh0 0).trans (hhH 0)
  calc _ ≤ ∑ n ∈ range N, (2 * M * H * (((r (s (n + 1)) : ℝ)) - r (s n)) +
        M * (h (s n) - h (s (n + 1)))) :=
        sum_le_sum fun n _ => step_le hr hq hqM hh hh0 hhH (hs (Nat.le_succ n))
    _ = 2 * M * H * ((r (s N) : ℝ) - r (s 0)) + M * (h (s 0) - h (s N)) := by
        have htele : ∑ n ∈ range N, (h (s n) - h (s (n + 1))) = h (s 0) - h (s N) := by
          have := sum_range_sub (fun n => h (s n)) N
          rw [← neg_sub, ← this, ← sum_neg_distrib]
          exact sum_congr rfl fun n _ => by ring
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub (fun n => (r (s n) : ℝ)) N, htele]
    _ ≤ 2 * M * H * R + M * H := by
        have h1 : ((r (s N) : ℝ)) - r (s 0) ≤ R := by
          have : ((r (s N) : ℕ) : ℝ) ≤ R := by exact_mod_cast hR _
          have : (0 : ℝ) ≤ r (s 0) := Nat.cast_nonneg _
          linarith
        have h2 : h (s 0) - h (s N) ≤ H := by linarith [hhH (s 0), hh0 (s N)]
        gcongr
    _ = _ := by ring

theorem window_var_le {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) {V : ℝ}
    (hV : ∀ s ∈ Icc 0 δ, ∑ n ∈ range N, |g (s + (n + 1) * δ) - g (s + n * δ)| ≤ V) :
    ∑ n ∈ range N, |(∫ u in ((n : ℝ) + 1) * δ..((n : ℝ) + 2) * δ, g u) -
      ∫ u in (n : ℝ) * δ..((n : ℝ) + 1) * δ, g u| ≤ δ * V := by
  have hii : ∀ c : ℝ, IntervalIntegrable (fun s => g (s + c)) volume 0 δ := fun c =>
    ii_of_bdd (hg.comp (measurable_id.add_const c)) hδ.le fun s _ => hM _
  have hshift : ∀ c : ℝ, ∫ u in c..c + δ, g u = ∫ s in (0 : ℝ)..δ, g (s + c) := fun c => by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm]
  have hterm : ∀ n : ℕ, (∫ u in ((n : ℝ) + 1) * δ..((n : ℝ) + 2) * δ, g u) -
      ∫ u in (n : ℝ) * δ..((n : ℝ) + 1) * δ, g u =
      ∫ s in (0 : ℝ)..δ, (g (s + (n + 1) * δ) - g (s + n * δ)) := fun n => by
    rw [show ((n : ℝ) + 2) * δ = ((n : ℝ) + 1) * δ + δ by ring,
      show ((n : ℝ) + 1) * δ = (n : ℝ) * δ + δ by ring, hshift, hshift,
      ← intervalIntegral.integral_sub (hii _) (hii _)]
  have hmeas : ∀ n : ℕ, Measurable fun s => |g (s + (n + 1) * δ) - g (s + n * δ)| := fun n =>
    ((hg.comp (measurable_id.add_const _)).sub (hg.comp (measurable_id.add_const _))).abs
  have hii2 : ∀ n ∈ range N, IntervalIntegrable
      (fun s => |g (s + (n + 1) * δ) - g (s + n * δ)|) volume 0 δ := fun n _ =>
    ii_of_bdd (M := M + M) (hmeas n) hδ.le fun s _ => by
      rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hM _) (hM _))
  calc _ = ∑ n ∈ range N, |∫ s in (0 : ℝ)..δ, (g (s + (n + 1) * δ) - g (s + n * δ))| :=
        sum_congr rfl fun n _ => by rw [hterm]
    _ ≤ ∑ n ∈ range N, ∫ s in (0 : ℝ)..δ, |g (s + (n + 1) * δ) - g (s + n * δ)| :=
        sum_le_sum fun n _ => by
          have := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun s => g (s + (n + 1) * δ) - g (s + n * δ)) hδ.le
          simpa only [Real.norm_eq_abs] using this
    _ = ∫ s in (0 : ℝ)..δ, ∑ n ∈ range N, |g (s + (n + 1) * δ) - g (s + n * δ)| :=
        (intervalIntegral.integral_finsetSum hii2).symm
    _ ≤ ∫ s in (0 : ℝ)..δ, V := by
        refine intervalIntegral.integral_mono_on hδ.le ?_ intervalIntegrable_const hV
        refine ii_of_bdd (M := ∑ _n ∈ range N, (M + M))
          (Finset.measurable_sum _ fun n _ => hmeas n) hδ.le fun s _ => ?_
        rw [abs_of_nonneg (sum_nonneg fun n _ => abs_nonneg _)]
        exact sum_le_sum fun n _ => (abs_sub _ _).trans (add_le_add (hM _) (hM _))
    _ = δ * V := by simp

end BV

open Finset

def stripWeight (a b : ℝ) :=
  Set.indicator (Set.Ioc a b) (fun u : ℝ => 1 / Real.log u)

theorem one_density {a b u v : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) (hu : u ≤ v) :
    cont [(a,b)] v - cont [(a,b)] u =
      ∫ t in u..v, stripWeight a b t := by
  have hint := fun y => intervalIntegrable_cont (l := []) (by simp)
    (show 1 < a by linarith) hb y
  rw [cont_cons,cont_cons,← intervalIntegral.integral_sub (hint v) (hint u),
    intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hu]
  unfold stripWeight
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_comm,← setIntegral_indicator measurableSet_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  have ht0 : 0 < t := by linarith [ht.1]
  have e1 (z : ℝ) : 1 ≤ z/t ↔ t ≤ z := by rw [le_div_iff₀ ht0,one_mul]
  simp only [cont_nil,e1,Set.indicator,Set.mem_Ioc]
  split_ifs <;> solve | ring | grind

theorem strip_var {a b : ℝ} (ha : 2 ≤ a) (_hb : a ≤ b)
    {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    (∑ n ∈ range N, |(∫ u in ((n : ℝ) + 1) * δ..((n : ℝ) + 2) * δ, stripWeight a b u) -
      ∫ u in (n : ℝ) * δ..((n : ℝ) + 1) * δ, stripWeight a b u|) ≤
      δ * (5 * (1 / Real.log 2)) := by
  let r (u : ℝ) : ℕ := if u ≤ a then 0 else if u ≤ b then 1 else 2
  let q (u : ℝ) := if r u = 1 then (1:ℝ) else 0
  let h (u : ℝ) := 1 / Real.log (max 2 u)
  have hlo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : Monotone r := by
    intro u v huv
    unfold r
    split_ifs <;> first | decide | linarith
  have hR : ∀ u, r u ≤ 2 := by intro u; unfold r; split_ifs <;> decide
  have hq : ∀ u v, r u = r v → q u = q v := by
    intro u v e
    unfold q
    rw [e]
  have hqM : ∀ u, |q u| ≤ 1 := by intro u; unfold q; split <;> norm_num
  have hlog (u : ℝ) := Real.log_le_log (by norm_num : (0:ℝ) < 2) (le_max_left 2 u)
  have hh : Antitone h := by
    intro u v huv
    exact div_le_div_of_nonneg_left zero_le_one (hlo.trans_le (hlog u))
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 u)) (max_le_max le_rfl huv))
  have hh0 : ∀ u, 0 ≤ h u :=
    fun u => div_nonneg zero_le_one (hlo.le.trans (hlog u))
  have hhH : ∀ u, h u ≤ 1 / Real.log 2 :=
    fun u => div_le_div_of_nonneg_left zero_le_one hlo (hlog u)
  have he (u : ℝ) : stripWeight a b u = q u * h u := by
    by_cases hc : u ∈ Set.Ioc a b
    · have h1 : 2 ≤ u := ha.trans hc.1.le
      simp [stripWeight,Set.indicator_of_mem hc,q,r,not_le.mpr hc.1,hc.2,h,max_eq_right h1]
    · have hne : r u ≠ 1 := by
        unfold r
        split_ifs <;> first | decide | exact absurd ⟨by linarith, by linarith⟩ hc
      simp [stripWeight,hc,q,hne]
  have hme : Measurable (stripWeight a b) :=
    (measurable_const.div (Real.measurable_log.comp measurable_id)).indicator measurableSet_Ioc
  refine BV.window_var_le hme (M := 1 / Real.log 2) (fun u => ?_) hd N ?_
  · rw [he,abs_mul,abs_of_nonneg (hh0 _)]
    exact (mul_le_mul (hqM u) (hhH u) (hh0 _) zero_le_one).trans_eq (one_mul _)
  · intro s _
    let seq (n : ℕ) := s + (n:ℝ) * δ
    have hm : Monotone seq := by
      intro i j hij
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd.le)
    simpa only [he,seq,Nat.cast_add,Nat.cast_one,show (2 * (1:ℝ) * (2:ℕ) + 1) = 5 by norm_num]
      using BV.bv_of_rank hr hR hq hqM hh hh0 hhH seq hm N

def jump (l : Intervals) (δ : ℝ) (n : ℕ) :=
  (cont l (((n : ℝ)+2)*δ) - cont l (((n : ℝ)+1)*δ)) -
  (cont l (((n : ℝ)+1)*δ) - cont l ((n : ℝ)*δ))

theorem jump_cons {e : ℝ × ℝ} {l : Intervals}
    (hl : ∀ w ∈ l, 1 < w.1 ∧ w.1 ≤ w.2)
    (he : 1 < e.1) (hab : e.1 ≤ e.2) (δ : ℝ) (n : ℕ) :
    IntervalIntegrable (fun t => jump l (δ / t) n / Real.log t) volume e.1 e.2 ∧
    jump (e::l) δ n = ∫ t in e.1..e.2, jump l (δ / t) n / Real.log t := by
  let f (z t : ℝ) := cont l (z * δ / t) / Real.log t
  have hint (z : ℝ) : IntervalIntegrable (f z) volume e.1 e.2 :=
    intervalIntegrable_cont hl he hab (z * δ)
  have heq : (fun t => jump l (δ / t) n / Real.log t) =
      fun t => (f (n+2) t - f (n+1) t) - (f (n+1) t - f n t) := by
    funext t
    simp only [jump,f,← mul_div_assoc,sub_div]
  rw [heq]
  refine ⟨((hint _).sub (hint _)).sub ((hint _).sub (hint _)),?_⟩
  rw [intervalIntegral.integral_sub ((hint _).sub (hint _)) ((hint _).sub (hint _)),
      intervalIntegral.integral_sub (hint _) (hint _),intervalIntegral.integral_sub (hint _) (hint _)]
  simp only [jump,f,cont_cons]

theorem int_sum_abs {a b C : ℝ} {N : ℕ} (f : ℕ → ℝ → ℝ) (hab : a ≤ b)
    (hi : ∀ n : ℕ, IntervalIntegrable (f n) volume a b)
    (hc : ∀ t ∈ Set.Icc a b, (∑ n ∈ range N, |f n t|) ≤ C) :
    (∑ n ∈ range N, |∫ t in a..b, f n t|) ≤ (b-a)*C := by
  have ha (n : ℕ) (_hn : n ∈ range N) : IntervalIntegrable (fun t => |f n t|) volume a b :=
    (hi n).abs
  have hs : IntervalIntegrable (fun t => ∑ n ∈ range N, |f n t|) volume a b := by
    have hfun : (fun t => ∑ n ∈ range N, |f n t|) =
        (∑ n ∈ range N, fun t => |f n t|) := by
      funext t
      rw [Finset.sum_apply]
    rw [hfun]
    exact IntervalIntegrable.sum (range N) ha
  calc
    _ ≤ ∑ n ∈ range N, ∫ t in a..b, |f n t| := by
      exact sum_le_sum fun n _ => by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := f n) (μ := volume) hab
    _ = ∫ t in a..b, ∑ n ∈ range N, |f n t| := (intervalIntegral.integral_finsetSum ha).symm
    _ ≤ ∫ _t in a..b, C := intervalIntegral.integral_mono_on hab hs intervalIntegrable_const hc
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]

theorem jump_step {e : ℝ × ℝ} {l : Intervals}
    (hl : ∀ w ∈ l, 1 < w.1 ∧ w.1 ≤ w.2)
    (he : 2 ≤ e.1) (hab : e.1 ≤ e.2) (hdy : e.2 ≤ 2 * e.1) (N : ℕ)
    (ih : ∀ δ : ℝ, 0 < δ → (∑ n ∈ range N, |jump l δ n|) ≤
      5 * (1 / Real.log 2)^l.length * δ) {δ : ℝ} (hd : 0 < δ) :
    (∑ n ∈ range N, |jump (e::l) δ n|) ≤
      5 * (1 / Real.log 2)^(e::l).length * δ := by
  have h0 : 1 < e.1 := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := 5 * (1 / Real.log 2)^l.length
  have hA : 0 ≤ A := by unfold A; positivity
  simp_rw [fun n => (jump_cons hl h0 hab δ n).2]
  refine le_trans (b := (e.2-e.1) * (A * δ / (e.1 * Real.log 2)))
    (int_sum_abs (fun n t => jump l (δ/t) n / Real.log t) hab
      (fun n => (jump_cons hl h0 hab δ n).1) ?_) ?_
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt := Real.log_le_log (by norm_num : (0:ℝ) < 2) (he.trans ht.1)
    simp only [abs_div,abs_of_pos (hlog.trans_le hlt),← sum_div]
    refine le_trans (div_le_div_of_nonneg_right (ih (δ/t) (by positivity)) (hlog.le.trans hlt)) ?_
    change A * (δ / t) / Real.log t ≤ _
    rw [← mul_div_assoc,div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul ht.1 hlt hlog.le ht0.le)
  · calc
      _ ≤ e.1 * (A * δ / (e.1 * Real.log 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by
        have h1 : 0 < e.1 := by linarith
        rw [List.length_cons,pow_succ]
        unfold A
        field_simp

theorem jump_total {l : Intervals} (hne : l ≠ [])
    (hl : ∀ w ∈ l, 2 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ 2 * w.1)
    (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    (∑ n ∈ range N, |jump l δ n|) ≤ 5 * (1 / Real.log 2)^l.length * δ := by
  induction l generalizing δ with
  | nil => contradiction
  | cons w l ih =>
    obtain ⟨ha,hb,hc⟩ := hl w List.mem_cons_self
    by_cases h : l = []
    · subst l
      have he (n : ℕ) : jump [w] δ n =
          (∫ t in ((n:ℝ)+1)*δ..((n:ℝ)+2)*δ, stripWeight w.1 w.2 t) -
             ∫ t in (n:ℝ)*δ..((n:ℝ)+1)*δ, stripWeight w.1 w.2 t := by
        unfold jump
        rw [one_density ha hb (mul_le_mul_of_nonneg_right
          (show (n:ℝ)+1 ≤ n+2 by linarith) hd.le),
          one_density ha hb (mul_le_mul_of_nonneg_right
          (show (n:ℝ) ≤ n+1 by linarith) hd.le)]
      simp_rw [he]
      exact (strip_var ha hb hd N).trans_eq (by
        simp only [List.length_cons,List.length_nil,zero_add,pow_one]
        ring)
    · have ht (z) (hz : z ∈ l) := hl z (List.mem_cons_of_mem _ hz)
      exact jump_step (fun z hz => ⟨lt_of_lt_of_le (by norm_num) (ht z hz).1,(ht z hz).2.1⟩)
        ha hb hc N (fun _ hd' => ih h ht hd') hd

def densityCost : ℝ := 5 * (1 / Real.log 2)^9

theorem densityCost_pos : 0 < densityCost := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold densityCost
  positivity

theorem density_total {X : ℕ} {t : ℝ} {l : Intervals} (hl : Interior X t l) (N : ℕ) :
    (∑ n ∈ Icc 1 N, |density l (n+1)-density l n|) ≤ densityCost := by
  have hne : l ≠ [] := by
    intro he
    have := hl.lower
    simp [he] at this
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (1:ℝ) ≤ 1 / Real.log 2 := (le_div_iff₀ hlog).mpr (by
    linarith [Real.log_two_lt_d9])
  calc
    _ = ∑ n ∈ range N, |jump l 1 n| := by
      symm
      refine sum_bij (fun n _ => n+1) ?_ ?_ ?_ ?_
      · intro n hn
        rw [mem_range] at hn
        rw [mem_Icc]
        omega
      · intro a _ b _ he
        omega
      · intro b hb
        rw [mem_Icc] at hb
        exact ⟨b-1,mem_range.mpr (by omega),by omega⟩
      · intro a _
        simp only [jump,density,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,
          show ∀ y : ℝ, y+1+1 = y+2 by intro y; ring]
    _ ≤ _ := by
      refine (jump_total hne hl.basic N (show (0:ℝ) < 1 by norm_num)).trans ?_
      rw [mul_one,densityCost]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hl.upper) (by norm_num)

theorem density_le {X : ℕ} {Z : ℝ} {l : Intervals} (hl : Interior X Z l) (n : ℕ) :
    |density l n| ≤ densityCost := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (density_bound hl n).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

def boxG (l : Intervals) (d : ℕ) := seqG (fun n => countWords l n) (density l) d

def boxCost (K : ℝ) : ℝ := 2 * CT (7 * windowConstant K) densityCost (2 * (Nat.factorial 9 : ℝ))

theorem boxCost_pos (K : ℝ) : 0 < boxCost K := by
  have h := windowConstant_pos K
  unfold boxCost CT
  positivity

theorem combEnergy_box_wide {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    {X d H : ℕ} [NeZero d] {Z : ℝ} {l : Intervals} (hX : 16 ≤ X) (hZ : 2 ≤ Z)
    (hZx : Z ≤ (X : ℝ)) (hH : 1 ≤ H) (hspan : 24 * (d * H) ≤ X)
    (hl : Interior X Z l) :
    combEnergy (series (boxG l d) (Y X)) H d ≤
      CT (7 * windowConstant K) densityCost (2 * (Nat.factorial 9 : ℝ)) *
        (X : ℝ) * L X ^ 37 * (H + (H : ℝ)^2 / Z) := by
  have hd : 0 < d := NeZero.pos _
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans (by omega)
  have hZ0 : 0 < Z := by linarith
  have hL : 1 ≤ L X := one_le_L X (by omega)
  have hC : 0 < 7 * windowConstant K := mul_pos (by norm_num) (windowConstant_pos K)
  have hR (n : ℕ) : |(countWords l n : ℝ)| ≤ (Nat.factorial 9 : ℝ) * L X := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_trans (Nat.cast_le.mpr ((word_bound l n).trans (Nat.factorial_le hl.upper)))
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)
  have h := combEnergy_from_variance (fun n => countWords l n) (density l) (K := 34)
    (d := d) hC hX hZ0 hZx hH (by omega) hR (fun _ => countWords_support hl)
    (fun χ => raw_windows hK hT hZ χ hX hdX (Nat.mul_pos hd hH) hspan hl)
    (density_le hl) (density_total hl (Y X))
  exact h

theorem combEnergy_box {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    {X d H : ℕ} [NeZero d] {Z : ℝ} {l : Intervals} (hX : 16 ≤ X) (hZ : 2 ≤ Z)
    (hZx : Z ≤ (X : ℝ)) (hH : 1 ≤ H) (hHz : (H : ℝ) ≤ Z) (hspan : 24 * (d * H) ≤ X)
    (hl : Interior X Z l) :
    combEnergy (series (boxG l d) (Y X)) H d ≤ boxCost K * (X : ℝ) * L X ^ 37 * H := by
  have hZ0 : 0 < Z := by linarith
  have hL : 1 ≤ L X := one_le_L X (by omega)
  have hC : 0 < 7 * windowConstant K := mul_pos (by norm_num) (windowConstant_pos K)
  have h := combEnergy_box_wide hK hT (d := d) hX hZ hZx hH hspan hl
  have h₂ : (H : ℝ) + (H : ℝ) ^ 2 / Z ≤ 2 * H := by
    have he : (H : ℝ) ^ 2 / Z ≤ H := (div_le_iff₀ hZ0).mpr (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hHz (Nat.cast_nonneg _))
    linarith
  refine h.trans ?_
  have hCT : 0 ≤ CT (7 * windowConstant K) densityCost (2 * (Nat.factorial 9 : ℝ)) := by
    unfold CT
    positivity
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_
  unfold boxCost
  norm_num
  ring

end
end AdjacentPair.Ord

end FileOrdDensity
