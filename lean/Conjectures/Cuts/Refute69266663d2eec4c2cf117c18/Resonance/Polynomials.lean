import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Resonance.Coefficients
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Resonance.Transform

open MeasureTheory Filter
noncomputable section

/- Regroup the long sum by the product m*n. Support in the narrow window and in
the test function removes both truncations exactly inside each divisor sum. -/
namespace Annulus.Resonance

open Finset
open scoped ArithmeticFunction.vonMangoldt

def longCoeff (f W : ℝ → ℝ) (h T : ℝ) (n : ℕ) :=
  mobiusSum f T n * profile h W (x T n) / Real.sqrt n

def weight (f W : ℝ → ℝ) (h T t : ℝ) (m k : ℕ) : ℂ :=
  (((ArithmeticFunction.moebius m : ℝ) * f (x T m) * profile h W (x T k) /
    Real.sqrt k : ℝ) : ℂ) * e (-t*Real.log k)

lemma inner_sub : innerBand ⊆ subband := by
  intro a ha
  exact ⟨by linarith [ha.1],by linarith [ha.2]⟩

lemma small_factor {f : ℝ → ℝ} (hf : Test f) {T : ℝ} (ht : 1 < T)
    {m : ℕ} (hm : 0 < m) (hne : f (x T m) ≠ 0) : m ≤ N T := by
  have hT : 0 < T := by linarith
  have he := hf.2.1 (show x T m ∈ Function.support f from hne)
  apply Nat.le_floor
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr hm) (by positivity)).mp
  rw [Real.log_rpow hT]
  exact (div_le_iff₀ (Real.log_pos ht)).mp (by change x T m ≤ _; linarith [he.2])

lemma weight_zero_large {f W : ℝ → ℝ} (hw : Window W) {h T : ℝ} (hh : 0 < h)
    (ht : 1 < T) (t : ℝ) (m : ℕ) {k : ℕ} (hk : 0 < k) (hl : k ∉ Icc 1 ⌊T⌋₊) :
    weight f W h T t m k = 0 := by
  have he : profile h W (x T k) = 0 := by
    by_contra hn
    exact (beyond_floor ht hk.ne' hl).not_ge (profile_supp hh (hw.2.1.trans inner_sub) hn).2
  simp [weight,he]

lemma sum_multiple (M m : ℕ) (hm : 0 < m) (F : ℕ → ℂ)
    (hz : ∀ k, 0 < k → k ∉ Icc 1 M → F k = 0) :
    (∑ n ∈ Icc 1 M, F (m*n)) = ∑ k ∈ Icc 1 M with m ∣ k, F k := by
  have hinj : Set.InjOn (fun n : ℕ => m*n) (Icc 1 M) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  rw [← Finset.sum_image hinj]
  symm
  refine sum_subset ?_ ?_
  · intro k hk
    obtain ⟨hk,⟨n,rfl⟩⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    have hn : 0 < n := by
      by_contra! he
      rw [show n=0 by omega,mul_zero] at hl
      omega
    exact mem_image.mpr ⟨n,mem_Icc.mpr ⟨hn,(Nat.le_mul_of_pos_left n hm).trans hu⟩,rfl⟩
  · intro k hk hs
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    exact hz _ (Nat.mul_pos hm (mem_Icc.mp hn).1) (fun h => hs
      (mem_filter.mpr ⟨h,dvd_mul_right _ _⟩))

lemma regroup {f W : ℝ → ℝ} (hf : Test f) (hw : Window W) {h T : ℝ} (hh : 0 < h)
    (ht : 1 < T) (t : ℝ) :
    (∑ m ∈ Icc 1 (N T), ∑ n ∈ Icc 1 ⌊T⌋₊, weight f W h T t m (m*n)) =
    ∑ k ∈ Icc 1 ⌊T⌋₊, ∑ m ∈ k.divisors, weight f W h T t m k := by
  calc
    _ = ∑ m ∈ Icc 1 (N T), ∑ k ∈ Icc 1 ⌊T⌋₊,
        if m ∣ k then weight f W h T t m k else 0 := by
      refine sum_congr rfl fun m hm => ?_
      rw [← sum_filter]
      exact sum_multiple _ _ (mem_Icc.mp hm).1 (weight f W h T t m)
        (fun _ hk hn => weight_zero_large hw hh ht t m hk hn)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      have hk0 : 0 < k := (mem_Icc.mp hk).1
      rw [← sum_filter]
      refine sum_subset (fun m hm => Nat.mem_divisors.mpr ⟨(mem_filter.mp hm).2,hk0.ne'⟩) ?_
      intro m hm hnot
      have hm0 := Nat.pos_of_mem_divisors hm
      have he : f (x T m) = 0 := by
        by_contra hh'
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm0,small_factor hf ht hm0 hh'⟩,
          Nat.dvd_of_mem_divisors hm⟩)
      simp [weight,he]

lemma long_poly {f W : ℝ → ℝ} (hf : Test f) (hw : Window W) {h T : ℝ} (hh : 0 < h)
    (ht : 1 < T) (t : ℝ) :
    longWave f W h T t = poly T (longCoeff f W h T) t := by
  refine Eq.trans ?_ ((regroup hf hw hh ht t).trans ?_)
  · unfold longWave
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
    have hm' := pos_cast hm
    have hn' := pos_cast hn
    simp only [weight,profile,x,Nat.cast_mul,Real.sqrt_mul hm'.le,Real.log_mul hm'.ne' hn'.ne']
    rw [add_comm (Real.log m),add_div,← sub_sub]
  · rw [poly]
    refine sum_congr rfl fun k _ => ?_
    rw [longCoeff,mobiusSum,sum_mul,sum_div,Complex.ofReal_sum,sum_mul]
    rfl

lemma poly_cont (T : ℝ) (a : ℕ → ℝ) : Continuous (poly T a) := by
  unfold poly e
  fun_prop

lemma bounded_on_interval {g : ℝ → ℝ} {a b : ℝ} (hg : Continuous g)
    (hs : Function.support g ⊆ Set.Icc a b) : ∃ M : ℝ, 0 < M ∧ ∀ v, |g v| ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun v => ?_⟩
  by_cases h : g v = 0
  · rw [h,abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  rw [← Real.norm_eq_abs]
  exact (hM v (hs h)).trans (le_max_left _ _)

lemma test_bound {f : ℝ → ℝ} (hf : Test f) : ∃ F : ℝ, 0 < F ∧ ∀ a, |f a| ≤ F :=
  bounded_on_interval hf.1.continuous hf.2.1

lemma window_bound {W : ℝ → ℝ} (hw : Window W) : ∃ F : ℝ, 0 < F ∧ ∀ a, |W a| ≤ F :=
  bounded_on_interval hw.1.continuous hw.2.1

def mass (T : ℝ) (a : ℕ → ℝ) := ∑ n ∈ Icc 1 ⌊T⌋₊, a n ^ 2

lemma mass_nonneg_poly (T : ℝ) (a : ℕ → ℝ) : 0 ≤ mass T a :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma long_mass {f W : ℝ → ℝ} (hf : Test f) (hw : Window W) :
    ∃ F : ℝ, 0 < F ∧ ∀ h T : ℝ, 1 < T → mass T (longCoeff f W h T) ≤ F := by
  obtain ⟨M,hm,hM⟩ := mobius_bound hf
  obtain ⟨B,hb,hB⟩ := window_bound hw
  refine ⟨B^2 * M,by positivity,fun h T ht => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM T ht) (sq_nonneg B))
  rw [mass,mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [longCoeff,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,← mul_div_assoc,mul_comm (B^2)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB _) _

lemma prime_mass {B : ℝ → ℝ} {D T : ℝ} (hB : ∀ a, |B a| ≤ D)
    (ht : 1 < T) (hl : 1 ≤ Real.log T) : mass T (primeCoeff B T) ≤ 9*D^2 := by
  have ht0 : 0 < T := by linarith
  have hL := Real.log_pos ht
  calc
    _ ≤ (D^2 / Real.log T) * harmonic T := by
      rw [mass,harmonic,← icc_eq,mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hu := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (pos_cast hn) (le_floor_cast ht0.le hn))
      have hl' := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have hsq : B (x T n)^2 ≤ D^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB _) _
      rw [primeCoeff,div_pow,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      have hn0 := pos_cast hn
      field_simp
      nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_left hu hl') hsq (sq_nonneg _)
        (mul_nonneg hl' hL.le)]
    _ ≤ D^2/Real.log T * (9*Real.log T) :=
      mul_le_mul_of_nonneg_left (by linarith [(harmonic_bounds ht.le).2]) (by positivity)
    _ = _ := by field_simp

def shortSupport (T h : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 ⌊T⌋₊, a n ≠ 0 → (n:ℝ) ≤ T^(1-0.4*h : ℝ)

lemma long_support {f W : ℝ → ℝ} (hw : Window W) {h T : ℝ} (hh : 0 < h)
    (ht : 1 < T) : shortSupport T h (longCoeff f W h T) := by
  intro n hn he
  have hw' : profile h W (x T n) ≠ 0 := fun h0 => he (by simp [longCoeff,h0])
  have hz : (1-x T n)/h ∈ innerBand := hw.2.1 hw'
  exact cutoff hh ht (pos_cast hn) (by linarith [hz.1])

lemma prime_support {V : ℝ → ℝ} (hs : Function.support V ⊆ subband) {h T : ℝ}
    (hh : 0 < h) (ht : 1 < T) : shortSupport T h (primeCoeff (profile h V) T) := by
  intro n hn he
  have hv : profile h V (x T n) ≠ 0 := fun h0 => he (by simp [primeCoeff,h0])
  have hz : (1-x T n)/h ∈ subband := hs hv
  exact cutoff hh ht (pos_cast hn) (by linarith [hz.1])

end Annulus.Resonance

/- Polarization of the weighted Montgomery–Vaughan estimate gives the real part
of the mixed mean. The common length bound saves the factor T to the power 0.4h. -/
namespace Annulus.Resonance

open Finset GoldbachMV74 AnalyticNumberTheory.AnalyticTools

def mv := 4*weightedHilbertConstant
lemma mv_pos : 0 < mv := mul_pos (by norm_num) weightedHilbertConstant_pos

def cross (T : ℝ) (U F : ℝ → ℂ) := ∫ t in Jmid T, U t * star (F t)

def dot (T : ℝ) (a b : ℕ → ℝ) := ∑ n ∈ Icc 1 ⌊T⌋₊, a n * b n

lemma poly_dirichlet (T : ℝ) (a : ℕ → ℝ) (t : ℝ) :
    dirichletPoly (fun n => (a n:ℂ)) ⌊T⌋₊ ((0:ℝ)+(t:ℂ)*Complex.I) = poly T a t := by
  unfold dirichletPoly poly
  refine sum_congr rfl fun n hn => ?_
  have hpos := pos_cast hn
  have hne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp hn).1)
  rw [Complex.cpow_def_of_ne_zero hne,← Complex.ofReal_natCast,← Complex.ofReal_log hpos.le,e]
  congr 2
  push_cast
  ring

lemma mv_bound {T X : ℝ} (ht : 0 ≤ T) (a : ℕ → ℝ)
    (hs : ∀ n ∈ Icc 1 ⌊T⌋₊, a n ≠ 0 → (n:ℝ) ≤ X) :
    |(∫ t in Jmid T, ‖poly T a t‖^2) - T/3 * mass T a| ≤ mv * X * mass T a := by
  have hm := weighted_dirichletPoly_mean_square (fun n => (a n:ℂ)) ⌊T⌋₊ 0 (4*T/3) (5*T/3)
  simp only [poly_dirichlet, mul_zero,Real.rpow_zero,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at hm
  rw [show 5*T/3-4*T/3 = T/3 by ring,
    intervalIntegral.integral_of_le (by linarith : 4*T/3 ≤ 5*T/3),
    ← integral_Icc_eq_integral_Ioc] at hm
  refine hm.trans ?_
  rw [mul_assoc mv,mass]
  apply mul_le_mul_of_nonneg_left _ mv_pos.le
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  by_cases ha : a n = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_right (hs n hn ha) (sq_nonneg _)

lemma poly_energy {T : ℝ} (ht : 0 ≤ T) (a : ℕ → ℝ) :
    (∫ t in Jmid T, ‖poly T a t‖^2) ≤ ((1+mv)*mass T a)*T := by
  have he := (abs_le.mp (mv_bound (X := T) ht a (fun _ hn _ => le_floor_cast ht hn))).2
  linarith only [he, mul_nonneg ht (mass_nonneg_poly T a)]

lemma long_energy {f W : ℝ → ℝ} (hf : Test f) (hw : Window W) :
    ∃ F : ℝ, 0 < F ∧ ∀ h T : ℝ, 0 < h → 1 < T →
      (∫ t in Jmid T, ‖longWave f W h T t‖^2) ≤ F*T := by
  obtain ⟨B,hb,hB⟩ := long_mass hf hw
  have hm := mv_pos
  refine ⟨(1+mv)*B,by positivity,fun h T hh ht => ?_⟩
  have ht0 : 0 ≤ T := by linarith
  simp_rw [long_poly hf hw hh ht]
  exact (poly_energy ht0 _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB h T ht) (by positivity)) ht0)

lemma poly_add (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    poly T (a+b) t = poly T a t + poly T b t := by
  simp only [poly,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

lemma poly_sub (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    poly T (a-b) t = poly T a t - poly T b t := by
  simp only [poly,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

lemma mass_add_sub (T : ℝ) (a b : ℕ → ℝ) :
    mass T (a+b) + mass T (a-b) = 2*(mass T a + mass T b) ∧
    mass T (a+b) - mass T (a-b) = 4*dot T a b := by
  unfold mass dot
  rw [← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib,mul_sum,mul_sum]
  constructor <;> refine sum_congr rfl fun n _ => ?_ <;>
    simp only [Pi.add_apply,Pi.sub_apply] <;> ring

lemma cross_int {U F : ℝ → ℂ} (hu : Continuous U) (hf : Continuous F) (T : ℝ) :
    IntegrableOn (fun t => U t * star (F t)) (Jmid T) :=
  (hu.mul hf.star).integrableOn_Icc

lemma polar (z w : ℂ) : ‖z+w‖^2 - ‖z-w‖^2 = 4*(z * star w).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.normSq_apply]
  simp [Complex.mul_re]
  ring

lemma cross_id (T : ℝ) (a b : ℕ → ℝ) :
    (∫ t in Jmid T, ‖poly T (a+b) t‖^2) - (∫ t in Jmid T, ‖poly T (a-b) t‖^2) =
      4*(cross T (poly T a) (poly T b)).re := by
  have h₁ : IntegrableOn (fun t => ‖poly T (a+b) t‖^2) (Jmid T) :=
    ((poly_cont T _).norm.pow 2).integrableOn_Icc
  have h₂ : IntegrableOn (fun t => ‖poly T (a-b) t‖^2) (Jmid T) :=
    ((poly_cont T _).norm.pow 2).integrableOn_Icc
  have h₃ : (∫ t in Jmid T, (poly T a t * star (poly T b t)).re) =
      (cross T (poly T a) (poly T b)).re :=
    integral_re (cross_int (poly_cont T a) (poly_cont T b) T)
  rw [← integral_sub h₁ h₂,← h₃,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [poly_add,poly_sub,polar])

lemma mv_mixed {T h : ℝ} (ht : 0 < T) {a b : ℕ → ℝ} (ha : shortSupport T h a)
    (hb : shortSupport T h b) :
    (cross T (poly T a) (poly T b)).re ≤
      T/3 * dot T a b + mv*T^(1-0.4*h : ℝ)*(mass T a + mass T b) := by
  let X := T^(1-0.4*h : ℝ)
  have hs (n : ℕ) (hn : n ∈ Icc 1 ⌊T⌋₊) (hz : ¬ (a n = 0 ∧ b n = 0)) :
      (n:ℝ) ≤ X := by
    by_cases he : a n = 0
    · exact hb n hn fun h => hz ⟨he,h⟩
    exact ha n hn he
  have hplus := (abs_le.mp (mv_bound (X := X) ht.le (a+b) fun n hn he =>
    hs n hn fun hz => he (by simp [hz.1,hz.2]))).2
  have hminus := (abs_le.mp (mv_bound (X := X) ht.le (a-b) fun n hn he =>
    hs n hn fun hz => he (by simp [hz.1,hz.2]))).1
  obtain ⟨h₁,h₂⟩ := mass_add_sub T a b
  have hnon : 0 ≤ mv * X * (mass T a + mass T b) :=
    mul_nonneg (mul_nonneg mv_pos.le (by unfold X; positivity))
      (add_nonneg (mass_nonneg_poly T a) (mass_nonneg_poly T b))
  change _ ≤ T/3 * dot T a b + mv*X*(mass T a + mass T b)
  linarith only [hplus,hminus,cross_id T a b,hnon,congrArg (fun z => mv*X*z) h₁,
    congrArg (fun z => T/3*z) h₂]

lemma cutoff_error {h δ : ℝ} (hh : 0 < h) (hd : 0 < δ) (K : ℝ) :
    ∀ᶠ T : ℝ in atTop, K * T^(1-0.4*h : ℝ) ≤ δ*T := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (show 0 < 0.4*h by positivity)).eventually_ge_atTop (K/δ)]
    with T ht he
  rw [Real.rpow_sub ht,Real.rpow_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp he) ht.le]

lemma mixed_asymptotic {f W : ℝ → ℝ} (hf : Test f) (hw : Window W) {h : ℝ} (hh : 0 < h)
    {V : ℝ → ℝ} (hs : Function.support V ⊆ subband) {D : ℝ} (hb : ∀ a, |V a| ≤ D)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop,
      (cross T (poly T (primeCoeff (profile h V) T)) (longWave f W h T)).re ≤
      T/3 * dot T (primeCoeff (profile h V) T) (longCoeff f W h T) + δ*T := by
  obtain ⟨B,_,hB⟩ := long_mass hf hw
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    cutoff_error hh hd (mv*(9*D^2+B))] with T ht hl he
  have ht0 : 0 < T := by linarith
  have hmass := add_le_add (prime_mass (B := profile h V) (fun a => hb _) ht hl) (hB h T ht)
  rw [show longWave f W h T = poly T (longCoeff f W h T) from funext (long_poly hf hw hh ht)]
  refine (mv_mixed ht0 (prime_support hs hh ht) (long_support hw hh ht)).trans
    (add_le_add_right ?_ _)
  have := mv_pos
  exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans
    ((le_of_eq (by ring)).trans he)

end Annulus.Resonance
