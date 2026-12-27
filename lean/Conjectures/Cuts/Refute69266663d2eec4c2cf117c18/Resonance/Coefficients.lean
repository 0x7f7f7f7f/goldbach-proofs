import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.TriangleLogSaving.By17

open MeasureTheory Filter
noncomputable section

/- The local squared factor is independent of the positive prime exponent. Summing
that exponent geometrically leaves the denominator p-1. Splitting at square roots
bounds the whole product by a polynomial in the Fourier variable. -/
namespace Annulus.Resonance

open Finset

def localCost (y : ℝ) (p : ℕ) := ‖1 - e (y*Real.log p)‖^2 / ((p:ℝ)-1)
def factorMass (y : ℝ) (n : ℕ) : ℝ :=
  (∏ p ∈ n.primeFactors, ‖1 - e (y*Real.log p)‖^2) / n

lemma mass_nonneg (y : ℝ) (n : ℕ) : 0 ≤ factorMass y n := by
  unfold factorMass
  positivity

lemma mass_one (y : ℝ) : factorMass y 1 = 1 := by simp [factorMass]

lemma mass_mul (y : ℝ) {m n : ℕ} (hc : Nat.Coprime m n) :
    factorMass y (m*n) = factorMass y m * factorMass y n := by
  by_cases hm : m = 0
  · simp [hm,factorMass]
  by_cases hn : n = 0
  · simp [hn,factorMass]
  unfold factorMass
  rw [Nat.primeFactors_mul hm hn,prod_union hc.disjoint_primeFactors,Nat.cast_mul]
  ring

lemma mass_prime (y : ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ => factorMass y (p^n)) (1+localCost y p) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have hpm : (p:ℝ)-1 ≠ 0 := by linarith
  let A := ‖1 - e (y*Real.log p)‖^2
  have htail : HasSum (fun n : ℕ => factorMass y (p^(n+1))) (localCost y p) := by
    have h := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ (p:ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hp1)).mul_left (A/(p:ℝ))
    have he : A / (p:ℝ) * (1 - (p:ℝ)⁻¹)⁻¹ = localCost y p := by
      change _ = A / ((p:ℝ)-1)
      rw [show 1-(p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp]
      field_simp
    rw [he] at h
    refine h.congr_fun (fun n => ?_)
    rw [factorMass,Nat.primeFactors_pow_succ,hp.primeFactors,prod_singleton,
      Nat.cast_pow,pow_succ,inv_pow]
    unfold A
    ring
  rw [← hasSum_nat_add_iff' 1]
  simpa [mass_one] using htail

lemma mass_product (y : ℝ) (M : ℕ) :
    (∑ n ∈ Icc 1 M, factorMass y n) ≤ Real.exp (∑ p ∈ M.primesLE, localCost y p) := by
  have hsum (p : ℕ) (hp : p.Prime) : Summable (fun n : ℕ => ‖factorMass y (p^n)‖) :=
    (mass_prime y hp).summable.norm
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (mass_one y) (mass_mul y) (fun {p} hp => hsum p hp) (M+1)).2
  have hi := (hasSum_subtype_iff_indicator (f := factorMass y)
    (s := (M+1).smoothNumbers)).mp he
  calc
    _ = ∑ n ∈ Icc 1 M, (M+1).smoothNumbers.indicator (factorMass y) n := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨ha,hb⟩ := mem_Icc.mp hn
      exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt ha (Nat.lt_succ_of_le hb)) _).symm
    _ ≤ ∑' n, (M+1).smoothNumbers.indicator (factorMass y) n :=
      hi.summable.sum_le_tsum _ fun n _ => Set.indicator_nonneg (fun i _ => mass_nonneg y i) n
    _ = ∏ p ∈ M.primesLE, (1 + localCost y p) := by
      rw [hi.tsum_eq]
      exact prod_congr rfl fun p hp => (mass_prime y (Nat.prime_of_mem_primesLE hp)).tsum_eq
    _ ≤ _ := by
      rw [Real.exp_sum]
      refine prod_le_prod₀ ?_ ?_
      · intro p hp
        have h1 : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
        unfold localCost
        positivity
      · intro p _
        linarith [Real.add_one_le_exp (localCost y p)]

lemma localCost_le {p : ℕ} (hp : p.Prime) (y : ℝ) :
    localCost y p ≤ 8 * (p:ℝ)⁻¹ ∧
    localCost y p ≤ (4*|y|) * (Real.log p / p) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have h1 : ‖1-e (y*Real.log p)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,e_norm]
    norm_num
  have h2 : ‖1-e (y*Real.log p)‖ ≤ |y| * Real.log p := by
    rw [norm_sub_rev]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ (p:ℝ)))]
  have hr : ‖1-e (y*Real.log p)‖^2 / ((p:ℝ)-1) ≤ 2*‖1-e (y*Real.log p)‖^2 / p := by
    rw [div_le_div_iff₀ hp1 hp0]
    nlinarith only [mul_le_mul_of_nonneg_right hp2 (sq_nonneg ‖1-e (y*Real.log p)‖)]
  constructor
  · refine hr.trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (by nlinarith [norm_nonneg (1-e (y*Real.log p))]) hp0.le
  · refine hr.trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp0.le
    nlinarith only [mul_le_mul_of_nonneg_right h1 (norm_nonneg (1-e (y*Real.log p))),h2]

lemma cost_dyadic (y : ℝ) (k : ℕ) (M : ℕ) (hk : |y| * Real.log M ≤ 2^k) :
    (∑ p ∈ M.primesLE, localCost y p) ≤ 8 + 32*(k:ℝ) := by
  induction k generalizing M with
  | zero =>
    by_cases hm : M = 0
    · simp [hm]
    calc
      _ ≤ ∑ p ∈ M.primesLE, (4*|y|) * (Real.log p / p) :=
        sum_le_sum fun p hp => (localCost_le (Nat.prime_of_mem_primesLE hp) y).2
      _ ≤ _ := by
        rw [← mul_sum]
        have h := mul_le_mul_of_nonneg_left (CentralSelberg.weighted_harmonic M (by omega))
          (show 0 ≤ 4*|y| by positivity)
        norm_num at hk ⊢
        linarith only [hk,h]
  | succ k ih =>
    by_cases hm : 2 ≤ M
    · have hs : 1 ≤ M.sqrt := Nat.le_sqrt.mpr (by omega)
      have hs' : 0 < (M.sqrt:ℝ) := Nat.cast_pos.mpr hs
      have hlog : 2*Real.log M.sqrt ≤ Real.log M := by
        rw [two_mul,← Real.log_mul hs'.ne' hs'.ne']
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.sqrt_le M)
      have hlow : |y| * Real.log M.sqrt ≤ 2^k := by
        rw [pow_succ] at hk
        linarith only [hk,mul_le_mul_of_nonneg_left hlog (abs_nonneg y)]
      have hsub := Nat.primesLE_mono (Nat.sqrt_le_self M)
      let S := M.primesLE \ M.sqrt.primesLE
      have hhigh : ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 4 := by
        refine Gap17.large_recip hm sdiff_subset (fun p hp => ?_)
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
        exact lt_of_not_ge fun he => h₂ (Nat.mem_primesLE.mpr
          ⟨he,Nat.prime_of_mem_primesLE h₁⟩)
      have hcost : ∑ p ∈ S, localCost y p ≤ 8*4 := by
        calc
          _ ≤ ∑ p ∈ S, 8 * (p:ℝ)⁻¹ := sum_le_sum fun p hp =>
            (localCost_le (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1) y).1
          _ ≤ _ := by rw [← mul_sum]; gcongr
      rw [← sum_sdiff hsub (f := localCost y),Nat.cast_succ]
      dsimp [S] at hcost
      linarith only [hcost, ih M.sqrt hlow]
    · have he : M = 0 ∨ M = 1 := by omega
      rcases he with h|h <;> rw [h] <;> simp <;> positivity

lemma mass_bound {T : ℝ} (ht : 1 < T) (s : ℝ) :
    (∑ n ∈ Icc 1 ⌊T⌋₊, factorMass (2*Real.pi*s/Real.log T) n) ≤
      Real.exp 136 * (1+|s|)^64 := by
  have hT : 0 < T := by linarith
  have hl := Real.log_pos ht
  have hm : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using ht.le)
  have hm' : 0 < (⌊T⌋₊:ℝ) := Nat.cast_pos.mpr hm
  let k := ⌈2*Real.log (1+|s|)⌉₊
  have hlog := Real.log_nonneg (show 1 ≤ 1+|s| by simp)
  have hk : (k:ℝ) < 2*Real.log (1+|s|)+1 := Nat.ceil_lt_add_one (by positivity)
  have hk' : 1+|s| ≤ (2:ℝ)^k := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    have h₁ : 2*Real.log (1+|s|) ≤ (k:ℝ) := Nat.le_ceil _
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α := ℝ) k]
  have he : |2*Real.pi*s/Real.log T| * Real.log ⌊T⌋₊ ≤ 2^(k+3) := by
    have hp := Real.pi_pos
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),abs_of_pos hl,pow_add]
    calc
      _ ≤ 2*Real.pi*|s| / Real.log T * Real.log T := mul_le_mul_of_nonneg_left
        (Real.log_le_log hm' (Nat.floor_le hT.le)) (by positivity)
      _ ≤ _ := by
        rw [div_mul_cancel₀ _ hl.ne']
        nlinarith [Real.pi_lt_four,abs_nonneg s]
  refine (mass_product _ _).trans ?_
  rw [← Real.exp_log (by positivity : 0 < (1+|s|)^64),← Real.exp_add,Real.log_pow]
  apply Real.exp_le_exp.mpr
  refine (cost_dyadic _ (k+3) _ he).trans ?_
  push_cast
  linarith

end Annulus.Resonance

/- Fourier inversion converts the truncated Möbius divisor sum to a product over
distinct primes. Its mean square follows from the preceding positive Euler product. -/
namespace Annulus.Resonance

open scoped FourierTransform SchwartzMap ContDiff
open Finset

def mobiusSum (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * f (x T d)

def freq (T s : ℝ) := 2*Real.pi*s/Real.log T

def twist (y : ℝ) (n : ℕ) : ℂ :=
  ∏ p ∈ n.primeFactors, (1 - e (y*Real.log p))

def phaseAF (y : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else e (y*Real.log n),by simp⟩

lemma phaseAF_apply (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    phaseAF y n = e (y*Real.log n) := ite_eq_right hn

lemma phaseAF_mul (y : ℝ) : (phaseAF y).IsMultiplicative := by
  constructor
  · rw [phaseAF_apply y one_ne_zero]
    simp [e]
  · intro m n _
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [phaseAF_apply y (mul_ne_zero hm hn),phaseAF_apply y hm,phaseAF_apply y hn,
      Nat.cast_mul, Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn),mul_add,e_add]

lemma twist_eq (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    twist y n = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * e (y * Real.log d) := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub (phaseAF y)
    (phaseAF_mul y) hn
  unfold twist
  refine Eq.trans ?_ (h.trans ?_)
  · refine prod_congr rfl fun p hp => ?_
    rw [phaseAF_apply y (Nat.prime_of_mem_primeFactors hp).ne_zero]
  · refine sum_congr rfl fun d hd => ?_
    rw [phaseAF_apply y (Nat.pos_of_mem_divisors hd).ne']

lemma twist_sq (y : ℝ) (n : ℕ) :
    ‖twist y n‖^2 / (n:ℝ) = factorMass y n := by
  rw [twist,norm_prod,← prod_pow,factorMass]

lemma test_fourier {f : ℝ → ℝ} (hf : Test f) :
    ∃ U : 𝓢(ℝ, ℂ), ∀ a : ℝ, (f a:ℂ) = ∫ s : ℝ, U s * e (2*Real.pi*s*a) := by
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hf.2.1
  have hc' : HasCompactSupport (fun a => (f a:ℂ)) := hc.comp_left
    (g := fun a : ℝ => (a:ℂ)) (by simp)
  let S := hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf.1)
  let U : 𝓢(ℝ, ℂ) := 𝓕 S
  have hU : Integrable (𝓕 (S : ℝ → ℂ)) := U.integrable
  refine ⟨U,fun a => ?_⟩
  have h := congrFun (S.continuous.fourierInv_fourier_eq S.integrable hU) a
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
  change S a = _
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [smul_eq_mul,mul_comm,e]
  change U s * _ = _
  congr 2
  push_cast
  ring

lemma mobius_formula {f : ℝ → ℝ} {U : 𝓢(ℝ, ℂ)}
    (he : ∀ a : ℝ, (f a:ℂ) = ∫ s : ℝ, U s * e (2*Real.pi*s*a))
    (T : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (mobiusSum f T n : ℂ) = ∫ s : ℝ, U s * twist (freq T s) n := by
  rw [mobiusSum,Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul,he,← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [twist_eq _ hn,Finset.mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [show 2*Real.pi*s*x T d = freq T s * Real.log d by unfold x freq; ring]
    push_cast
    ring
  · intro d _
    apply Integrable.const_mul
    refine U.integrable.norm.mono' ?_ ?_
    · exact (U.continuous.mul (e_cont.comp (by fun_prop))).aestronglyMeasurable
    · exact Eventually.of_forall fun s => by simp [e_norm]

lemma polynomial_weight (U : 𝓢(ℝ, ℂ)) (k : ℕ) :
    Integrable (fun s => ‖U s‖ * (Real.exp 136 * (1+|s|)^k)) := by
  have hi : Integrable (fun s : ℝ => ‖U s‖) := U.integrable.norm
  have hk := U.integrable_pow_mul volume k
  refine ((hi.add hk).const_mul (Real.exp 136 * 2^k)).mono' ?_ ?_
  · have hc := U.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  refine Eventually.of_forall fun s => ?_
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),Real.norm_eq_abs]
  have h : (1+|s|)^k ≤ 2^k * (1 + |s|^k) := by
    rcases le_total |s| 1 with hs|hs
    · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+|s| ≤ 2) k).trans ?_
      exact le_mul_of_one_le_right (by positivity) (by simp)
    · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+|s| ≤ 2*|s|) k).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    (norm_nonneg _)).trans_eq (by ring)

lemma weighted_sq {U P : ℝ → ℂ} {c K : ℝ} (hc : (c:ℂ) = ∫ s, U s * P s)
    (hi : Integrable U) (hk : K = (∫ s, ‖U s‖) + 1) {m : ℝ} (hm : 0 < m)
    {q : ℝ → ℝ} (hq : ∀ s, ‖P s‖^2 / m = q s)
    (hi' : Integrable (fun s => ‖U s‖ * q s)) :
    c^2 / m ≤ K * ∫ s, ‖U s‖ * q s := by
  have hn : 0 ≤ ∫ s, ‖U s‖ := integral_nonneg fun _ => norm_nonneg _
  have hk' : 0 < K := by linarith
  let r := 2*K*c/m
  have h : ‖(r:ℂ) * c‖ ≤
      (c^2/m) * (∫ s, ‖U s‖) + K^2 * (∫ s, ‖U s‖ * q s) := by
    rw [hc,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hi.norm.const_mul _) (hi'.const_mul _)]
    refine norm_integral_le_of_norm_le ((hi.norm.const_mul _).add (hi'.const_mul _))
      (Eventually.of_forall fun s => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,← hq]
    dsimp [r]
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*K),abs_of_pos hm]
    field_simp
    nlinarith only [mul_nonneg (norm_nonneg (U s)) (sq_nonneg (|c| - K*‖P s‖)),sq_abs c,
      congrArg (fun x => ‖U s‖*x) (sq_abs c)]
  have hr : ‖(r:ℂ) * c‖ = 2*K*(c^2/m) := by
    rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
      show r*c = 2*K*(c^2/m) by unfold r; ring,abs_of_nonneg (by positivity)]
  rw [hr] at h
  apply le_of_mul_le_mul_left _ hk'
  nlinarith only [h,congrArg (fun x => x*(c^2/m)) hk,show 0 ≤ c^2/m by positivity]

set_option maxHeartbeats 1500000 in
theorem mobius_bound {f : ℝ → ℝ} (hf : Test f) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 1 < T →
      (∑ n ∈ Icc 1 ⌊T⌋₊, mobiusSum f T n ^ 2 / n) ≤ A := by
  obtain ⟨U,hU⟩ := test_fourier hf
  let K := (∫ s, ‖U s‖) + 1
  let H : ℝ → ℝ := fun s => ‖U s‖ * (Real.exp 136 * (1+|s|)^64)
  have hK : 0 < K := add_pos_of_nonneg_of_pos (integral_nonneg fun _ => norm_nonneg _) zero_lt_one
  have hH : 0 ≤ ∫ s, H s := integral_nonneg fun _ => by unfold H; positivity
  refine ⟨K * (∫ s, H s) + 1,by positivity,fun T ht => ?_⟩
  let F := fun (n : ℕ) (s : ℝ) => ‖U s‖ * factorMass (freq T s) n
  have hF (s : ℝ) : (∑ n ∈ Icc 1 ⌊T⌋₊, F n s) ≤ H s := by
    unfold F H
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (mass_bound ht s) (norm_nonneg _)
  have hn (n : ℕ) (s : ℝ) : 0 ≤ F n s := mul_nonneg (norm_nonneg _) (mass_nonneg _ _)
  have hi (n : ℕ) (h : n ∈ Icc 1 ⌊T⌋₊) : Integrable (F n) := by
    refine (polynomial_weight U 64).mono' (Continuous.aestronglyMeasurable ?_)
      (Eventually.of_forall fun s => ?_)
    · have hu := U.continuous
      unfold F factorMass freq e
      fun_prop
    · rw [Real.norm_eq_abs,abs_of_nonneg (hn n s)]
      exact (single_le_sum (fun i _ => hn i s) h).trans (hF s)
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊T⌋₊, K * ∫ s, F n s := by
      refine sum_le_sum fun n h => ?_
      have h0 : 0 < n := (mem_Icc.mp h).1
      exact weighted_sq (mobius_formula hU T h0.ne') U.integrable rfl (Nat.cast_pos.mpr h0)
        (fun s => twist_sq (freq T s) n) (hi n h)
    _ ≤ K * ∫ s, H s := by
      rw [← mul_sum,← integral_finsetSum _ hi]
      exact mul_le_mul_of_nonneg_left
        (integral_mono (integrable_finsetSum _ hi) (polynomial_weight U 64) hF) hK.le
    _ ≤ _ := by linarith

end Annulus.Resonance

/- Counting the multiples of each n gives the first Mertens estimate for the
von Mangoldt weights, with a bounded error at each end of a power interval. -/
namespace Annulus.Resonance

open Finset
open scoped ArithmeticFunction.vonMangoldt

def harmonic (X : ℝ) := ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n / (n:ℝ)

lemma floor_sum (X : ℝ) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, (⌊X/n⌋₊:ℝ) * Λ n) =
    ∑ m ∈ Ioc 0 ⌊X⌋₊, Real.log m := by
  calc
    _ = ∑ n ∈ Ioc 0 ⌊X⌋₊, ∑ m ∈ Ioc 0 ⌊X⌋₊, if n ∣ m then Λ n else 0 := by
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div,Nat.floor_div_natCast]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨hm0,hmx⟩ := mem_Ioc.mp hm
      have h : (Ioc 0 ⌊X⌋₊).filter (· ∣ m) = m.divisors := by
        ext n
        rw [mem_filter,mem_Ioc,Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,hm0.ne'⟩,
          fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm0,(Nat.le_of_dvd hm0 h.1).trans hmx⟩,h.1⟩⟩
      rw [← sum_filter,h,ArithmeticFunction.vonMangoldt_sum]

lemma harmonic_bounds {X : ℝ} (hx : 1 ≤ X) :
    Real.log X - 2 ≤ harmonic X ∧ harmonic X ≤ Real.log X + 8 := by
  have hx0 : 0 < X := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hx0
    calc
      _ = X * Real.log X - 2*X := by ring
      _ ≤ ∑ m ∈ Ioc 0 ⌊X⌋₊, Real.log m := Real.le_sum_log' hx
      _ ≤ _ := by
        rw [← floor_sum,harmonic,mul_sum]
        refine sum_le_sum fun n _ => ?_
        exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ X/n))
          ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)
  · apply le_of_mul_le_mul_left _ hx0
    calc
      _ ≤ (∑ m ∈ Ioc 0 ⌊X⌋₊, Real.log m) + Chebyshev.psi X := by
        rw [← floor_sum,harmonic,Chebyshev.psi,mul_sum,← sum_add_distrib]
        refine sum_le_sum fun n _ => ?_
        have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (X/n)).le
          (ArithmeticFunction.vonMangoldt_nonneg (n := n))
        convert h using 1 <;> ring
      _ ≤ _ := by
        have hs := Chebyshev.psi_le_const_mul_self hx0.le
        have he := mul_le_mul_of_nonneg_right (Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)) hx0.le
        linarith only [Real.sum_log_le' hx,hs,he]

lemma icc_eq (M : ℕ) : Icc 1 M = Ioc 0 M := Icc_add_one_left_eq_Ioc 0 M

lemma pos_cast {n M : ℕ} (hn : n ∈ Icc 1 M) : 0 < (n:ℝ) :=
  Nat.cast_pos.mpr (mem_Icc.mp hn).1

lemma le_floor_cast {T : ℝ} (ht : 0 ≤ T) {n : ℕ} (hn : n ∈ Icc 1 ⌊T⌋₊) :
    (n:ℝ) ≤ T :=
  (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le ht)

def block (T a b : ℝ) : Finset ℕ := Ioc ⌊T^a⌋₊ ⌊T^b⌋₊

lemma block_sub {T a b : ℝ} (ht : 1 < T) (hb : b ≤ 1) :
    block T a b ⊆ Icc 1 ⌊T⌋₊ := by
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hs : T^b ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht.le hb
  exact mem_Icc.mpr ⟨by omega,hu.trans (Nat.floor_mono hs)⟩

lemma block_x {T a b : ℝ} (ht : 1 < T) {n : ℕ} (hn : n ∈ block T a b) :
    a < x T n ∧ x T n ≤ b := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hT : 0 < T := by linarith
  have hn' := (Nat.floor_lt (by positivity : 0 ≤ T^a)).mp hl
  have hn0 : 0 < (n:ℝ) := (by positivity : 0 < T^a).trans hn'
  have hn'' := (Nat.cast_le (α := ℝ) |>.mpr hu).trans (Nat.floor_le (by positivity))
  rw [x,lt_div_iff₀ (Real.log_pos ht),div_le_iff₀ (Real.log_pos ht),
    ← Real.log_rpow hT,← Real.log_rpow hT]
  exact ⟨Real.log_lt_log (by positivity) hn',Real.log_le_log hn0 hn''⟩

lemma block_mass {T a b : ℝ} (ht : 1 < T) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b-a) * Real.log T - 10 ≤ ∑ n ∈ block T a b, Λ n / (n:ℝ) := by
  have ht' : 0 < T := by linarith
  have h₁ := (harmonic_bounds (Real.one_le_rpow ht.le ha)).2
  have h₂ := (harmonic_bounds (Real.one_le_rpow ht.le (ha.trans hab))).1
  have hadd : harmonic (T^a) + (∑ n ∈ block T a b, Λ n / (n:ℝ)) = harmonic (T^b) := by
    unfold harmonic block
    rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono
        (Real.rpow_le_rpow_of_exponent_le ht.le hab))]
  rw [Real.log_rpow ht'] at h₁ h₂
  linarith only [h₁,h₂,hadd]

lemma cutoff {h T : ℝ} (hh : 0 < h) (ht : 1 < T) {n : ℕ} (hn : 0 < (n:ℝ))
    (hp : (0.4:ℝ) ≤ (1-x T n)/h) :
    (n:ℝ) ≤ T^(1-0.4*h : ℝ) := by
  have ht' : 0 < T := by linarith
  apply (Real.log_le_log_iff hn (by positivity)).mp
  rw [Real.log_rpow ht']
  apply (div_le_iff₀ (Real.log_pos ht)).mp
  change x T n ≤ _
  linarith [(le_div_iff₀ hh).mp hp]

lemma above_sqrt {h T : ℝ} (hh : 0 < h) (hu : h ≤ 0.001) (ht : 1 < T)
    {n : ℕ} (hn : 0 < (n:ℝ)) (hp : (1-x T n)/h ≤ 1) : Real.sqrt T ≤ n := by
  have ht' : 0 < T := by linarith
  rw [Real.sqrt_eq_rpow]
  apply (Real.log_le_log_iff (by positivity) hn).mp
  rw [Real.log_rpow ht']
  apply (le_div_iff₀ (Real.log_pos ht)).mp
  change _ ≤ x T n
  linarith [(div_le_iff₀ hh).mp hp]

end Annulus.Resonance
