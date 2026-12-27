import Conjectures.Goldbach.RoughShiftExceptionalSet.Part003
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part002
import Mathlib.NumberTheory.Chebyshev

/-! 前缀中的素数幂损失，包括模数与目标有公因子的剩余类。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
noncomputable section

def powers (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

def PowersBound (K : ℝ) : Prop :=
  ∀ U : ℕ, ∑ k ∈ range (U+1), powers k ≤ K * sqrt U

theorem powers_nonneg (k : ℕ) : 0 ≤ powers k := by
  unfold powers
  split
  · exact le_rfl
  · exact vonMangoldt_nonneg

/-- 素数幂误差采用研究台 GrhGoldbachExceptionDensity 中的 ψ−θ 拆法。 -/
theorem powers_bound : ∃ K : ℝ, 0 < K ∧ PowersBound K := by
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro U
  have h : ∑ k ∈ range (U+1), powers k = Chebyshev.psi U - Chebyshev.theta U := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
    have he : range (U+1) = insert 0 (Ioc 0 U) := by ext; simp
    rw [he,sum_insert (by simp)]
    simp only [powers,Nat.not_prime_zero,ite_false,ArithmeticFunction.map_zero,zero_add]
    apply sum_congr rfl
    intro k _
    by_cases hp : k.Prime <;> simp [hp]
  exact h.trans_le ((hK U).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sqrt_nonneg _)))

theorem lambda_log {X k : ℕ} (hx : 1 ≤ X) (hk : k ≤ X) : vonMangoldt k ≤ log X := by
  by_cases h : k = 0
  · rw [h,ArithmeticFunction.map_zero]
    exact log_nonneg (by exact_mod_cast hx)
  · exact vonMangoldt_le_log.trans (log_le_log
      (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hk))

theorem nonunit_progression {K : ℝ} (hK : PowersBound K) {N d U : ℕ}
    (hn : 1 ≤ N) (hu : U ≤ N) (hcop : ¬N.Coprime d) :
    |progression N d U| ≤ K * sqrt U + log N := by
  have hp : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p ∣ d := by
    by_contra hno
    exact hcop (Nat.coprime_of_dvd' fun p h pN pd => (hno ⟨p,h,pN,pd⟩).elim)
  obtain ⟨p,hp,hN,hd⟩ := hp
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hn)
  have h (k : ℕ) (hk : k ∈ range (U+1)) :
      (if k % d = N % d then vonMangoldt k else 0) ≤
        powers k + if k = p then log N else 0 := by
    have hkn : k ≤ N := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hu
    have hz : 0 ≤ (if k = p then log N else 0) := by split <;> positivity
    by_cases hr : k % d = N % d
    · rw [ite_eq_left hr]
      by_cases hprime : k.Prime
      · have hv := hd.trans ((Nat.modEq_iff_dvd' hkn).mp hr)
        have hdiv := Nat.dvd_sub hN hv
        rw [Nat.sub_sub_self hkn] at hdiv
        have he : k = p := ((Nat.prime_dvd_prime_iff_eq hp hprime).mp hdiv).symm
        rw [ite_eq_left he]
        exact (lambda_log hn hkn).trans (le_add_of_nonneg_left (powers_nonneg _))
      · rw [powers,ite_eq_right hprime]
        exact le_add_of_nonneg_right hz
    · rw [ite_eq_right hr]
      exact add_nonneg (powers_nonneg _) hz
  have hpos : 0 ≤ progression N d U := sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  rw [abs_of_nonneg hpos,progression,sum_filter]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_ite_eq']
  exact add_le_add (hK U) (by split <;> first | exact le_rfl | exact hl)

def weightedPrefix (N U : ℕ) : ℝ :=
  ∑ k ∈ range (U+1), vonMangoldt k * vonMangoldt (N-k)

def primePay (N k : ℕ) : ℝ :=
  if k.Prime ∧ (N-k).Prime then vonMangoldt k * vonMangoldt (N-k) else 0

def primePrefix (N U : ℕ) : ℝ := ∑ k ∈ range (U+1), primePay N k

theorem pay_bounds (N k : ℕ) :
    0 ≤ primePay N k ∧ primePay N k ≤ vonMangoldt k * vonMangoldt (N-k) := by
  have hz := mul_nonneg (vonMangoldt_nonneg (n := k)) (vonMangoldt_nonneg (n := N-k))
  unfold primePay
  split <;> simp [hz]

theorem prefix_powers {N U : ℕ} (hn : 1 ≤ N) (hu : U ≤ N) {K : ℝ} (hK : PowersBound K) :
    |weightedPrefix N U - primePrefix N U| ≤ 2*K*sqrt N*log N := by
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hn)
  have h (k : ℕ) (hk : k ∈ range (N+1)) :
      vonMangoldt k * vonMangoldt (N-k) - primePay N k ≤
        (powers k + powers (N-k)) * log N := by
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hp := (pay_bounds N k).1
    by_cases hprime : k.Prime
    · by_cases hq : (N-k).Prime
      · simp [primePay,powers,hprime,hq]
      · have h₁ := mul_le_mul_of_nonneg_right (lambda_log hn hkn)
          (vonMangoldt_nonneg (n := N-k))
        rw [powers,powers,ite_eq_left hprime,ite_eq_right hq]
        linarith only [h₁,hp]
    · have h₁ := mul_le_mul_of_nonneg_left (lambda_log hn (Nat.sub_le N k))
        (vonMangoldt_nonneg (n := k))
      rw [powers,ite_eq_right hprime]
      linarith only [h₁,hp,mul_nonneg (powers_nonneg (N-k)) hl]
  have href : ∑ k ∈ range (N+1), powers (N-k) = ∑ k ∈ range (N+1), powers k := by
    simpa using sum_range_reflect powers (N+1)
  rw [weightedPrefix,primePrefix,← sum_sub_distrib,
    abs_of_nonneg (sum_nonneg fun k _ => sub_nonneg.mpr (pay_bounds N k).2)]
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hu))
    (fun k _ _ => sub_nonneg.mpr (pay_bounds N k).2)).trans
  apply (sum_le_sum h).trans
  rw [← sum_mul,sum_add_distrib,href]
  linarith only [mul_le_mul_of_nonneg_right (hK N) hl]

end
end ExceptionalSetResearch.RoughShift

/-! 单个前缀的低频主项。先在有理数模型上应用等差数列估计，
真素数对与模型之间的剩余项单独保留，供二阶矩控制。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Real
open ArithmeticFunction (vonMangoldt)
noncomputable section

def modelPrefix (D N U : ℕ) : ℝ :=
  ∑ k ∈ range (U+1), vonMangoldt k * rModel D (N-k)

def discrepancy (D N U : ℕ) : ℝ :=
  if U ≤ N then weightedPrefix N U - modelPrefix D N U else 0

def apCost (c K : ℝ) (X : ℕ) := budget c X + K * sqrt X + log X

theorem model_eq {N U : ℕ} (D : ℕ) (hu : U ≤ N) :
    modelPrefix D N U = rEval D (fun d => progression N d U) := by
  simp only [modelPrefix,rModel,rEval,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [progression,sum_filter,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hu
  have hd : den T ∣ N-k ↔ k % den T = N % den T := (Nat.modEq_iff_dvd' hkn).symm
  simp only [hd]
  split <;> simp [mul_comm]

theorem apCost_nonneg {c K : ℝ} (hc : 0 < c) (hK : 0 < K) {X : ℕ} (hx : 1 ≤ X) :
    0 ≤ apCost c K X := by
  have hl : 0 ≤ log X := log_nonneg (by exact_mod_cast hx)
  unfold apCost budget
  positivity

theorem ap_full {c K : ℝ} (hc : 0 < c) (hap : ProgressionInput c) (hK : 0 < K)
    (hpow : PowersBound K) {N X d U : ℕ} (hn : 2 ≤ N) (hx : N ≤ X) (hu : U ≤ N)
    (hd : 0 < d) (hdn : d ≤ N) :
    |progression N d U - (U:ℝ) * apMain N d| ≤ apCost c K X := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hnx : (N:ℝ) ≤ X := by exact_mod_cast hx
  have hln := log_le_log hn' hnx
  have hlx := hlog.trans hln
  unfold apMain apCost
  split
  · rename_i h
    rw [← mul_div_assoc,mul_one]
    apply (apControl_of_estimate hc hap hn d hd hdn h U hu).trans
    have hrt := sqrt_le_sqrt hnx
    have hsq := pow_le_pow_left₀ hlog hln 2
    unfold budget
    have hv := mul_le_mul (mul_le_mul_of_nonneg_left hrt
      (show 0 ≤ 9*c by positivity)) hsq (sq_nonneg _) (by positivity)
    linarith only [hv,hlx,show 0 ≤ K*sqrt X by positivity]
  · rename_i h
    rw [mul_zero,sub_zero]
    have hrt := sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr (hu.trans hx))
    linarith only [nonunit_progression hpow (by omega : 1 ≤ N) hu h,
      mul_le_mul_of_nonneg_left hrt hK.le,hln,budget_one hc X]

theorem model_error {c K : ℝ} (hc : 0 < c) (hap : ProgressionInput c) (hK : 0 < K)
    (hpow : PowersBound K) {D N X U : ℕ} (hn : 2 ≤ N) (hx : N ≤ X) (hu : U ≤ N)
    (hd : D ≤ N) :
    |modelPrefix D N U - (U:ℝ) * partialSeries N D| ≤ rNorm D * apCost c K X := by
  rw [model_eq D hu,← projected]
  exact eval_bound (fun _ h₁ h₂ => ap_full hc hap hK hpow hn hx hu h₁ (h₂.trans hd))

theorem prime_error {c K : ℝ} (hc : 0 < c) (hap : ProgressionInput c) (hK : 0 < K)
    (hpow : PowersBound K) {D N X U : ℕ} (hn : 2 ≤ N) (hx : N ≤ X) (hu : U ≤ N)
    (hd : D ≤ N) :
    |primePrefix N U - (U:ℝ) * partialSeries N D| ≤
      |discrepancy D N U| + rNorm D * apCost c K X + 2*K*sqrt X*log X := by
  have hrt := sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hx)
  have h₁ : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have h₂ := log_le_log (by exact_mod_cast (show 0 < N by omega) : 0 < (N:ℝ)) (Nat.cast_le.mpr hx)
  have pp := (prefix_powers (by omega : 1 ≤ N) hu hpow).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hrt (by positivity)) h₂ h₁ (by positivity))
  rw [discrepancy,ite_eq_left hu,add_comm _ (2*K*sqrt X*log X)]
  apply (abs_sub_le _ (weightedPrefix N U) _).trans
  rw [abs_sub_comm (primePrefix N U)]
  exact add_le_add pp ((abs_sub_le _ (modelPrefix D N U) _).trans
    (add_le_add_right (model_error hc hap hK hpow hn hx hu hd) _))

end
end ExceptionalSetResearch.RoughShift
