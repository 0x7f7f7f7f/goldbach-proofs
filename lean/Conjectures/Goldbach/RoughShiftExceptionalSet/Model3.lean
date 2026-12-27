import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Model2

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.Cuts.Taskd7633dd858178f9bdbc49612。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/

namespace RoughShiftExceptionalLibrary

/-
Five-power theorem and proof due to Andrew D. Droll and contributors. Copyright 2026 the authors of goldbach-frontier.
Source https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0
Upstream notices https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
Adaptations here cover version 4.36.0, real progression endpoints, the character estimate from short intervals, and the six-to-five implication.
The short-interval result is due to the FrontierSqrtModulusArcBand contributors in CGandGameEngineLearner/goldbach-proofs.
Dirichlet GRH is provided by Levent Alpöge and Claude, with the formalization from grh-lean.
-/

section

namespace Goldbach

open Finset Filter

set_option maxHeartbeats 4000000 in
theorem ps_log_budget_of : ps_log_budget := by
  intro C h n hh
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (n : ℝ) hh).const_mul_left
    (|C| * (3 : ℝ) ^ n)).bound (show (0 : ℝ) < 1 by norm_num)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hsmall.natCast_atTop.and hlog.natCast_atTop)
  refine ⟨max 3 X₀, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hsmallX, hlogX⟩ := hX₀ X ((le_max_right _ _).trans hX)
  change 1 ≤ Real.log (x X) at hlogX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx1
  have hlog0 : 0 ≤ Real.log (x X) := zero_le_one.trans hlogX
  have hL0 : 0 ≤ L X := by
    unfold L
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hx1]))
  have hL : L X ≤ 3 * Real.log (x X) := by
    rw [L, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    linarith only [hlogX, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  change ‖(|C| * (3 : ℝ) ^ n) * Real.log (x X) ^ (n : ℝ)‖ ≤ 1 * ‖x X ^ h‖ at hsmallX
  rw [Real.rpow_natCast, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg C) (by positivity)) (pow_nonneg hlog0 n)),
    one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le h)] at hsmallX
  calc
    |C| * L X ^ n ≤ |C| * (3 * Real.log (x X)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL n) (abs_nonneg C)
    _ = (|C| * (3 : ℝ) ^ n) * Real.log (x X) ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ x X ^ h := hsmallX

set_option maxHeartbeats 4000000 in
theorem ps_divisor_budget_of : ps_divisor_budget := by
  intro p
  have hξ : 0 < ξ p := div_pos p.s_pos (by norm_num)
  have hk : 28 / ξ p ≤ (kdiv p : ℝ) := Nat.le_ceil _
  have hk0 : 0 < (kdiv p : ℝ) := (div_pos (by norm_num) hξ).trans_le hk
  let exponent : ℝ := 7 / (kdiv p : ℝ)
  have hexponent0 : 0 < exponent := div_pos (by norm_num) hk0
  have hexponent : exponent ≤ ξ p / 4 := by
    apply (div_le_iff₀ hk0).2
    nlinarith only [(div_le_iff₀ hξ).mp hk]
  have hroot : (kdiv p : ℝ) * exponent = 7 := mul_div_cancel₀ 7 hk0.ne'
  obtain ⟨C, hC, hbound⟩ := card_divisors_pow_le (kdiv p)
  let A : ℝ := (4 * C) ^ exponent
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  obtain ⟨X₀, hX₀, hbudget⟩ := ps_log_budget_of A (ξ p / 4) 0 (by positivity)
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX n hn hnX
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx1
  have hn0 : n ≠ 0 := by omega
  have hnX' : (n : ℝ) ≤ 4 * x X := by
    change (n : ℝ) ≤ 4 * (X : ℝ)
    exact_mod_cast hnX
  have hA := hbudget X hX
  rw [pow_zero, mul_one, abs_of_nonneg hA0] at hA
  have hcount : (n.divisors.card : ℝ) ^ (7 : ℕ) ≤ x X ^ (ξ p / 2) := by
    calc
      (n.divisors.card : ℝ) ^ (7 : ℕ) = ((n.divisors.card : ℝ) ^ kdiv p) ^ exponent := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), hroot, Real.rpow_ofNat]
      _ ≤ (C * (4 * x X)) ^ exponent :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _)
          ((hbound n hn0).trans (mul_le_mul_of_nonneg_left hnX' hC.le)) hexponent0.le
      _ = A * x X ^ exponent := by
        dsimp [A]
        rw [← mul_assoc, mul_comm C (4 : ℝ), Real.mul_rpow (by positivity) hx0.le]
      _ ≤ x X ^ (ξ p / 4) * x X ^ (ξ p / 4) :=
        mul_le_mul hA (Real.rpow_le_rpow_of_exponent_le hx1 hexponent)
          (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)
      _ = x X ^ (ξ p / 2) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
  have hdivisors : 1 ≤ (n.divisors.card : ℝ) :=
    Nat.one_le_cast.mpr (one_le_card.mpr (Nat.nonempty_divisors.mpr hn0))
  constructor
  · calc
      (n.divisors.card : ℝ) = (n.divisors.card : ℝ) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ (n.divisors.card : ℝ) ^ (7 : ℕ) := pow_le_pow_right₀ hdivisors (by norm_num)
      _ ≤ x X ^ (ξ p / 2) := hcount
      _ ≤ Dv X p := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hξ])
  · intro j hj₁ hj₈
    have hfac : (orderedFactorizations j n).card ≤ n.divisors.card ^ (j - 1) := by
      rw [← zeta_pow_apply_eq_card_orderedFactorizations]
      exact zeta_pow_apply_le_card_divisors_pow j n hj₁
    calc
      ((orderedFactorizations j n).card : ℝ) ≤ (n.divisors.card : ℝ) ^ (j - 1) := by
        exact_mod_cast hfac
      _ ≤ (n.divisors.card : ℝ) ^ (7 : ℕ) := pow_le_pow_right₀ hdivisors (by omega)
      _ ≤ _ := hcount

set_option maxHeartbeats 4000000 in
lemma intervalGeom_eq_mul_dirBlock (lo : ℤ) (length : ℕ) (y : ℝ) :
    intervalGeom lo length y = e (((lo : ℝ) - length) * y) * dirBlock length y := by
  unfold intervalGeom dirBlock
  rw [Int.Ico_eq_finset_map, sum_map, add_sub_cancel_left, Int.toNat_natCast,
    sum_Ico_eq_sum_range, two_mul, Nat.add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  rw [← Fourier.e_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem ps_interval_geom_of : ps_interval_geom := by
  intro lo length y
  rw [intervalGeom_eq_mul_dirBlock, norm_mul, Exc.norm_e, one_mul]
  refine ⟨dirBlock_norm_le length y, ?_⟩
  intro hy
  have hne : y - (round y : ℝ) ≠ 0 := abs_pos.mp hy
  exact dirBlock_norm_le_inv length y hne

end Goldbach

end

section

namespace Goldbach

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace PowerSavingGap

open ModelCount

set_option maxHeartbeats 4000000 in
lemma ram_one (res : ℕ) : ram 1 res = 1 := by
  simpa using sum_ram_divisors res 1 Nat.one_pos

set_option maxHeartbeats 4000000 in
lemma ram_prime (res : ℕ) {p : ℕ} (hp : p.Prime) :
    ram p res = (if p ∣ res then (p : ℝ) else 0) - 1 := by
  have h := sum_ram_divisors res p hp.pos
  rw [hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton, ram_one] at h
  linarith

set_option maxHeartbeats 4000000 in
lemma ram_mul_of_coprime (res : ℕ) {d t : ℕ} (hdt : d.Coprime t) :
    ram (d * t) res = ram d res * ram t res := by
  let hit : ArithmeticFunction ℤ := ⟨fun n => if n ∣ res then (n : ℤ) else 0, by simp⟩
  have hh : hit.IsMultiplicative := by
    refine ⟨by simp [hit], ?_⟩
    intro m n hmn
    have hdiv : m * n ∣ res ↔ m ∣ res ∧ n ∣ res :=
      ⟨fun h => ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩,
        fun h => hmn.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases hm : m ∣ res <;> by_cases hn : n ∣ res <;> simp [hit, hdiv, hm, hn]
  have hram (q : ℕ) : ram q res = (((μ * hit) q : ℤ) : ℝ) := by
    rw [ram, ArithmeticFunction.mul_apply, Int.cast_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [hit, ArithmeticFunction.coe_mk, Int.cast_mul]
    split_ifs <;> simp
  rw [hram (d * t), (isMultiplicative_moebius.mul hh).map_mul_of_coprime hdt,
    Int.cast_mul, ← hram d, ← hram t]

set_option maxHeartbeats 4000000 in
lemma coprime_ram_sum (t res : ℕ) :
    (∑ q ∈ t.divisors, (μ q : ℝ) / (q.totient : ℝ) * ram q res) =
      if res.Coprime t then (t : ℝ) / t.totient else 0 := by
  let coeff : ArithmeticFunction ℝ :=
    ⟨fun q => (μ q : ℝ) / (q.totient : ℝ) * ram q res, by simp⟩
  let total : ArithmeticFunction ℝ := coeff * (ζ : ArithmeticFunction ℝ)
  let units : ArithmeticFunction ℝ :=
    ⟨fun q => if res.Coprime q then (q : ℝ) / q.totient else 0, by simp⟩
  have hone : coeff 1 = 1 := by simp [coeff, ram_one]
  have hc : coeff.IsMultiplicative := by
    refine ⟨hone, ?_⟩
    intro d q h
    change (μ (d * q) : ℝ) / ((d * q).totient : ℝ) * ram (d * q) res = _
    rw [isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h,
      ram_mul_of_coprime res h, Int.cast_mul, Nat.cast_mul]
    simp only [coeff, ArithmeticFunction.coe_mk, div_eq_mul_inv, mul_inv]
    ring
  have htotal : total.IsMultiplicative := hc.mul (isMultiplicative_zeta.natCast (R := ℝ))
  have hu : units.IsMultiplicative := by
    refine ⟨by simp [units], ?_⟩
    intro d q h
    change (if res.Coprime (d * q) then (↑(d * q) : ℝ) / ((d * q).totient : ℝ) else 0) = _
    simp only [units, ArithmeticFunction.coe_mk, Nat.coprime_mul_iff_right]
    by_cases hd : res.Coprime d
    · by_cases hq : res.Coprime q
      · rw [if_pos ⟨hd, hq⟩, if_pos hd, if_pos hq, Nat.totient_mul h, Nat.cast_mul,
          Nat.cast_mul, mul_div_mul_comm]
      · rw [if_neg (fun h : res.Coprime d ∧ res.Coprime q => hq h.2), if_neg hq, mul_zero]
    · rw [if_neg (fun h : res.Coprime d ∧ res.Coprime q => hd h.1), if_neg hd, zero_mul]
  have heq : total = units := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers total htotal units hu).mpr ?_
    intro p k hp
    cases k with
    | zero => simp only [pow_zero, htotal.map_one, hu.map_one]
    | succ i =>
      have hzero : (∑ j ∈ range i, coeff (p ^ (j + 1 + 1))) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        have hne : j + 1 + 1 ≠ 0 := by omega
        simp [coeff, moebius_apply_prime_pow hp hne]
      have hsum : total (p ^ (i + 1)) = 1 + coeff p := by
        change (coeff * (ζ : ArithmeticFunction ℝ)) (p ^ (i + 1)) = _
        rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ',
          sum_range_succ', hzero, pow_zero, pow_one, hone]
        ring
      have hpower : (p : ℝ) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hunit : res.Coprime (p ^ (i + 1)) ↔ ¬ p ∣ res := by
        rw [Nat.coprime_pow_right_iff (by omega),
          (show res.Coprime p ↔ p.Coprime res from Nat.coprime_comm), hp.coprime_iff_not_dvd]
      have hpφ : (p : ℝ) - 1 ≠ 0 := by
        have h : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
        linarith
      change total (p ^ (i + 1)) =
        if res.Coprime (p ^ (i + 1)) then (↑(p ^ (i + 1)) : ℝ) / ((p ^ (i + 1)).totient : ℝ)
        else 0
      rw [hsum]
      simp only [hunit, Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow]
      rw [pow_succ, mul_div_mul_left _ _ hpower]
      change 1 + (μ p : ℝ) / (p.totient : ℝ) * ram p res = _
      rw [moebius_apply_prime hp, ram_prime res hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
      by_cases h : p ∣ res <;> simp [h] <;> field_simp <;> ring
  change (∑ q ∈ t.divisors, coeff q) = units t
  rw [← coe_mul_zeta_apply]
  exact congrArg (fun G : ArithmeticFunction ℝ => G t) heq

set_option maxHeartbeats 4000000 in
lemma model_class_density (R t res : ℕ) (ht : 0 < t) (htR : t ≤ R) :
    (∑ d ∈ Icc 1 R, modelWeight R d * gterm d t res) =
      if res.Coprime t then (1 : ℝ) / t.totient else 0 := by
  have ht₀ : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  apply mul_left_cancel₀ ht₀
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
    _ = ∑ q ∈ t.divisors, (μ q : ℝ) / (q.totient : ℝ) * ram q res := by
      refine sum_congr rfl fun q hq => ?_
      have hqt := (Nat.mem_divisors.mp hq).1
      have hqR : q ∈ Icc 1 R :=
        mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hqt ht, (Nat.le_of_dvd ht hqt).trans htR⟩
      rw [← sum_mul, weight_key R q hqR]
    _ = _ := by
      rw [coprime_ram_sum]
      split_ifs
      · rw [mul_one_div]
      · rw [mul_zero]

end PowerSavingGap

open PowerSavingGap ModelCount

set_option maxHeartbeats 4000000 in
theorem ps_model_class_of : ps_model_class := by
  intro R t res lo hi ht htR hlo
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
  have hdens : ((∑ d ∈ Icc 1 R, modelWeight R d * gterm d t res : ℝ) : ℂ) = dens t res := by
    rw [model_class_density R t res ht htR, dens]
    split_ifs <;> simp
  have hmain : ((hi - lo : ℕ) : ℂ) * dens t res =
      ((gap * ∑ d ∈ Icc 1 R, modelWeight R d * gterm d t res : ℝ) : ℂ) := by
    simp [gap, Nat.cast_sub hlo, hdens]
  rw [hsum, hmain, ← Complex.ofReal_sub, Complex.norm_real, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have herr : |count d - gap * gterm d t res| ≤ 1 := by
    simpa only [count, T, gap, filter_filter, and_comm] using
      card_pair_bound lo hi d t res (mem_Icc.mp hd).1 ht hlo
  rw [show modelWeight R d * count d - gap * (modelWeight R d * gterm d t res) =
    modelWeight R d * (count d - gap * gterm d t res) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) herr

end Goldbach

end

section

namespace Goldbach

open Finset

set_option maxHeartbeats 4000000 in
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

set_option maxHeartbeats 4000000 in
noncomputable def ramSum (n : ℕ) : ℂ :=
  ∑ b ∈ (range n).filter (fun b => b.Coprime n),
    Complex.exp (2 * Real.pi * Complex.I * b / n)

set_option maxHeartbeats 4000000 in
lemma sum_range_exp (n : ℕ) (hn : 0 < n) :
    ∑ c ∈ range n, Complex.exp (2 * Real.pi * Complex.I * c / n) =
      if n = 1 then 1 else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hpow : ∀ c : ℕ, Complex.exp (2 * Real.pi * Complex.I * c / n) =
      Complex.exp (2 * Real.pi * Complex.I / n) ^ c := by
    intro c
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with h1
  · subst h1
    simp
  · exact hζ.geom_sum_eq_zero (by omega)

set_option maxHeartbeats 4000000 in
lemma sum_fiber_gcd (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∑ c ∈ (range (d * m)).filter (fun c => (d * m).gcd c = d),
        Complex.exp (2 * Real.pi * Complex.I * c / ((d * m : ℕ) : ℂ)) = ramSum m := by
  unfold ramSum
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine Finset.sum_nbij' (fun c => c / d) (fun b => d * b) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hlt, hg⟩ := Finset.mem_filter.mp hc
    have hlt' := Finset.mem_range.mp hlt
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    obtain ⟨c', rfl⟩ := hdc
    rw [Nat.gcd_mul_left] at hg
    have hg' : m.gcd c' = 1 := Nat.eq_of_mul_eq_mul_left hd (by rw [hg, mul_one])
    have hc' : c' < m := lt_of_mul_lt_mul_left hlt' (Nat.zero_le d)
    show d * c' / d ∈ (range m).filter (fun b => b.Coprime m)
    rw [Nat.mul_div_cancel_left c' hd]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc', Nat.Coprime.symm hg'⟩
  · intro b hb
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hb
    have hlt' := Finset.mem_range.mp hlt
    have hg : m.gcd b = 1 := Nat.Coprime.symm hcop
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mul_lt_mul_of_pos_left hlt' hd), ?_⟩
    rw [Nat.gcd_mul_left, hg, mul_one]
  · intro c hc
    obtain ⟨_, hg⟩ := Finset.mem_filter.mp hc
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    exact Nat.mul_div_cancel' hdc
  · intro b _
    exact Nat.mul_div_cancel_left b hd
  · intro c hc
    obtain ⟨_, hg⟩ := Finset.mem_filter.mp hc
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    obtain ⟨c', rfl⟩ := hdc
    rw [Nat.mul_div_cancel_left c' hd]
    congr 1
    push_cast
    field_simp

set_option maxHeartbeats 4000000 in
lemma sum_divisors_ramSum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ramSum d = if n = 1 then 1 else 0 := by
  have h1 : ∑ c ∈ range n, Complex.exp (2 * Real.pi * Complex.I * c / n) =
      ∑ d ∈ n.divisors, ∑ c ∈ (range n).filter (fun c => n.gcd c = d),
        Complex.exp (2 * Real.pi * Complex.I * c / n) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun c => n.gcd c) (t := n.divisors)
      (fun c _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n c, hn.ne'⟩) _).symm
  have h2 : ∀ d ∈ n.divisors, ∑ c ∈ (range n).filter (fun c => n.gcd c = d),
      Complex.exp (2 * Real.pi * Complex.I * c / n) = ramSum (n / d) := by
    intro d hd
    obtain ⟨m, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    rw [Nat.mul_div_cancel_left m hd0]
    exact sum_fiber_gcd d m hd0 hm0
  rw [← sum_range_exp n hn, h1, Finset.sum_congr rfl h2, Nat.sum_div_divisors]

set_option maxHeartbeats 4000000 in
theorem ramSum_eq_moebius (n : ℕ) (hn : 0 < n) :
    ramSum n = ((ArithmeticFunction.moebius n : ℤ) : ℂ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := ramSum)
    (g := fun n => if n = 1 then (1 : ℂ) else 0)).mp
    (fun n hn => sum_divisors_ramSum n hn) n hn
  rw [← h]
  refine (Finset.sum_eq_single (n, 1) ?_ ?_).trans ?_
  · rintro ⟨x, y⟩ hx hne
    have hxy : x * y = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hy : y ≠ 1 := by
      rintro rfl
      apply hne
      rw [← hxy, mul_one]
    simp [hy]
  · intro hnot
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn.ne'⟩) hnot
  · simp

set_option maxHeartbeats 4000000 in
theorem sum_units_stdAddChar (q : ℕ) [NeZero q] :
    ∑ y : (ZMod q)ˣ, ZMod.stdAddChar (y : ZMod q) = ramSum q := by
  unfold ramSum
  refine Finset.sum_bij (fun y _ => (y : ZMod q).val) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime y⟩
  · intro y₁ _ y₂ _ h
    exact Units.ext (ZMod.val_injective q h)
  · intro b hb
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hb
    refine ⟨ZMod.unitOfCoprime b hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)]
  · intro y _
    have h := ZMod.stdAddChar_coe (N := q) (((y : ZMod q).val : ℕ) : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    exact h

set_option maxHeartbeats 4000000 in
theorem sum_units_stdAddChar_mul (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    ∑ y : (ZMod q)ˣ, ZMod.stdAddChar ((u : ZMod q) * (y : ZMod q)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [← ramSum_eq_moebius q (NeZero.pos q), ← sum_units_stdAddChar q]
  exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun y => by simp)

set_option maxHeartbeats 4000000 in
lemma stdAddChar_mul_natCast (q : ℕ) [NeZero q] (a m : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) = e ((m : ℝ) * ((a : ℝ) / q)) := by
  have h := ZMod.stdAddChar_coe (N := q) ((a * m : ℕ) : ℤ)
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at h
  rw [h]
  unfold e
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma norm_stdAddChar (q : ℕ) [NeZero q] (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

section Characters

variable {q : ℕ} [NeZero q]

set_option maxHeartbeats 4000000 in
noncomputable def gcoef (F : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ y : (ZMod q)ˣ, χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * F (y : ZMod q)

set_option maxHeartbeats 4000000 in
lemma sum_char_mul_gcoef (F : ZMod q → ℂ) (u : (ZMod q)ˣ) :
    ∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * gcoef F χ =
      (q.totient : ℂ) * F (u : ZMod q) := by
  have key : ∀ y : (ZMod q)ˣ,
      ∑ χ : DirichletCharacter ℂ q,
        χ (u : ZMod q) * (χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * F (y : ZMod q)) =
      if y = u then (q.totient : ℂ) * F (u : ZMod q) else 0 := by
    intro y
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ y.isUnit (u : ZMod q)
    rw [ZMod.inv_coe_unit] at h
    have h' : ∑ χ : DirichletCharacter ℂ q,
        χ (u : ZMod q) * (χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * F (y : ZMod q)) =
        (∑ χ : DirichletCharacter ℂ q,
          χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * χ (u : ZMod q)) * F (y : ZMod q) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [h', h]
    by_cases hyu : y = u
    · subst hyu
      rw [if_pos rfl, if_pos rfl]
    · have hne : (y : ZMod q) ≠ (u : ZMod q) := fun h'' => hyu (Units.ext h'')
      rw [if_neg hne, if_neg hyu, zero_mul]
  unfold gcoef
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [key]
  rw [Finset.sum_ite_eq' Finset.univ u, if_pos (Finset.mem_univ u)]

set_option maxHeartbeats 4000000 in
lemma sum_char_natCast_mul_gcoef (F : ZMod q → ℂ) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * gcoef F χ =
      if n.Coprime q then (q.totient : ℂ) * F (n : ZMod q) else 0 := by
  by_cases hn : n.Coprime q
  · rw [if_pos hn]
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n q).mpr hn
    rw [← hu]
    exact sum_char_mul_gcoef F u
  · rw [if_neg hn]
    have hx : ¬ IsUnit (n : ZMod q) := fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h)
    exact Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ hx, zero_mul]

omit [NeZero q] in
set_option maxHeartbeats 4000000 in
lemma conj_char_inv (χ : DirichletCharacter ℂ q) (y : (ZMod q)ˣ) :
    (starRingEnd ℂ) (χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q)) = χ (y : ZMod q) := by
  have h1 : χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * χ (y : ZMod q) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h2 : (starRingEnd ℂ) (χ (y : ZMod q)) * χ (y : ZMod q) = 1 := by
    rw [Complex.conj_mul', DirichletCharacter.unit_norm_eq_one]
    simp
  have h3 : χ (y : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have h4 : χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) = (starRingEnd ℂ) (χ (y : ZMod q)) :=
    mul_right_cancel₀ h3 (h1.trans h2.symm)
  rw [h4, Complex.conj_conj]

set_option maxHeartbeats 4000000 in
lemma conj_gcoef (F : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :
    (starRingEnd ℂ) (gcoef F χ) =
      ∑ z : (ZMod q)ˣ, χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q)) := by
  unfold gcoef
  rw [map_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [map_mul, conj_char_inv]

set_option maxHeartbeats 4000000 in
lemma sum_norm_sq_gcoef (F : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖ ^ 2 =
      (q.totient : ℝ) * ∑ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ^ 2 := by
  have h : ∑ χ : DirichletCharacter ℂ q, gcoef F χ * (starRingEnd ℂ) (gcoef F χ) =
      (q.totient : ℂ) *
        ∑ z : (ZMod q)ˣ, F (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q)) := by
    have hstep : ∀ z : (ZMod q)ˣ,
        ∑ χ : DirichletCharacter ℂ q,
          gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) =
        (q.totient : ℂ) * (F (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) := by
      intro z
      have h' : ∑ χ : DirichletCharacter ℂ q,
          gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) =
          (∑ χ : DirichletCharacter ℂ q, χ (z : ZMod q) * gcoef F χ) *
            (starRingEnd ℂ) (F (z : ZMod q)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun χ _ => by ring
      rw [h', sum_char_mul_gcoef]
      ring
    calc ∑ χ : DirichletCharacter ℂ q, gcoef F χ * (starRingEnd ℂ) (gcoef F χ)
        = ∑ χ : DirichletCharacter ℂ q, ∑ z : (ZMod q)ˣ,
            gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [conj_gcoef, Finset.mul_sum]
      _ = ∑ z : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q,
            gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) :=
          Finset.sum_comm
      _ = ∑ z : (ZMod q)ˣ,
            (q.totient : ℂ) * (F (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) :=
          Finset.sum_congr rfl fun z _ => hstep z
      _ = _ := (Finset.mul_sum _ _ _).symm
  simp_rw [Complex.mul_conj'] at h
  exact_mod_cast h

set_option maxHeartbeats 4000000 in
theorem norm_sum_gcoef_mul_le (F : ZMod q → ℂ) (hF : ∀ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ≤ 1)
    (D : DirichletCharacter ℂ q → ℂ) (E : ℝ) (hD : ∀ χ, ‖D χ‖ ≤ E) :
    ‖∑ χ : DirichletCharacter ℂ q, gcoef F χ * D χ‖ ≤
      (q.totient : ℝ) * Real.sqrt q.totient * E := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (hD 1)
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hunits : ∑ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ^ 2 ≤ (q.totient : ℝ) := by
    calc ∑ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ^ 2 ≤ ∑ _z : (ZMod q)ˣ, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => by
            have h1 := hF z
            have h0 := norm_nonneg (F (z : ZMod q))
            nlinarith
      _ = (q.totient : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
            mul_one]
  have hφ0 : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
  have hsq : (∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖) ^ 2 ≤
      ((q.totient : ℝ) * Real.sqrt q.totient) ^ 2 := by
    calc (∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖) ^ 2
        ≤ ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) *
            ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (q.totient : ℝ) * ((q.totient : ℝ) * ∑ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ^ 2) := by
          rw [hcard, sum_norm_sq_gcoef]
      _ ≤ (q.totient : ℝ) * ((q.totient : ℝ) * (q.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hunits hφ0) hφ0
      _ = ((q.totient : ℝ) * Real.sqrt q.totient) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hφ0]
          ring
  have hsum : ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖ ≤
      (q.totient : ℝ) * Real.sqrt q.totient :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hφ0 (Real.sqrt_nonneg _)) hsq
  calc ‖∑ χ : DirichletCharacter ℂ q, gcoef F χ * D χ‖
      ≤ ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ * D χ‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖ * E :=
        Finset.sum_le_sum fun χ _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hD χ) (norm_nonneg _)
    _ = (∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖) * E := (Finset.sum_mul _ _ _).symm
    _ ≤ (q.totient : ℝ) * Real.sqrt q.totient * E := mul_le_mul_of_nonneg_right hsum hE

end Characters

set_option maxHeartbeats 4000000 in
theorem vonMangoldt_noncoprime_le (q M : ℕ) (hq : 0 < q) :
    ∑ m ∈ (Icc 1 M).filter (fun m => ¬ m.Coprime q), ArithmeticFunction.vonMangoldt m ≤
      (Nat.log 2 M : ℝ) * Real.log q := by
  classical
  have hsub : ∀ m ∈ (Icc 1 M).filter (fun m => ¬ m.Coprime q),
      ArithmeticFunction.vonMangoldt m ≠ 0 → m ∈ (q ^ Nat.log 2 M).divisors := by
    intro m hm hΛ
    obtain ⟨hmem, hncop⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hM⟩ := Finset.mem_Icc.mp hmem
    obtain ⟨p, k, hp, _, rfl⟩ :=
      (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hpq : p ∣ q := by
      by_contra hpq
      exact hncop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq))
    have hkL : k ≤ Nat.log 2 M :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le k).trans hM)
    exact Nat.mem_divisors.mpr
      ⟨(pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hkL), (pow_pos hq _).ne'⟩
  calc ∑ m ∈ (Icc 1 M).filter (fun m => ¬ m.Coprime q), ArithmeticFunction.vonMangoldt m
      = ∑ m ∈ ((Icc 1 M).filter (fun m => ¬ m.Coprime q)).filter
          (fun m => ArithmeticFunction.vonMangoldt m ≠ 0),
          ArithmeticFunction.vonMangoldt m := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ m ∈ (q ^ Nat.log 2 M).divisors, ArithmeticFunction.vonMangoldt m :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
            exact hsub m h1 h2)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q ^ Nat.log 2 M : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 M : ℝ) * Real.log q := by
        rw [Nat.cast_pow, Real.log_pow]

set_option maxHeartbeats 4000000 in
lemma natLog_two_mul_log_two_le (M : ℕ) (hM : 0 < M) :
    (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log M := by
  have h : ((2 : ℝ)) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hM.ne'
  calc (Nat.log 2 M : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 M)) :=
        (Real.log_pow _ _).symm
    _ ≤ Real.log M := Real.log_le_log (by positivity) h

set_option maxHeartbeats 4000000 in
lemma norm_noncoprime_part_le (q : ℕ) (hq : 0 < q) (M : ℕ) (θ : ℝ) :
    ‖∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q), vM n * e ((n : ℝ) * θ)‖ ≤
      (Nat.log 2 M : ℝ) * Real.log q := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (le_of_eq ?_) (vonMangoldt_noncoprime_le q M hq)
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_mul, norm_e, mul_one]
  unfold vM
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

end Goldbach

end

section

namespace Goldbach

open Finset
open scoped Classical

namespace PowerSavingGap

set_option maxHeartbeats 4000000 in
lemma cast_Y (X : ℕ) : (Y X : ℝ) = 2 * x X := by
  simp [Y, x]

set_option maxHeartbeats 4000000 in
lemma sqrt_Y_le (X : ℕ) : Real.sqrt (Y X : ℝ) ≤ 2 * Real.sqrt (x X) := by
  rw [cast_Y, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 4000000 in
lemma one_le_L (X : ℕ) : 1 ≤ L X := by
  have hlog := Real.log_natCast_nonneg (Y X)
  rw [cast_Y] at hlog
  unfold L
  linarith

set_option maxHeartbeats 4000000 in
lemma classSum_sub_prefix (seq : ℕ → ℂ) {lo hi t res : ℕ} (hlo : lo ≤ hi) :
    classSum seq lo hi t res = classSum seq 0 hi t res - classSum seq 0 lo t res := by
  let P := fun n : ℕ => n ≡ res [MOD t]
  have hdis : Disjoint ((Ioc lo hi).filter P) ((Ioc 0 lo).filter P) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have h₂ := (mem_Ioc.mp (mem_filter.mp hn').1).2
    omega
  have hsplit : (Ioc lo hi).filter P ∪ (Ioc 0 lo).filter P = (Ioc 0 hi).filter P := by
    ext n
    by_cases h : P n
    · simp only [mem_union, mem_filter, mem_Ioc, h, and_true]
      omega
    · simp [h]
  apply eq_sub_of_add_eq
  change (∑ n ∈ (Ioc lo hi).filter P, seq n) + (∑ n ∈ (Ioc 0 lo).filter P, seq n) =
    ∑ n ∈ (Ioc 0 hi).filter P, seq n
  rw [← sum_union hdis, hsplit]

set_option maxHeartbeats 4000000 in
lemma prime_prefix_real (j t res : ℕ) :
    classSum vM 0 j t res =
      ((∑ n ∈ (Icc 1 j).filter (fun n => n ≡ res [MOD t]),
        ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
  have hI : Ioc 0 j = Icc 1 j := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [classSum, hI, Complex.ofReal_sum]
  rfl

set_option maxHeartbeats 4000000 in
lemma prime_prefix_noncoprime {X t res j : ℕ}
    (hX : 3 ≤ X) (ht : 1 ≤ t) (htX : t ≤ X) (hj : j ≤ Y X) (hcop : ¬ res.Coprime t) :
    ‖classSum vM 0 j t res - (j : ℂ) * dens t res‖ ≤ 2 * L X ^ 2 := by
  rw [dens, if_neg hcop, mul_zero, sub_zero, prime_prefix_real, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
  have hsub : (Icc 1 j).filter (fun n => n ≡ res [MOD t]) ⊆
      (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime t) := by
    intro n hn
    obtain ⟨hI, heq⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2.trans hj⟩, ?_⟩
    intro hnc
    have hu := (ZMod.isUnit_iff_coprime n t).mpr hnc
    rw [(ZMod.natCast_eq_natCast_iff n res t).mpr heq] at hu
    exact hcop ((ZMod.isUnit_iff_coprime res t).mp hu)
  have hlogt : Real.log (t : ℝ) ≤ L X := by
    have htY : t ≤ Y X := by unfold Y; omega
    have hlog := Real.log_le_log (Nat.cast_pos.mpr ht) (Nat.cast_le.mpr htY)
    rw [cast_Y] at hlog
    unfold L
    linarith
  have hlogY : (Nat.log 2 (Y X) : ℝ) ≤ 2 * L X := by
    have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hY : 0 < Y X := by unfold Y; omega
    have hlog := natLog_two_mul_log_two_le (Y X) hY
    rw [cast_Y] at hlog
    have h := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 (Y X)))
    unfold L
    linarith
  calc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (Nat.log 2 (Y X) : ℝ) * Real.log t := vonMangoldt_noncoprime_le t (Y X) ht
    _ ≤ (2 * L X) * L X := mul_le_mul hlogY hlogt
      (Real.log_natCast_nonneg t) (by linarith [one_le_L X])
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma prime_prefix_short {j t res : ℕ} (hj : j < 2) (ht : 1 ≤ t)
    (hcop : res.Coprime t) : ‖classSum vM 0 j t res - (j : ℂ) * dens t res‖ ≤ 1 := by
  have hsum : classSum vM 0 j t res = 0 := by
    rw [prime_prefix_real]
    refine Complex.ofReal_eq_zero.mpr (sum_eq_zero fun n hn => ?_)
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have h : n = 1 := by omega
    simp [h]
  rw [hsum, zero_sub, norm_neg, dens, if_pos hcop, mul_one_div, norm_div,
    Complex.norm_natCast, Complex.norm_natCast]
  have hφ := Nat.totient_pos.mpr ht
  exact (div_le_one (Nat.cast_pos.mpr hφ)).mpr (Nat.cast_le.mpr (by omega))

end PowerSavingGap

open PowerSavingGap

set_option maxHeartbeats 4000000 in
theorem ps_prime_class_of : ps_prime_class := by
  intro H
  obtain ⟨K, hK, hprog⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound H
  refine ⟨2 * (8 * K + 2), by positivity, ?_⟩
  intro X t res lo hi hX ht htX hlo hhi
  have : NeZero t := ⟨by omega⟩
  let E := Real.sqrt (x X) * L X ^ 2
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hsqrt : 1 ≤ Real.sqrt (x X) := Real.one_le_sqrt.mpr hx
  have hE₁ : 1 ≤ E := one_le_mul_of_one_le_of_one_le hsqrt (one_le_pow₀ (one_le_L X))
  have hC : 2 ≤ 8 * K + 2 := by linarith
  have hpref (j : ℕ) (hj : j ≤ Y X) :
      ‖classSum vM 0 j t res - (j : ℂ) * dens t res‖ ≤ (8 * K + 2) * E := by
    by_cases hcop : res.Coprime t
    · by_cases hj₂ : 2 ≤ j
      · have hb := hprog t res hcop (j : ℝ) (by exact_mod_cast hj₂)
        rw [Nat.floor_natCast] at hb
        have hmain : (j : ℂ) * dens t res = (((j : ℝ) / t.totient : ℝ) : ℂ) := by
          simp only [dens, if_pos hcop, mul_one_div, Complex.ofReal_div, Complex.ofReal_natCast]
        rw [prime_prefix_real, hmain, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hbase : 2 * (t : ℝ) * j ≤ (2 * x X) ^ 2 := by
          have ht' : (t : ℝ) ≤ x X := Nat.cast_le.mpr htX
          have hj' : (j : ℝ) ≤ 2 * x X := (Nat.cast_le.mpr hj).trans_eq (cast_Y X)
          calc
            _ ≤ 2 * x X * (2 * x X) := by gcongr
            _ = _ := by ring
        have hlog : Real.log (2 * (t : ℝ) * j) ≤ 2 * L X := by
          calc
            _ ≤ Real.log ((2 * x X) ^ 2) := Real.log_le_log (by positivity) hbase
            _ = 2 * Real.log (2 * x X) := by simp [Real.log_pow]
            _ ≤ _ := by unfold L; linarith
        have hlog₀ : 0 ≤ Real.log (2 * (t : ℝ) * j) := by
          apply Real.log_nonneg
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr ht))
            (Nat.one_le_cast.mpr (by omega))
        have hs : Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (x X) :=
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hj)).trans (sqrt_Y_le X)
        calc
          _ ≤ _ := hb
          _ ≤ K * (2 * Real.sqrt (x X)) * (2 * L X) ^ 2 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hs hK.le)
              (pow_le_pow_left₀ hlog₀ hlog _) (sq_nonneg _) (by positivity)
          _ = 8 * K * E := by dsimp [E]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact (prime_prefix_short (by omega) ht hcop).trans
          (one_le_mul_of_one_le_of_one_le (by linarith) hE₁)
    · have hL₂ : L X ^ 2 ≤ E := by
        calc
          _ = 1 * L X ^ 2 := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt (sq_nonneg _)
      exact (prime_prefix_noncoprime hX ht htX hj hcop).trans
        (mul_le_mul hC hL₂ (sq_nonneg _) (by linarith))
  have hsplit :
      classSum vM lo hi t res - ((hi - lo : ℕ) : ℂ) * dens t res =
        (classSum vM 0 hi t res - (hi : ℂ) * dens t res) -
          (classSum vM 0 lo t res - (lo : ℂ) * dens t res) := by
    rw [classSum_sub_prefix vM hlo, Nat.cast_sub hlo]
    ring
  rw [hsplit]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hpref hi hhi) (hpref lo (hlo.trans hhi))
    _ = _ := by dsimp [E]; ring

end Goldbach

end

section

namespace Goldbach.Progression

open Finset
open scoped Classical

noncomputable abbrev muR (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ)

set_option maxHeartbeats 4000000 in
noncomputable def rowScale (d : ℕ) : ℝ := (d : ℝ) / d.totient

set_option maxHeartbeats 4000000 in
lemma abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

set_option maxHeartbeats 4000000 in
lemma rowScale_nonneg (d : ℕ) : 0 ≤ rowScale d := by unfold rowScale; positivity

set_option maxHeartbeats 4000000 in
lemma rowScale_le (d : ℕ) (hd : 0 < d) : rowScale d ≤ 3 * (1 + Real.log d) := by
  let r : ℕ := UniqueFactorizationMonoid.radical d
  have hr := Nat.radical_pos d
  have hrd : r ≤ d := (Nat.radical_le_self_iff).mpr hd.ne'
  have hr' : Squarefree r := UniqueFactorizationMonoid.squarefree_radical
  have hprod : d.totient * r = d * r.totient := by
    rw [ModelCount.totient_eq_prod_of_squarefree r hr', Nat.primeFactors_radical]
    have h := Nat.totient_mul_prod_primeFactors d
    rwa [← Nat.radical_eq_prod_primeFactors] at h
  have hrφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have hdφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hratio : rowScale d = rowScale r := by
    unfold rowScale
    rw [div_eq_div_iff hdφ.ne' hrφ.ne']
    exact_mod_cast hprod.symm.trans (Nat.mul_comm _ _)
  have hpart : ∑ a ∈ r.divisors, ((a.totient : ℝ))⁻¹ ≤ selbergG r := by
    unfold selbergG
    refine (sum_le_sum (s := r.divisors) (fun j hj => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity))
    · have hsq := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hj).1 hr'
      have hμ : (muR j) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      change _ ≤ (muR j) ^ 2 / _
      rw [hμ, one_div]
    · intro j hj
      obtain ⟨hjd, _⟩ := Nat.mem_divisors.mp hj
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hjd hr, Nat.le_of_dvd hr hjd⟩
  rw [hratio, rowScale, ← ModelCount.sum_inv_totient_divisors r hr']
  have hl := Real.log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hrd)
  linarith [hpart.trans (ModelCount.selbergG_le r hr)]

end Goldbach.Progression

end

section

namespace Goldbach

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem ps_model_weights_of : ps_model_weights := by
  intro R _hR
  suffices h : ∀ d, |modelWeight R d| ≤ weightBound R from
    ⟨h, ModelCount.sum_abs_weight_le R (weightBound R) h⟩
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [modelWeight, weightBound]
    positivity
  by_cases hdR : d ≤ R
  · let logR := 1 + Real.log (R : ℝ)
    have hlogR : 0 ≤ logR := by dsimp [logR]; positivity
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hterm (q : ℕ) (hq : q ∈ (Icc 1 R).filter (fun q => d ∣ q)) :
        |Progression.muR q * Progression.muR (q / d) / (q.totient : ℝ)| ≤
          (3 * logR) * (q : ℝ)⁻¹ := by
      obtain ⟨hq1, hqR⟩ := mem_Icc.mp (mem_filter.mp hq).1
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
      have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hscale : Progression.rowScale q ≤ 3 * logR := by
        have hlog := Real.log_le_log hqpos (Nat.cast_le.mpr hqR)
        exact (Progression.rowScale_le q hq1).trans (by dsimp [logR]; linarith)
      rw [abs_div, abs_mul, abs_of_pos hφ]
      calc
        _ ≤ 1 / (q.totient : ℝ) := div_le_div_of_nonneg_right
          (mul_le_one₀ (Progression.abs_muR_le_one q) (abs_nonneg _)
            (Progression.abs_muR_le_one (q / d))) hφ.le
        _ = Progression.rowScale q * (q : ℝ)⁻¹ := by
          unfold Progression.rowScale
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)
    have hharm := ModelCount.sum_inv_multiples_le R d hd hdR
    unfold modelWeight
    rw [abs_mul, abs_of_pos hdpos]
    calc
      _ ≤ (d : ℝ) * ∑ q ∈ (Icc 1 R).filter (fun q => d ∣ q),
          (3 * logR) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)) hdpos.le
      _ ≤ (d : ℝ) * ((3 * logR) * ((d : ℝ)⁻¹ * logR)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hharm (by positivity)) hdpos.le
      _ = weightBound R := by
        unfold weightBound
        dsimp [logR]
        field_simp
  · have hempty : (Icc 1 R).filter (fun q => d ∣ q) = ∅ := by
      refine filter_eq_empty_iff.mpr fun q hq hdiv => hdR ?_
      obtain ⟨hq1, hqR⟩ := mem_Icc.mp hq
      exact (Nat.le_of_dvd hq1 hdiv).trans hqR
    rw [modelWeight, hempty, sum_empty, mul_zero, abs_zero, weightBound]
    positivity

end Goldbach

end

section

namespace Goldbach.PowerSavingShell

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
lemma one_le_x {X : ℕ} (hX : 1 ≤ X) : 1 ≤ x X := by
  change (1 : ℝ) ≤ (X : ℝ)
  exact_mod_cast hX

set_option maxHeartbeats 4000000 in
lemma xi_pos (p : PSExponents) : 0 < ξ p := by
  unfold ξ s
  exact div_pos p.s_pos (by norm_num)

set_option maxHeartbeats 4000000 in
lemma one_le_L {X : ℕ} (hX : 1 ≤ X) : 1 ≤ L X := by
  have h := Real.log_nonneg (show 1 ≤ 2 * x X by linarith only [one_le_x hX])
  unfold L
  linarith only [h]

set_option maxHeartbeats 4000000 in
lemma one_add_log_le_L {X t : ℕ} (ht : 0 < t) (htX : (t : ℝ) ≤ 2 * x X) :
    1 + Real.log t ≤ L X := by
  exact add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr ht) htX) 1

set_option maxHeartbeats 4000000 in
lemma cutoff_le (X : ℕ) : (Q₀ X : ℝ) ≤ x X ^ (1 / 3 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)

set_option maxHeartbeats 4000000 in
lemma cutoff_pos {X : ℕ} (hX : 1 ≤ X) : 0 < Q₀ X :=
  Nat.floor_pos.mpr (Real.one_le_rpow (one_le_x hX) (by norm_num))

set_option maxHeartbeats 4000000 in
lemma cutoff_le_sqrt {X : ℕ} (hX : 1 ≤ X) : (Q₀ X : ℝ) ≤ Real.sqrt (x X) := by
  rw [Real.sqrt_eq_rpow]
  exact (cutoff_le X).trans (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) (by norm_num))

set_option maxHeartbeats 4000000 in
lemma weight_le {X : ℕ} (hX : 1 ≤ X) : W X ≤ 3 * L X ^ 2 := by
  have ht : (Q₀ X : ℝ) ≤ 2 * x X :=
    (cutoff_le_sqrt hX).trans ((Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX))).trans (by
      linarith only [one_le_x hX]))
  have hlog := one_add_log_le_L (cutoff_pos hX) ht
  have hnonneg := Real.log_natCast_nonneg (Q₀ X)
  unfold W weightBound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hnonneg]) hlog 2)
    (by norm_num)

end Goldbach.PowerSavingShell

end

section

namespace Goldbach

open Finset MeasureTheory Linnik

namespace LinnikAssembly

set_option maxHeartbeats 4000000 in
lemma addCount_as_Icc {N n : ℕ} (hn : n ≤ N) (a b : ℕ → ℂ) :
    addCount a b N n = ∑ j ∈ Icc 1 (n - 1), a j * b (n - j) := by
  unfold addCount
  congr 1
  ext j
  simp only [mem_filter, mem_Icc]
  omega

set_option maxHeartbeats 4000000 in
lemma addCount_comm {N n : ℕ} (hn : n ≤ N) (a b : ℕ → ℂ) :
    addCount a b N n = addCount b a N n := by
  rw [addCount_as_Icc hn, addCount_as_Icc hn]
  refine sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj
    rw [mem_Icc] at hj
    omega
  · intro j hj
    rw [mem_Icc] at hj
    omega
  · intro j hj
    rw [mem_Icc] at hj
    have h : n - (n - j) = j := by omega
    rw [h, mul_comm]

end LinnikAssembly

open LinnikAssembly

end Goldbach

end

section

namespace Goldbach

open Finset Filter Linnik

namespace LinnikAssembly

set_option maxHeartbeats 4000000 in
lemma hWeight_nonneg (d : ℕ) : 0 ≤ hWeight d := by
  unfold hWeight
  split_ifs with h
  · apply prod_nonneg
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hodd : Odd p := Odd.of_dvd_nat h.1 hpd
    have hp3 : 3 ≤ p := by
      have h1 := Nat.odd_iff.mp hodd
      have h2 := hpp.two_le
      omega
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    apply div_nonneg zero_le_one
    linarith
  · exact le_refl 0

set_option maxHeartbeats 4000000 in
lemma localMass_nonneg (n : ℕ) : 0 ≤ localMass n :=
  sum_nonneg fun d _ => hWeight_nonneg d

set_option maxHeartbeats 4000000 in
lemma localMass_le_sum {n : ℕ} (hn : 0 < n) :
    localMass n ≤ ∑ d ∈ Icc 1 n, hWeight d := by
  unfold localMass
  refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => hWeight_nonneg d)
  have hdn := Nat.mem_divisors.mp hd
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdn.1 hn, Nat.le_of_dvd hn hdn.1⟩

end LinnikAssembly

end Goldbach

end

section

namespace Goldbach

open Finset
open scoped Classical

namespace PowerSavingGap

set_option maxHeartbeats 4000000 in
lemma addCount_as_sum {N n : ℕ} (h : n ≤ N) (a b : ℕ → ℂ) :
    addCount a b N n = ∑ j ∈ Ioc 0 (n - 1), a j * b (n - j) := by
  have hset : (Icc 1 N).filter (fun j => j < n ∧ n - j ≤ N) = Ioc 0 (n - 1) := by
    ext j
    simp only [mem_Ioc, mem_filter, mem_Icc]
    omega
  rw [addCount, hset]

set_option maxHeartbeats 4000000 in
lemma addCount_model_right {N n : ℕ} (hn : n ≤ N) (a : ℕ → ℂ) (R : ℕ) :
    addCount a (model R) N n =
      ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * classSum a 0 (n - 1) d n := by
  rw [addCount_as_sum hn]
  have hterm (j : ℕ) :
      a j * model R (n - j) = ∑ d ∈ (Icc 1 R).filter (fun d => d ∣ n - j),
        (modelWeight R d : ℂ) * a j := by
    rw [model, modelR, Complex.ofReal_sum, mul_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_congr rfl fun j _ => hterm j]
  rw [sum_comm' (t' := Icc 1 R)
    (s' := fun d => (Ioc 0 (n - 1)).filter (fun j => j ≡ n [MOD d])) (h := by
      intro j d
      simp only [mem_filter]
      constructor
      · rintro ⟨hj, hd, hdiv⟩
        have hjn : j ≤ n := (mem_Ioc.mp hj).2.trans (Nat.sub_le _ _)
        exact ⟨⟨hj, (Nat.modEq_iff_dvd' hjn).mpr hdiv⟩, hd⟩
      · rintro ⟨⟨hj, hmod⟩, hd⟩
        exact ⟨hj, hd, hmod.dvd'⟩)]
  exact sum_congr rfl fun d _ => by rw [classSum, mul_sum]

set_option maxHeartbeats 4000000 in
lemma cast_cutoff_le (X : ℕ) : (Q₀ X : ℝ) ≤ x X ^ (1 / 3 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)

set_option maxHeartbeats 4000000 in
lemma cutoff_le {X : ℕ} (hX : 1 ≤ X) : Q₀ X ≤ X := by
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr hX
  have hr : x X ^ (1 / 3 : ℝ) ≤ x X := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  exact Nat.cast_le.mp ((cast_cutoff_le X).trans hr)

end PowerSavingGap

open PowerSavingGap

set_option maxHeartbeats 4000000 in
theorem ps_mixed_coefficient_of : ps_mixed_coefficient := by
  intro H
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  refine ⟨C, hC, ?_⟩
  intro X n hX _hn hnY
  rw [g, addCount_model_right hnY]
  have hclass (d : ℕ) (hd : d ∈ Icc 1 (Q₀ X)) :
      ‖classSum (f X) 0 (n - 1) d n‖ ≤ C * Real.sqrt (x X) * L X ^ 2 + W₁ X := by
    obtain ⟨hd₁, hdQ⟩ := mem_Icc.mp hd
    have hdX : d ≤ X := hdQ.trans (cutoff_le (by omega))
    have h₁ := hprime X d n 0 (n - 1) hX hd₁ hdX (Nat.zero_le _)
      ((Nat.sub_le _ _).trans hnY)
    have h₂ := ps_model_class_of (Q₀ X) d n 0 (n - 1) hd₁ hdQ (Nat.zero_le _)
    have hsplit : classSum (f X) 0 (n - 1) d n =
        classSum vM 0 (n - 1) d n - classSum (model (Q₀ X)) 0 (n - 1) d n := by
      simp only [classSum, f, g, sum_sub_distrib]
    rw [hsplit]
    exact (Exc.norm_sub_le_two _ _ _).trans (add_le_add h₁ h₂)
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 (Q₀ X), |modelWeight (Q₀ X) d| *
        (C * Real.sqrt (x X) * L X ^ 2 + W₁ X) := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hclass d hd) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; rfl

end Goldbach

end

section

namespace Goldbach

open Finset Filter Linnik

namespace LinnikAssembly

set_option maxHeartbeats 4000000 in
lemma weightTotal_nonneg (R : ℕ) : 0 ≤ weightTotal R :=
  sum_nonneg fun _ _ => abs_nonneg _

set_option maxHeartbeats 4000000 in
lemma weightTotal_le {X : ℕ} (hX : 1 ≤ X) :
    weightTotal (Q₀ X) ≤ 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2 := by
  have hQpos := PowerSavingShell.cutoff_pos hX
  obtain ⟨-, htotal⟩ := ps_model_weights_of (Q₀ X) hQpos
  have hx1 : 1 ≤ x X := PowerSavingShell.one_le_x hX
  have hQ : (Q₀ X : ℝ) ≤ x X ^ (1 / 3 : ℝ) := PowerSavingShell.cutoff_le X
  have hroot : x X ^ (1 / 3 : ℝ) ≤ x X := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hQ2 : (Q₀ X : ℝ) ≤ 2 * x X := by linarith
  have hlog := PowerSavingShell.one_add_log_le_L hQpos hQ2
  have hlog0 : 0 ≤ 1 + Real.log (Q₀ X) := by
    have := Real.log_natCast_nonneg (Q₀ X)
    linarith
  have hB : weightBound (Q₀ X) ≤ 3 * L X ^ 2 := by
    unfold weightBound
    have := pow_le_pow_left₀ hlog0 hlog 2
    linarith
  have hB0 : 0 ≤ weightBound (Q₀ X) := by unfold weightBound; positivity
  calc weightTotal (Q₀ X) ≤ (Q₀ X : ℝ) * weightBound (Q₀ X) := htotal
    _ ≤ x X ^ (1 / 3 : ℝ) * (3 * L X ^ 2) :=
        mul_le_mul hQ hB hB0 (Real.rpow_nonneg (by linarith) _)
    _ = 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2 := by ring

set_option maxHeartbeats 4000000 in
lemma weightTotal_sq_le {X : ℕ} (hX : 1 ≤ X) :
    weightTotal (Q₀ X) ^ 2 ≤ 9 * x X ^ (2 / 3 : ℝ) * L X ^ 4 := by
  have hx0 : 0 ≤ x X := by unfold x; positivity
  have h := pow_le_pow_left₀ (weightTotal_nonneg _) (weightTotal_le hX) 2
  have hT : (x X ^ (1 / 3 : ℝ)) ^ 2 = x X ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  calc weightTotal (Q₀ X) ^ 2 ≤ (3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) ^ 2 := h
    _ = 9 * (x X ^ (1 / 3 : ℝ)) ^ 2 * L X ^ 4 := by ring
    _ = 9 * x X ^ (2 / 3 : ℝ) * L X ^ 4 := by rw [hT]

set_option maxHeartbeats 4000000 in
lemma series_abs_le {X n : ℕ} {C : ℝ} (hC : 0 < C)
    (hpartial : ∀ t : ℕ, 1 ≤ t → ∑ d ∈ Icc 1 t, hWeight d ≤ C * (1 + Real.log t))
    (hn1 : 1 ≤ n) (hn2x : (n : ℝ) ≤ 2 * x X) :
    |series n| ≤ 2 * |C₂| * C * L X := by
  have hLM : localMass n ≤ C * L X := by
    calc localMass n ≤ ∑ d ∈ Icc 1 n, hWeight d := localMass_le_sum (by omega)
      _ ≤ C * (1 + Real.log n) := hpartial n hn1
      _ ≤ C * L X := mul_le_mul_of_nonneg_left
          (PowerSavingShell.one_add_log_le_L (by omega) hn2x) hC.le
  have hpos : 0 ≤ 2 * |C₂| * C * L X := by
    have := localMass_nonneg n
    have h2 : (0 : ℝ) ≤ 2 * |C₂| := by positivity
    nlinarith
  unfold series
  split_ifs
  · rw [abs_mul, abs_mul, abs_of_nonneg (localMass_nonneg n),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left hLM
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg C₂))
    linarith
  · rw [abs_zero]
    exact hpos

end LinnikAssembly

open LinnikAssembly

end Goldbach

end

section

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

abbrev mobius (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

set_option maxHeartbeats 4000000 in
lemma mobius_indicator {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ l ∈ d.divisors.filter (fun l => l ∣ n), mobius l =
      if n.Coprime d then 1 else 0 := by
  have hset : d.divisors.filter (fun l => l ∣ n) = (Nat.gcd n d).divisors := by
    ext l
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    simp [hd.ne', (Nat.gcd_pos_of_pos_right n hd).ne', and_comm]
  rw [hset, ← Int.cast_sum, ModelCount.sum_moebius_divisors]
  simp [Nat.Coprime]

set_option maxHeartbeats 4000000 in
lemma unit_expansion {d : ℕ} (hd : 0 < d) (hi : ℕ) (α : ℝ) :
    expSum (unitDensity d) hi α = ((d : ℂ) / d.totient) *
      ∑ l ∈ d.divisors, mobius l * ∑ j ∈ Icc 1 (hi / l), e ((j : ℝ) * ((l : ℝ) * α)) := by
  have hterm (n : ℕ) : unitDensity d n * e ((n : ℝ) * α) = ((d : ℂ) / d.totient) *
      ∑ l ∈ d.divisors, if l ∣ n then mobius l * e ((n : ℝ) * α) else 0 := by
    rw [← sum_filter, ← sum_mul, mobius_indicator hd]
    unfold unitDensity
    split_ifs <;> simp
  simp only [expSum, hterm]
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl₀ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hd
  rw [← sum_filter, ← mul_sum, ModelMajor.sum_filter_dvd_Icc _ _ hl₀]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
lemma geom_interval (hi : ℕ) (y : ℝ) :
    (∑ j ∈ Icc 1 hi, e ((j : ℝ) * y)) = intervalGeom 1 hi y := by
  unfold intervalGeom
  refine sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro j _ k _ he
    exact_mod_cast he
  · intro j hj
    have := mem_Ico.mp hj
    exact ⟨j.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j _
    rw [Int.cast_natCast]

set_option maxHeartbeats 4000000 in
lemma dist_of_small_divisor {α : ℝ} (arc : ArcData) (ht : 1 ≤ arc.q)
    (hc : arc.num.Coprime arc.q) (hβ : |arc.β| ≤ 1 / (arc.q : ℝ) ^ 2)
    (hα : α = (arc.num : ℝ) / arc.q + arc.β + arc.shift) {l : ℕ} (hl : 0 < l)
    (hsmall : (l : ℝ) < (arc.q : ℝ) / 2) :
    1 / (2 * (arc.q : ℝ)) ≤ torusDist ((l : ℝ) * α) := by
  have ht₀ : 0 < (arc.q : ℝ) := Nat.cast_pos.mpr ht
  let j := round ((l : ℝ) * α)
  let n : ℤ := (l : ℤ) * arc.num - (j - (l : ℤ) * arc.shift) * arc.q
  have hn : n ≠ 0 := by
    intro hn
    have he := sub_eq_zero.mp hn
    have hdvd : (arc.q : ℤ) ∣ (l : ℤ) * arc.num :=
      ⟨j - (l : ℤ) * arc.shift, by rw [he, mul_comm]⟩
    have hlq : arc.q ∣ l := hc.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp (by
      simpa only [Nat.cast_mul] using hdvd))
    have hlq' : (arc.q : ℝ) ≤ l := Nat.cast_le.mpr (Nat.le_of_dvd hl hlq)
    linarith only [ht₀, hsmall, hlq']
  have hnum : 1 / (arc.q : ℝ) ≤ |(n : ℝ) / arc.q| := by
    rw [abs_div, abs_of_pos ht₀]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hn) ht₀.le
  have herr : |(l : ℝ) * arc.β| ≤ 1 / (2 * (arc.q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
    calc
      _ ≤ ((arc.q : ℝ) / 2) * (1 / (arc.q : ℝ) ^ 2) :=
        mul_le_mul hsmall.le hβ (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  change _ ≤ |(l : ℝ) * α - (j : ℝ)|
  have hsplit : (l : ℝ) * α - (j : ℝ) = (n : ℝ) / arc.q + (l : ℝ) * arc.β := by
    rw [hα]
    unfold n
    push_cast
    field_simp
    ring
  rw [hsplit]
  have htri := abs_sub_abs_le_abs_add ((n : ℝ) / arc.q) ((l : ℝ) * arc.β)
  have hhalf : 1 / (arc.q : ℝ) = 2 * (1 / (2 * (arc.q : ℝ))) := by ring
  linarith only [hnum, herr, htri, hhalf]

set_option maxHeartbeats 4000000 in
lemma geom_divisor_le (hgeom : ps_interval_geom) {α : ℝ} (arc : ArcData)
    (ht : 1 ≤ arc.q) (hc : arc.num.Coprime arc.q) (hβ : |arc.β| ≤ 1 / (arc.q : ℝ) ^ 2)
    (hα : α = (arc.num : ℝ) / arc.q + arc.β + arc.shift) (hi : ℕ) {l : ℕ} (hl : 0 < l) :
    ‖∑ j ∈ Icc 1 (hi / l), e ((j : ℝ) * ((l : ℝ) * α))‖ ≤
      max (arc.q : ℝ) (2 * (hi : ℝ) / arc.q) := by
  have ht₀ : 0 < (arc.q : ℝ) := Nat.cast_pos.mpr ht
  rw [geom_interval]
  obtain ⟨hcount, hrecip⟩ := hgeom 1 (hi / l) ((l : ℝ) * α)
  by_cases hsmall : (l : ℝ) < (arc.q : ℝ) / 2
  · have hdist := dist_of_small_divisor arc ht hc hβ hα hl hsmall
    have hpos : 0 < torusDist ((l : ℝ) * α) := (by positivity : 0 < 1 / (2 * (arc.q : ℝ))).trans_le hdist
    apply (hrecip hpos).trans (le_trans ?_ (le_max_left _ _))
    rw [div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ (by positivity : 0 < 2 * (arc.q : ℝ))).mp hdist
    linarith only [h]
  · have hl₀ : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
    calc
      _ ≤ ((hi / l : ℕ) : ℝ) := hcount
      _ ≤ (hi : ℝ) / l := (le_div_iff₀ hl₀).mpr (by exact_mod_cast Nat.div_mul_le_self hi l)
      _ ≤ (hi : ℝ) / ((arc.q : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (le_of_not_gt hsmall)
      _ = 2 * (hi : ℝ) / arc.q := by rw [div_div_eq_mul_div, mul_comm]
      _ ≤ _ := le_max_right _ _

set_option maxHeartbeats 4000000 in
lemma unit_expSum_le (hgeom : ps_interval_geom) {d : ℕ} (hd : 0 < d) (hi : ℕ)
    {α : ℝ} {order : ℕ} (arc : ArcData) (harc : Arc order α arc)
    (hβ : |arc.β| ≤ 1 / (arc.q : ℝ) ^ 2) :
    ‖expSum (unitDensity d) hi α‖ ≤ Progression.rowScale d * (d.divisors.card : ℝ) *
      max (arc.q : ℝ) (2 * (hi : ℝ) / arc.q) := by
  let bound := max (arc.q : ℝ) (2 * (hi : ℝ) / arc.q)
  have hbound : 0 ≤ bound := (Nat.cast_nonneg arc.q).trans (le_max_left _ _)
  rw [unit_expansion hd, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    ← Progression.rowScale, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Progression.rowScale_nonneg d)
  calc
    _ ≤ ∑ l ∈ d.divisors, ‖mobius l * ∑ j ∈ Icc 1 (hi / l), e ((j : ℝ) * ((l : ℝ) * α))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _l ∈ d.divisors, bound := by
      refine sum_le_sum fun l hl => ?_
      have hl₀ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hd
      rw [norm_mul, Complex.norm_intCast]
      exact (mul_le_mul (Progression.abs_muR_le_one l)
        (geom_divisor_le hgeom arc harc.1 harc.2.2.1 hβ harc.2.2.2.2 hi hl₀)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul bound)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end
end Goldbach.PowerSavingRankRange

end

section

namespace GoldbachFivePower.Window
open Finset GoldbachWindow
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem box_lower {h : ℕ} {t : ℝ} (ht : 6 * (h : ℝ) * |t| ≤ 1) :
    (h : ℝ) / 2 ≤ ‖poly h (fun _ => 1) t‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  unfold poly
  simp only [one_mul, Complex.re_sum, GoldbachFourthMoment.phase, Complex.exp_ofReal_mul_I_re]
  calc
    _ = ∑ _ ∈ range h, (1 / 2 : ℝ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjh : (j : ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
      have hfac := mul_le_mul_of_nonneg_right hjh (abs_nonneg t)
      have hangle : |2 * Real.pi * ((j : ℝ) * t)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
        calc
          _ ≤ (2 * Real.pi) * ((h : ℝ) * |t|) := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ ≤ _ := by
            have h' : (h : ℝ) * |t| ≤ 1 / 6 := by linarith only [ht]
            have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * Real.pi by positivity)
            linarith only [h'']
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * ((j : ℝ) * t))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle

set_option maxHeartbeats 4000000 in
theorem poly_sq (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖poly n a t‖ ^ 2 ≤ (n : ℝ) * ∑ j ∈ range n, ‖a j‖ ^ 2 := by
  have h : ‖poly n a t‖ ≤ ∑ j ∈ range n, ‖a j‖ := by
    unfold poly
    refine (norm_sum_le _ _).trans_eq ?_
    apply sum_congr rfl
    intro j _
    simp [GoldbachFourthMoment.phase, Complex.norm_exp]
  have hc := sum_mul_sq_le_sq_mul_sq (range n) (fun _ : ℕ => (1 : ℝ)) (fun j => ‖a j‖)
  simpa using (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by simpa using hc :
    (∑ j ∈ range n, ‖a j‖) ^ 2 ≤ (n : ℝ) * ∑ j ∈ range n, ‖a j‖ ^ 2)

set_option maxHeartbeats 4000000 in
theorem choose_length {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ n ∧ (h = 1 ∨ 6 * (h : ℝ) * |t| ≤ 1) ∧
      (n : ℝ) ≤ 16 * (h : ℝ) * (1 + (n : ℝ) * |t|) := by
  let T : ℝ := 1 + (n : ℝ) * |t|
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  let r : ℝ := n / (8 * T)
  let k := ⌊r⌋₊
  let h := max 1 k
  have hk : (k : ℝ) ≤ r := Nat.floor_le (by dsimp [r]; positivity)
  have hrn : r ≤ n := by
    apply div_le_self (Nat.cast_nonneg _) (by linarith)
  have hkn : k ≤ n := by exact_mod_cast hk.trans hrn
  have h1 : 1 ≤ h := le_max_left _ _
  have hhk : k ≤ h := le_max_right _ _
  have hh : h ≤ n := max_le (by omega) hkn
  have hf : r < (h : ℝ) + 1 :=
    (Nat.lt_floor_add_one r).trans_le (add_le_add (Nat.cast_le.mpr hhk) le_rfl)
  have h1r : (1 : ℝ) ≤ h := by exact_mod_cast h1
  refine ⟨h, h1, hh, ?_, ?_⟩
  · by_cases Hone : h = 1
    · exact Or.inl Hone
    · right
      have hkeq : h = k := max_eq_right (by omega)
      have hb : (h : ℝ) * (8 * T) ≤ n :=
        (le_div_iff₀ (by positivity)).mp (by simpa only [hkeq] using hk)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnt : 0 ≤ (h : ℝ) * |t| := by positivity
      dsimp only [T] at hb
      have hm : 8 * (h : ℝ) * |t| * (n : ℝ) ≤ n := by
        nlinarith only [hb, Nat.cast_nonneg (α := ℝ) h]
      exact (by nlinarith only [(le_of_mul_le_mul_right (by simpa using hm : 8 * (h : ℝ) * |t| * (n : ℝ) ≤ 1 * n) hnpos), hnt])
  · have hr : r ≤ 2 * (h : ℝ) := by linarith
    have hm := (div_le_iff₀ (by positivity : 0 < 8 * T)).mp hr
    change (n : ℝ) ≤ 16 * (h : ℝ) * T
    linarith only [hm]

set_option maxHeartbeats 4000000 in
theorem window_algebra {u n h t l C : ℝ} (hu : 0 ≤ u) (hn : 0 ≤ n) (hh : 0 < h)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hscale : n ≤ 16 * h * t)
    (hq : u ^ 2 * (h / 2) ^ 2 ≤ (3 * n) * (C * n * h * l ^ 4)) :
    u ≤ Real.sqrt (192 * C) * Real.sqrt n * Real.sqrt t * l ^ 2 := by
  have h1 : u ^ 2 * h ≤ 12 * C * n ^ 2 * l ^ 4 := by
    apply le_of_mul_le_mul_right _ hh
    nlinarith only [hq]
  have h2 : u ^ 2 ≤ 192 * C * n * t * l ^ 4 := by
    apply le_of_mul_le_mul_right _ hh
    calc
      u ^ 2 * h ≤ 12 * C * n ^ 2 * l ^ 4 := h1
      _ = (12 * C * n * l ^ 4) * n := by ring
      _ ≤ (12 * C * n * l ^ 4) * (16 * h * t) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  apply (sq_le_sq₀ hu (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 192 * C),
    Real.sq_sqrt hn, Real.sq_sqrt ht]
  convert h2 using 1 <;> ring

end GoldbachFivePower.Window

end

section

namespace GoldbachFivePower.Window
open SqrtBandGRH
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem ms_all :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ n → 1 ≤ h → h ≤ n →
      (∑ m ∈ Finset.range (n + 1 + h),
        ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
          (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
        C * (n : ℝ) * (h : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 4 := by
  obtain ⟨C1, hC1, hb1⟩ := GoldbachGRHCharacter.twistedMangoldtInterval SqrtBandGRH.grh
  obtain ⟨C2, hC2, hb2⟩ := ms_interior
  refine ⟨810 * C1 ^ 2 + 3 * C2, by positivity, ?_⟩
  intro n q h _ χ hn hh hhn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let z := 2 * q * n
  have hnz : n ≤ z := by
    have h : 1 ≤ 2 * q := by have := NeZero.pos q; omega
    exact le_mul_of_one_le_left (Nat.zero_le _) h
  have hqz : q ≤ z := by
    have h : 1 ≤ 2 * n := by omega
    simpa [z, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (le_mul_of_one_le_left (Nat.zero_le q) h)
  have hzR : (z : ℝ) = 2 * (q : ℝ) * n := by simp [z]
  have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * n) := by
    rw [← hzR]
    exact Real.log_natCast_nonneg _
  have hlog : Real.log (2 * (q : ℝ) * n) ≤ 3 * Real.log (2 * (q : ℝ) * n) := by linarith
  have hpt : ∀ m : ℕ, ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
      (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2 ≤ 81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 := by
    intro m
    have h1 : ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ≤
        C1 * Real.sqrt (n : ℝ) * (3 * Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 := by
      by_cases hab : m + 1 - h ≤ min m n
      · refine (hb1 q χ n (m + 1 - h) (min m n) hn hab (min_le_right _ _)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog 2)
          (mul_nonneg hC1.le (Real.sqrt_nonneg _))
      · have h0 : winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n)) = 0 := by
          rw [Finset.Icc_eq_empty hab]
          simp [winErr]
        rw [h0, norm_zero]
        positivity
    calc ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
          (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2
        ≤ (C1 * Real.sqrt (n : ℝ) * (3 * Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 81 * C1 ^ 2 * Real.sqrt (n : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 := by ring
      _ = 81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hdy : (∑ m ∈ Finset.Ioc (8 * h) n,
      ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
      3 * (C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) * n := by
    apply dyadic_sum_le (fun m : ℕ => ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2)
      (fun m => by positivity) (C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) (by positivity) (8 * h) n
      (by omega)
    intro Y hY hYn
    calc (∑ m ∈ Finset.Ioc Y (2 * Y), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2)
        ≤ C2 * (Y : ℝ) * (h : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 4 := by
          simpa only [hzR] using hb2 z q χ h Y (hn.trans hnz) hqz hh hY (hYn.trans hnz)
      _ = C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 * Y := by ring
  have hA : (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => 8 * h < m ∧ m ≤ n),
      ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
      3 * (C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) * n := by
    have hs : (Finset.range (n + 1 + h)).filter (fun m => 8 * h < m ∧ m ≤ n) =
        Finset.Ioc (8 * h) n := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
    rw [hs]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) hdy
    rw [ms_vonMangoldt_aux1 χ m h n (by have := (Finset.mem_Ioc.mp hm).1; omega)
      (Finset.mem_Ioc.mp hm).2]
  have hB : (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
      ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
      10 * h * (81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) := by
    have hcard : ((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card ≤
        10 * h := by
      have hsub : (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)) ⊆
          Finset.range (8 * h + 1) ∪ Finset.Ico (n + 1) (n + 1 + h) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hm ⊢
        omega
      calc ((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card
          ≤ (Finset.range (8 * h + 1) ∪ Finset.Ico (n + 1) (n + 1 + h)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range (8 * h + 1)).card + (Finset.Ico (n + 1) (n + 1 + h)).card :=
            Finset.card_union_le _ _
        _ ≤ 10 * h := by rw [Finset.card_range, Nat.card_Ico]; omega
    calc (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
          ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2)
        ≤ ∑ _m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
            81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 := Finset.sum_le_sum fun m _ => hpt m
      _ = (((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card : ℝ) *
            (81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 10 * h * (81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1 + h))
    (fun m => 8 * h < m ∧ m ≤ n)]
  calc _ ≤ 3 * (C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) * n +
        10 * h * (81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) := add_le_add hA hB
    _ = (810 * C1 ^ 2 + 3 * C2) * (n : ℝ) * (h : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 4 := by ring

end GoldbachFivePower.Window

end

section

namespace GoldbachFivePower.Window
open Finset Goldbach SqrtBandGRH GoldbachWindow
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) : ℂ :=
  vM k * χ (k : ZMod q) - (if χ = 1 then 1 else 0)

set_option maxHeartbeats 4000000 in
lemma coeff_zero_norm {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖coeff χ 0‖ ≤ 1 := by
  by_cases h : χ = 1 <;> simp [coeff, vM, h]

set_option maxHeartbeats 4000000 in
lemma sum_coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (I : Finset ℕ) :
    ∑ k ∈ I, coeff χ k = winErr vM χ I := by
  by_cases hc : χ = 1 <;> simp [coeff, winErr, hc, sum_sub_distrib]

set_option maxHeartbeats 4000000 in
lemma indexed_window (n h m : ℕ) :
    (range (n + 1)).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m) =
      Icc (m + 1 - h) (min m n) := by
  ext k
  simp only [mem_filter, mem_range, mem_Icc, le_min_iff]
  omega

set_option maxHeartbeats 4000000 in
lemma moving_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n h m : ℕ) :
    moving (n + 1) h (coeff χ) m = winErr vM χ (Icc (m + 1 - h) (min m n)) := by
  rw [moving_eq_sum, indexed_window, sum_coeff]

set_option maxHeartbeats 4000000 in
lemma erasing_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (I : Finset ℕ) :
    ‖winErr vM χ (I.erase 0)‖ ^ 2 ≤ 2 * ‖winErr vM χ I‖ ^ 2 + 2 := by
  rw [← sum_coeff, ← sum_coeff]
  have h : ‖∑ k ∈ I.erase 0, coeff χ k‖ ≤ ‖∑ k ∈ I, coeff χ k‖ + 1 := by
    by_cases hz : 0 ∈ I
    · have he := sum_erase_add I (coeff χ) hz
      rw [eq_sub_of_add_eq he]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (coeff_zero_norm χ))
    · rw [erase_eq_of_notMem hz]
      linarith
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h', sq_nonneg (‖∑ k ∈ I, coeff χ k‖ - 1)]

set_option maxHeartbeats 4000000 in
lemma phase_agrees (x : ℝ) : GoldbachFourthMoment.phase x = e x := by
  unfold GoldbachFourthMoment.phase e
  push_cast
  rfl

set_option maxHeartbeats 4000000 in
lemma poly_centered {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (β : ℝ) :
    expSum (fun k => vM k * χ (k : ZMod q)) n β -
        (if χ = 1 then expSum (fun _ => 1) n β else 0)
      = poly (n + 1) (coeff χ) β - coeff χ 0 := by
  have hr : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hz : (0 : ℕ) ∉ Icc 1 n := by simp
  rw [poly, hr, sum_insert hz]
  simp only [Nat.cast_zero, zero_mul, GoldbachFourthMoment.phase, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]
  change _ = coeff χ 0 + (∑ k ∈ Icc 1 n, coeff χ k * GoldbachFourthMoment.phase ((k : ℝ) * β)) - coeff χ 0
  rw [add_sub_cancel_left]
  simp only [phase_agrees, coeff, sub_mul, sum_sub_distrib, expSum]
  by_cases hp : χ = 1 <;> simp [hp]

end
end GoldbachFivePower.Window

end

end RoughShiftExceptionalLibrary
