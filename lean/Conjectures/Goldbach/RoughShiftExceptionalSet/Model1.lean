import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Character2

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

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

set_option maxHeartbeats 4000000 in
noncomputable def expSum (f : ℕ → ℂ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 N, f m * e (m * α)

set_option maxHeartbeats 4000000 in
noncomputable def vM (m : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)

set_option maxHeartbeats 4000000 in
noncomputable def muOverPhi (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)

set_option maxHeartbeats 4000000 in
noncomputable def modelWeight (Q0 d : ℕ) : ℝ :=
  (d : ℝ) * ∑ q ∈ (Icc 1 Q0).filter (fun q => d ∣ q),
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) /
      (Nat.totient q : ℝ)

set_option maxHeartbeats 4000000 in
noncomputable def modelR (Q0 m : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ m), modelWeight Q0 d

set_option maxHeartbeats 4000000 in
noncomputable def model (Q0 : ℕ) (m : ℕ) : ℂ := ((modelR Q0 m : ℝ) : ℂ)

set_option maxHeartbeats 4000000 in
noncomputable def addCount (f g : ℕ → ℂ) (N n : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N), f m * g (n - m)

set_option maxHeartbeats 4000000 in
noncomputable def selbergG (Q0 : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q0, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)

set_option maxHeartbeats 4000000 in
def TotientLowerBound : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (Nat.totient q : ℝ)

end Goldbach

end

section

namespace Goldbach.Exc

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have h : (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold e
  rw [h, Complex.norm_exp_ofReal_mul_I]

set_option maxHeartbeats 4000000 in
theorem e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  unfold e
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

set_option maxHeartbeats 4000000 in
theorem expSum_add_int (f : ℕ → ℂ) (N : ℕ) (α : ℝ) (k : ℤ) :
    expSum f N (α + k) = expSum f N α := by
  unfold expSum
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have h : (m : ℝ) * (α + k) = (m : ℝ) * α + ((m * k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, e_add_int]

set_option maxHeartbeats 4000000 in
theorem exists_approx (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ (q a : ℕ) (β : ℝ) (k : ℤ), 0 < q ∧ q ≤ Q ∧ a.Coprime q ∧
      |β| ≤ 1 / (((Q : ℝ) + 1) * q) ∧ α = (a : ℝ) / q + β + k := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hq : 0 < r.den := r.den_pos
  have hqz : ((r.den : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have ha0 : 0 ≤ r.num % (r.den : ℤ) := Int.emod_nonneg _ hqz
  have hsplit : r.num = r.num % (r.den : ℤ) + (r.den : ℤ) * (r.num / (r.den : ℤ)) :=
    (Int.emod_add_mul_ediv r.num r.den).symm
  have hcop : IsCoprime (r.num % (r.den : ℤ)) (r.den : ℤ) := by
    have h1 : IsCoprime r.num (r.den : ℤ) := Rat.isCoprime_num_den r
    have h2 := h1.add_mul_left_left (-(r.num / (r.den : ℤ)))
    have h3 : r.num + (r.den : ℤ) * -(r.num / (r.den : ℤ)) = r.num % (r.den : ℤ) := by
      rw [mul_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact hsplit
    rwa [h3] at h2
  have htn : ((Int.toNat (r.num % (r.den : ℤ)) : ℕ) : ℤ) = r.num % (r.den : ℤ) :=
    Int.toNat_of_nonneg ha0
  refine ⟨r.den, Int.toNat (r.num % (r.den : ℤ)), α - r, r.num / (r.den : ℤ), hq, hden, ?_,
    hr, ?_⟩
  · rw [← Nat.isCoprime_iff_coprime, htn]
    exact hcop
  · have hden0 : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hr' : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    have h4 : ((Int.toNat (r.num % (r.den : ℤ)) : ℕ) : ℝ) =
        ((r.num % (r.den : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast htn
    have h5 : (r.num : ℝ) =
        ((r.num % (r.den : ℤ) : ℤ) : ℝ) + (r.den : ℝ) * ((r.num / (r.den : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hsplit
    rw [h4, hr', h5, add_div, mul_div_cancel_left₀ _ hden0]
    ring

set_option maxHeartbeats 4000000 in
theorem norm_muOverPhi_le (q : ℕ) : ‖muOverPhi q‖ ≤ 1 / (Nat.totient q : ℝ) := by
  unfold muOverPhi
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have h : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
theorem norm_expSum_one_le (N : ℕ) (β : ℝ) : ‖expSum (fun _ => 1) N β‖ ≤ N := by
  unfold expSum
  calc ‖∑ m ∈ Icc 1 N, (1 : ℂ) * e (m * β)‖ ≤ ∑ m ∈ Icc 1 N, ‖(1 : ℂ) * e (m * β)‖ :=
        norm_sum_le _ _
    _ = ∑ m ∈ Icc 1 N, (1 : ℝ) :=
        Finset.sum_congr rfl (fun m _ => by rw [one_mul, norm_e])
    _ = N := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]

set_option maxHeartbeats 4000000 in
theorem norm_sub_le_two (S Sm M : ℂ) : ‖S - Sm‖ ≤ ‖S - M‖ + ‖Sm - M‖ := by
  have e : S - Sm = (S - M) - (Sm - M) := by ring
  rw [e]
  exact norm_sub_le _ _

end Goldbach.Exc

end

section

namespace Goldbach

open Finset

set_option maxHeartbeats 4000000 in
theorem succ_pow_le_factorial_mul_two_pow (k a : ℕ) :
    (a + 1) ^ k ≤ (k.factorial * 2 ^ k) * 2 ^ a := by
  calc
    (a + 1) ^ k ≤ (a + k).descFactorial k := by
      simpa only [show a + k + 1 - k = a + 1 by omega] using
        (a + k).pow_sub_le_descFactorial k
    _ = k.factorial * (a + k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ k.factorial * 2 ^ (a + k) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (k.factorial * 2 ^ k) * 2 ^ a := by rw [pow_add]; ac_rfl

set_option maxHeartbeats 4000000 in
theorem succ_pow_le_prime_pow {k p : ℕ} (hp : 2 ^ k ≤ p) (a : ℕ) :
    (a + 1) ^ k ≤ p ^ a := by
  calc
    (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
    _ = (2 ^ k) ^ a := by rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    _ ≤ p ^ a := Nat.pow_le_pow_left hp a

set_option maxHeartbeats 4000000 in
theorem card_divisors_pow_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≠ 0 →
    (m.divisors.card : ℝ) ^ k ≤ C * m := by
  let B : ℕ := k.factorial * 2 ^ k
  have hB : 0 < B := Nat.mul_pos k.factorial_pos (pow_pos (by decide) _)
  refine ⟨(B ^ (2 ^ k) : ℕ), Nat.cast_pos.mpr (pow_pos hB _), ?_⟩
  intro m hm
  have hsmall : (m.primeFactors.filter (· < 2 ^ k)).card ≤ 2 ^ k := by
    calc
      _ ≤ (range (2 ^ k)).card :=
        card_le_card fun _ hp ↦ mem_range.mpr (mem_filter.mp hp).2
      _ = 2 ^ k := card_range _
  have hbound : m.divisors.card ^ k ≤ B ^ (2 ^ k) * m := by
    rw [Nat.card_divisors hm, ← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, (if p < 2 ^ k then B else 1) * p ^ m.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        split_ifs with h
        · have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          exact (succ_pow_le_factorial_mul_two_pow k _).trans
            (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hp2 _))
        · simpa only [one_mul] using succ_pow_le_prime_pow (not_lt.mp h) (m.factorization p)
      _ = B ^ (m.primeFactors.filter (· < 2 ^ k)).card * m := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization hm]
      _ ≤ B ^ (2 ^ k) * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hB hsmall)
  exact_mod_cast hbound

set_option maxHeartbeats 4000000 in
theorem zeta_pow_apply_le_card_divisors_pow (j m : ℕ) (hj : 1 ≤ j) :
    (ArithmeticFunction.zeta ^ j) m ≤ m.divisors.card ^ (j - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  clear hj
  simp only [Nat.add_sub_cancel]
  induction r generalizing m with
  | zero => by_cases hm : m = 0 <;> simp [hm]
  | succ r ih =>
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
    calc
      _ ≤ ∑ _d ∈ m.divisors, m.divisors.card ^ r := by
        refine sum_le_sum fun d hd ↦ (ih d).trans ?_
        obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
        exact Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hm hdm)) r
      _ = _ := by simp [pow_succ']

end Goldbach

end

section

namespace Goldbach

open Finset

set_option maxHeartbeats 4000000 in
def orderedFactorizations (j m : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j ↦ m.divisors).filter fun t ↦ (∏ i, t i) = m ∧ m ≠ 0

set_option maxHeartbeats 4000000 in
theorem mem_orderedFactorizations {j m : ℕ} {t : Fin j → ℕ} :
    t ∈ orderedFactorizations j m ↔ (∏ i, t i) = m ∧ m ≠ 0 := by
  rw [orderedFactorizations, mem_filter]
  refine ⟨And.right, fun ht ↦ ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ht⟩⟩
  refine Nat.mem_divisors.mpr ⟨?_, ht.2⟩
  rw [← ht.1]
  exact dvd_prod_of_mem t (mem_univ i)

set_option maxHeartbeats 4000000 in
theorem mem_divisors_of_mem_orderedFactorizations {j m : ℕ} {t : Fin j → ℕ}
    (ht : t ∈ orderedFactorizations j m) (i : Fin j) : t i ∈ m.divisors :=
  Fintype.mem_piFinset.mp (mem_filter.mp ht).1 i

set_option maxHeartbeats 4000000 in
theorem prod_arithmeticFunction_apply {R : Type*} [CommSemiring R] {j : ℕ}
    (f : Fin j → ArithmeticFunction R) (m : ℕ) :
    (∏ i, f i) m = ∑ t ∈ orderedFactorizations j m, ∏ i, f i (t i) := by
  induction j generalizing m with
  | zero =>
    by_cases hm : m = 1
    · have hset : orderedFactorizations 0 m = {fun i : Fin 0 ↦ Fin.elim0 i} := by
        ext t
        simp [mem_orderedFactorizations, hm, Subsingleton.elim t (fun i : Fin 0 ↦ Fin.elim0 i)]
      rw [hset]
      simp [hm, Fin.prod_univ_zero, ArithmeticFunction.one_apply]
    · have hset : orderedFactorizations 0 m = ∅ := by
        ext t
        simp [mem_orderedFactorizations, Fin.prod_univ_zero, Ne.symm hm]
      simp [hm, hset, Fin.prod_univ_zero, ArithmeticFunction.one_apply]
  | succ j ih =>
    rw [Fin.prod_univ_succ, ArithmeticFunction.mul_apply]
    simp_rw [ih (fun i : Fin j ↦ f i.succ), mul_sum]
    rw [sum_sigma' m.divisorsAntidiagonal (fun p ↦ orderedFactorizations j p.2)
      (fun p t ↦ f 0 p.1 * ∏ i : Fin j, f i.succ (t i))]
    refine sum_nbij' (fun p : Σ _ : ℕ × ℕ, Fin j → ℕ ↦ Fin.cons p.1.1 p.2)
      (fun t ↦ ⟨(t 0, ∏ i : Fin j, t i.succ), Fin.tail t⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp, ht⟩ := mem_sigma.mp hp
      obtain ⟨hp, hm⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      obtain ⟨ht, _⟩ := mem_orderedFactorizations.mp ht
      exact mem_orderedFactorizations.mpr ⟨by rw [Fin.prod_cons, ht, hp], hm⟩
    · intro t ht
      obtain ⟨ht, hm⟩ := mem_orderedFactorizations.mp ht
      rw [Fin.prod_univ_succ] at ht
      refine mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨ht, hm⟩,
        mem_orderedFactorizations.mpr ⟨rfl, ?_⟩⟩
      exact right_ne_zero_of_mul (ht ▸ hm)
    · intro p hp
      have ht := (mem_orderedFactorizations.mp (mem_sigma.mp hp).2).1
      rcases p with ⟨⟨a, b⟩, t⟩
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons] at *
      rw [ht]
    · intro t _
      exact Fin.cons_self_tail t
    · intro p _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

set_option maxHeartbeats 4000000 in
theorem zeta_pow_apply_eq_card_orderedFactorizations (j m : ℕ) :
    (ArithmeticFunction.zeta ^ j) m = (orderedFactorizations j m).card := by
  calc
    _ = (∏ _i : Fin j, ArithmeticFunction.zeta) m := by simp
    _ = ∑ t ∈ orderedFactorizations j m, ∏ i, ArithmeticFunction.zeta (t i) :=
      prod_arithmeticFunction_apply _ _
    _ = _ := by
      rw [card_eq_sum_ones]
      apply sum_congr rfl
      intro t ht
      exact prod_eq_one fun i _ ↦ ArithmeticFunction.zeta_apply_ne
        (Nat.pos_of_mem_divisors (mem_divisors_of_mem_orderedFactorizations ht i)).ne'

end Goldbach

end

section

namespace Goldbach

open Finset
open scoped ArithmeticFunction

set_option maxHeartbeats 4000000 in
noncomputable def muLe (z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ z then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

set_option maxHeartbeats 4000000 in
@[simp]
theorem muLe_apply (z n : ℕ) :
    muLe z n = if n ≤ z then (ArithmeticFunction.moebius n : ℝ) else 0 := rfl

noncomputable abbrev ζR : ArithmeticFunction ℝ := ArithmeticFunction.zeta

noncomputable abbrev logR : ArithmeticFunction ℝ := ArithmeticFunction.log

set_option maxHeartbeats 4000000 in
theorem sub_muLe_mul_zeta_apply_eq_zero (z n : ℕ) (hn : n < z + 1) :
    (1 - muLe z * ζR) n = 0 := by
  change (1 : ArithmeticFunction ℝ) n - (muLe z * ζR) n = 0
  rw [sub_eq_zero]
  calc
    (1 : ArithmeticFunction ℝ) n =
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ζR) n := by
      rw [show (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ζR = 1 from
        ArithmeticFunction.coe_moebius_mul_coe_zeta]
    _ = (muLe z * ζR) n := by
      simp only [ζR, ArithmeticFunction.coe_mul_zeta_apply]
      apply sum_congr rfl
      intro d hd
      rw [muLe_apply, if_pos ((Nat.divisor_le hd).trans (Nat.lt_succ_iff.mp hn)),
        ArithmeticFunction.intCoe_apply]

set_option maxHeartbeats 4000000 in
theorem convolution_apply_eq_zero_of_lt {f g : ArithmeticFunction ℝ} {A B n : ℕ}
    (hf : ∀ d < A, f d = 0) (hg : ∀ d < B, g d = 0) (hn : n < A * B) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  by_cases ha : p.1 < A
  · rw [hf _ ha, zero_mul]
  · have hb : p.2 < B := by
      by_contra! hb
      exact (not_le_of_gt hn) ((Nat.mul_le_mul (not_lt.mp ha) hb).trans_eq
        (Nat.mem_divisorsAntidiagonal.mp hp).1)
    rw [hg _ hb, mul_zero]

set_option maxHeartbeats 4000000 in
theorem convolution_pow_apply_eq_zero_of_lt (f : ArithmeticFunction ℝ) {A : ℕ}
    (hf : ∀ n < A, f n = 0) (k n : ℕ) (hn : n < A ^ k) : (f ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply_ne]
    simpa only [pow_zero] using hn.ne
  | succ k ih =>
    rw [pow_succ]
    exact convolution_apply_eq_zero_of_lt ih hf (by simpa only [pow_succ] using hn)

set_option maxHeartbeats 4000000 in
theorem one_sub_one_sub_pow {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    1 - (1 - a) ^ k = ∑ j ∈ Icc 1 k, (-1 : R) ^ (j - 1) * (k.choose j : R) * a ^ j := by
  have hrange : range (k + 1) = insert 0 (Icc 1 k) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [sub_eq_add_neg (1 : R) a, add_comm (1 : R) (-a), add_pow, hrange,
    sum_insert (by simp : 0 ∉ Icc 1 k)]
  simp only [one_pow, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sub_add_cancel_left,
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  have hsign : (-1 : R) ^ j = -((-1 : R) ^ (j - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel (mem_Icc.mp hj).1]
    rw [pow_succ, mul_neg_one]
  rw [neg_pow, hsign, neg_mul, neg_mul, neg_neg, mul_right_comm]

set_option maxHeartbeats 4000000 in
theorem heathBrown_identity (k z m : ℕ) (_hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm : m < (z + 1) ^ k) :
    ArithmeticFunction.vonMangoldt m =
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * (Nat.choose k j : ℝ) *
        ((muLe z) ^ j * ζR ^ (j - 1) * logR) m := by
  let u : ArithmeticFunction ℝ := 1 - muLe z * ζR
  have hzero : (Λ * u ^ k) m = 0 := by
    rw [ArithmeticFunction.mul_apply]
    apply sum_eq_zero
    intro p hp
    have hpdiv := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).1
    have hlt := (Nat.le_of_dvd hm1 hpdiv).trans_lt hm
    rw [convolution_pow_apply_eq_zero_of_lt u (sub_muLe_mul_zeta_apply_eq_zero z) k _ hlt,
      mul_zero]
  have hexpand : Λ * (1 - u ^ k) =
      ∑ j ∈ Icc 1 k, ((-1 : ℝ) ^ (j - 1) * (k.choose j : ℝ)) •
        (muLe z ^ j * ζR ^ (j - 1) * logR) := by
    change Λ * (1 - (1 - muLe z * ζR) ^ k) = _
    rw [one_sub_one_sub_pow, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hzeta : ζR ^ j = ζR ^ (j - 1) * ζR := by
      rw [← pow_succ, Nat.sub_add_cancel (mem_Icc.mp hj).1]
    have hterm : Λ * (muLe z * ζR) ^ j = muLe z ^ j * ζR ^ (j - 1) * logR := by
      calc
        _ = (muLe z ^ j * ζR ^ (j - 1)) * (Λ * ζR) := by
          rw [mul_pow, hzeta]
          ac_rfl
        _ = _ := by rw [show Λ * ζR = logR from ArithmeticFunction.vonMangoldt_mul_zeta]
    rw [Algebra.smul_def (((-1 : ℝ) ^ (j - 1)) * (k.choose j : ℝ))
      (muLe z ^ j * ζR ^ (j - 1) * logR), ← hterm]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ac_rfl
  let eval : ArithmeticFunction ℝ →+ ℝ :=
    { toFun := fun f ↦ f m
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  calc
    Λ m = (Λ * (1 - u ^ k)) m := by
      rw [mul_sub, mul_one]
      change Λ m = Λ m - (Λ * u ^ k) m
      rw [hzero, sub_zero]
    _ = _ := by
      rw [hexpand]
      change eval (∑ j ∈ Icc 1 k, _) = _
      rw [map_sum]
      exact sum_congr rfl fun _ _ ↦ ArithmeticFunction.smul_map _ _ _

set_option maxHeartbeats 4000000 in
def heathBrownFactorizations (z j m : ℕ) : Finset ((Fin j → ℕ) × (Fin j → ℕ)) :=
  ((orderedFactorizations (j + j) m).filter fun t ↦ ∀ i : Fin j, t (Fin.castAdd j i) ≤ z).map
    (Fin.appendEquiv j j).symm.toEmbedding

set_option maxHeartbeats 4000000 in
theorem mem_heathBrownFactorizations {z j m : ℕ} {p : (Fin j → ℕ) × (Fin j → ℕ)} :
    p ∈ heathBrownFactorizations z j m ↔
      (∏ i, p.1 i) * (∏ i, p.2 i) = m ∧ m ≠ 0 ∧ ∀ i, p.1 i ≤ z := by
  simp only [heathBrownFactorizations, mem_map_equiv, Equiv.symm_symm, mem_filter,
    mem_orderedFactorizations, Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, and_assoc]

set_option maxHeartbeats 4000000 in
theorem heathBrown_summand (z j m : ℕ) :
    (muLe z ^ (j + 1) * ζR ^ j * logR) m =
      ∑ p ∈ heathBrownFactorizations z (j + 1) m,
        (∏ i, (ArithmeticFunction.moebius (p.1 i) : ℝ)) * Real.log (p.2 0) := by
  let f : Fin (j + 1) → ArithmeticFunction ℝ := fun _ ↦ muLe z
  let g : Fin (j + 1) → ArithmeticFunction ℝ := Fin.cons logR (fun _ : Fin j ↦ ζR)
  have hprod : (∏ i, Fin.append f g i) = muLe z ^ (j + 1) * ζR ^ j * logR := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Fin.prod_univ_succ g]
    simp [f, g, mul_assoc, mul_comm logR]
  rw [← hprod, prod_arithmeticFunction_apply]
  simp only [heathBrownFactorizations, sum_map, Equiv.toEmbedding_apply,
    Fin.appendEquiv, Equiv.coe_fn_symm_mk, sum_filter]
  apply sum_congr rfl
  intro t ht
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, f, g]
  by_cases hz : ∀ i : Fin (j + 1), t (Fin.castAdd (j + 1) i) ≤ z
  · rw [if_pos hz]
    congr 1
    · apply prod_congr rfl
      intro i _
      rw [muLe_apply, if_pos (hz i)]
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, logR, ArithmeticFunction.log_apply]
      have hones : (∏ i : Fin j, ζR (t (Fin.natAdd (j + 1) i.succ))) = 1 := by
        apply prod_eq_one
        intro i _
        have hi := Nat.pos_of_mem_divisors (mem_divisors_of_mem_orderedFactorizations ht
          (Fin.natAdd (j + 1) i.succ))
        rw [ζR, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hi.ne',
          Nat.cast_one]
      rw [hones, mul_one]
  · rw [if_neg hz]
    obtain ⟨i, hi⟩ := not_forall.mp hz
    have hi0 : muLe z (t (Fin.castAdd (j + 1) i)) = 0 := by rw [muLe_apply, if_neg hi]
    rw [prod_eq_zero (mem_univ i) hi0, zero_mul]

set_option maxHeartbeats 4000000 in
theorem heathBrown_identity_pointwise (k z m : ℕ) (hk : 1 ≤ k) (hm1 : 1 ≤ m)
    (hm : m < (z + 1) ^ k) :
    ArithmeticFunction.vonMangoldt m =
      ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * (Nat.choose k (i + 1) : ℝ) *
        (∑ p ∈ heathBrownFactorizations z (i + 1) m,
          (∏ a, (ArithmeticFunction.moebius (p.1 a) : ℝ)) * Real.log (p.2 0)) := by
  rw [heathBrown_identity k z m hk hm1 hm]
  refine sum_nbij' (fun j ↦ j - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  · intro i hi
    have hi' := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    exact Nat.sub_add_cancel (mem_Icc.mp hj).1
  · intro i _
    exact Nat.add_sub_cancel i 1
  · intro j hj
    rw [← heathBrown_summand, Nat.sub_add_cancel (mem_Icc.mp hj).1]

end Goldbach

end

section

namespace Goldbach

open Finset

namespace Fourier

set_option maxHeartbeats 4000000 in
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, map_ofNat]
  ring

set_option maxHeartbeats 4000000 in
lemma e_mul_nat (x : ℝ) (k : ℕ) : e (x * k) = e x ^ k := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h3 : (x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [← hn]
      ring
    have h4 : (x : ℂ) = (n : ℂ) := mul_right_cancel₀ Complex.two_pi_I_ne_zero h3
    exact_mod_cast h4
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

set_option maxHeartbeats 4000000 in
lemma sum_e_range (M : ℕ) (hM : 0 < M) (j : ℤ) :
    ∑ k ∈ range M, e ((j : ℝ) * k / M) = if (M : ℤ) ∣ j then (M : ℂ) else 0 := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hpow : ∀ k : ℕ, e ((j : ℝ) * k / M) = e ((j : ℝ) / M) ^ k := by
    intro k
    rw [← e_mul_nat]
    congr 1
    ring
  simp only [hpow]
  split_ifs with hdvd
  · obtain ⟨c, rfl⟩ := hdvd
    have h1 : e ((((M : ℤ) * c : ℤ) : ℝ) / M) = 1 := by
      rw [e_eq_one_iff]
      refine ⟨c, ?_⟩
      rw [div_eq_iff hM']
      push_cast
      ring
    simp only [h1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have hne : e ((j : ℝ) / M) ≠ 1 := by
      intro h
      rw [e_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : (j : ℝ) = (M : ℝ) * n := by
        rw [div_eq_iff hM'] at hn
        rw [hn]
        ring
      exact_mod_cast h2
    have hone : e ((j : ℝ) / M) ^ M = 1 := by
      rw [← e_mul_nat, e_eq_one_iff]
      refine ⟨j, ?_⟩
      rw [div_mul_cancel₀ _ hM']
    rw [geom_sum_eq hne, hone, sub_self, zero_div]

set_option maxHeartbeats 4000000 in
lemma kernel_sum {ι κ : Type*} (M : ℕ) (hM : 0 < M) (S : Finset ι) (T : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (x : ι → ℕ → ℂ) (y : κ → ℕ → ℂ) (w : ℕ → ℂ) (c : ι → κ → ℤ)
    (hxy : ∀ s t k, x s k * y t k * w k = e ((c s t : ℝ) * k / M)) :
    ∑ k ∈ range M, (∑ s ∈ S, a s * x s k) * (∑ t ∈ T, b t * y t k) * w k =
      ∑ s ∈ S, ∑ t ∈ T, a s * b t * (if (M : ℤ) ∣ c s t then (M : ℂ) else 0) := by
  calc ∑ k ∈ range M, (∑ s ∈ S, a s * x s k) * (∑ t ∈ T, b t * y t k) * w k
      = ∑ k ∈ range M, ∑ s ∈ S, ∑ t ∈ T, a s * b t * e ((c s t : ℝ) * k / M) := by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rw [← hxy s t k]
        ring
    _ = ∑ s ∈ S, ∑ t ∈ T, ∑ k ∈ range M, a s * b t * e ((c s t : ℝ) * k / M) := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        exact sum_comm
    _ = ∑ s ∈ S, ∑ t ∈ T, a s * b t * (if (M : ℤ) ∣ c s t then (M : ℂ) else 0) := by
        refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
        rw [← mul_sum, sum_e_range M hM]

set_option maxHeartbeats 4000000 in
lemma parseval_gen {ι : Type*} (M : ℕ) (hM : 0 < M) (S : Finset ι) (a : ι → ℂ) (φ : ι → ℤ)
    (hφ : ∀ s ∈ S, ∀ t ∈ S, (M : ℤ) ∣ φ s - φ t → s = t) :
    ∑ k ∈ range M, ‖∑ s ∈ S, a s * e ((φ s : ℝ) * k / M)‖ ^ 2 =
      (M : ℝ) * ∑ s ∈ S, ‖a s‖ ^ 2 := by
  have key := kernel_sum M hM S S a (fun t => (starRingEnd ℂ) (a t))
    (fun s k => e ((φ s : ℝ) * k / M)) (fun t k => (starRingEnd ℂ) (e ((φ t : ℝ) * k / M)))
    (fun _ => 1) (fun s t => φ s - φ t) (by
      intro s t k
      show e ((φ s : ℝ) * k / M) * (starRingEnd ℂ) (e ((φ t : ℝ) * k / M)) * 1 =
        e (((φ s - φ t : ℤ) : ℝ) * k / M)
      rw [mul_one, conj_e, ← e_add]
      congr 1
      push_cast
      ring)
  have hC : ∑ k ∈ range M, ((‖∑ s ∈ S, a s * e ((φ s : ℝ) * k / M)‖ : ℝ) : ℂ) ^ 2 =
      (M : ℂ) * ∑ s ∈ S, ((‖a s‖ : ℝ) : ℂ) ^ 2 := by
    calc ∑ k ∈ range M, ((‖∑ s ∈ S, a s * e ((φ s : ℝ) * k / M)‖ : ℝ) : ℂ) ^ 2
        = ∑ k ∈ range M, (∑ s ∈ S, a s * e ((φ s : ℝ) * k / M)) *
            (∑ t ∈ S, (starRingEnd ℂ) (a t) * (starRingEnd ℂ) (e ((φ t : ℝ) * k / M))) * 1 := by
          refine sum_congr rfl fun k _ => ?_
          rw [mul_one, ← Complex.mul_conj', map_sum]
          simp only [map_mul]
      _ = ∑ s ∈ S, ∑ t ∈ S, a s * (starRingEnd ℂ) (a t) *
            (if (M : ℤ) ∣ φ s - φ t then (M : ℂ) else 0) := key
      _ = (M : ℂ) * ∑ s ∈ S, ((‖a s‖ : ℝ) : ℂ) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun s hs => ?_
          rw [sum_eq_single s]
          · rw [sub_self, if_pos (dvd_zero _), Complex.mul_conj']
            ring
          · intro t ht hts
            rw [if_neg (fun h => hts (hφ s hs t ht h).symm), mul_zero]
          · intro h
            exact absurd hs h
  exact_mod_cast hC

set_option maxHeartbeats 4000000 in
lemma norm_add_sq_le_two (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

end Fourier

end Goldbach

end

section

namespace Goldbach

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def bilinSum (a b : ℕ → ℂ) (M N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Ico M (2 * M), ∑ n ∈ Ico N (2 * N), a m * b n * e ((m : ℝ) * (n : ℝ) * α)

set_option maxHeartbeats 4000000 in
noncomputable def dirBlock (M : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Ico M (2 * M), e ((m : ℝ) * θ)

set_option maxHeartbeats 4000000 in
lemma card_block (M : ℕ) : (Ico M (2 * M)).card = M := by
  rw [Nat.card_Ico]
  omega

set_option maxHeartbeats 4000000 in
lemma e_eq_exp_I_mul (θ : ℝ) :
    e θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
  unfold e
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma norm_e_eq_one (θ : ℝ) : ‖e θ‖ = 1 := by
  rw [e_eq_exp_I_mul, Complex.norm_exp_I_mul_ofReal]

set_option maxHeartbeats 4000000 in
theorem dirBlock_norm_le (M : ℕ) (θ : ℝ) : ‖dirBlock M θ‖ ≤ M := by
  calc
    ‖dirBlock M θ‖ ≤ ∑ m ∈ Ico M (2 * M), ‖e ((m : ℝ) * θ)‖ := norm_sum_le _ _
    _ = (M : ℝ) := by
      simp only [norm_e_eq_one, sum_const, nsmul_eq_mul, mul_one, card_block]

set_option maxHeartbeats 4000000 in
lemma four_mul_abs_sub_round_le_norm_e_sub_one (θ : ℝ) :
    4 * |θ - round θ| ≤ ‖e θ - 1‖ := by
  let δ : ℝ := θ - round θ
  have hshift : e θ = e δ := by
    have hround : e (round θ : ℝ) = 1 :=
      (Fourier.e_eq_one_iff _).mpr ⟨round θ, rfl⟩
    calc
      e θ = e (δ + (round θ : ℝ)) := by rw [show δ + (round θ : ℝ) = θ by simp [δ]]
      _ = e δ := by rw [Fourier.e_add, hround, mul_one]
  have habs : |Real.pi * δ| = Real.pi * |δ| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin (x := Real.pi * δ) (by
    rw [habs, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_sub_round θ) Real.pi_pos.le)
  rw [habs, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hsin
  rw [hshift, e_eq_exp_I_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * δ / 2 = Real.pi * δ by ring, Real.norm_eq_abs, abs_mul, abs_two]
  change 4 * |δ| ≤ 2 * |Real.sin (Real.pi * δ)|
  linarith only [hsin]

set_option maxHeartbeats 4000000 in
theorem dirBlock_norm_le_inv (M : ℕ) (θ : ℝ) (h : θ - round θ ≠ 0) :
    ‖dirBlock M θ‖ ≤ 1 / (2 * |θ - round θ|) := by
  have he (m : ℕ) : e ((m : ℝ) * θ) = e θ ^ m := by
    rw [mul_comm, Fourier.e_mul_nat]
  have hgeom : dirBlock M θ * (e θ - 1) = e θ ^ (2 * M) - e θ ^ M := by
    simp only [dirBlock, he]
    exact geom_sum_Ico_mul (e θ) (by omega)
  have hnum : ‖dirBlock M θ‖ * ‖e θ - 1‖ ≤ 2 := by
    calc
      ‖dirBlock M θ‖ * ‖e θ - 1‖ = ‖e θ ^ (2 * M) - e θ ^ M‖ := by rw [← norm_mul, hgeom]
      _ ≤ ‖e θ ^ (2 * M)‖ + ‖e θ ^ M‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, norm_e_eq_one]
  rw [le_div_iff₀ (mul_pos (by norm_num) (abs_pos.mpr h))]
  have hden := mul_le_mul_of_nonneg_left (four_mul_abs_sub_round_le_norm_e_sub_one θ)
    (norm_nonneg (dirBlock M θ))
  nlinarith only [hnum, hden]

end Goldbach

end

section

namespace Goldbach

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def fejerW (L : ℕ) (j : ℤ) : ℝ :=
  max 0 (1 - |(j : ℝ)| / L)

set_option maxHeartbeats 4000000 in
noncomputable def fejerKernel (L : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Icc (-(L : ℤ)) L, fejerW L j * (e ((j : ℝ) * θ)).re

set_option maxHeartbeats 4000000 in
noncomputable def gridFourier (A : Finset ℤ) (P k : ℕ) : ℂ :=
  ∑ x ∈ A, e ((x : ℝ) * k / P)

set_option maxHeartbeats 4000000 in
lemma e_zero : e 0 = 1 :=
  (Fourier.e_eq_one_iff _).2 ⟨0, by simp⟩

set_option maxHeartbeats 4000000 in
noncomputable def fejerSeries (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(L : ℤ)) L, (fejerW L j : ℂ) * e ((j : ℝ) * θ)

set_option maxHeartbeats 4000000 in
lemma fejerSeries_re (L : ℕ) (θ : ℝ) : (fejerSeries L θ).re = fejerKernel L θ := by
  simp [fejerSeries, fejerKernel, Complex.re_sum, Complex.mul_re]

set_option maxHeartbeats 4000000 in
lemma fejer_difference_card (L : ℕ) (j : ℤ) (hj : j ∈ Icc (-(L : ℤ)) L) :
    (((range L ×ˢ range L).filter (fun p => (p.1 : ℤ) - p.2 = j)).card : ℝ) =
      (L : ℝ) - |(j : ℝ)| := by
  rw [mem_Icc] at hj
  let pairs := (range L ×ˢ range L).filter (fun p => (p.1 : ℤ) - p.2 = j)
  let seconds := Ico (max 0 (-j)) (min (L : ℤ) ((L : ℤ) - j))
  have hcard : pairs.card = seconds.card := by
    refine card_nbij' (fun p => (p.2 : ℤ)) (fun q => ((q + j).toNat, q.toNat)) ?_ ?_ ?_ ?_
    · intro p hp
      change p ∈ pairs at hp
      change (p.2 : ℤ) ∈ seconds
      simp only [pairs, mem_filter, mem_product, mem_range] at hp
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff]
      omega
    · intro q hq
      change q ∈ seconds at hq
      change ((q + j).toNat, q.toNat) ∈ pairs
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff] at hq
      simp only [pairs, mem_filter, mem_product, mem_range]
      omega
    · intro p hp
      change p ∈ pairs at hp
      simp only [pairs, mem_filter, mem_product, mem_range] at hp
      exact Prod.ext (by dsimp; omega) (by simp)
    · intro q hq
      change q ∈ seconds at hq
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff] at hq
      change (q.toNat : ℤ) = q
      omega
  have hends : max 0 (-j) ≤ min (L : ℤ) ((L : ℤ) - j) := by
    simp only [le_min_iff, max_le_iff]
    omega
  have hcardInt : (pairs.card : ℤ) = (L : ℤ) - |j| := by
    rw [hcard]
    change ((Ico (max 0 (-j)) (min (L : ℤ) ((L : ℤ) - j))).card : ℤ) = (L : ℤ) - |j|
    rw [Int.card_Ico_of_le _ _ hends]
    by_cases h : 0 ≤ j
    · rw [abs_of_nonneg h, max_eq_left (by omega), min_eq_right (by omega)]
      omega
    · rw [abs_of_neg (by omega : j < 0), max_eq_right (by omega), min_eq_left (by omega)]
  change (pairs.card : ℝ) = (L : ℝ) - |(j : ℝ)|
  exact_mod_cast hcardInt

set_option maxHeartbeats 4000000 in
lemma fejerSeries_mul (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    (L : ℂ) * fejerSeries L θ =
      ((‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ : ℝ) : ℂ) ^ 2 := by
  let difference (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    (L : ℂ) * fejerSeries L θ =
        ∑ j ∈ Icc (-(L : ℤ)) L, ∑ _ ∈ (range L ×ˢ range L).filter (fun p => difference p = j),
          e ((j : ℝ) * θ) := by
      rw [fejerSeries, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      congr 1
      have hcount := fejer_difference_card L j hj
      have hsub : 0 ≤ (L : ℝ) - |(j : ℝ)| := by rw [← hcount]; positivity
      have hratio : 1 - |(j : ℝ)| / L = ((L : ℝ) - |(j : ℝ)|) / L := by
        rw [sub_div, div_self hLr.ne']
      have hweight : (L : ℝ) * fejerW L j =
          (((range L ×ˢ range L).filter (fun p => difference p = j)).card : ℝ) := by
        rw [fejerW, hratio, max_eq_right (div_nonneg hsub hLr.le), hcount]
        field_simp
      exact_mod_cast hweight
    _ = ∑ p ∈ range L ×ˢ range L, e ((difference p : ℝ) * θ) := by
      refine sum_fiberwise_of_maps_to' (s := range L ×ˢ range L) (t := Icc (-(L : ℤ)) L)
        (g := difference) (fun p hp => ?_) (fun j => e ((j : ℝ) * θ))
      simp only [mem_product, mem_range] at hp
      rw [mem_Icc]
      dsimp [difference]
      omega
    _ = _ := by
      rw [← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [Fourier.conj_e, ← Fourier.e_add]
      congr 1
      push_cast [difference]
      ring

set_option maxHeartbeats 4000000 in
lemma fejerSeries_eq_norm_sq_div (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    fejerSeries L θ = ((‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ ^ 2 / (L : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    eq_div_iff (Nat.cast_ne_zero.mpr hL.ne'), mul_comm]
  exact fejerSeries_mul L hL θ

set_option maxHeartbeats 4000000 in
theorem fejerKernel_eq_norm_sq_div (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    fejerKernel L θ = ‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ ^ 2 / (L : ℝ) := by
  simpa only [fejerSeries_re, Complex.ofReal_re] using
    congrArg Complex.re (fejerSeries_eq_norm_sq_div L hL θ)

set_option maxHeartbeats 4000000 in
theorem fejerKernel_nonneg (L : ℕ) (θ : ℝ) : 0 ≤ fejerKernel L θ := by
  by_cases hL : 0 < L
  · rw [fejerKernel_eq_norm_sq_div L hL]
    positivity
  · have : L = 0 := by omega
    subst L
    simp [fejerKernel, fejerW, e_zero]

end Goldbach

end

section

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
def c₀ : ℝ := 1 / 100
set_option maxHeartbeats 4000000 in
def rangeGap (c : ℝ) : ℝ := 1 / 4 - 3 * c / 2

structure PSExponents where
  c : ℝ
  s : ℝ
  c_pos : 0 < c
  c_lt : c < 1 / 6
  s_pos : 0 < s
  margin : 20 * s ≤ rangeGap c

set_option maxHeartbeats 4000000 in
def fixedExponents : PSExponents where
  c := c₀
  s := 1 / 100
  c_pos := by norm_num [c₀]
  c_lt := by norm_num [c₀]
  s_pos := by norm_num
  margin := by norm_num [c₀, rangeGap]

set_option maxHeartbeats 4000000 in
def c (p : PSExponents := fixedExponents) : ℝ := p.c
set_option maxHeartbeats 4000000 in
def s (p : PSExponents := fixedExponents) : ℝ := p.s
set_option maxHeartbeats 4000000 in
def a (p : PSExponents := fixedExponents) : ℝ := 1 / 2 - c p
set_option maxHeartbeats 4000000 in
def ξ (p : PSExponents := fixedExponents) : ℝ := s p / 10000
set_option maxHeartbeats 4000000 in
def u (p : PSExponents := fixedExponents) : ℝ := a p - 2 * p.s
set_option maxHeartbeats 4000000 in
def r (p : PSExponents := fixedExponents) : ℝ := u p / 2
set_option maxHeartbeats 4000000 in
def b (p : PSExponents := fixedExponents) : ℝ := 1 / 4 + p.c / 2 + 3 * p.s
set_option maxHeartbeats 4000000 in
def w (p : PSExponents := fixedExponents) : ℝ := (1 + a p) / 2
set_option maxHeartbeats 4000000 in
def δ (p : PSExponents := fixedExponents) : ℝ := p.c / 2 + p.s
set_option maxHeartbeats 4000000 in
def dStar (p : PSExponents := fixedExponents) : ℝ := w p - p.s

set_option maxHeartbeats 4000000 in
def x (X : ℕ) : ℝ := X
set_option maxHeartbeats 4000000 in
def Y (X : ℕ) : ℕ := 2 * X
set_option maxHeartbeats 4000000 in
def L (X : ℕ) : ℝ := 1 + Real.log (2 * x X)
set_option maxHeartbeats 4000000 in
def m (A : Finset ℕ) : ℝ := A.card
set_option maxHeartbeats 4000000 in
def P (X : ℕ) : ℕ := 16 * X ^ 2 + 1
set_option maxHeartbeats 4000000 in
def D (X : ℕ) : ℤ := Y X
set_option maxHeartbeats 4000000 in
def Q₀ (X : ℕ) : ℕ := ⌊x X ^ (1 / 3 : ℝ)⌋₊

set_option maxHeartbeats 4000000 in
def Q (X : ℕ) : ℕ := ⌊Real.sqrt (x X)⌋₊
set_option maxHeartbeats 4000000 in
def B₀ (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ (a p - p.s)
set_option maxHeartbeats 4000000 in
def η (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ (-ξ p)
set_option maxHeartbeats 4000000 in
def H₀ (X : ℕ) (p : PSExponents := fixedExponents) : ℕ := ⌈4 * x X / B₀ X p⌉₊
set_option maxHeartbeats 4000000 in
def V (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ dStar p

set_option maxHeartbeats 4000000 in
def weightBound (R : ℕ) : ℝ := 3 * (1 + Real.log R) ^ 2
set_option maxHeartbeats 4000000 in
def weightTotal (R : ℕ) : ℝ := ∑ t ∈ Icc 1 R, |modelWeight R t|
set_option maxHeartbeats 4000000 in
def W (X : ℕ) : ℝ := weightBound (Q₀ X)
set_option maxHeartbeats 4000000 in
def W₁ (X : ℕ) : ℝ := weightTotal (Q₀ X)
set_option maxHeartbeats 4000000 in
def kdiv (p : PSExponents := fixedExponents) : ℕ := ⌈28 / ξ p⌉₊
set_option maxHeartbeats 4000000 in
def kHB : ℕ := 4
set_option maxHeartbeats 4000000 in
def z (X : ℕ) : ℕ := ⌊(2 * x X) ^ (1 / 4 : ℝ)⌋₊
set_option maxHeartbeats 4000000 in
def U_N (N : ℕ) : ℕ := 2 * N + 1
set_option maxHeartbeats 4000000 in
def J_N (N : ℕ) : Finset ℕ := Ico N (2 * N)
set_option maxHeartbeats 4000000 in
def Bcoef (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ ξ p
set_option maxHeartbeats 4000000 in
def modeWeight (N h : ℕ) : ℝ := 2 / (1 + (min h (U_N N - h) : ℝ))
set_option maxHeartbeats 4000000 in
def Dv (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ ξ p
set_option maxHeartbeats 4000000 in
def v (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := x X ^ (-20 * ξ p)
set_option maxHeartbeats 4000000 in
def Λ (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := 2 * Dv X p / v X p
set_option maxHeartbeats 4000000 in
def ω (X : ℕ) (p : PSExponents := fixedExponents) : ℝ := v X p / (4 * Dv X p)

set_option maxHeartbeats 4000000 in
def Aℤ (A : Finset ℕ) : Finset ℤ := A.map ⟨Int.ofNat, Int.ofNat_injective⟩

set_option maxHeartbeats 4000000 in
def grid (modulus : ℕ) : Finset ℕ := range modulus
set_option maxHeartbeats 4000000 in
def gridPoint (modulus k : ℕ) : ℝ := (k : ℝ) / modulus
set_option maxHeartbeats 4000000 in
def α_k (X k : ℕ) : ℝ := gridPoint (P X) k
set_option maxHeartbeats 4000000 in
def torusDist (t : ℝ) : ℝ := |t - (round t : ℤ)|

set_option maxHeartbeats 4000000 in
def gridMean (modulus : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) : ℝ :=
  (∑ k ∈ E, ‖Z (gridPoint modulus k)‖ ^ 2) / (modulus : ℝ)

set_option maxHeartbeats 4000000 in
def g (X : ℕ) : ℕ → ℂ := model (Q₀ X)
set_option maxHeartbeats 4000000 in
def f (X n : ℕ) : ℂ := vM n - g X n
set_option maxHeartbeats 4000000 in
def S (X : ℕ) : ℝ → ℂ := expSum vM (Y X)
set_option maxHeartbeats 4000000 in
def Sg (X : ℕ) : ℝ → ℂ := expSum (g X) (Y X)
set_option maxHeartbeats 4000000 in
def F (X : ℕ) : ℝ → ℂ := expSum (f X) (Y X)

structure ArcData where
  q : ℕ
  num : ℕ
  β : ℝ
  shift : ℤ

set_option maxHeartbeats 4000000 in
def Arc (order : ℕ) (α : ℝ) (d : ArcData) : Prop :=
  1 ≤ d.q ∧ d.q ≤ order ∧ d.num.Coprime d.q ∧
    |d.β| ≤ 1 / (((order : ℝ) + 1) * d.q) ∧ α = (d.num : ℝ) / d.q + d.β + d.shift

set_option maxHeartbeats 4000000 in
def B (X : ℕ) (d : ArcData) : ℝ := (d.q : ℝ) * (1 + x X * |d.β|)

set_option maxHeartbeats 4000000 in
def classSum (seq : ℕ → ℂ) (lo hi t res : ℕ) : ℂ :=
  ∑ n ∈ (Ioc lo hi).filter (fun n => n ≡ res [MOD t]), seq n

set_option maxHeartbeats 4000000 in
def dens (t res : ℕ) : ℂ := if res.Coprime t then 1 / (t.totient : ℂ) else 0

set_option maxHeartbeats 4000000 in
def intervalGeom (lo : ℤ) (length : ℕ) (y : ℝ) : ℂ :=
  ∑ n ∈ Ico lo (lo + (length : ℤ)), e ((n : ℝ) * y)

set_option maxHeartbeats 4000000 in
def geomMajorant (length : ℕ) (y : ℝ) : ℝ :=
  if torusDist y = 0 then length else min (length : ℝ) (1 / (2 * torusDist y))

set_option maxHeartbeats 4000000 in
def dyadicLevels (hi : ℕ) : ℕ := if hi = 0 then 0 else Nat.log 2 hi + 1

structure Box (X : ℕ) where
  level : Fin kHB
  exponent : Fin ((level.val + 1) + (level.val + 1)) → Fin (dyadicLevels (Y X))
  deriving Fintype

abbrev Box.j {X : ℕ} (box : Box X) : ℕ := box.level.val + 1
set_option maxHeartbeats 4000000 in
def Box.D {X : ℕ} (box : Box X) (i : Fin (box.j + box.j)) : ℕ := 2 ^ (box.exponent i).val
set_option maxHeartbeats 4000000 in
def Box.U {X : ℕ} (box : Box X) : ℕ := ∏ i, box.D i
set_option maxHeartbeats 4000000 in
def boxes (X : ℕ) : Finset (Box X) := univ.filter fun box => box.U ≤ Y X

set_option maxHeartbeats 4000000 in
def Box.tuples {X : ℕ} (box : Box X) (n : ℕ) :
    Finset ((Fin box.j → ℕ) × (Fin box.j → ℕ)) :=
  (heathBrownFactorizations (z X) box.j n).filter fun t =>
    ∀ i, Fin.append t.1 t.2 i ∈ J_N (box.D i)

set_option maxHeartbeats 4000000 in
def Box.weight {X : ℕ} (box : Box X) (t : (Fin box.j → ℕ) × (Fin box.j → ℕ)) : ℝ :=
  (∏ i, (ArithmeticFunction.moebius (t.1 i) : ℝ)) * Real.log (t.2 0)

set_option maxHeartbeats 4000000 in
def Box.val {X : ℕ} (box : Box X) (α : ℝ) : ℂ :=
  (-1 : ℂ) ^ box.level.val * (kHB.choose box.j : ℂ) *
    ∑ n ∈ Icc 1 (Y X), ((∑ t ∈ box.tuples n, box.weight t : ℝ) : ℂ) * e ((n : ℝ) * α)

structure Piece where
  M : ℕ
  N : ℕ
  a : ℕ → ℕ → ℂ
  b : ℕ → ℕ → ℂ

set_option maxHeartbeats 4000000 in
def Piece.val (T : Piece) (α : ℝ) : ℂ :=
  ∑ h ∈ range (U_N T.N), (modeWeight T.N h : ℂ) * bilinSum (T.a h) (T.b h) T.M T.N α

set_option maxHeartbeats 4000000 in
def residual (X : ℕ) {l : ℕ} (T : Fin l → Piece) (α : ℝ) : ℂ :=
  F X α - ∑ i, (T i).val α

set_option maxHeartbeats 4000000 in
def ps_log_budget : Prop :=
  ∀ (C h : ℝ) (n : ℕ), 0 < h →
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → |C| * L X ^ n ≤ x X ^ h

set_option maxHeartbeats 4000000 in
def ps_divisor_budget : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ n : ℕ, 1 ≤ n → n ≤ 4 * X →
      (n.divisors.card : ℝ) ≤ Dv X p ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ((orderedFactorizations j n).card : ℝ) ≤ x X ^ (ξ p / 2)

set_option maxHeartbeats 4000000 in
def ps_interval_geom : Prop :=
  ∀ (lo : ℤ) (length : ℕ) (y : ℝ), ‖intervalGeom lo length y‖ ≤ (length : ℝ) ∧
    (0 < torusDist y → ‖intervalGeom lo length y‖ ≤ 1 / (2 * torusDist y))

set_option maxHeartbeats 4000000 in
def ps_model_weights : Prop :=
  ∀ R : ℕ, 1 ≤ R →
    (∀ d : ℕ, |modelWeight R d| ≤ weightBound R) ∧ weightTotal R ≤ (R : ℝ) * weightBound R

set_option maxHeartbeats 4000000 in
def ps_prime_class : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X t res lo hi : ℕ,
    3 ≤ X → 1 ≤ t → t ≤ X → lo ≤ hi → hi ≤ Y X →
    ‖classSum vM lo hi t res - ((hi - lo : ℕ) : ℂ) * dens t res‖ ≤
      C * Real.sqrt (x X) * L X ^ 2

set_option maxHeartbeats 4000000 in
def ps_model_class : Prop :=
  ∀ R t res lo hi : ℕ, 1 ≤ t → t ≤ R → lo ≤ hi →
    ‖classSum (model R) lo hi t res - ((hi - lo : ℕ) : ℂ) * dens t res‖ ≤ weightTotal R

set_option maxHeartbeats 4000000 in
def ps_mixed_coefficient : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 3 ≤ X → 1 ≤ n → n ≤ Y X →
    ‖addCount (f X) (g X) (Y X) n‖ ≤ W₁ X * (C * Real.sqrt (x X) * L X ^ 2 + W₁ X)

set_option maxHeartbeats 4000000 in
def ps_arc_bounds : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d →
      1 ≤ B X d ∧ B X d ≤ 2 * Real.sqrt (x X) ∧
      ‖F X α‖ ≤ x X ^ ξ p * Real.sqrt (x X * B X d) ∧
      ‖F X α‖ ≤ x X ^ (3 / 4 + ξ p) ∧
      ‖Sg X α‖ ≤ x X ^ ξ p * max (Real.sqrt (x X)) (x X / B X d)

set_option maxHeartbeats 4000000 in
def ps_hb_boxes : Prop :=
  ∀ X : ℕ, 3 ≤ X →
    (∀ α : ℝ, S X α = ∑ box ∈ boxes X, box.val α) ∧
    (boxes X).card ≤ 4 * (1 + Nat.log 2 (Y X)) ^ 8

set_option maxHeartbeats 4000000 in
def ps_second_arc : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d → B₀ X p ≤ B X d →
      ∃ d' : ArcData, Arc (H₀ X p) α d' ∧
        3 * B₀ X p / 4 ≤ (d'.q : ℝ) ∧ (d'.q : ℝ) ≤ 5 * x X / B₀ X p ∧
        |d'.β| ≤ 1 / (d'.q : ℝ) ^ 2

set_option maxHeartbeats 4000000 in
def ps_multiplier_blocks : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (t length count num : ℕ) (i : ℤ) (γ : ℝ),
    2 ≤ t → 1 ≤ length → num.Coprime t → |γ| ≤ 1 / (t : ℝ) ^ 2 →
    let α := (num : ℝ) / t + i + γ
    (∑ k ∈ Icc 1 count, geomMajorant length ((k : ℝ) * α)) ≤
      C * ((t : ℝ) * (1 + Real.log t) + (count : ℝ) * (1 + Real.log t) +
        (count : ℝ) * length / t)

set_option maxHeartbeats 4000000 in
def ps_cutoff_modes : Prop :=
  ∀ bound N : ℕ, 1 ≤ N → ∃ coeff : ℕ → ℕ → ℂ,
    (∀ m' h : ℕ, 1 ≤ m' → h < U_N N → ‖coeff m' h‖ ≤ modeWeight N h) ∧
    (∀ m' n : ℕ, 1 ≤ m' → n ∈ J_N N →
      (if m' * n ≤ bound then (1 : ℂ) else 0) =
        ∑ h ∈ range (U_N N), coeff m' h * e ((h : ℝ) * n / U_N N)) ∧
    (∑ h ∈ range (U_N N), modeWeight N h) ≤ 6 * (1 + Real.log (U_N N))

set_option maxHeartbeats 4000000 in
def unitDensity (d n : ℕ) : ℂ := if n.Coprime d then (d : ℂ) / d.totient else 0
set_option maxHeartbeats 4000000 in
def stepError (X d : ℕ) (α : ℝ) : ℂ := S X α - expSum (unitDensity d) (Y X) α
set_option maxHeartbeats 4000000 in
def negativeBlock (length : ℕ) (y : ℝ) : ℂ := ∑ j ∈ range length, e (-(j : ℝ) * y)
set_option maxHeartbeats 4000000 in
def rankWindowLength (X d : ℕ) (t : ℝ) : ℕ := max 1 ⌊1 / (8 * max t ((d : ℝ) / x X))⌋₊

set_option maxHeartbeats 4000000 in
def ps_step_window : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X d length : ℕ,
    3 ≤ X → 1 ≤ d → 1 ≤ length → d * length ≤ X →
    gridMean (P X) (grid (P X)) (fun α => stepError X d α * negativeBlock length ((d : ℝ) * α)) ≤
      C * x X * length * L X ^ 4

end
end Goldbach

end

section

namespace Goldbach

open Finset

set_option maxHeartbeats 4000000 in
def ramanujanInt (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d)

set_option maxHeartbeats 4000000 in
noncomputable def singularTrunc (R n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R,
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (ramanujanInt q n : ℝ) /
      ((Nat.totient q : ℝ)) ^ 2

namespace GeneralTargets

noncomputable section

end
end GeneralTargets
end Goldbach

end

section

namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

namespace Linnik

set_option maxHeartbeats 4000000 in
def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1
set_option maxHeartbeats 4000000 in
def C₂ : ℝ := ∏' p : ℕ, twinFactor p
set_option maxHeartbeats 4000000 in
def shiftFactor (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)

set_option maxHeartbeats 4000000 in
def eligible (d : ℕ) : Prop := Odd d ∧ Squarefree d

set_option maxHeartbeats 4000000 in
def hWeight (d : ℕ) : ℝ :=
  if eligible d then ∏ p ∈ d.primeFactors, (1 / ((p : ℝ)-2)) else 0

set_option maxHeartbeats 4000000 in
def localMass (n : ℕ) : ℝ := ∑ d ∈ n.divisors, hWeight d

set_option maxHeartbeats 4000000 in
def series (n : ℕ) : ℝ := if 0 < n ∧ Even n then 2*C₂*localMass n else 0

end Linnik

open Linnik

set_option maxHeartbeats 4000000 in
def lk_twin : Prop :=
  Multipliable twinFactor ∧ 6601/10000 < C₂ ∧ C₂ < 6602/10000 ∧ Real.log 2 < 694/1000

set_option maxHeartbeats 4000000 in
def lk_arithmetic : Prop :=
  (∀ n : ℕ, 0 < n → Even n → localMass n = shiftFactor n) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → (∑ d ∈ Icc 1 t, hWeight d) ≤ C*(1+Real.log t)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y X → Even n →
    |singularTrunc (Q₀ X) n - series n| ≤ ε

end
end Goldbach

end

section

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
lemma odd_of_dvd_odd {a b : ℕ} (hab : a ∣ b) (hb : Odd b) : Odd a :=
  Nat.not_even_iff_odd.mp fun ha =>
    (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (ha.two_dvd.trans hab))

set_option maxHeartbeats 4000000 in
lemma prime_gt_two_of_odd {d p : ℕ} (hd : Odd d) (hp : p ∈ d.primeFactors) : 2 < p :=
  (Nat.prime_of_mem_primeFactors hp).odd_iff.mp
    (odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hp) hd)

set_option maxHeartbeats 4000000 in
lemma squarefree_prime_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
  · intro p hp
    exact (hs p hp).squarefree

set_option maxHeartbeats 4000000 in
lemma sum_squarefree_divisors (n : ℕ) (hn : n ≠ 0) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors.filter eligible, ∏ p ∈ d.primeFactors, f p) =
      ∏ p ∈ n.primeFactors.filter (2 < ·), (1 + f p) := by
  rw [prod_one_add]
  refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, hed⟩ := mem_filter.mp hd
    apply mem_powerset.mpr
    intro p hp
    exact mem_filter.mpr
      ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn hp, prime_gt_two_of_odd hed.1 hp⟩
  · intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.2,
      ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2.2, hab]
  · intro s hs
    have hsub := mem_powerset.mp hs
    have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_filter.mp (hsub hp)).1
    have hs' : s ⊆ n.primeFactors := fun p hp => (mem_filter.mp (hsub hp)).1
    have hdvd : (∏ p ∈ s, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hs').trans n.prod_primeFactors_dvd
    have hodd : Odd (∏ p ∈ s, p) := by
      apply Nat.coprime_two_left.mp
      rw [Nat.prime_two.coprime_iff_not_dvd]
      intro hv
      obtain ⟨p, hp, hpv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hv
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime p hp)).mp hpv
      exact (Nat.ne_of_lt (mem_filter.mp (hsub hp)).2) he
    exact ⟨∏ p ∈ s, p, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩,
      hodd, squarefree_prime_prod hprime⟩, Nat.primeFactors_prod hprime⟩
  · intro d _
    rfl

set_option maxHeartbeats 4000000 in
lemma localMass_eq_shiftFactor {n : ℕ} (hn : n ≠ 0) : localMass n = shiftFactor n := by
  unfold localMass hWeight shiftFactor
  rw [← sum_filter, sum_squarefree_divisors n hn]
  apply prod_congr rfl
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
  ring

set_option maxHeartbeats 4000000 in
lemma prod_one_add_le_exp (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ s, 0 ≤ f p) :
    (∏ p ∈ s, (1 + f p)) ≤ Real.exp (∑ p ∈ s, f p) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun p hp => by linarith [hf p hp])
    (fun p _ => by linarith [Real.add_one_le_exp (f p)])

end
end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
lemma sum_telescope_le {s : Finset ℕ} {a : ℕ} {f g : ℕ → ℝ}
    (hs : ∀ j ∈ s, a ≤ j)
    (hf : ∀ j ∈ s, f j ≤ g j - g (j + 1))
    (hg : ∀ j ≥ a, 0 ≤ g j)
    (hg' : ∀ j ≥ a, g (j + 1) ≤ g j) :
    (∑ j ∈ s, f j) ≤ g a := by
  let b := max a (s.sup id + 1)
  have hab : a ≤ b := le_max_left _ _
  have hs' : s ⊆ Ico a b := by
    intro j hj
    have hle : j ≤ s.sup id := le_sup (f := id) hj
    exact mem_Ico.mpr ⟨hs j hj, (Nat.lt_succ_of_le hle).trans_le (le_max_right _ _)⟩
  calc
    (∑ j ∈ s, f j) ≤ ∑ j ∈ s, (g j - g (j + 1)) := sum_le_sum hf
    _ ≤ ∑ j ∈ Ico a b, (g j - g (j + 1)) :=
      sum_le_sum_of_subset_of_nonneg hs' fun j hj _ => sub_nonneg.mpr (hg' j (mem_Ico.mp hj).1)
    _ = g a - g b := by
      rw [sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub (fun i => g (a + i)) (b - a)
      have h' : a + (b - a) = b := by omega
      simpa [Nat.add_assoc, h', neg_sub] using congrArg Neg.neg h
    _ ≤ g a := sub_le_self _ (hg b hab)

set_option maxHeartbeats 4000000 in
lemma sum_over_odd_le {s : Finset ℕ} {a : ℕ} {f g : ℕ → ℝ}
    (hs : ∀ p ∈ s, Odd p ∧ 2 * a + 1 ≤ p)
    (hf : ∀ j ≥ a, f (2 * j + 1) ≤ g j - g (j + 1))
    (hg : ∀ j ≥ a, 0 ≤ g j)
    (hg' : ∀ j ≥ a, g (j + 1) ≤ g j) :
    (∑ p ∈ s, f p) ≤ g a := by
  have hodd (p : ℕ) (hp : p ∈ s) : 2 * (p / 2) + 1 = p := by
    have := Nat.odd_iff.mp (hs p hp).1
    omega
  calc
    (∑ p ∈ s, f p) = ∑ j ∈ s.image (· / 2), f (2 * j + 1) := by
      rw [sum_image]
      · exact sum_congr rfl fun p hp => by rw [hodd p hp]
      · intro p hp q hq h
        change p / 2 = q / 2 at h
        have := hodd p hp
        have := hodd q hq
        omega
    _ ≤ g a := by
      have ha : ∀ j ∈ s.image (· / 2), a ≤ j := by
        intro j hj
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
        have := (hs p hp).2
        omega
      exact sum_telescope_le ha (fun j hj => hf j (ha j hj)) hg hg'

set_option maxHeartbeats 4000000 in
lemma sum_odd_reciprocal_gap {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p ∧ 2 < p) :
    (∑ p ∈ s, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 / 2 := by
  let g : ℕ → ℝ := fun j => 1 / (2 * (2 * (j : ℝ) - 1))
  have h := sum_over_odd_le (a := 1) (f := fun p => 1 / ((p : ℝ) * ((p : ℝ) - 2)))
    (g := g) (fun p hp => ⟨(hs p hp).1, by have := (hs p hp).2; omega⟩) ?_ ?_ ?_
  · convert h using 1 <;> norm_num [g]
  · intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    push_cast
    have hne' : 2 * ((j : ℝ) + 1) - 1 = 2 * (j : ℝ) + 1 := by ring
    rw [hne', show 2 * (j : ℝ) + 1 - 2 = 2 * (j : ℝ) - 1 by ring]
    have hpos : 0 < 2 * (j : ℝ) - 1 := by linarith
    have hne : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    apply le_of_eq
    field_simp [hpos.ne', hne] <;> ring
  · intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    exact div_nonneg zero_le_one (by linarith)
  · intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    push_cast
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma log_two_upper : Real.log 2 < 694 / 1000 :=
  Real.log_two_lt_d9.trans (by norm_num)

end
end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset

set_option maxHeartbeats 4000000 in
def productGrid : ℕ := 1000000000

set_option maxHeartbeats 4000000 in
def roundUp (a b : ℕ) : ℕ := (a + b - 1) / b

set_option maxHeartbeats 4000000 in
lemma le_roundUp_mul (a b : ℕ) (hb : 0 < b) : a ≤ roundUp a b * b := by
  have h := Nat.div_add_mod (a + b - 1) b
  have hm := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm b] at h
  unfold roundUp
  omega

set_option maxHeartbeats 4000000 in
def trialFactor (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if n < k * k then n else if n % k = 0 then k else trialFactor n (k + 2) fuel

set_option maxHeartbeats 4000000 in
lemma trialFactor_eq (n k fuel : ℕ) (h : n < (k + 2 * fuel) ^ 2) :
    trialFactor n k fuel = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, pow_two] at h
    rw [trialFactor, Nat.minFacAux, if_pos h]
  | succ fuel ih =>
    rw [trialFactor, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs
    · rfl
    · rfl
    · apply ih
      convert h using 2 <;> omega

set_option maxHeartbeats 4000000 in
def leastFactor (n : ℕ) : ℕ :=
  if n ≤ 131072 then
    if n % 2 = 0 then 2 else trialFactor n 3 181
  else Nat.minFac n

set_option maxHeartbeats 4000000 in
lemma leastFactor_eq (n : ℕ) : leastFactor n = Nat.minFac n := by
  by_cases h : n ≤ 131072
  · rw [leastFactor, if_pos h, Nat.minFac]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs
    · rfl
    · apply trialFactor_eq
      norm_num
      omega
  · exact if_neg h

set_option maxHeartbeats 4000000 in
def primeTest (n : ℕ) : Bool := decide (2 ≤ n ∧ leastFactor n = n)

set_option maxHeartbeats 4000000 in
lemma primeTest_eq (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp [primeTest, leastFactor_eq, Nat.prime_def_minFac]

set_option maxHeartbeats 4000000 in
def foldOdds {α : Type} (step : α → ℕ → α) : ℕ → ℕ → α → α
  | 0, i, a => step a (2 * i + 1)
  | n + 1, i, a =>
    foldOdds step n (i + 2 ^ n) (foldOdds step n i a)

set_option maxHeartbeats 4000000 in
def twinStep (upper : Bool) (u p : ℕ) : ℕ :=
  if 2 < p ∧ primeTest p = true then
    let b := (p - 1) ^ 2
    let a := u * (b - 1)
    if upper then roundUp a b else a / b
  else u

set_option maxHeartbeats 4000000 in
def twinGridValue (upper : Bool) : ℕ := foldOdds (twinStep upper) 12 0 productGrid

namespace OrderGrid

end OrderGrid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem twinGridValues : twinGridValue false = 660169406 ∧ twinGridValue true = 660170430 := by
  decide +kernel

end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset Filter
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 4000000 in
lemma prod_odds_eq (B : ℕ) (f : ℕ → ℝ) (hf : ∀ p, ¬Odd p → f p = 1) :
    (∏ i ∈ range B, f (2 * i + 1)) = ∏ p ∈ range (2 * B + 1), f p := by
  have hsub : (range B).image (fun i => 2 * i + 1) ⊆ range (2 * B + 1) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  rw [← prod_subset hsub]
  · rw [prod_image]
    intro i _ j _ h
    change 2 * i + 1 = 2 * j + 1 at h
    omega
  · intro p hp hnot
    apply hf
    intro ho
    obtain ⟨i, rfl⟩ := ho.exists_bit1
    exact hnot (mem_image.mpr ⟨i, mem_range.mpr (by have := mem_range.mp hp; omega), rfl⟩)

set_option maxHeartbeats 4000000 in
lemma foldOdds_correct {α : Type} (step : α → ℕ → α) (f : ℕ → ℝ) (R : α → ℝ → Prop)
    (hstep : ∀ a p z, R a z → R (step a p) (z * f p))
    (d i : ℕ) (a : α) (z : ℝ) (h : R a z) :
    R (foldOdds step d i a) (z * ∏ j ∈ Ico i (i + 2 ^ d), f (2 * j + 1)) := by
  induction d generalizing i a z with
  | zero => simpa [foldOdds] using hstep a (2 * i + 1) z h
  | succ d ih =>
    rw [foldOdds, pow_succ]
    have he : i + 2 ^ d * 2 = i + 2 ^ d + 2 ^ d := by omega
    rw [he, ← prod_Ico_consecutive _ (Nat.le_add_right i _) (Nat.le_add_right (i + 2 ^ d) _),
      ← mul_assoc]
    exact ih _ _ _ (ih _ _ _ h)

set_option maxHeartbeats 4000000 in
lemma twinFactor_nonneg (p : ℕ) : 0 ≤ twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    apply sub_nonneg.mpr
    apply div_le_one (pow_pos (by linarith) _) |>.mpr
    nlinarith
  · norm_num

set_option maxHeartbeats 4000000 in
lemma twinFactor_le_one (p : ℕ) : twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs
  · exact sub_le_self _ (by positivity)
  · rfl

set_option maxHeartbeats 4000000 in
lemma twinStep_bounds (u p : ℕ) :
    (twinStep false u p : ℝ) ≤ (u : ℝ) * twinFactor p ∧
      (u : ℝ) * twinFactor p ≤ (twinStep true u p : ℝ) := by
  by_cases hp : p.Prime ∧ 2 < p
  · have htest : 2 < p ∧ primeTest p = true := ⟨hp.2, (primeTest_eq p).mpr hp.1⟩
    simp only [twinStep, twinFactor, if_pos htest, if_pos hp,
      Bool.false_eq_true, if_false, if_true]
    set b := (p - 1) ^ 2 with hbdef
    have hb : 0 < b := by rw [hbdef]; exact pow_pos (by omega) _
    have hp' : 1 ≤ p := by omega
    have hbcast : (b : ℝ) = ((p : ℝ) - 1) ^ 2 := by
      rw [hbdef, Nat.cast_pow, Nat.cast_sub hp']; norm_num
    have hreal : ((u * (b - 1) : ℕ) : ℝ) / (b : ℝ) =
        (u : ℝ) * (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      push_cast [Nat.cast_sub (Nat.succ_le_of_lt hb), ← hbcast]
      field_simp [Nat.cast_ne_zero.mpr hb.ne']
    rw [← hreal]
    exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast Nat.div_mul_le_self _ _),
      (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast le_roundUp_mul _ _ hb)⟩
  · have htest : ¬(2 < p ∧ primeTest p = true) :=
      fun h => hp ⟨(primeTest_eq p).mp h.2, h.1⟩
    simp [twinStep, twinFactor, htest, hp]

set_option maxHeartbeats 4000000 in
lemma twin_prefix :
    (660169406 : ℝ) / productGrid ≤ ∏ p ∈ range 8193, twinFactor p ∧
    (∏ p ∈ range 8193, twinFactor p) ≤ (660170430 : ℝ) / productGrid := by
  have hodd : ∀ p, ¬Odd p → twinFactor p = 1 := by
    intro p h
    exact if_neg fun hp => h (hp.1.odd_iff.mpr hp.2)
  have he := prod_odds_eq 4096 twinFactor hodd
  have hstepLo (a p : ℕ) (z : ℝ) (h : (a : ℝ) ≤ z) :
      (twinStep false a p : ℝ) ≤ z * twinFactor p :=
    (twinStep_bounds a p).1.trans (mul_le_mul_of_nonneg_right h (twinFactor_nonneg p))
  have hstepHi (a p : ℕ) (z : ℝ) (h : z ≤ (a : ℝ)) :
      z * twinFactor p ≤ (twinStep true a p : ℝ) :=
    (mul_le_mul_of_nonneg_right h (twinFactor_nonneg p)).trans (twinStep_bounds a p).2
  have hlo := foldOdds_correct (twinStep false) twinFactor (fun (a : ℕ) z => (a : ℝ) ≤ z)
    hstepLo 12 0 productGrid productGrid le_rfl
  have hhi := foldOdds_correct (twinStep true) twinFactor (fun (a : ℕ) z => z ≤ (a : ℝ))
    hstepHi 12 0 productGrid productGrid le_rfl
  change (twinGridValue false : ℝ) ≤ (productGrid : ℝ) *
    (∏ j ∈ Ico 0 4096, twinFactor (2 * j + 1)) at hlo
  change (productGrid : ℝ) * (∏ j ∈ Ico 0 4096, twinFactor (2 * j + 1)) ≤
    (twinGridValue true : ℝ) at hhi
  rw [Nat.Ico_zero_eq_range, he, twinGridValues.1] at hlo
  rw [Nat.Ico_zero_eq_range, he, twinGridValues.2] at hhi
  exact ⟨(div_le_iff₀ (by norm_num [productGrid])).mpr (by simpa [mul_comm] using hlo),
    (le_div_iff₀ (by norm_num [productGrid])).mpr (by simpa [mul_comm] using hhi)⟩

set_option maxHeartbeats 4000000 in
def twinLoss (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0

set_option maxHeartbeats 4000000 in
lemma twinFactor_eq (p : ℕ) : twinFactor p = 1 - twinLoss p := by
  unfold twinFactor twinLoss
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
lemma twinLoss_nonneg (p : ℕ) : 0 ≤ twinLoss p := by
  unfold twinLoss
  split_ifs <;> positivity

set_option maxHeartbeats 4000000 in
lemma twinLoss_summable : Summable twinLoss := by
  have h : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_nonneg_of_le twinLoss_nonneg (fun p => ?_) (h.mul_left 4)
  unfold twinLoss
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    have h₁ : 0 < ((p : ℝ) - 1) ^ 2 := pow_pos (by linarith) _
    have h₂ : 0 < (p : ℝ) ^ 2 := pow_pos (by linarith) _
    rw [show 4 * (1 / (p : ℝ)^2) = 4 / (p : ℝ)^2 by ring, div_le_div_iff₀ h₁ h₂]
    nlinarith
  · positivity

set_option maxHeartbeats 4000000 in
lemma twin_tail_sum {s : Finset ℕ} (hs : ∀ p ∈ s, 8193 ≤ p) :
    (∑ p ∈ s, twinLoss p) ≤ 1 / 16380 := by
  unfold twinLoss
  rw [← sum_filter]
  let g : ℕ → ℝ := fun j => 1 / (4 * ((j : ℝ) - 1))
  have h := sum_over_odd_le (a := 4096) (g := g)
    (s := s.filter (fun p => p.Prime ∧ 2 < p))
    (f := fun p => 1 / ((p : ℝ) - 1)^2)
    (fun p hp => ⟨(mem_filter.mp hp).2.1.odd_iff.mpr (mem_filter.mp hp).2.2,
      hs p (mem_filter.mp hp).1⟩) ?_ ?_ ?_
  · convert h using 1 <;> norm_num [g]
  · intro j hj
    have hj' : (4096 : ℝ) ≤ j := by exact_mod_cast hj
    have h0 : 0 < (j : ℝ) := by linarith
    have h1 : 0 < (j : ℝ) - 1 := by linarith
    have h2 : 0 < 2 * (j : ℝ) := by positivity
    dsimp [g]
    push_cast
    rw [show (j : ℝ) + 1 - 1 = j by ring, show 2 * (j : ℝ) + 1 - 1 = 2 * j by ring]
    field_simp [h0.ne', h1.ne', h2.ne']
    nlinarith
  · intro j hj
    have hj' : (4096 : ℝ) ≤ j := by exact_mod_cast hj
    exact div_nonneg zero_le_one (by linarith)
  · intro j hj
    have hj' : (4096 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    push_cast
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma twin_tail_lower {s : Finset ℕ} (hs : ∀ p ∈ s, 8193 ≤ p) :
    (1 : ℝ) - 1 / 16380 ≤ ∏ p ∈ s, twinFactor p := by
  simp_rw [twinFactor_eq]
  rw [prod_one_sub_ordered]
  apply sub_le_sub_left
  calc
    _ ≤ ∑ p ∈ s, twinLoss p := by
      apply sum_le_sum fun p hp => ?_
      apply mul_le_of_le_one_right (twinLoss_nonneg p)
      simp_rw [← twinFactor_eq]
      exact prod_le_one₀ (fun j _ => twinFactor_nonneg j) (fun j _ => twinFactor_le_one j)
    _ ≤ _ := twin_tail_sum hs

set_option maxHeartbeats 4000000 in
theorem twin_bounds : lk_twin := by
  have hmul : Multipliable twinFactor := by
    rw [show twinFactor = fun p => 1 + -twinLoss p from
      funext fun p => by rw [twinFactor_eq, sub_eq_add_neg]]
    exact
      Real.multipliable_one_add_of_summable twinLoss_summable.neg
  have hlim : Tendsto (fun n => ∏ p ∈ range n, twinFactor p) atTop (𝓝 C₂) :=
    hmul.tendsto_prod_tprod_nat
  have hsplit (n : ℕ) (hn : 8193 ≤ n) :
      (∏ p ∈ range n, twinFactor p) =
        (∏ p ∈ range 8193, twinFactor p) * ∏ p ∈ Ico 8193 n, twinFactor p :=
    (prod_range_mul_prod_Ico _ hn).symm
  have hlo : (660169406 : ℝ) / productGrid * (1 - 1 / 16380) ≤ C₂ := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 8193] with n hn
    rw [hsplit n hn]
    apply mul_le_mul twin_prefix.1 (twin_tail_lower (fun p hp => (mem_Ico.mp hp).1))
    · norm_num
    · exact prod_nonneg fun p _ => twinFactor_nonneg p
  have hhi : C₂ ≤ (660170430 : ℝ) / productGrid := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 8193] with n hn
    rw [hsplit n hn]
    refine (mul_le_of_le_one_right (prod_nonneg fun p _ => twinFactor_nonneg p) ?_).trans twin_prefix.2
    exact prod_le_one₀ (fun p _ => twinFactor_nonneg p) (fun p _ => twinFactor_le_one p)
  exact ⟨hmul, (by norm_num [productGrid] : (6601 : ℝ) / 10000 < _).trans_le hlo,
    hhi.trans_lt (by norm_num [productGrid]), log_two_upper⟩

end
end Goldbach.Linnik

end

section

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
def correctionWeight (d : ℕ) : ℝ :=
  if eligible d then ∏ p ∈ d.primeFactors, (2 / ((p : ℝ) - 2)) else 0

set_option maxHeartbeats 4000000 in
lemma correction_nonneg (d : ℕ) : 0 ≤ correctionWeight d := by
  unfold correctionWeight
  split_ifs with h
  · apply prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast prime_gt_two_of_odd h.1 hp
    positivity
  · exact le_rfl

set_option maxHeartbeats 4000000 in
lemma hWeight_le_divisorSum (d : ℕ) :
    hWeight d ≤ (∑ a ∈ d.divisors, correctionWeight a) / (d : ℝ) := by
  by_cases he : eligible d
  · apply le_of_eq
    have hc : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree he.2]
    unfold hWeight correctionWeight
    rw [if_pos he, ← sum_filter, sum_squarefree_divisors _ he.2.ne_zero]
    have hf : d.primeFactors.filter (2 < ·) = d.primeFactors :=
      filter_true_of_mem fun p hp => prime_gt_two_of_odd he.1 hp
    rw [hf, ← hc, ← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast prime_gt_two_of_odd he.1 hp
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
    <;> ring
  · rw [hWeight, if_neg he]
    exact div_nonneg (sum_nonneg fun a _ => correction_nonneg a) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma sum_correction_le (t : ℕ) :
    (∑ d ∈ Icc 1 t, correctionWeight d / (d : ℝ)) ≤ Real.exp 1 := by
  let D := (Icc 1 t).filter eligible
  let S := (Icc 3 t).filter Nat.Prime
  let f : ℕ → ℝ := fun p => 2 / ((p : ℝ) * ((p : ℝ) - 2))
  have hmem (d : ℕ) (hd : d ∈ D) : d.primeFactors ∈ S.powerset := by
    obtain ⟨hdI, he⟩ := mem_filter.mp hd
    apply mem_powerset.mpr
    intro p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime_gt_two_of_odd he.1 hp,
      (Nat.le_of_dvd (mem_Icc.mp hdI).1 (Nat.dvd_of_mem_primeFactors hp)).trans
        (mem_Icc.mp hdI).2⟩, Nat.prime_of_mem_primeFactors hp⟩
  have h_inj : Set.InjOn Nat.primeFactors D := by
    intro d hd e he hh
    change d ∈ D at hd
    change e ∈ D at he
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.2,
      ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp he).2.2, hh]
  have hp (p : ℕ) (hp : p ∈ S) : 2 < p := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hf (p : ℕ) (h : p ∈ S) : 0 ≤ f p := by
    have hp' : (2 : ℝ) < p := by exact_mod_cast hp p h
    dsimp [f]
    positivity
  calc
    _ = ∑ d ∈ D, ∏ p ∈ d.primeFactors, f p := by
      simp only [correctionWeight, ite_div, zero_div, ← sum_filter]
      apply sum_congr rfl
      intro d hd
      have hc : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.2]
      rw [← hc, ← prod_div_distrib]
      apply prod_congr rfl
      intro p hp'
      have hpos : (2 : ℝ) < p := by
        exact_mod_cast prime_gt_two_of_odd (mem_filter.mp hd).2.1 hp'
      dsimp [f]
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
    _ = ∑ a ∈ D.image Nat.primeFactors, ∏ p ∈ a, f p :=
      (sum_image (f := fun a => ∏ p ∈ a, f p) h_inj).symm
    _ ≤ ∑ a ∈ S.powerset, ∏ p ∈ a, f p := by
      apply sum_le_sum_of_subset_of_nonneg
      · rintro a ha
        obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
        exact hmem d hd
      · exact fun a ha _ => prod_nonneg fun p hp' => hf p (mem_powerset.mp ha hp')
    _ = ∏ p ∈ S, (1 + f p) := (prod_one_add S).symm
    _ ≤ _ := by
      refine (prod_one_add_le_exp S f hf).trans (Real.exp_le_exp.mpr ?_)
      have hh := sum_odd_reciprocal_gap (s := S) fun p h =>
        ⟨((mem_filter.mp h).2).odd_iff.mpr (hp p h), hp p h⟩
      have he (p : ℕ) : f p = 2 * (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
        dsimp [f]
        ring
      simp only [he, ← mul_sum]
      linarith

set_option maxHeartbeats 4000000 in
theorem hWeight_prefix_le (t : ℕ) :
    (∑ d ∈ Icc 1 t, hWeight d) ≤ Real.exp 1 * (1 + Real.log t) := by
  let I := Icc 1 t
  let A := I.sigma (fun d => d.divisorsAntidiagonal)
  let f : ℕ × ℕ → ℝ := fun x => correctionWeight x.1 / (x.1 : ℝ) * (x.2 : ℝ)⁻¹
  have hf (x : ℕ × ℕ) : 0 ≤ f x :=
    mul_nonneg (div_nonneg (correction_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  have hpair (d : ℕ) :
      (∑ x ∈ d.divisorsAntidiagonal, f x) = (∑ a ∈ d.divisors, correctionWeight a) / (d : ℝ) := by
    rw [Finset.sum_div, ← Nat.sum_divisorsAntidiagonal (fun a _ => correctionWeight a / (d : ℝ))]
    refine sum_congr rfl fun x hx => ?_
    have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have heR : (x.1 : ℝ) * (x.2 : ℝ) = (d : ℝ) := by exact_mod_cast he
    dsimp [f]
    rw [← heR, div_mul_eq_div_div, div_eq_mul_inv (correctionWeight x.1 / (x.1 : ℝ))]
  have h_inj : Set.InjOn (fun a : Σ _d : ℕ, ℕ × ℕ => a.2) A := by
    rintro ⟨d, x⟩ hd ⟨e, y⟩ he h
    change x = y at h
    subst y
    have hd' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hd).2).1
    have he' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp he).2).1
    have de : d = e := hd'.symm.trans he'
    subst e
    rfl
  have ha : A.image (fun a => a.2) ⊆ I ×ˢ I := by
    intro x hx
    obtain ⟨⟨d, x⟩, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hdt, hx⟩ := mem_sigma.mp hd
    have hx0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hx0.1,
      (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).trans (mem_Icc.mp hdt).2⟩,
      mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hx0.2,
        (Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).trans (mem_Icc.mp hdt).2⟩⟩
  calc
    _ ≤ ∑ d ∈ I, (∑ a ∈ d.divisors, correctionWeight a) / (d : ℝ) :=
      sum_le_sum fun d _ => hWeight_le_divisorSum d
    _ = ∑ y ∈ A, f y.2 := by
      rw [Finset.sum_sigma]
      exact sum_congr rfl fun d _ => (hpair d).symm
    _ = ∑ x ∈ A.image (fun a => a.2), f x := (sum_image h_inj).symm
    _ ≤ ∑ x ∈ I ×ˢ I, f x := sum_le_sum_of_subset_of_nonneg ha fun x _ _ => hf x
    _ = (∑ a ∈ I, correctionWeight a / (a : ℝ)) * (∑ b ∈ I, (b : ℝ)⁻¹) := by
      rw [Finset.sum_product, sum_mul]
      simp only [f, mul_sum]
    _ ≤ _ := by
      apply mul_le_mul (sum_correction_le t) _ (sum_nonneg fun b _ => by positivity)
        (Real.exp_nonneg _)
      simpa [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log t

end
end Goldbach.Linnik

end

end RoughShiftExceptionalLibrary
