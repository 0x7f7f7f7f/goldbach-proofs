import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BasisNine
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloPrimes

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from @quietsmile, AgfHighdegZzetaNineMitsuiTernaryTheorem,
CycloPrimes and Nine. We use the verified generic prime-ideal lemmas
from AntCycloOddPrimePidMitsuiTernary for the underlying ideals. -/

open NumberField Ideal IsCyclotomicExtension.Rat Polynomial CMGold
open scoped Classical Real
namespace NineCM.Field
noncomputable section

abbrev K := CycloNine.K
abbrev O := CycloNine.O

def cycloInertia (p q : ℕ) : ℕ :=
  if q = p then 1 else orderOf (q : ZMod (p ^ 2))

section
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
  [hK : IsCyclotomicExtension {p ^ 2} ℚ K] {q : ℕ} {P : Ideal (𝓞 K)}

lemma cycloInertia_eq (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    cycloInertia p q = P.inertiaDeg ℤ := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hP₁, hP₂⟩ := (mem_idealOver hq).mp hP
  by_cases hqp : q = p
  · subst q
    rw [cycloInertia, ite_eq_left rfl, inertiaDeg_eq_of_prime_pow p 1 K P]
  · have hd : ¬q ∣ p ^ 2 := fun hd => (mt (Nat.prime_dvd_prime_iff_eq hq hp.out).mp hqp) (hq.dvd_of_dvd_pow hd)
    rw [cycloInertia, ite_eq_right hqp, inertiaDeg_eq_of_not_dvd q K P hd]

lemma cycloInertia_pos_of_mem (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    0 < cycloInertia p q := by
  have := ((mem_idealOver hq).mp hP).1
  rw [cycloInertia_eq p hq hP]
  exact Ideal.inertiaDeg_pos P ℤ

lemma absNorm_of_mem_idealOver (hq : Nat.Prime q) (hP : P ∈ idealOver K q) :
    absNorm P = q ^ cycloInertia p q := by
  obtain ⟨hP₁, hP₂⟩ := (mem_idealOver hq).mp hP
  rw [cycloInertia_eq p hq hP]
  exact (Ideal.pow_inertiaDeg q P).symm

lemma cyclo_absNorm_prime (hP : Prime P) :
    absNorm P = p ∨ ∃ k : ℕ, 0 < k ∧ absNorm P = p ^ 2 * k + 1 := by
  obtain ⟨q, hq, hm⟩ := exists_mem_idealOver hP
  have hpos : 1 < absNorm P := by
    rw [absNorm_of_mem_idealOver p hq hm]
    exact one_lt_pow₀ hq.one_lt (cycloInertia_pos_of_mem p hq hm).ne'
  by_cases he : q = p
  · subst q
    left
    rw [absNorm_of_mem_idealOver p hq hm, cycloInertia, ite_eq_left rfl, pow_one]
  · have hcast : (absNorm P : ZMod (p ^ 2)) = 1 := by
      rw [absNorm_of_mem_idealOver p hq hm, cycloInertia, ite_eq_right he, Nat.cast_pow,
        pow_orderOf_eq_one]
    have : Fact (1 < p ^ 2) := ⟨le_trans hp.out.two_le (Nat.le_self_pow (by decide) _)⟩
    have hmod : absNorm P % (p ^ 2) = 1 := by
      rw [← ZMod.val_natCast, hcast, ZMod.val_one]
    have hd := Nat.div_add_mod (absNorm P) (p ^ 2)
    rw [hmod] at hd
    right
    refine ⟨absNorm P / (p ^ 2), ?_, hd.symm⟩
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hd
    omega

end

section
variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3 ^ 2} ℚ K]

include K in
lemma nine_pid : IsPrincipalIdealRing (𝓞 K) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hI
  have hf : Module.finrank ℚ K = 6 := by
    rw [IsCyclotomicExtension.Rat.finrank (3 ^ 2) K]
    decide
  have hc : InfinitePlace.nrComplexPlaces K = 3 := by
    rw [nrComplexPlaces_eq_totient_div_two (3 ^ 2) (K := K)]
    decide
  have hd : NumberField.discr K = -19683 := by
    rw [discr_prime_pow_succ 3 1 K]
    norm_num
  rw [hf, hc, hd] at hI
  have hsmall : (absNorm (I : Ideal (𝓞 K)) : ℝ) < 10 := by
    apply lt_of_le_of_lt hI
    have hpi : (4 : ℝ) / Real.pi ≤ 4 / 3 := by
      gcongr
      exact Real.pi_gt_three.le
    have hs : Real.sqrt |((-19683 : ℤ) : ℝ)| ≤ 141 := by
      apply Real.sqrt_le_iff.mpr
      norm_num
    calc
      _ ≤ ((4:ℝ) / 3)^3 * ((Nat.factorial 6 : ℝ) / (6:ℝ)^6 * 141) := by
        push_cast
        push_cast at hs
        gcongr
      _ < 10 := by norm_num [Nat.factorial]
  have hn : absNorm (I : Ideal (𝓞 K)) < 10 := by exact_mod_cast hsmall
  have hprime := Ideal.prime_of_isPrime (nonZeroDivisors.coe_ne_zero I) hi
  rcases cyclo_absNorm_prime 3 hprime with h3 | ⟨k,hk,hk'⟩
  · have hm := mem_idealOver_of_mem Nat.prime_three hprime (h3 ▸ absNorm_mem _)
    have hlie := ((mem_idealOver Nat.prime_three).mp hm).2
    rw [eq_span_zeta_sub_one_of_liesOver 3 1 K (IsCyclotomicExtension.zeta_spec (3^2) ℚ K) (I : Ideal (𝓞 K))]
    exact ⟨⟨_, rfl⟩⟩
  · omega

end

local instance : IsCyclotomicExtension {3 ^ 2} ℚ K :=
  CyclotomicField.isCyclotomicExtension _ _

instance principal_ring : IsPrincipalIdealRing O := nine_pid K

theorem rank : Module.finrank ℚ K = 6 := by
  rw [IsCyclotomicExtension.Rat.finrank (3 ^ 2) K]
  decide

theorem class_one : classNumber K = 1 := NumberField.classNumber_eq_one_iff.mpr principal_ring

theorem absNorm_ne_two (I : Ideal O) (hI : I.IsPrime) : I.absNorm ≠ 2 := by
  intro h
  have hi : I ≠ 0 := by rintro rfl; simp at h
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases cyclo_absNorm_prime 3 (Ideal.prime_of_isPrime hi hI) with h'|⟨k,hk,h'⟩ <;> omega

end
end NineCM.Field
