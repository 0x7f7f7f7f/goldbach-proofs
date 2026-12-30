import Conjectures.Bsd.PortErStripZeroFree.L010
import Conjectures.Bsd.PortErStripZeroFree.L023
import Conjectures.Bsd.PortErStripZeroFree.L029

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Hecke/LFunctions/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Complex ComplexConjugate

def unitaryComplexCharacter (t : ℝ) (n : ℤ) (z : ℂ) : ℂ := (‖z‖ : ℂ) ^ (t * I) * (z / ‖z‖) ^ n

section
variable {t t' : ℝ} {n n' : ℤ} {z w : ℂ}

theorem ofReal_cpow_eq {x : ℝ} (h : 0 < x) (s : ℂ) : (x : ℂ) ^ s = exp (Real.log x * s) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast h.ne'), ofReal_log h.le]

theorem unitaryComplexCharacter_eq (h : z ≠ 0) : unitaryComplexCharacter t n z = exp ((t * Real.log ‖z‖ : ℝ) * I) * (z / ‖z‖) ^ n := by
  rw [unitaryComplexCharacter, ofReal_cpow_eq (norm_pos_iff.2 h)]; push_cast; ring_nf

theorem norm_unitaryComplexCharacter (h : z ≠ 0) : ‖unitaryComplexCharacter t n z‖ = 1 := by
  rw [unitaryComplexCharacter_eq h, norm_mul, norm_exp_ofReal_mul_I]; simp [h]

@[simp] theorem unitaryComplexCharacter_one : unitaryComplexCharacter t n 1 = 1 := by simp [unitaryComplexCharacter]

@[simp] theorem unitaryChar_zero_zero : unitaryComplexCharacter 0 0 z = 1 := by simp [unitaryComplexCharacter]

theorem unitaryComplexCharacter_mul : unitaryComplexCharacter t n (z * w) = unitaryComplexCharacter t n z * unitaryComplexCharacter t n w := by
  simp only [unitaryComplexCharacter, norm_mul, ofReal_mul]
  rw [mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_div_mul_comm, mul_zpow]; ring

theorem unitaryComplexCharacter_add (h : z ≠ 0) : unitaryComplexCharacter (t + t') (n + n') z = unitaryComplexCharacter t n z * unitaryComplexCharacter t' n' z := by
  have : (‖z‖ : ℂ) ≠ 0 := by simpa using h
  simp only [unitaryComplexCharacter, ofReal_add, add_mul]
  rw [cpow_add _ _ this, zpow_add₀ (div_ne_zero h this)]; ring

theorem unitaryComplexCharacter_neg (h : z ≠ 0) : unitaryComplexCharacter (-t) (-n) z = conj (unitaryComplexCharacter t n z) := by
  rw [← inv_eq_conj (norm_unitaryComplexCharacter h)]
  exact eq_inv_of_mul_eq_one_left (by rw [← unitaryComplexCharacter_add h]; simp)

theorem unitaryChar_conj (h : z ≠ 0) : unitaryComplexCharacter t n (conj z) = unitaryComplexCharacter t (-n) z := by
  have : ‖z / ‖z‖‖ = 1 := by simp [h]
  rw [unitaryComplexCharacter, unitaryComplexCharacter, zpow_neg, ← inv_zpow, inv_eq_conj this]; simp

end

variable {K : Type} [Field K] [NumberField K]

def arch (t : InfinitePlace K → ℝ) (n : InfinitePlace K → ℤ) : K →* ℂ where
  toFun a := ∏ v, unitaryComplexCharacter (t v) (n v) (v.embedding a)
  map_one' := by simp
  map_mul' a b := by simp [unitaryComplexCharacter_mul, Finset.prod_mul_distrib]

section
variable {t t' : InfinitePlace K → ℝ} {n n' : InfinitePlace K → ℤ} {a : K}

theorem arch_apply : arch t n a = ∏ v, unitaryComplexCharacter (t v) (n v) (v.embedding a) := rfl

theorem arch_eq : arch t n a = ∏ v : InfinitePlace K, (v a : ℂ) ^ (t v * I) * (v.embedding a / v a) ^ n v := by
  simp only [arch_apply, unitaryComplexCharacter, InfinitePlace.norm_embedding_eq]

theorem norm_arch (h : a ≠ 0) : ‖arch t n a‖ = 1 := by
  rw [arch_apply, norm_prod]
  exact Finset.prod_eq_one fun v _ => norm_unitaryComplexCharacter (by simpa using h)

theorem arch_ne_zero (h : a ≠ 0) : arch t n a ≠ 0 := fun e => by simpa [e] using norm_arch (t := t) (n := n) h

@[simp] theorem arch_zero_zero : arch 0 0 a = 1 := by simp [arch_apply]

theorem arch_add (h : a ≠ 0) : arch (t + t') (n + n') a = arch t n a * arch t' n' a := by
  simp only [arch_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => unitaryComplexCharacter_add (by simpa using h)

theorem arch_neg (h : a ≠ 0) : arch (-t) (-n) a = conj (arch t n a) := by
  simp only [arch_apply, map_prod]
  exact Finset.prod_congr rfl fun v _ => unitaryComplexCharacter_neg (by simpa using h)

theorem arch_norm (τ : ℝ) (h : a ≠ 0) :
    arch (fun v => τ * v.mult) 0 a = ((|Algebra.norm ℚ a| : ℚ) : ℝ) ^ (τ * I : ℂ) := by
  have pos (v : InfinitePlace K) : 0 < v a := InfinitePlace.pos_iff.2 h
  rw [← InfinitePlace.prod_eq_abs_norm, ofReal_cpow_eq (Finset.prod_pos fun v _ => pow_pos (pos v) _),
    Real.log_prod fun v _ => (pow_pos (pos v) _).ne', arch_eq, ofReal_sum, Finset.sum_mul, exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [ofReal_cpow_eq (pos v), Real.log_pow]; simp; ring_nf

theorem absNorm_span (a : 𝓞 K) : ((Ideal.span {a}).absNorm : ℚ) = |Algebra.norm ℚ (a : K)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int]

end

variable (ψ φ : Hecke K) {𝔞 : Ideal (𝓞 K)}

theorem eq_arch {a : 𝓞 K} (h : a ≠ 0) (m : a - 1 ∈ ψ.𝔪) : ψ.χ (.span {a}) = arch ψ.t ψ.n (a : K) := by
  rw [ψ.principal a h m, arch_eq]

@[simp] theorem χ_bot : ψ.χ ⊥ = 0 := map_zero ψ.χ

@[simp] theorem χ_top : ψ.χ ⊤ = 1 := by rw [← Ideal.one_eq_top, map_one]

theorem ne_zero_iff : ψ.χ 𝔞 ≠ 0 ↔ 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 ψ.𝔪 :=
  ⟨fun h => ⟨fun e => h (by simp [e]), not_not.1 fun k => h (ψ.eq_zero _ k)⟩,
    fun h e => by simpa [e] using ψ.norm_eq 𝔞 h.1 h.2⟩

theorem norm_le (𝔞) : ‖ψ.χ 𝔞‖ ≤ 1 := by
  by_cases h : ψ.χ 𝔞 = 0
  · simp [h]
  · exact (ψ.norm_eq 𝔞 (ψ.ne_zero_iff.1 h).1 (ψ.ne_zero_iff.1 h).2).le

theorem absNorm_pos : 0 < ψ.𝔪.absNorm := Nat.pos_of_ne_zero fun h => ψ.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

omit [NumberField K] in
theorem coprime_top (𝔞 : Ideal (𝓞 K)) : IsCoprime 𝔞 ⊤ := Ideal.one_eq_top (R := 𝓞 K) ▸ isCoprime_one_right

omit [NumberField K] in
theorem coprime_mono {𝔪 𝔫 : Ideal (𝓞 K)} (h : IsCoprime 𝔞 𝔪) (le : 𝔪 ≤ 𝔫) : IsCoprime 𝔞 𝔫 := by
  rw [Ideal.isCoprime_iff_sup_eq] at h ⊢
  exact top_unique (h ▸ sup_le_sup_left le _)

omit [NumberField K] in
theorem coprime_inf {𝔪 𝔫 : Ideal (𝓞 K)} : IsCoprime 𝔞 (𝔪 ⊓ 𝔫) ↔ IsCoprime 𝔞 𝔪 ∧ IsCoprime 𝔞 𝔫 :=
  ⟨fun h => ⟨coprime_mono h inf_le_left, coprime_mono h inf_le_right⟩,
    fun h => coprime_mono (h.1.mul_right h.2) Ideal.mul_le_inf⟩

instance instMul : Mul (Hecke K) where
  mul ψ φ :=
    { χ := ⟨⟨fun 𝔞 => ψ.χ 𝔞 * φ.χ 𝔞, by simp⟩, by simp, fun a b => by simp only [map_mul]; ring⟩
      𝔪 := ψ.𝔪 ⊓ φ.𝔪
      ne_bot := Ideal.inf_ne_bot_of_ne_bot ψ.ne_bot φ.ne_bot
      norm_eq 𝔞 h c := by simp [ψ.norm_eq 𝔞 h (coprime_inf.1 c).1, φ.norm_eq 𝔞 h (coprime_inf.1 c).2]
      eq_zero 𝔞 h := mul_eq_zero.2 ((not_and_or.1 (mt coprime_inf.2 h)).imp (ψ.eq_zero 𝔞) (φ.eq_zero 𝔞))
      t := ψ.t + φ.t
      n := ψ.n + φ.n
      principal a h m := by
        rw [← arch_eq, arch_add (by simpa using h), ← ψ.eq_arch h m.1, ← φ.eq_arch h m.2]; rfl }

@[simp] theorem mul_χ : (ψ * φ).χ 𝔞 = ψ.χ 𝔞 * φ.χ 𝔞 := rfl
@[simp] theorem mul_𝔪 : (ψ * φ).𝔪 = ψ.𝔪 ⊓ φ.𝔪 := rfl
@[simp] theorem mul_t : (ψ * φ).t = ψ.t + φ.t := rfl
@[simp] theorem mul_n : (ψ * φ).n = ψ.n + φ.n := rfl

instance instInv : Inv (Hecke K) where
  inv ψ :=
    { χ := ⟨⟨fun 𝔞 => conj (ψ.χ 𝔞), by simp⟩, by simp, by simp⟩
      𝔪 := ψ.𝔪
      ne_bot := ψ.ne_bot
      norm_eq 𝔞 h c := by simp [ψ.norm_eq 𝔞 h c]
      eq_zero 𝔞 h := by simp [ψ.eq_zero 𝔞 h]
      t := -ψ.t
      n := -ψ.n
      principal a h m := by rw [← arch_eq, arch_neg (by simpa using h), ← ψ.eq_arch h m]; rfl }

@[simp] theorem inv_χ : ψ⁻¹.χ 𝔞 = conj (ψ.χ 𝔞) := rfl
@[simp] theorem inv_𝔪 : ψ⁻¹.𝔪 = ψ.𝔪 := rfl
@[simp] theorem inv_t : ψ⁻¹.t = -ψ.t := rfl
@[simp] theorem inv_n : ψ⁻¹.n = -ψ.n := rfl

open Classical in
def power (τ : ℝ) (𝔪 : Ideal (𝓞 K)) (h : 𝔪 ≠ ⊥) : Hecke K where
  χ.toFun 𝔞 := if 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔪 then (𝔞.absNorm : ℂ) ^ (τ * I) else 0
  χ.map_zero' := by simp
  χ.map_one' := by simp [(coprime_top 𝔪).symm]
  χ.map_mul' a b := by
    simp only [ne_eq, Ideal.mul_eq_bot, IsCoprime.mul_left_iff, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
    grind
  𝔪 := 𝔪
  ne_bot := h
  norm_eq 𝔞 h c := by
    simp [h, c, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h))]
  eq_zero 𝔞 h := by simp [h]
  t v := τ * v.mult
  n := 0
  principal a h m := by
    have c : IsCoprime (Ideal.span {a}) 𝔪 :=
      Ideal.isCoprime_iff_exists.2 ⟨a, Ideal.mem_span_singleton_self a, _, 𝔪.neg_mem m, by ring⟩
    rw [← arch_eq (t := fun v => τ * v.mult), arch_norm τ (by simpa using h), ← absNorm_span]
    simp [h, c, -Ideal.absNorm_span_singleton]

open Classical in
theorem power_χ (τ 𝔪 h) :
    (power τ 𝔪 h).χ 𝔞 = if 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔪 then (𝔞.absNorm : ℂ) ^ (τ * I) else 0 := rfl

@[simp] theorem power_𝔪 (τ) (𝔪 : Ideal (𝓞 K)) (h) : (power τ 𝔪 h).𝔪 = 𝔪 := rfl
@[simp] theorem power_t (τ) (𝔪 : Ideal (𝓞 K)) (h v) : (power τ 𝔪 h).t v = τ * v.mult := rfl
@[simp] theorem power_n (τ) (𝔪 : Ideal (𝓞 K)) (h) : (power τ 𝔪 h).n = 0 := rfl

theorem isPower_power (τ) (𝔪 : Ideal (𝓞 K)) (h) : (power τ 𝔪 h).IsPower (τ * I) := fun _ a b => by
  rw [power_χ]; exact ite_eq_left ⟨a, b⟩

instance instOne : One (Hecke K) := ⟨power 0 ⊤ top_ne_bot⟩

theorem one_χ (h : 𝔞 ≠ ⊥) : (1 : Hecke K).χ 𝔞 = 1 := (isPower_power 0 ⊤ top_ne_bot 𝔞 h (coprime_top _)).trans (by simp)
@[simp] theorem one_𝔪 : (1 : Hecke K).𝔪 = ⊤ := rfl
@[simp] theorem one_t : (1 : Hecke K).t = 0 := funext fun _ => zero_mul _
@[simp] theorem one_n : (1 : Hecke K).n = 0 := rfl

theorem isPower_one : (1 : Hecke K).IsPower 0 := fun _ h _ => by simp [one_χ h]

def Primitive : Prop := ∀ 𝔫, ψ.𝔪 ≤ 𝔫 →
  (∀ a : 𝓞 K, a ≠ 0 → IsCoprime (.span {a}) ψ.𝔪 → a - 1 ∈ 𝔫 → ψ.χ (.span {a}) = arch ψ.t ψ.n (a : K)) → 𝔫 ≤ ψ.𝔪

theorem primitive_of_top (h : ψ.𝔪 = ⊤) : ψ.Primitive := fun _ _ _ => h ▸ le_top

variable (K) in
def ofNorm (n : ℕ) : Finset (Ideal (𝓞 K)) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset

@[simp] theorem mem_ofNorm {n : ℕ} : 𝔞 ∈ ofNorm K n ↔ 𝔞.absNorm = n := by simp [ofNorm]

def coeff (n : ℕ) : ℂ := ∑ 𝔞 ∈ ofNorm K n, ψ.χ 𝔞

open Classical in
def order (v : InfinitePlace K) : ℕ := if v.IsReal then (ψ.n v).natAbs % 2 else (ψ.n v).natAbs

def shift (v : InfinitePlace K) : ℂ := (ψ.order v - ψ.t v * I) / v.mult

def shifts : Multiset ℂ := ∑ v : InfinitePlace K, (Multiset.range v.mult).map fun i : ℕ => ψ.shift v + i

def level : ℕ := (discr K).natAbs * ψ.𝔪.absNorm

def logCond (s : ℂ) : ℝ := Real.log ψ.level + ∑ v : InfinitePlace K, v.mult * Real.log (2 + ‖s + ψ.shift v‖)

def RiemannHypothesisForCharacter : Prop := ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 1 / 2 < s.re → ¬ψ.IsPower (s - 1) → L s ≠ 0

structure Weight (ρ : ℂ) (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 φ
  decay (A : ℝ) : ∃ C, ∀ y, ‖φ y‖ ≤ C * Real.exp (-A * |y|) ∧ ‖deriv φ y‖ ≤ C * Real.exp (-A * |y|)
  sum : ∀ σ > (1 / 2 : ℝ), ∃ C, ∀ y ≥ (0 : ℝ), ∃ S,
    HasSum (fun p : Nat.Primes => (Real.log p / p : ℝ) * ψ.coeff p * φ (Real.log p - y)) S ∧
      ‖S - exp ((ρ - 1) * y)‖ ≤ C * Real.exp ((σ - 1) * y)

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/LFunctions/PrimePowers.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField IsDedekindDomain Statement.Hecke Finset
open ArithmeticFunction (vonMangoldt)

theorem isOpen_re (a : ℝ) : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re

variable {K : Type} [Field K] [NumberField K] {n p : ℕ}

variable (K) in
abbrev Power := HeightOneSpectrum (𝓞 K) × ℕ+

def size (x : Power K) : ℕ := x.1.asIdeal.absNorm ^ (x.2 : ℕ)

theorem pow_injective : Function.Injective fun x : Power K => x.1.asIdeal ^ (x.2 : ℕ) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ (e : v.asIdeal ^ (i : ℕ) = w.asIdeal ^ (j : ℕ))
  obtain rfl : v = w := HeightOneSpectrum.ext (eq_of_prime_pow_eq v.prime w.prime i.2 e)
  rw [PNat.eq (pow_injective_of_not_isUnit v.prime.not_isUnit v.ne_bot e)]

variable (K) in
def powers (n : ℕ) : Finset (Power K) := (ofNorm K n).preimage _ pow_injective.injOn

@[simp] theorem mem_powers {x : Power K} : x ∈ powers K n ↔ size x = n := by simp [powers, size]

theorem isPrimePow_absNorm (v : HeightOneSpectrum (𝓞 K)) : IsPrimePow v.asIdeal.absNorm := by
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using FiniteField.isPrimePow_card (𝓞 K ⧸ v.asIdeal)

theorem minFac_mem (v : HeightOneSpectrum (𝓞 K)) : (v.asIdeal.absNorm.minFac : 𝓞 K) ∈ v.asIdeal := by
  have := v.asIdeal.absNorm_mem
  rw [← (isPrimePow_absNorm v).minFac_pow_factorization_eq, Nat.cast_pow] at this
  exact v.isPrime.mem_of_pow_mem _ this

theorem prod_absNorm_le (h : 0 < p) {T : Finset (HeightOneSpectrum (𝓞 K))} (m : ∀ v ∈ T, (p : 𝓞 K) ∈ v.asIdeal) :
    ∏ v ∈ T, v.asIdeal.absNorm ≤ p ^ Module.finrank ℚ K := by
  have : ∏ v ∈ T, v.asIdeal ∣ .span {(p : 𝓞 K)} := prod_dvd_of_coprime
    (fun v _ w _ n => Ideal.isCoprime_of_isMaximal (mt HeightOneSpectrum.ext n)) fun v k => Ideal.dvd_span_singleton.2 (m v k)
  have := map_dvd Ideal.absNorm this
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
  exact Nat.le_of_dvd (by positivity) this

theorem card_over_le (h : 1 < p) {T : Finset (HeightOneSpectrum (𝓞 K))} (m : ∀ v ∈ T, v.asIdeal.absNorm.minFac = p) :
    Finset.card T ≤ Module.finrank ℚ K :=
  (Nat.pow_le_pow_iff_right h).1 ((pow_card_le_prod _ _ _ fun v k => m v k ▸ Nat.minFac_le (isPrimePow_absNorm v).pos).trans
    (prod_absNorm_le (by omega) fun v k => m v k ▸ minFac_mem v))

theorem sum_log_le (n : ℕ) : ∑ x ∈ powers K n, Real.log x.1.asIdeal.absNorm ≤ vonMangoldt n * Module.finrank ℚ K := by
  classical
  obtain e | ⟨x, m⟩ := (powers K n).eq_empty_or_nonempty
  · rw [e]; exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have pp : IsPrimePow n := mem_powers.1 m ▸ (isPrimePow_absNorm x.1).pow x.2.ne_zero
  have pos (v : HeightOneSpectrum (𝓞 K)) : (0 : ℝ) < v.asIdeal.absNorm := mod_cast (isPrimePow_absNorm v).pos
  rw [← sum_image (f := fun v : HeightOneSpectrum (𝓞 K) => Real.log v.asIdeal.absNorm), ← Real.log_prod fun v _ => (pos v).ne',
    ArithmeticFunction.vonMangoldt_apply, ite_eq_left pp, mul_comm, ← Real.log_pow]
  · refine Real.log_le_log (prod_pos fun v _ => pos v) (mod_cast prod_absNorm_le n.minFac_pos (forall_mem_image.2 fun y k => ?_))
    rw [← mem_powers.1 k, size, Nat.pow_minFac y.2.ne_zero]; exact minFac_mem _
  rintro ⟨v, i⟩ a ⟨w, j⟩ b (rfl : v = w)
  rw [PNat.eq (m := i) (n := j) (Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm v) ((mem_powers.1 a).trans (mem_powers.1 b).symm))]

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField IsDedekindDomain HeckeCharacters₂ Finset Complex
open ArithmeticFunction (vonMangoldt)

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {p : ℕ} {s : ℂ}

def logCoeff (n : ℕ) : ℂ := ∑ x ∈ powers K n, ψ.χ x.1.asIdeal ^ (x.2 : ℕ) / (x.2 : ℕ)

def mangoldt : ℕ → ℂ := LSeries.logMul ψ.logCoeff

theorem norm_mangoldt (n) : ‖ψ.mangoldt n‖ ≤ vonMangoldt n * Module.finrank ℚ K := by
  rw [mangoldt, LSeries.logMul, logCoeff, mul_sum]
  refine (norm_sum_le_of_le _ fun x m => ?_).trans (sum_log_le n)
  rw [← mem_powers.1 m, ← natCast_log, norm_mul, Complex.norm_of_nonneg (Real.log_natCast_nonneg _), size, Nat.cast_pow, Real.log_pow,
    norm_div, norm_natCast, norm_pow]
  grw [ψ.norm_le]
  rw [one_pow]; exact le_of_eq (by field_simp)

theorem norm_logCoeff (n) : ‖ψ.logCoeff n‖ ≤ Module.finrank ℚ K := by
  obtain e | ⟨x, m⟩ := (powers K n).eq_empty_or_nonempty
  · simp [logCoeff, e]
  have pp : IsPrimePow n := mem_powers.1 m ▸ (isPrimePow_absNorm x.1).pow x.2.ne_zero
  have := ψ.norm_mangoldt n
  grw [ArithmeticFunction.vonMangoldt_le_log, mangoldt, LSeries.logMul, ← natCast_log, norm_mul,
    Complex.norm_of_nonneg (Real.log_natCast_nonneg _)] at this
  exact le_of_mul_le_mul_left this (Real.log_pos (mod_cast pp.one_lt))

theorem mangoldt_prime (hp : p.Prime) : ψ.mangoldt p = Real.log p * ψ.coeff p := by
  have mem {x : Power K} : x ∈ powers K p ↔ x.1.asIdeal.absNorm = p ∧ x.2 = 1 := by simp [size, hp.pow_eq_iff]
  rw [mangoldt, LSeries.logMul, natCast_log]
  refine congrArg _ (sum_nbij (·.1.asIdeal) (fun x m => mem_ofNorm.2 (mem.1 m).1)
    (fun x a y b e => Prod.ext (HeightOneSpectrum.ext e) ((mem.1 a).2.trans (mem.1 b).2.symm)) (fun 𝔞 m => ?_) fun x m => by simp [(mem.1 m).2])
  have e := mem_ofNorm.1 m
  exact ⟨(⟨𝔞, Ideal.isPrime_of_irreducible_absNorm (e ▸ hp), fun z => hp.ne_zero (by simp [← e, z])⟩, 1), mem.2 ⟨e, rfl⟩, rfl⟩

theorem abscissa_lt (h : 1 < s.re) : LSeries.abscissaOfAbsConv ψ.logCoeff < s.re :=
  (LSeries.abscissaOfAbsConv_le_of_le_const ⟨_, fun n _ => ψ.norm_logCoeff n⟩).trans_lt (mod_cast h)

theorem summable_mangoldt (h : 1 < s.re) : LSeriesSummable ψ.mangoldt s := LSeriesSummable_logMul_of_lt_re (ψ.abscissa_lt h)

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/LFunctions/EulerProduct.lean
section
noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField IsDedekindDomain Complex Filter Topology HeckeCharacters₂

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {s : ℂ} {𝔞 : Ideal (𝓞 K)}

variable (K) in
theorem summable_ideals {σ : ℝ} (h : 1 < σ) : Summable fun 𝔞 : Ideal (𝓞 K) => ((𝔞.absNorm : ℝ) ^ σ)⁻¹ := by
  obtain ⟨a, ne, le⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and
    (nhdsWithin_le_nhds (eventually_le_nhds h))).exists
  have := (LSeriesSummable.of_re_le_re (s := a) (s' := σ) le
    (not_not.1 (mt (LSeries.eq_zero_of_not_LSeriesSummable _ _) (right_ne_zero_of_mul ne)))).norm
  have _ (n) : Finite {𝔞 : Ideal (𝓞 K) // 𝔞.absNorm = n} := Ideal.finite_setOfPred_absNorm_eq n
  refine (Equiv.sigmaFiberEquiv fun 𝔞 : Ideal (𝓞 K) => 𝔞.absNorm).summable_iff.1 ((summable_sigma_of_nonneg fun _ => ?_).2
    ⟨fun n => .of_finite, this.congr fun n => ?_⟩)
  · dsimp; positivity
  rw [tsum_congr (g := fun _ => ((n : ℝ) ^ σ)⁻¹) fun a => by simp [a.2], LSeries.norm_term_eq]
  split_ifs with z
  · simp [z, (zero_lt_one.trans h).ne']
  · simp [div_eq_mul_inv]

def term (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun 𝔞 := ψ.χ 𝔞 / (𝔞.absNorm : ℂ) ^ s
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]; ring

theorem term_apply : ψ.term s 𝔞 = ψ.χ 𝔞 / (𝔞.absNorm : ℂ) ^ s := rfl

theorem term_eq : ψ.term s 𝔞 = ψ.χ 𝔞 * exp (-s * Real.log 𝔞.absNorm) := by
  obtain rfl | h := eq_or_ne 𝔞 ⊥
  · simp [term_apply]
  rw [term_apply, cpow_def_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff]), div_eq_mul_inv, ← exp_neg]
  push_cast; ring_nf

theorem norm_term_le (h : s.re ≠ 0) : ‖ψ.term s 𝔞‖ ≤ ((𝔞.absNorm : ℝ) ^ s.re)⁻¹ := by
  rw [term_apply, norm_div, norm_natCast_cpow_of_re_ne_zero _ h, ← one_div]; gcongr; exact ψ.norm_le _

theorem norm_term_lt (h : 0 < s.re) (v : (HeightOneSpectrum (𝓞 K))) : ‖ψ.term s v.asIdeal‖ < 1 :=
  (ψ.norm_term_le h.ne').trans_lt (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (mod_cast HeightOneSpectrum.one_lt_absNorm v) h))

theorem summable_term (h : 1 < s.re) : Summable (ψ.term s) :=
  (summable_ideals K h).of_norm_bounded fun _ => ψ.norm_term_le (by linarith)

def series (s : ℂ) : ℂ := ∑' 𝔞, ψ.term s 𝔞

open Classical in
theorem sieve (h : 1 < s.re) (T : Finset ((HeightOneSpectrum (𝓞 K)))) :
    HasSum (fun 𝔞 => if ∀ v ∈ T, ¬v.asIdeal ∣ 𝔞 then ψ.term s 𝔞 else 0)
      ((∏ v ∈ T, (1 - ψ.term s v.asIdeal)) * ψ.series s) := by
  induction T using Finset.cons_induction with
  | empty => simpa [series] using (ψ.summable_term h).hasSum
  | cons v T m ih =>
    have k (w) (hw : w ∈ T) (𝔞) : w.asIdeal ∣ v.asIdeal * 𝔞 ↔ w.asIdeal ∣ 𝔞 := by
      rw [w.prime.dvd_mul, or_iff_right]
      exact fun d => m (IsDedekindDomain.HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq w.prime v.prime).1 d) ▸ hw)
    have := ((mul_right_injective₀ v.ne_bot).hasSum_iff
      (f := fun 𝔞 => if v.asIdeal ∣ 𝔞 ∧ ∀ v ∈ T, ¬v.asIdeal ∣ 𝔞 then ψ.term s 𝔞 else 0)
        fun 𝔞 n => ite_eq_right fun ⟨⟨b, e⟩, _⟩ => n ⟨b, e.symm⟩).1
      ((ih.mul_left (ψ.term s v.asIdeal)).congr_fun fun 𝔞 => by simp +contextual [k])
    convert ih.sub this using 1
    · ext 𝔞; by_cases d : v.asIdeal ∣ 𝔞 <;> simp [d]
    · rw [Finset.prod_cons]; ring

def logTerm (s : ℂ) (x : Power K) : ℂ := ψ.χ x.1.asIdeal ^ (x.2 : ℕ) / ((x.2 : ℕ) * (size x : ℂ) ^ s)

theorem logTerm_eq (x) : ψ.logTerm s x = ψ.term s (x.1.asIdeal ^ (x.2 : ℕ)) / (x.2 : ℕ) := by
  rw [term_apply, logTerm, map_pow, map_pow, size]; ring

theorem summable_logTerm (h : 1 < s.re) : Summable (ψ.logTerm s) :=
  ((ψ.summable_term h).norm.comp_injective pow_injective).of_norm_bounded fun x => by
    rw [logTerm_eq, norm_div, norm_natCast]; exact div_le_self (norm_nonneg _) (Nat.one_le_cast.2 x.2.2)

theorem hasSum_log (h : 1 < s.re) : HasSum (fun v : (HeightOneSpectrum (𝓞 K)) => -log (1 - ψ.term s v.asIdeal)) (∑' x, ψ.logTerm s x) :=
  (ψ.summable_logTerm h).hasSum.prod_fiberwise fun v => by
    refine ((PNat.coe_injective.hasSum_iff fun n k => ?_).2
      (hasSum_taylorSeries_neg_log (ψ.norm_term_lt (zero_lt_one.trans h) v))).congr_fun fun n => ?_
    · simp [Nat.eq_zero_of_not_pos fun p => k ⟨⟨n, p⟩, rfl⟩]
    · simp [logTerm_eq]

theorem series_eq (h : 1 < s.re) : ψ.series s = exp (∑' x, ψ.logTerm s x) := by
  classical
  have lt := ψ.norm_term_lt (zero_lt_one.trans h)
  have P := (ψ.hasSum_log h).neg.cexp
  have e (v : (HeightOneSpectrum (𝓞 K))) : exp (log (1 - ψ.term s v.asIdeal)) = 1 - ψ.term s v.asIdeal :=
    exp_log (sub_ne_zero.2 fun e => by simpa [← e] using lt v)
  simp only [Function.comp_def, neg_neg, e] at P
  have Q := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun 𝔞 => if 𝔞 = 1 then 1 else 0)
    (f := fun (T : Finset ((HeightOneSpectrum (𝓞 K)))) 𝔞 => if ∀ v ∈ T, ¬v.asIdeal ∣ 𝔞 then ψ.term s 𝔞 else 0) (ψ.summable_term h).norm
    (fun 𝔞 => by
      split_ifs with t
      · subst t; exact tendsto_const_nhds.congr fun T => by rw [ite_eq_left fun v _ => v.prime.not_dvd_one, map_one]
      obtain ⟨M, m, le⟩ := 𝔞.exists_le_maximal (by simpa using t)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop {⟨M, m.isPrime, NeZero.ne M⟩}).mono fun T k => ?_)
      exact (ite_eq_right fun a => a _ (k (Finset.mem_singleton_self _)) (Ideal.dvd_iff_le.2 le)).symm)
    (.of_forall fun T 𝔞 => by split_ifs <;> simp)
  simp only [(ψ.sieve h _).tsum_eq, tsum_ite_eq] at Q
  have := tendsto_nhds_unique (Tendsto.mul_const (ψ.series s) P) Q
  rw [exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at this
  exact this.symm

theorem series_ne_zero (h : 1 < s.re) : ψ.series s ≠ 0 := ψ.series_eq h ▸ exp_ne_zero _

theorem hasProd (h : 1 < s.re) : HasProd (fun v : (HeightOneSpectrum (𝓞 K)) => (1 - ψ.term s v.asIdeal)⁻¹) (ψ.series s) :=
  ψ.series_eq h ▸ (ψ.hasSum_log h).cexp.congr_fun fun v => by
    rw [Function.comp_apply, exp_neg, exp_log (sub_ne_zero.2 fun e => by simpa [← e] using ψ.norm_term_lt (zero_lt_one.trans h) v)]

theorem series_eq_exp (h : 1 < s.re) : ψ.series s = exp (LSeries ψ.logCoeff s) := by
  rw [ψ.series_eq h, ← ((ψ.summable_logTerm h).hasSum.tsum_fiberwise size).tsum_eq]
  refine congrArg _ (tsum_congr fun n => ?_)
  rw [show size ⁻¹' {n} = (powers K n : Set (Power K)) by ext; simp, Finset.tsum_subtype', LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re h),
    logCoeff, Finset.sum_div]
  exact Finset.sum_congr rfl fun x m => by rw [logTerm, mem_powers.1 m, div_div]

def bad : Finset ((HeightOneSpectrum (𝓞 K))) := (Ideal.finite_factors ψ.ne_bot).toFinset

theorem coprime_iff : IsCoprime 𝔞 ψ.𝔪 ↔ ∀ v ∈ ψ.bad, ¬v.asIdeal ∣ 𝔞 := by
  simp only [bad, Set.Finite.mem_toFinset]
  exact ⟨fun c v a b => v.prime.not_isUnit (c.isUnit_of_dvd' b a), fun h => Ideal.coprime_of_no_prime_ge fun P a b p =>
    h ⟨P, p, ne_bot_of_le_ne_bot ψ.ne_bot b⟩ (Ideal.dvd_iff_le.2 b) (Ideal.dvd_iff_le.2 a)⟩

def Induces (φ ψ : Hecke K) : Prop := ψ.𝔪 ≤ φ.𝔪 ∧ ∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞

theorem Induces.series_eq {φ ψ : Hecke K} (i : φ.Induces ψ) (h : 1 < s.re) :
    ψ.series s = (∏ v ∈ ψ.bad, (1 - φ.term s v.asIdeal)) * φ.series s := by
  refine (tsum_congr fun 𝔞 => ?_).trans (φ.sieve h ψ.bad).tsum_eq
  split_ifs with c <;> rw [← coprime_iff] at c
  · simp only [term_apply, i.2 _ c]
  · simp [term_apply, ψ.eq_zero _ c]

def twist (τ : ℝ) : Hecke K := ψ * power τ ⊤ top_ne_bot

variable (τ : ℝ)

@[simp] theorem twist_𝔪 : (ψ.twist τ).𝔪 = ψ.𝔪 := inf_top_eq _
@[simp] theorem twist_n : (ψ.twist τ).n = ψ.n := add_zero _
@[simp] theorem twist_t (v) : (ψ.twist τ).t v = ψ.t v + τ * v.mult := rfl

theorem twist_χ : (ψ.twist τ).χ 𝔞 = ψ.χ 𝔞 * (𝔞.absNorm : ℂ) ^ (τ * I) := by
  by_cases h : 𝔞 = ⊥ <;> simp [twist, power_χ, coprime_top, h]

theorem twist_term : (ψ.twist τ).term (s + τ * I) 𝔞 = ψ.term s 𝔞 := by
  obtain rfl | h := eq_or_ne 𝔞 ⊥
  · simp [term_apply]
  have : (𝔞.absNorm : ℂ) ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff]
  rw [term_apply, twist_χ, cpow_add _ _ this, mul_div_mul_right _ _ (cpow_ne_zero_iff.2 (.inl this)), term_apply]

theorem twist_series : (ψ.twist τ).series (s + τ * I) = ψ.series s := tsum_congr fun _ => ψ.twist_term τ

theorem isPower_iff : ψ.IsPower s ↔ ∀ 𝔞 ≠ ⊥, IsCoprime 𝔞 ψ.𝔪 → ψ.term s 𝔞 = 1 :=
  forall₃_congr fun 𝔞 h _ => (div_eq_one_iff_eq (by simp [Ideal.absNorm_eq_zero_iff, h])).symm

theorem twist_isPower : (ψ.twist τ).IsPower (s + τ * I) ↔ ψ.IsPower s := by simp only [isPower_iff, twist_term, twist_𝔪]

theorem twist_shift (v) : (ψ.twist τ).shift v = ψ.shift v - τ * I := by
  have : (v.mult : ℂ) ≠ 0 := by simp
  simp only [shift, order, twist_n, twist_t]; push_cast; field_simp; ring

variable {ψ} in
theorem Primitive.twist (p : ψ.Primitive) : (ψ.twist τ).Primitive := by
  simp only [Primitive, twist_𝔪]
  refine fun 𝔫 le H => p 𝔫 le fun a h c m => ?_
  have h' : (a : K) ≠ 0 := by simpa using h
  have := H a h c m
  rwa [Hecke.twist, mul_χ, mul_t, mul_n, arch_add h', (power τ ⊤ top_ne_bot).eq_arch h trivial,
    mul_left_inj' (arch_ne_zero h')] at this

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/LFunctions/Primitive.lean
section
noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Ideal

variable {K : Type} [Field K] [NumberField K] {𝔞 𝔟 𝔪 𝔫 : Ideal (𝓞 K)} {a b : 𝓞 K}

omit [NumberField K] in
theorem coprime_span : IsCoprime (span {a}) 𝔪 ↔ ∃ b, a * b - 1 ∈ 𝔪 := by
  simp only [isCoprime_iff_exists, mem_span_singleton]
  refine ⟨fun ⟨_, ⟨b, rfl⟩, m, h, e⟩ => ⟨b, by simpa [← e]⟩, fun ⟨b, h⟩ => ⟨_, ⟨b, rfl⟩, _, 𝔪.neg_mem h, by ring⟩⟩

omit [NumberField K] in
theorem coprime_of_sub (h : a - 1 ∈ 𝔪) : IsCoprime (span {a}) 𝔪 := coprime_span.2 ⟨1, by simpa⟩

omit [NumberField K] in
theorem mul_sub_one (h : a - 1 ∈ 𝔪) (k : b - 1 ∈ 𝔪) : a * b - 1 ∈ 𝔪 := by simpa using 𝔪.mul_sub_mul_mem h k

theorem finite_ge (h : 𝔪 ≠ ⊥) : {I | 𝔪 ≤ I}.Finite :=
  (finite_setOfPred_absNorm_le 𝔪.absNorm).subset fun _ le =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.1 h)) (absNorm_dvd_absNorm_of_le le)

theorem exists_lift (c : IsCoprime (span {a}) 𝔫) (h : 𝔪 ≠ ⊥) (le : 𝔪 ≤ 𝔫) : ∃ n ∈ 𝔫, IsCoprime (span {a + n}) 𝔪 := by
  classical
  let s := {I ∈ (finite_ge h).toFinset | IsCoprime (span {a}) I}
  obtain ⟨b, m⟩ := coprime_span.1 (IsCoprime.prod_right (t := s) fun I k => (Finset.mem_filter.1 k).2)
  have mem {I} (l : 𝔪 ≤ I) (c : IsCoprime (span {a}) I) : a * b - 1 ∈ I :=
    le_of_dvd (Finset.dvd_prod_of_mem _ (by simp [s, l, c])) m
  refine ⟨_, mem le c, coprime_of_no_prime_ge fun P k l p => ?_⟩
  rw [span_singleton_le_iff_mem] at k
  have : a ∉ P := fun i => p.one_notMem ((P.sub_mem_iff_right (P.mul_mem_right b i)).1 ((P.add_mem_iff_right i).1 k))
  obtain ⟨y, i, hi, e⟩ := (p.isMaximal (ne_bot_of_le_ne_bot h l)).exists_inv this
  exact this ((P.add_mem_iff_left (mem l (coprime_span.2 ⟨y, by simpa [← e, mul_comm]⟩))).1 k)

theorem exists_partner (h : 𝔞 ≠ ⊥) (c : IsCoprime 𝔞 𝔫) (k : 𝔪 ≠ ⊥) (le : 𝔪 ≤ 𝔫) :
    ∃ a 𝔟, a ≠ 0 ∧ a - 1 ∈ 𝔫 ∧ IsCoprime 𝔟 𝔪 ∧ 𝔞 * 𝔟 = span {a} := by
  wlog t : 𝔪 ≠ ⊤
  · obtain ⟨P, b, t⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.1 (RingOfIntegers.not_isField K)
    obtain ⟨a, 𝔟, x, y, z, e⟩ := this h c (inf_ne_bot_of_ne_bot k b.ne') (inf_le_left.trans le) (by simp [t.ne])
    exact ⟨a, 𝔟, x, y, (coprime_inf.1 z).1, e⟩
  obtain ⟨a, e⟩ := IsDedekindDomain.exists_sup_span_eq (le_of_dvd (dvd_mul_right 𝔞 𝔪)) (mul_ne_zero h k)
  obtain ⟨𝔟, f⟩ := dvd_iff_le.2 (le_sup_right.trans_eq e)
  have d : IsCoprime 𝔟 𝔪 := (isCoprime_iff_sup_eq.2 (mul_left_cancel₀ h (by rw [Ideal.mul_sup, ← f, e, mul_top]))).symm
  obtain ⟨b, m⟩ := coprime_span.1 (f ▸ c.mul_left (coprime_mono d le))
  obtain ⟨n, hn, d'⟩ := exists_lift (a := b) (coprime_span.2 ⟨a, mul_comm a b ▸ m⟩) k le
  have g : 𝔞 * (𝔟 * span {b + n}) = span {a * (b + n)} := by rw [← mul_assoc, ← f, span_singleton_mul_span_singleton]
  refine ⟨_, _, fun z => t ?_, by convert 𝔫.add_mem m (𝔫.mul_mem_left a hn) using 1; ring, d.mul_left d', g⟩
  have := d.mul_left d'
  rwa [(mul_eq_bot.1 (g.trans (span_singleton_eq_bot.2 z))).resolve_left h, isCoprime_iff_sup_eq, bot_sup_eq] at this

omit [NumberField K] in
theorem ne_bot_of_mul (e : 𝔞 * 𝔟 = span {a}) (h : a ≠ 0) : 𝔞 ≠ ⊥ ∧ 𝔟 ≠ ⊥ := by
  simpa only [← span_singleton_eq_bot (x := a), ne_eq, ← e, mul_eq_bot, not_or] using h

theorem exists_ratio {𝔠 : Ideal (𝓞 K)} {x} (e : 𝔠 * 𝔞 = span {a}) (f : 𝔠 * 𝔟 = span {b}) (h : a ≠ 0) (m : x ∈ 𝔞) :
    ∃ y, a * y = b * x ∧ span {y} * 𝔞 = span {x} * 𝔟 := by
  have : span {a} * 𝔟 = span {b} * 𝔞 := by rw [← e, ← f]; ring
  obtain ⟨y, -, g⟩ := mem_span_singleton_mul.1 (this ▸ mul_mem_mul (mem_span_singleton_self b) m)
  refine ⟨y, g, mul_left_cancel₀ (ne_bot_of_mul e h).1 ?_⟩
  rw [mul_left_comm, e, mul_left_comm, f]
  simp only [span_singleton_mul_span_singleton, mul_comm y, g, mul_comm x]

variable (ψ : Hecke K)

def raw (a : 𝓞 K) : ℂ := ψ.χ (span {a}) / arch ψ.t ψ.n (a : K)

theorem finitePart_mul₃ : ψ.raw (a * b) = ψ.raw a * ψ.raw b := by
  simp only [raw, ← span_singleton_mul_span_singleton, map_mul]; ring

theorem finitePart_eq_one (h : a ≠ 0) : ψ.raw a = 1 ↔ ψ.χ (span {a}) = arch ψ.t ψ.n (a : K) :=
  div_eq_one_iff_eq (arch_ne_zero (by simpa using h))

theorem auxiliaryMap_congr (ha : a ≠ 0) (hb : b ≠ 0) (m : a - b ∈ ψ.𝔪) : ψ.raw a = ψ.raw b := by
  wlog h : IsCoprime (span {b}) ψ.𝔪
  · by_cases k : IsCoprime (span {a}) ψ.𝔪
    · exact (this ψ hb ha (by simpa using ψ.𝔪.neg_mem m) k).symm
    · simp [raw, ψ.eq_zero _ h, ψ.eq_zero _ k]
  obtain ⟨c, hc, k⟩ : ∃ c ≠ 0, b * c - 1 ∈ ψ.𝔪 := by
    obtain ⟨c, k⟩ := coprime_span.1 h
    obtain rfl | hc := eq_or_ne c 0
    exacts [⟨1, one_ne_zero, by simp [ψ.𝔪.eq_top_iff_one.2 (by simpa using k)]⟩, ⟨c, hc, k⟩]
  have k' : a * c - 1 ∈ ψ.𝔪 := by convert ψ.𝔪.add_mem k (ψ.𝔪.mul_mem_left c m) using 1; ring
  have x := (ψ.finitePart_eq_one (mul_ne_zero hb hc)).2 (ψ.eq_arch (mul_ne_zero hb hc) k)
  have y := (ψ.finitePart_eq_one (mul_ne_zero ha hc)).2 (ψ.eq_arch (mul_ne_zero ha hc) k')
  rw [finitePart_mul₃] at x y
  grind

open Classical in
def fin (a : 𝓞 K) : ℂ := ψ.raw (if a = 0 then ψ.𝔪.absNorm else a)

theorem fin_eq (h : a ≠ 0) : ψ.fin a = ψ.raw a := by simp [fin, h]

theorem fin_congr (m : a - b ∈ ψ.𝔪) : ψ.fin a = ψ.fin b := by
  have := ψ.absNorm_pos.ne'
  have n := ψ.𝔪.absNorm_mem
  apply ψ.auxiliaryMap_congr <;> split_ifs <;> simp_all [Submodule.sub_mem]

theorem fin_mul (a b : 𝓞 K) : ψ.fin (a * b) = ψ.fin a * ψ.fin b := by
  have this (a : 𝓞 K) : ∃ c ≠ 0, a - c ∈ ψ.𝔪 := by
    obtain rfl | h := eq_or_ne a 0
    exacts [⟨ψ.𝔪.absNorm, Nat.cast_ne_zero.2 ψ.absNorm_pos.ne', by simpa using ψ.𝔪.absNorm_mem⟩, ⟨a, h, by simp⟩]
  obtain ⟨⟨c, hc, x⟩, d, hd, y⟩ := And.intro (this a) (this b)
  rw [ψ.fin_congr x, ψ.fin_congr y, ψ.fin_congr (ψ.𝔪.mul_sub_mul_mem x y), ψ.fin_eq hc, ψ.fin_eq hd,
    ψ.fin_eq (mul_ne_zero hc hd), finitePart_mul₃]

@[simp] theorem fin_one : ψ.fin 1 = 1 := by simp [fin, raw]

theorem fin_mul_arch (h : a ≠ 0) : ψ.fin a * arch ψ.t ψ.n (a : K) = ψ.χ (span {a}) := by
  rw [ψ.fin_eq h, raw, div_mul_cancel₀ _ (arch_ne_zero (by simpa using h))]

theorem norm_fin_le (a) : ‖ψ.fin a‖ ≤ 1 := by
  rw [fin, raw, norm_div, norm_arch, div_one]
  exacts [ψ.norm_le _, by split_ifs <;> simp [ψ.ne_bot, absNorm_eq_zero_iff, *]]

theorem norm_fin (h : IsCoprime (span {a}) ψ.𝔪) : ‖ψ.fin a‖ = 1 := by
  obtain ⟨b, m⟩ := coprime_span.1 h
  have := congrArg (‖·‖) (ψ.fin_congr m)
  simp only [fin_mul, fin_one, norm_mul, norm_one] at this
  nlinarith [ψ.norm_fin_le a, ψ.norm_fin_le b, norm_nonneg (ψ.fin a)]

theorem fin_eq_zero (h : ¬IsCoprime (span {a}) ψ.𝔪) : ψ.fin a = 0 := by
  rw [fin, raw, ψ.eq_zero, zero_div]
  split_ifs
  · rw [isCoprime_iff_sup_eq, sup_eq_right.2 ψ.𝔪.span_singleton_absNorm_le]
    exact fun e => h (e ▸ coprime_top _)
  · exact h

theorem exists_extension (le : ψ.𝔪 ≤ 𝔫)
    (H : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (span {a}) ψ.𝔪 → a - 1 ∈ 𝔫 → ψ.χ (span {a}) = arch ψ.t ψ.n (a : K)) :
    ∃ φ : Hecke K, φ.𝔪 = 𝔫 ∧ φ.t = ψ.t ∧ φ.n = ψ.n ∧ ∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞 := by
  have ex {𝔞} (h : 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔫) := exists_partner h.1 h.2 ψ.ne_bot le
  have this (𝔞 : Ideal (𝓞 K)) : ∃ z : ℂ, (¬(𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔫) → z = 0) ∧
      ∀ a 𝔟, a ≠ 0 → a - 1 ∈ 𝔫 → IsCoprime 𝔟 ψ.𝔪 → 𝔞 * 𝔟 = span {a} → z = arch ψ.t ψ.n (a : K) / ψ.χ 𝔟 := by
    by_cases h : 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔫
    swap; exact ⟨0, fun _ => rfl, fun a 𝔟 x y _ e => (h ⟨(ne_bot_of_mul e x).1, (e ▸ coprime_of_sub y).of_mul_left_left⟩).elim⟩
    obtain ⟨a, 𝔟, x, y, z, e⟩ := ex h
    refine ⟨arch ψ.t ψ.n (a : K) / ψ.χ 𝔟, fun k => (k h).elim, fun a' 𝔟' x' y' z' e' => ?_⟩
    obtain ⟨c, 𝔠, hc, mc, -, f⟩ := exists_partner (ne_bot_of_mul e x).2 z ψ.ne_bot le_rfl
    obtain ⟨d, g, g'⟩ := exists_ratio e e' x (le_of_dvd (Dvd.intro _ f) (mem_span_singleton_self c))
    have md : d - 1 ∈ 𝔫 := by
      convert 𝔫.sub_mem (mul_sub_one y' (le mc)) (𝔫.mul_mem_left d y) using 1; linear_combination g
    have u := congrArg ψ.χ g'
    have v := congrArg (fun a : 𝓞 K => arch ψ.t ψ.n (a : K)) g
    simp only [map_mul] at u v
    rw [H d (right_ne_zero_of_mul (g ▸ mul_ne_zero x' hc)) (g' ▸ (coprime_of_sub mc).mul_left z').of_mul_left_left md,
      ψ.eq_arch hc mc] at u
    rw [div_eq_div_iff (ψ.ne_zero_iff.2 ⟨(ne_bot_of_mul e x).2, z⟩) (ψ.ne_zero_iff.2 ⟨(ne_bot_of_mul e' x').2, z'⟩)]
    apply mul_left_cancel₀ (arch_ne_zero (t := ψ.t) (n := ψ.n) (a := c) (by simpa using hc))
    linear_combination ψ.χ 𝔟 * v - arch ψ.t ψ.n (a : K) * u
  choose f zero val using this
  have prin (a : 𝓞 K) (h : a ≠ 0) (m : a - 1 ∈ 𝔫) : f (span {a}) = arch ψ.t ψ.n (a : K) := by
    simpa using val _ a ⊤ h m (coprime_top _).symm (mul_top _)
  refine ⟨⟨⟨⟨f, zero _ (by simp)⟩, by simpa using prin 1, fun I J => ?_⟩, 𝔫, ne_bot_of_le_ne_bot ψ.ne_bot le,
    fun 𝔞 h c => ?_, fun 𝔞 h => zero _ (by simp [h]), ψ.t, ψ.n, fun a h m => (prin a h m).trans arch_eq⟩,
    rfl, rfl, rfl, fun 𝔞 c => ?_⟩
  · change f _ = f _ * f _
    by_cases h : (I ≠ ⊥ ∧ IsCoprime I 𝔫) ∧ J ≠ ⊥ ∧ IsCoprime J 𝔫
    · obtain ⟨⟨a, 𝔟, x, y, z, e⟩, a', 𝔟', x', y', z', e'⟩ := And.intro (ex h.1) (ex h.2)
      rw [val _ _ _ x y z e, val _ _ _ x' y' z' e', val _ _ _ (mul_ne_zero x x') (mul_sub_one y y') (z.mul_left z')
        (by rw [mul_mul_mul_comm, e, e', span_singleton_mul_span_singleton])]
      simp only [map_mul]; ring
    · rw [zero _ (by simp only [ne_eq, mul_eq_bot, IsCoprime.mul_left_iff]; tauto),
        mul_eq_zero.2 ((not_and_or.1 h).imp (zero I) (zero J))]
  · obtain ⟨a, 𝔟, x, y, z, e⟩ := ex ⟨h, c⟩
    change ‖f _‖ = _
    rw [val _ _ _ x y z e, norm_div, norm_arch (by simpa using x), ψ.norm_eq _ (ne_bot_of_mul e x).2 z, div_one]
  · obtain rfl | h := eq_or_ne 𝔞 ⊥
    · rw [χ_bot, χ_bot]
    obtain ⟨a, 𝔟, x, y, z, e⟩ := exists_partner h c ψ.ne_bot le_rfl
    refine (val _ _ _ x (le y) z e).trans ?_
    rw [← ψ.eq_arch x y, ← e, map_mul, mul_div_cancel_right₀ _ (ψ.ne_zero_iff.2 ⟨(ne_bot_of_mul e x).2, z⟩)]

theorem exists_primitive : ∃ φ : Hecke K, φ.Primitive ∧ ψ.𝔪 ≤ φ.𝔪 ∧ φ.t = ψ.t ∧ φ.n = ψ.n ∧
    ∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞 := by
  obtain ⟨𝔫, ⟨le, H⟩, max⟩ := exists_maximal_of_wellFoundedGT (fun 𝔫 => ψ.𝔪 ≤ 𝔫 ∧ ∀ a : 𝓞 K, a ≠ 0 →
    IsCoprime (span {a}) ψ.𝔪 → a - 1 ∈ 𝔫 → ψ.χ (span {a}) = arch ψ.t ψ.n (a : K)) ⟨ψ.𝔪, le_rfl, fun _ h _ => ψ.eq_arch h⟩
  obtain ⟨φ, rfl, t, n, e⟩ := ψ.exists_extension le H
  refine ⟨φ, fun 𝔫 l k => max ⟨le.trans l, fun a h c m => ?_⟩ l, le, t, n, e⟩
  rw [← e _ c, k a h (coprime_mono c le) m, t, n]

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/LFunctions/Theta.lean
section
noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Ideal Complex ComplexConjugate HeckeCharacters₂

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {𝔞 𝔟 : Ideal (𝓞 K)} {a b δ : 𝓞 K} {y : K}

instance : Fintype (𝓞 K ⧸ ψ.𝔪) := @Fintype.ofFinite _ (finiteQuotientOfFreeOfNeBot _ ψ.ne_bot)

def gaussSum (y : K) : ℂ := ∑ r : 𝓞 K ⧸ ψ.𝔪, ψ.fin r.out * tr (y * (r.out : 𝓞 K))

section
variable {ψ} (g : ∀ m ∈ ψ.𝔪, tr (y * m) = 1)
include g

theorem tr_congr (m : a - b ∈ ψ.𝔪) : tr (y * a) = tr (y * b) := by
  rw [← mul_one (tr (y * b)), ← g _ m, ← tr_add]; push_cast; ring_nf

theorem gaussSum_unit (c : IsCoprime (span {a}) ψ.𝔪) : ψ.fin a * ψ.gaussSum (y * a) = ψ.gaussSum y := by
  obtain ⟨b, m⟩ := coprime_span.1 c
  have u : IsUnit (Ideal.Quotient.mk ψ.𝔪 a) := .of_mul_eq_one (Ideal.Quotient.mk _ b) (Ideal.Quotient.eq.2 m)
  rw [gaussSum, Finset.mul_sum]
  refine Fintype.sum_equiv u.unit.mulLeft _ _ fun r => ?_
  have : (u.unit.mulLeft r).out - a * r.out ∈ ψ.𝔪 := Ideal.Quotient.eq.1 (by simp)
  rw [ψ.fin_congr this, tr_congr g this, fin_mul]; push_cast; simp only [mul_assoc]

theorem gaussSum_mul (p : ψ.Primitive) (a : 𝓞 K) : ψ.gaussSum (y * a) = conj (ψ.fin a) * ψ.gaussSum y := by
  by_cases c : IsCoprime (span {a}) ψ.𝔪
  · rw [← gaussSum_unit g c, ← mul_assoc, conj_mul', ψ.norm_fin c]; simp
  rw [ψ.fin_eq_zero c, map_zero, zero_mul]
  by_contra h
  have le := p (Submodule.comap (LinearMap.mulLeft (𝓞 K) a) ψ.𝔪) (fun x => ψ.𝔪.mul_mem_left a) fun b hb c m => by
    rw [← ψ.finitePart_eq_one hb, ← ψ.fin_eq hb]
    have u := gaussSum_unit (y := y * a) (fun m k => by simpa [mul_assoc] using g _ (ψ.𝔪.mul_mem_left a k)) c
    have : ψ.gaussSum (y * a * b) = ψ.gaussSum (y * a) := Finset.sum_congr rfl fun r _ => congrArg _ <| by
      simpa [mul_assoc] using tr_congr g (a := a * b * r.out) (b := a * r.out)
        (by convert ψ.𝔪.mul_mem_left r.out m using 1; simp; ring)
    rwa [this, mul_eq_right₀ h] at u
  have inj : Function.Injective (Ideal.Quotient.mk ψ.𝔪 a * ·) := by
    rintro ⟨x⟩ ⟨z⟩ e
    exact Ideal.Quotient.eq.2 (le (by simpa [mul_sub] using (Ideal.Quotient.eq (x := a * x) (y := a * z)).1 e))
  obtain ⟨⟨b⟩, e⟩ := Finite.surjective_of_injective inj 1
  exact c (coprime_span.2 ⟨b, Ideal.Quotient.eq.1 e⟩)

end

theorem exists_root (p : ψ.Primitive) : ∃ W : ℂ, ∀ 𝔞 (δ a : 𝓞 K), δ ≠ 0 ∧ ψ.𝔪 * diff K * 𝔞 = span {δ} ∧ a ≠ 0 ∧ a ∈ 𝔞 ∧
    a - 1 ∈ ψ.𝔪 → ∀ b : 𝓞 K, ψ.gaussSum (a / δ * b) = conj (ψ.fin b) * (W * ψ.χ 𝔞 / arch ψ.t ψ.n (δ : K)) := by
  by_contra! H
  obtain ⟨𝔟, ε, b, ⟨hε, f, hb, mb, ob⟩, -⟩ := H 0
  obtain ⟨𝔞, δ, a, ⟨hδ, e, ha, ma, oa⟩, z, H⟩ := H (ψ.gaussSum (b / ε) * arch ψ.t ψ.n (ε : K) / ψ.χ 𝔟)
  have g := gaussSum_mul ((mem_dual hδ ((mul_right_comm ..).trans e) _).2 ⟨a, ma, rfl⟩) p
  have g' := gaussSum_mul ((mem_dual hε ((mul_right_comm ..).trans f) _).2 ⟨b, mb, rfl⟩) p a
  obtain ⟨c, k, k'⟩ := exists_ratio f e hε mb
  have kk : (ε : K) * c = δ * b := by exact_mod_cast congrArg RingOfIntegers.val k
  have δ0 : (δ : K) ≠ 0 := by simpa using hδ
  have ε0 : (ε : K) ≠ 0 := by simpa using hε
  rw [show (b : K) / ε * a = a / δ * c by field_simp; linear_combination -a * kk, g, ψ.fin_congr oa, fin_one, map_one,
    one_mul] at g'
  have u := congrArg ψ.χ k'
  have v := congrArg (arch ψ.t ψ.n) kk
  have cop {𝔞 a} (m : a ∈ 𝔞) (o : a - 1 ∈ ψ.𝔪) : IsCoprime 𝔞 ψ.𝔪 := isCoprime_iff_exists.2 ⟨a, m, _, ψ.𝔪.neg_mem o, by ring⟩
  have n : conj (ψ.fin c) * ψ.fin c = 1 := by
    simp [conj_mul', ψ.norm_fin (k' ▸ (coprime_of_sub ob).mul_left (cop ma oa)).of_mul_left_left]
  simp only [map_mul] at u v
  rw [ψ.eq_arch hb ob, ← ψ.fin_mul_arch (right_ne_zero_of_mul (k ▸ mul_ne_zero hδ hb))] at u
  refine H ((g z).trans (congrArg _ ?_))
  rw [eq_div_iff (arch_ne_zero δ0), div_mul_eq_mul_div, eq_div_iff (ψ.ne_zero_iff.2 ⟨(ne_bot_of_mul f hε).2, cop mb ob⟩), ← g']
  apply mul_left_cancel₀ (arch_ne_zero (t := ψ.t) (n := ψ.n) (a := b) (by simpa using hb))
  grind

open Classical in
def harmonic : Harmonic K where
  σ v := if 0 ≤ ψ.n v then v.embedding else ComplexEmbedding.conjugate v.embedding
  k := ψ.order
  mk_eq v := by split_ifs <;> simp
  le h := by simp only [order, h, ite_true]; omega

theorem harmonic_pow (v : InfinitePlace K) (h : y ≠ 0) :
    (ψ.harmonic.σ v y / v y) ^ ψ.order v = (v.embedding y / v y) ^ ψ.n v := by
  have u : ‖v.embedding y / v y‖ = 1 := by simp [InfinitePlace.norm_embedding_eq, abs_of_nonneg (apply_nonneg v y), h]
  have i := inv_eq_conj u
  rw [map_div₀, conj_ofReal] at i
  trans (ψ.harmonic.σ v y / v y) ^ (ψ.n v).natAbs
  · rw [order]; split_ifs with r
    swap; rfl
    have c := InfinitePlace.conjugate_embedding_eq_of_isReal r
    rw [← ComplexEmbedding.conjugate_coe_eq, c] at i
    refine (pow_eq_pow_mod _ ?_).symm
    simp only [harmonic, c, ite_self, sq]
    nth_rw 1 [← i]; exact inv_mul_cancel₀ (by simp [h])
  · rcases e : ψ.n v with n | n
    · simp [harmonic, e]
    · simp [harmonic, e, ← i, -inv_div]

def lg (y : K) (v : InfinitePlace K) : ℝ := v.mult * Real.log (v y)

def bell (x : InfinitePlace K → ℝ) (y : K) : ℂ := (∏ v, exp (-(ψ.t v * I) * (x v / v.mult))) * ψ.harmonic.bell x y

theorem bell_mul (x) (h : y ≠ 0) (z : K) : ψ.bell x (y * z) = arch ψ.t ψ.n y * ψ.bell (x + lg y) z := by
  simp only [bell, Harmonic.bell, arch_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have pos : 0 < v y := InfinitePlace.pos_iff.2 h
  have r : radius (x + lg y) v = radius x v * v y := by simp [radius, lg, add_div, Real.exp_add, Real.exp_log pos]
  have e : exp (-(ψ.t v * I) * (x v / v.mult)) = (v y : ℂ) ^ (ψ.t v * I) * exp (-(ψ.t v * I) * ((x + lg y) v / v.mult)) := by
    rw [ofReal_cpow_eq pos, ← exp_add]; simp [lg, add_div]; ring_nf
  have s : radius x v * ψ.harmonic.σ v (y * z) = ψ.harmonic.σ v y / v y * ((radius x v * v y : ℝ) * ψ.harmonic.σ v z) := by
    have := ofReal_ne_zero.2 pos.ne'
    rw [map_mul]; push_cast; field_simp
  rw [r, e, s, mul_pow, ← ψ.harmonic_pow v h, map_mul, mul_assoc (radius x v), show ψ.harmonic.k = ψ.order from rfl]
  ring

def theta (𝔞 : Ideal (𝓞 K)) (x : InfinitePlace K → ℝ) : ℂ := ∑' a : 𝔞, ψ.fin a * ψ.bell x a.1

set_option maxHeartbeats 2400000 in
theorem theta_law (p : ψ.Primitive) : ∃ W : ℂ, ∀ {𝔞 𝔟 δ}, δ ≠ 0 → ψ.𝔪 * diff K * (𝔞 * 𝔟) = span {δ} →
    IsCoprime 𝔞 ψ.𝔪 → IsCoprime 𝔟 ψ.𝔪 → ∀ x, HasSum (fun a : 𝔞 => ψ.fin a * ψ.bell x a.1)
      (W * ψ.χ 𝔞 * ψ.χ 𝔟 * conj (ψ.theta 𝔟 (-x - lg (δ : K))) / (𝔞.absNorm * Real.exp (∑ v, x v))) := by
  obtain ⟨c, P⟩ := ψ.harmonic.poisson
  obtain ⟨W, G⟩ := ψ.exists_root p
  refine ⟨c * W / ψ.𝔪.absNorm, fun {𝔞 𝔟 δ} hδ e ca cb x => ?_⟩
  have δ0 : (δ : K) ≠ 0 := by simpa using hδ
  have ne := (ne_bot_of_mul e hδ).2
  obtain ⟨a, 𝔠, ha, oa, -, f⟩ := exists_partner ne (ca.mul_left cb) ψ.ne_bot le_rfl
  have mab : a ∈ 𝔞 * 𝔟 := le_of_dvd (Dvd.intro _ f) (mem_span_singleton_self a)
  replace G := G _ _ _ ⟨hδ, e, ha, mab, oa⟩
  choose S h₁ h₂ using fun r : 𝓞 K ⧸ ψ.𝔪 => P (𝔞 := 𝔞 * ψ.𝔪) (𝔟 := 𝔟) hδ (by rw [← e]; ring) x (a * (r.out : 𝓞 K))
  let j (z : (𝓞 K ⧸ ψ.𝔪) × (𝔞 * ψ.𝔪 :)) : 𝔞 :=
    ⟨a * z.1.out + z.2, 𝔞.add_mem (𝔞.mul_mem_right _ (mul_le_inf mab).1) (mul_le_inf z.2.2).1⟩
  have one : Ideal.Quotient.mk ψ.𝔪 a = 1 := Ideal.Quotient.eq.2 oa
  have res (z) : Ideal.Quotient.mk ψ.𝔪 (j z) = z.1 := by simp [j, one, Quotient.eq_zero_iff_mem.2 (mul_le_inf z.2.2).2]
  have bij : Function.Bijective j := ⟨fun z w k => by
    have e : z.1 = w.1 := by rw [← res, k, res]
    exact Prod.ext e (by simpa [j, e] using k), fun b => ⟨⟨Ideal.Quotient.mk _ b, b - a * (Ideal.Quotient.mk ψ.𝔪 b).out, by
      rw [mul_eq_inf_of_isCoprime ca]
      exact ⟨𝔞.sub_mem b.2 (𝔞.mul_mem_right _ (mul_le_inf mab).1), Ideal.Quotient.eq.1 (by simp [one])⟩⟩, by simp [j]⟩⟩
  have A : HasSum (fun a : 𝔞 => ψ.fin a * ψ.harmonic.bell x a.1) (∑ r, ψ.fin r.out * S r) := by
    have fib (r) : HasSum (fun m => ψ.fin (j (r, m)) * ψ.harmonic.bell x (j (r, m)).1) (ψ.fin r.out * S r) :=
      ((h₁ r).mul_left _).congr_fun fun m => by rw [ψ.fin_congr (b := r.out) (Ideal.Quotient.eq.1 (by simp [res]))]; rfl
    refine (Equiv.ofBijective j bij).hasSum_iff.1 ((Equiv.sigmaEquivProd _ _).hasSum_iff.1 ?_)
    exact (hasSum_fintype _).sigma_of_hasSum fib (.of_norm
      ((summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun r => (fib r).summable.norm, .of_finite⟩))
  have B := (hasSum_sum (s := .univ) fun r _ => (h₂ r).mul_left (ψ.fin r.out)).mul_left
    (∏ v, exp (-(ψ.t v * I) * (x v / v.mult)))
  have T : conj (ψ.theta 𝔟 (-x - lg (δ : K))) * (c * W * ψ.χ (𝔞 * 𝔟)) = (∏ v, exp (-(ψ.t v * I) * (x v / v.mult))) *
      ∑ r, ψ.fin r.out * ((𝔞 * ψ.𝔪).absNorm * Real.exp (∑ v, x v) * S r) := by
    rw [theta, conj_tsum, ← tsum_mul_right]
    refine (tsum_congr fun b => ?_).trans B.tsum_eq
    have u := congrArg conj (ψ.bell_mul (-x - lg (δ : K)) δ0 (b.1 / δ))
    rw [mul_div_cancel₀ _ δ0, sub_add_cancel, map_mul, ← inv_eq_conj (norm_arch δ0)] at u
    trans (∏ v, exp (-(ψ.t v * I) * (x v / v.mult))) * (c * conj (ψ.harmonic.bell (-x) (b.1 / δ)) * ψ.gaussSum (a / δ * b.1))
    · rw [G, map_mul, u]; simp [bell, ← exp_conj, neg_div]; ring
    · rw [gaussSum, Finset.mul_sum]; congr 2; ext r; ring_nf
  convert A.mul_left (∏ v, exp (-(ψ.t v * I) * (x v / v.mult))) using 1
  · ext; rw [bell]; ring
  have m0 : (ψ.𝔪.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ψ.absNorm_pos.ne'
  rw [div_eq_iff (by simpa [absNorm_eq_zero_iff] using left_ne_zero_of_mul ne)]
  simp only [div_mul_eq_mul_div _ (ψ.𝔪.absNorm : ℂ), div_eq_iff m0]
  simp only [map_mul, Nat.cast_mul, mul_left_comm (ψ.fin _), ← Finset.mul_sum] at T
  linear_combination T

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/Frobenius.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Finset Statement Module
open scoped Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {p : ℕ} {P : Ideal (𝓞 K)}

variable (K) in
def above (p : ℕ) : Finset (Ideal (𝓞 K)) := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset

theorem mem_above (hp : p.Prime) : P ∈ above K p ↔ P.IsMaximal ∧ (p : 𝓞 K) ∈ P := by
  rw [above, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (by simp [hp.ne_zero]), Ideal.span_singleton_le_iff_mem]
  exact and_congr_left fun m => ⟨fun h => h.isMaximal fun e => by simp [e, hp.ne_zero] at m, fun h => h.isPrime⟩

def frobWeight (g : 𝓞 K → 𝓞 K) (p : ℕ) : ℂ := ∑ P ∈ above K p, if ∀ x, g x - x ^ p ∈ P then P.inertiaDeg ℤ else 0

variable [IsGalois F K]

theorem frob_iff (hp : p.Prime) [P.IsMaximal] (m : (p : 𝓞 K) ∈ P) (g : Gal(K/F)) :
    (∀ x, g • x - x ^ p ∈ P) ↔ (P.under (𝓞 F)).absNorm = p ∧ IsArithFrobAt (𝓞 F) g P := by
  rw [Ideal.absNorm_eq_natCard]
  refine ⟨fun h => ?_, by rintro ⟨rfl, h⟩; exact h⟩
  suffices e : Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = p by subst e; exact ⟨rfl, h⟩
  have e : ∀ x : 𝓞 F ⧸ P.under (𝓞 F), x = x ^ p := Ideal.Quotient.mk_surjective.forall.2 fun x => by
    rw [← map_pow, Ideal.Quotient.eq]; simpa [Ideal.mem_comap] using h (algebraMap _ _ x)
  have z : (p : 𝓞 F ⧸ P.under (𝓞 F)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (by simpa [Ideal.mem_comap])
  let := Ideal.Quotient.field (P.under (𝓞 F))
  let := Fintype.ofFinite (𝓞 F ⧸ P.under (𝓞 F))
  have := (CharP.charP_iff_prime_eq_zero hp).2 z
  have a := Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff _ p _).1 (FiniteField.cast_card_eq_zero (𝓞 F ⧸ P.under (𝓞 F))))
  have b := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) ((FiniteField.forall_pow_eq_one_iff (𝓞 F ⧸ P.under (𝓞 F)) (p - 1)).1 fun x =>
    mul_eq_right.1 ((pow_sub_one_mul hp.ne_zero x).trans (Units.ext (e x).symm)))
  have := hp.pos
  rw [Nat.card_eq_fintype_card]; omega

variable (F P) in
theorem exists_frob [P.IsMaximal] : ∃ g : Gal(K/F), IsArithFrobAt (𝓞 F) g P := IsArithFrobAt.exists_of_isInvariant ..

theorem card_frob [P.IsMaximal] : #{g : Gal(K/F) | IsArithFrobAt (𝓞 F) g P} = P.ramificationIdx (𝓞 F) := by
  obtain ⟨g, h⟩ := exists_frob F P
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 F)) P Gal(K/F), ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/F)) _ P,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.mulRight g⁻¹).subtypeEquiv fun k => ⟨fun a => a.mul_inv_mem_inertia h, fun a x => ?_⟩)
  simpa [mul_smul] using P.add_mem (a (g • x)) (h x)

theorem sum_frobWeight (hp : p.Prime) (c : Ideal (𝓞 F) → ℂ) (χ : Gal(K/F) → ℂ) (h : ∀ (P : Ideal (𝓞 K)) g, P.IsMaximal →
    (P.under (𝓞 F)).absNorm = p → IsArithFrobAt (𝓞 F) g P → c (P.under (𝓞 F)) = χ g) :
    ∑ g, χ g * frobWeight (K := K) (g • ·) p = finrank F K * ∑ 𝔭 ∈ Hecke.ofNorm F p, c 𝔭 := by
  trans ∑ P ∈ above K p with P.under (𝓞 F) ∈ Hecke.ofNorm F p, (P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) : ℕ) * c (P.under (𝓞 F))
  · simp only [frobWeight, mul_sum]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun P m => ?_
    obtain ⟨max, m⟩ := (mem_above hp).1 m
    simp only [frob_iff hp m, Hecke.mem_ofNorm]
    by_cases e : (P.under (𝓞 F)).absNorm = p
    swap; simp [e]
    have : P.LiesOver (.span {(p : ℤ)}) := (Ideal.liesOver_span_iff max.ne_top (Nat.prime_iff_prime_int.1 hp)).2 (by simpa)
    have := (Ideal.pow_inertiaDeg p P).trans (Ideal.absNorm_pow_inertiaDeg (P.under (𝓞 F)) P).symm
    rw [e] at this
    simp only [e, true_and, ite_true, Nat.pow_right_injective hp.two_le this, mul_ite, mul_zero]
    rw [← sum_filter, sum_congr rfl fun g k => congrArg (· * _) (h P g max e (mem_filter.1 k).2).symm, sum_const, card_frob]
    simp; ring
  rw [← sum_fiberwise_eq_sum_filter, mul_sum]
  refine sum_congr rfl fun 𝔭 m => ?_
  obtain rfl := Hecke.mem_ofNorm.1 m
  have := (Ideal.isPrime_of_irreducible_absNorm hp).isMaximal (mt Ideal.absNorm_eq_zero_iff.2 hp.ne_zero)
  rw [sum_congr rfl fun P k => by rw [(mem_filter.1 k).2], ← sum_mul, ← Nat.cast_sum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.sum_ramification_inertia_eq_card 𝔭 (𝓞 K)]
  congr 2
  refine sum_subtype _ (fun P => ?_) _
  rw [mem_filter, mem_above hp]
  exact ⟨fun k => ⟨k.1.1.isPrime, ⟨k.2.symm⟩⟩, fun ⟨_, o⟩ =>
    ⟨⟨.of_liesOver_isMaximal P 𝔭, by simpa using (P.mem_of_liesOver 𝔭 _).1 𝔭.absNorm_mem⟩, o.1.symm⟩⟩

variable (F K) in
theorem sum_frobWeight_one (hp : p.Prime) : ∑ g : Gal(K/F), frobWeight (K := K) (g • ·) p = finrank F K * (1 : Hecke F).coeff p := by
  simpa [Hecke.coeff] using sum_frobWeight (K := K) hp (1 : Hecke F).χ 1 fun P _ _ _ _ => Hecke.one_χ (NeZero.ne _)

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/LFunctions/GammaKernel.lean
section
noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Units dirichletUnitTheorem Complex MeasureTheory HeckeCharacters₂
open scoped Classical Real

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {s : ℂ}

def join (y : ℝ) (h : logSpace K) (v : InfinitePlace K) : ℝ := if e : v = w₀ then y - ∑ w, h w else h ⟨v, e⟩

def res : (InfinitePlace K → ℝ) →+ logSpace K := .mk' (fun x w => x w) fun _ _ => rfl

@[simp] theorem join_zero (y) (h : logSpace K) : join y h w₀ = y - ∑ w, h w := by simp [join]
@[simp] theorem join_val (y) (h : logSpace K) (w : {w : InfinitePlace K // w ≠ w₀}) : join y h w = h w := by simp [join, w.2]
@[simp] theorem res_join (y) (h : logSpace K) : res (join y h) = h := funext (join_val y h)
@[simp] theorem sum_join (y) (h : logSpace K) : ∑ v, join y h v = y := by simp [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ (K := K))]

theorem join_res (x : InfinitePlace K → ℝ) : join (∑ v, x v) (res x) = x := by
  ext v; rw [join]; split_ifs with e
  · simp [Fintype.sum_eq_add_sum_subtype_ne x w₀, res, e]
  · rfl

def bump (v : InfinitePlace K) (s : ℂ) (x : ℝ) : ℂ := exp ((s + ψ.shift v) * x - (π * v.mult * Real.exp (2 / v.mult * x) : ℝ))

theorem continuous_bump (v s) : Continuous (ψ.bump v s) := by unfold bump; fun_prop

theorem bell_one (s : ℂ) (y : ℝ) (h : logSpace K) :
    exp (s * y) * ψ.bell (join y h) 1 = ψ.bump w₀ s (y - ∑ w, h w) * ∏ w : {w // w ≠ w₀}, ψ.bump w s (h w) := by
  suffices ∀ x, exp (s * (∑ v, x v : ℝ)) * ψ.bell x 1 = ∏ v, ψ.bump v s (x v) by
    simpa only [sum_join, Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ (K := K)), join_zero, join_val] using this (join y h)
  intro x
  simp only [bell, Harmonic.bell, ofReal_sum, Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [map_one, mul_one, radius, bump, shift, harmonic]; push_cast
  simp only [← exp_nat_mul, ← exp_add]; push_cast; ring_nf

theorem shift_re (v) : 0 ≤ (ψ.shift v).re := by simp [shift]; positivity

def gammaAt (v : InfinitePlace K) (s : ℂ) : ℂ := ∏ i ∈ .range v.mult, Gammaℝ (s + (ψ.shift v + i))

def gamma (s : ℂ) : ℂ := ∏ v, ψ.gammaAt v s

theorem gammaAt_ne_zero (v) (h : 0 < s.re) : ψ.gammaAt v s ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => Gammaℝ_ne_zero_of_re_pos (by have := ψ.shift_re v; simp; positivity)

theorem integral_bump (v) (h : 0 < s.re) : ∫ x, ψ.bump v s x = ψ.gammaAt v s / 2 := by
  have key {z : ℂ} {r : ℝ} (hz : 0 < z.re) (hr : 0 < r) : ∫ x : ℝ, exp (z * x - (r * Real.exp x : ℝ)) = r ^ (-z) * Gamma z := by
    have := integral_cpow_mul_exp_neg_mul_Ioi hz hr
    rw [one_div, inv_cpow_ofReal_nonneg hr.le, ← cpow_neg, ← Real.range_exp, ← Set.image_univ,
      integral_image_eq_integral_abs_deriv_smul .univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
        Real.exp_injective.injOn] at this
    rw [← this, Measure.restrict_univ]; congr 1; ext x
    rw [ofReal_cpow_eq (Real.exp_pos x)]; simp [← exp_add]; ring_nf
  have pos : 0 < (s + ψ.shift v).re := add_pos_of_pos_of_nonneg h (ψ.shift_re v)
  obtain e | e : v.mult = 1 ∨ v.mult = 2 := by unfold InfinitePlace.mult; split_ifs <;> simp
  · have := Measure.integral_comp_mul_left (fun x : ℝ => exp ((s + ψ.shift v) / 2 * x - (π * Real.exp x : ℝ))) 2
    rw [key (by simpa using pos) Real.pi_pos] at this
    convert this using 1
    · apply integral_congr_ae
      filter_upwards with x
      simp only [bump, e]; push_cast; norm_num; ring_nf
    · simp [gammaAt, e, Gammaℝ_def]; ring_nf
  · convert key pos Real.two_pi_pos using 1
    · simp [bump, e, mul_comm]
    · simp [gammaAt, e, Finset.prod_range_succ, ← add_assoc, Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def]; ring

theorem integrable_bump (v) (h : 0 < s.re) : Integrable (ψ.bump v s) :=
  .of_integral_ne_zero (by simpa [ψ.integral_bump v h] using ψ.gammaAt_ne_zero v h)

theorem bump_le (v) (h : 0 < s.re) : ∃ C, ∀ x, ‖ψ.bump v s x‖ ≤ C := by
  have pos : 0 < (s + ψ.shift v).re := add_pos_of_pos_of_nonneg h (ψ.shift_re v)
  have m : (0 : ℝ) < v.mult := mod_cast v.mult_pos
  obtain ⟨a, e⟩ : ∃ a, (s + ψ.shift v).re = 2 * π * Real.exp a :=
    ⟨_, by rw [Real.exp_log (div_pos pos Real.two_pi_pos), mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  refine ⟨Real.exp (π * v.mult * Real.exp a * (a - 1)), fun x => ?_⟩
  rw [bump, norm_exp, Real.exp_le_exp, sub_re, re_mul_ofReal, ofReal_re, e]
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 / v.mult * x - a)) (by positivity : 0 ≤ π * v.mult * Real.exp a)
  rw [mul_assoc _ (Real.exp a) (Real.exp _), ← Real.exp_add, add_sub_cancel] at this
  linear_combination this - π * Real.exp a * x * mul_div_cancel₀ 2 m.ne'

theorem integrable_bumps (h : 0 < s.re) : Integrable fun x : logSpace K => ∏ w : {w // w ≠ w₀}, ψ.bump w s (x w) :=
  .fintype_prod fun w => ψ.integrable_bump w.1 h

theorem continuous_bell (a : K) : Continuous fun z : ℝ × logSpace K => ψ.bell (join z.1 z.2) a := by
  have this (v) : Continuous fun z : ℝ × logSpace K => join z.1 z.2 v := by unfold join; split_ifs <;> fun_prop
  have c : Continuous (ψ.bell · a) := by unfold bell Harmonic.bell radius; fun_prop
  exact c.comp (continuous_pi this)

theorem bell_le {σ : ℝ} (h : 0 < σ) : ∃ G : logSpace K → ℝ, Integrable G ∧
    ∀ y x, ‖ψ.bell (join y x) 1‖ ≤ G x * Real.exp (-σ * y) := by
  obtain ⟨C, k⟩ := ψ.bump_le (s := σ) w₀ h
  refine ⟨_, (ψ.integrable_bumps (s := σ) h).norm.const_mul C, fun y x => ?_⟩
  rw [neg_mul, Real.exp_neg, le_mul_inv_iff₀' (Real.exp_pos _)]
  simpa [norm_exp, -norm_prod] using (congrArg (‖·‖) (ψ.bell_one σ y x)).trans_le (norm_mul_le_of_le (k _) le_rfl)

def kernel (y : ℝ) : ℂ := ∫ x : logSpace K, ψ.bell (join y x) 1

theorem decays_kernel {σ : ℝ} (h : 0 < σ) : Decays ψ.kernel σ := by
  obtain ⟨G, i, k⟩ := ψ.bell_le h
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, _, fun y =>
    (norm_integral_le_of_norm_le (i.mul_const _) (.of_forall (k y))).trans_eq (integral_mul_const ..)⟩
  have c : ContinuousAt (fun y => Real.exp (-σ * y)) y := by fun_prop
  exact continuousAt_of_dominated (.of_forall fun y => ((ψ.continuous_bell 1).comp (.prodMk_right y)).aestronglyMeasurable)
    ((c.eventually_le_const (lt_add_one _)).mono fun z m => .of_forall fun x =>
      (k z x).trans (mul_le_mul (le_abs_self _) m (by positivity) (abs_nonneg _))) (i.abs.mul_const _)
    (.of_forall fun x => ((ψ.continuous_bell 1).comp (.prodMk_left x)).continuousAt)

theorem lap_kernel (h : 0 < s.re) : lap ψ.kernel s = ψ.gamma s / 2 ^ Fintype.card (InfinitePlace K) := by
  simp only [lap, kernel, ← integral_const_mul, bell_one]
  rw [integral_integral_swap]
  · simp only [integral_mul_const, integral_sub_right_eq_self (ψ.bump w₀ s), integral_const_mul]
    rw [integral_fintype_prod_volume_eq_prod, ← Fintype.prod_eq_mul_prod_subtype_ne fun v => ∫ x, ψ.bump v s x]
    simp [ψ.integral_bump _ h, gamma]
  refine (integrable_prod_iff' (Continuous.aestronglyMeasurable (by (have mathRule0 := @GaussianFoundations.Statement.Hecke.continuous_bump; fun_prop)))).2
    ⟨.of_forall fun x => ?_, ?_⟩
  · simp only [Function.uncurry]
    exact ((ψ.integrable_bump w₀ h).comp_sub_right (∑ w, x w)).mul_const _
  simp only [Function.uncurry, norm_mul, integral_mul_const, integral_sub_right_eq_self (‖ψ.bump w₀ s ·‖)]
  exact (ψ.integrable_bumps h).norm.const_mul _

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/LFunctions/Unfolding.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]

theorem hasSum_pairs {B C : Type*} {f : B × C → V} {n : B × C → ℝ} {N : B → ℝ} {S : B → V} (le : ∀ i, ‖f i‖ ≤ n i)
    (a : ∀ b, HasSum (fun c => n (b, c)) (N b)) (s : Summable N) (h : ∀ b, HasSum (fun c => f (b, c)) (S b)) :
    HasSum f (∑' b, S b) := by
  have := (((summable_prod_of_nonneg fun i => (norm_nonneg _).trans (le i)).2
    ⟨fun b => (a b).summable, s.congr fun b => (a b).tsum_eq.symm⟩).of_norm_bounded le).hasSum
  rwa [(this.prod_fiberwise h).tsum_eq]

omit [CompleteSpace V] in
theorem hasSum_punctured {I A : Type*} {j : I → A} {a : A} (inj : Function.Injective j) (r : Set.range j = {a}ᶜ) {f : A → V}
    {S} (h : HasSum (fun i => f (j i)) S) : HasSum f (f a + S) := by
  have := inj.hasSum_range_iff.2 h
  rw [r] at this
  exact (hasSum_singleton a f).add_compl this

variable {E Λ : Type*} [NormedAddCommGroup E] [Countable Λ] [MeasurableSpace E] [BorelSpace E] {e : Λ → E} {D : Set E}
  {μ : Measure E} [μ.IsAddRightInvariant]

set_option maxHeartbeats 2400000 in
theorem Tiles.hasSum_copies [NormedSpace ℝ V] (h : Tiles e D) (T : Type*) [Finite T] {g : E → V} (i : Integrable g μ) :
    HasSum (fun n : T × Λ => ∫ x in D, g (x + e n.2) ∂μ) (Nat.card T • ∫ x, g x ∂μ) := by
  rw [← tsum_const]
  refine hasSum_pairs (n := fun n => ∫ x in D, ‖g (x + e n.2)‖ ∂μ) (N := fun _ => ∫ x, ‖g x‖ ∂μ)
    (fun _ => norm_integral_le_integral_norm _) (fun _ => ?_) .of_finite fun _ => ?_ <;> dsimp only
  exacts [h.hasSum i.norm, h.hasSum i]

set_option maxHeartbeats 2400000 in
theorem Tiles.hasSum_family [NormedSpace ℝ V] (h : Tiles e D) (T : Type*) [Finite T] {B : Type*} {g : B → E → V}
    (i : ∀ b, Integrable (g b) μ) (s : Summable fun b => ∫ x, ‖g b x‖ ∂μ) :
    HasSum (fun n : B × T × Λ => ∫ x in D, g n.1 (x + e n.2.2) ∂μ) (∑' b, Nat.card T • ∫ x, g b x ∂μ) := by
  refine hasSum_pairs (n := fun n => ∫ x in D, ‖g n.1 (x + e n.2.2)‖ ∂μ) (fun _ => norm_integral_le_integral_norm _)
    (fun b => ?_) (s.const_smul (Nat.card T)) fun b => ?_ <;> dsimp only
  exacts [h.hasSum_copies T (i b).norm, h.hasSum_copies T (i b)]

omit [μ.IsAddRightInvariant] in
theorem Tiles.reflect [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {L : AddSubgroup E} [Countable L]
    (h : Tiles (Subtype.val : L → E) D) {g : E → ℂ} (p : ∀ l ∈ L, ∀ x, g (x + l) = g x) (c : E) :
    ∫ x in D, g (c - x) ∂μ = ∫ x in D, g x ∂μ := by
  have a : IsAddFundamentalDomain L D μ := .mk' h.1.nullMeasurableSet fun x =>
    ((Equiv.neg L).existsUnique_congr fun l => by simp [AddSubgroup.vadd_def, neg_add_eq_sub]).1 (h.2 x)
  have b : IsAddFundamentalDomain L ((c - ·) ⁻¹' D) μ := .mk' (measurable_id.const_sub c h.1).nullMeasurableSet fun x => by
    simpa [AddSubgroup.vadd_def, sub_add_eq_sub_sub_swap] using h.2 (c - x)
  rw [a.setIntegral_eq b (f := g) fun l x => (add_comm x l ▸ p l l.2 x :),
    ← (μ.measurePreserving_sub_left c).setIntegral_preimage_emb (measurableEmbedding_subLeft c) g]
  simp [Set.preimage_preimage]

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField Units dirichletUnitTheorem Complex ComplexConjugate MeasureTheory HeckeCharacters₂ Ideal
open ClassGroup (mk0)
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {D : Set (logSpace K)} {a : 𝓞 K} {𝔞 : Ideal (𝓞 K)}

variable (K) in
theorem exists_tile : ∃ D, Tiles (Subtype.val : unitLattice K → _) D ∧ Bornology.IsBounded D := by
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ
  refine ⟨_, ⟨ZSpan.fundamentalDomain_measurableSet b, fun x => ?_⟩, ZSpan.fundamentalDomain_isBounded b⟩
  have := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  rw [Module.Basis.ofZLatticeBasis_span] at this
  exact ((Equiv.neg _).existsUnique_congr fun l => by simp [Submodule.vadd_def, add_comm]).1 this

theorem sum_log_eq_log_absNorm (h : a ≠ 0) : ∑ v, lg (a : K) v = Real.log (span {a}).absNorm := by
  rw [← Rat.cast_natCast, absNorm_span, ← InfinitePlace.prod_eq_abs_norm, Real.log_prod (by simp [h])]
  simp [lg]

theorem join_add (h : a ≠ 0) (y x) :
    join y x + lg (a : K) = join (y + Real.log (span {a}).absNorm) (x + res (lg (a : K))) := by
  rw [← join_res (join y x + _)]; simp only [Pi.add_apply, Finset.sum_add_distrib, sum_join, sum_log_eq_log_absNorm h, map_add, res_join]

theorem join_unit (u : (𝓞 K)ˣ) (y x) : join y x + lg (u.1 : K) = join y (x + logEmbedding K (.ofMul u)) := by
  rw [join_add u.ne_zero, span_singleton_eq_top.2 u.isUnit]; simp only [absNorm_top, Nat.cast_one, Real.log_one, add_zero]; rfl

theorem summand_mul (h : a ≠ 0) (x) (b : 𝓞 K) :
    ψ.fin (a * b) * ψ.bell x (a * b :) = ψ.χ (span {a}) * (ψ.fin b * ψ.bell (x + lg (a : K)) b) := by
  rw [← ψ.fin_mul_arch h, fin_mul]; push_cast; rw [ψ.bell_mul x (by simpa using h)]; ring

theorem theta_periodic (𝔞 y) (l) (m : l ∈ unitLattice K) (x) : ψ.theta 𝔞 (join y (x + l)) = ψ.theta 𝔞 (join y x) := by
  obtain ⟨u, rfl⟩ : ∃ u, logEmbedding K (.ofMul u) = l := m.imp fun _ => And.right
  refine .trans (tsum_congr fun b => ?_) ((MulAction.toPerm u : Equiv.Perm 𝔞).tsum_eq _)
  refine .trans ?_ (ψ.summand_mul u.ne_zero _ b).symm
  rw [join_unit, span_singleton_eq_top.2 u.isUnit, χ_top, one_mul]

theorem summable_exp {s : ℂ} (h : 1 < s.re) : Summable fun 𝔞 => ψ.χ 𝔞 * exp (-s * Real.log 𝔞.absNorm) :=
  (ψ.summable_term h).congr fun _ => ψ.term_eq

theorem summable_abs {σ : ℝ} (h : 1 < σ) : Summable fun 𝔞 => ‖ψ.χ 𝔞‖ * Real.exp (-σ * Real.log 𝔞.absNorm) :=
  (ψ.summable_exp (s := σ) h).norm.congr fun _ => by simp only [norm_mul, norm_exp, re_mul_ofReal, neg_re, ofReal_re]

variable (T : Tiles (Subtype.val : unitLattice K → _) D)
include T

theorem integral_theta (bd : Bornology.IsBounded D) (𝔞 : (Ideal (𝓞 K))⁰) (y : ℝ) :
    ∫ x in D, ψ.theta 𝔞 (join y x) = (∫ x in D, ψ.fin 0 * ψ.bell (join y x) 0) + ψ.χ 𝔞 * Nat.card (torsion K) *
      ∑' 𝔟 : mk0 ⁻¹' {(mk0 𝔞)⁻¹}, ψ.χ 𝔟 * ψ.kernel (y + Real.log 𝔞.1.absNorm + Real.log 𝔟.1.1.absNorm) := by
  let B := mk0 ⁻¹' {(mk0 𝔞)⁻¹}
  choose gen ne e using fun 𝔟 : B => ClassGroup.mk0_eq_mk0_inv_iff.1 𝔟.2
  choose sec hs using fun l : unitLattice K => show ∃ u, logEmbedding K (.ofMul u) = l from l.2.imp fun _ => And.right
  let u (i : torsion K × unitLattice K) : (𝓞 K)ˣ := i.1 * sec i.2
  have lu (i) : logEmbedding K (.ofMul (u i)) = i.2 := by simp [u, hs, logEmbedding_eq_zero_iff.2 i.1.2]
  have sp (i : B × _) : span {gen i.1 * u i.2} = i.1 * 𝔞 := by rw [span_singleton_mul_right_unit (u _).isUnit, e]
  let j (i : B × _) : 𝔞.1 := ⟨gen i.1 * u i.2, le_of_dvd (Dvd.intro_left _ (sp i).symm) (mem_span_singleton_self _)⟩
  have inj : Function.Injective j := by
    rintro ⟨b, i⟩ ⟨c, k⟩ h
    have h : gen b * u i = gen c * u k := congrArg Subtype.val h
    obtain rfl : b = c := Subtype.ext (Subtype.ext (mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero 𝔞)
      ((sp (b, i)).symm.trans (h ▸ sp (c, k)))))
    have h := Units.ext (mul_left_cancel₀ (ne b) h)
    have : i.2 = k.2 := Subtype.ext (by rw [← lu, h, lu])
    exact congrArg _ (Prod.ext (by simpa [u, this] using h) this)
  have r : Set.range j = {0}ᶜ := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun i => by simp [j, ne]) fun a h => ?_
    have h : a.1 ≠ 0 := by simpa using h
    obtain ⟨𝔟, f⟩ := exists_eq_mul_left_of_dvd (dvd_span_singleton.2 a.2)
    let b : B := ⟨⟨𝔟, mem_nonZeroDivisors_of_ne_zero (ne_bot_of_mul f.symm h).1⟩, ClassGroup.mk0_eq_mk0_inv_iff.2 ⟨_, h, f.symm⟩⟩
    obtain ⟨w, k⟩ := span_singleton_eq_span_singleton.1 ((e b).symm.trans f.symm)
    let l : unitLattice K := ⟨logEmbedding K (.ofMul w), _, trivial, rfl⟩
    exact ⟨⟨b, ⟨w / sec l, logEmbedding_eq_zero_iff.1 (by simp [hs, l])⟩, l⟩, by simp only [j, u, div_mul_cancel, k]⟩
  let g (b : B) (x) := ψ.χ 𝔞 * (ψ.χ b * ψ.bell (join (y + Real.log 𝔞.1.absNorm + Real.log b.1.1.absNorm) x) 1)
  let g' (b : B) (x) := g b (x + res (lg (gen b : K)))
  have val (i x) : ψ.fin (j i) * ψ.bell (join y x) (j i).1 = g' i.1 (x + i.2.2) := by
    rw [show (j i).1 = u i.2 * (gen i.1 * 1) by simp [j, mul_comm], ψ.summand_mul (u _).ne_zero, ψ.summand_mul (ne _),
      join_unit, lu, join_add (ne _), ← e, span_singleton_eq_top.2 (u _).isUnit, map_mul, map_mul, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 (absNorm_ne_zero_of_nonZeroDivisors _))
        (Nat.cast_ne_zero.2 (absNorm_ne_zero_of_nonZeroDivisors _))]
    simp only [g', g, χ_top, fin_one, map_one]; ring_nf
  obtain ⟨G, iG, le⟩ := ψ.bell_le two_pos
  have le (b x) : ‖g b x‖ ≤ ‖ψ.χ 𝔞‖ * Real.exp (-2 * (y + Real.log 𝔞.1.absNorm)) *
      (‖ψ.χ b‖ * Real.exp (-2 * Real.log b.1.1.absNorm)) * G x :=
    (norm_mul_le_of_le le_rfl (norm_mul_le_of_le le_rfl (le ..))).trans_eq (by rw [mul_add, Real.exp_add]; ring)
  have i (b) : Integrable (g' b) := Integrable.comp_add_right ((iG.const_mul _).mono'
    ((((ψ.continuous_bell 1).comp (.prodMk_right _)).aestronglyMeasurable.const_mul _).const_mul _) (.of_forall (le b))) _
  have s : Summable fun b => ∫ x, ‖g' b x‖ := by
    have S := (ψ.summable_abs one_lt_two).comp_injective (i := fun b : B => b.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    refine ((S.mul_left (‖ψ.χ 𝔞‖ * Real.exp (-2 * (y + Real.log 𝔞.1.absNorm)))).mul_right (∫ x, G x)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun b => ?_
    rw [← integral_const_mul]
    exact (integral_add_right_eq_self (‖g b ·‖) _).trans_le
      (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (iG.const_mul _) (.of_forall (le b)))
  have A := hasSum_punctured (f := fun a : 𝔞.1 => ∫ x in D, ψ.fin a * ψ.bell (join y x) a.1) inj r
    ((T.hasSum_family (torsion K) i s).congr_fun fun i => by simp only [val])
  have N := hasSum_punctured (f := fun a : 𝔞.1 => ∫ x in D, ‖ψ.fin a * ψ.bell (join y x) a.1‖) inj r
    ((T.hasSum_family (torsion K) (fun b => (i b).norm) (by simpa only [norm_norm] using s)).congr_fun fun i => by simp only [val])
  have : Countable (𝓞 K) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  refine ((hasSum_integral_of_summable_integral_norm (fun a => ?_) N.summable).unique A).trans ?_
  · exact ((((ψ.continuous_bell _).comp (.prodMk_right y)).continuousOn.integrableOn_compact bd.isCompact_closure).mono_set
      subset_closure).const_mul _
  simp only [g', integral_add_right_eq_self (g _), ← tsum_mul_left]
  congr 2; ext b; simp only [g, integral_const_mul, kernel]; ring

theorem integral_reflect {g : logSpace K → ℂ} (p : ∀ l ∈ unitLattice K, ∀ x, g (x + l) = g x) (c) :
    ∫ x in D, g (c - x) = ∫ x in D, g x :=
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  Tiles.reflect (L := (unitLattice K).toAddSubgroup) T p c

omit T in
theorem bell_zero (t : ψ.t w₀ = 0) (y x) : ψ.bell (join y x) 0 = ψ.bell (join 0 x) 0 := by
  simp [bell, Harmonic.bell, Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ (K := K)), t]

theorem constant_eq (t : ψ.t w₀ = 0) (h : a ≠ 0) :
    ψ.χ (span {a}) * ∫ x in D, ψ.fin 0 * ψ.bell (join 0 x) 0 = ∫ x in D, ψ.fin 0 * ψ.bell (join 0 x) 0 := by
  let Z (x) := ψ.fin 0 * ψ.bell (join 0 x) 0
  have e {a : 𝓞 K} (h : a ≠ 0) (x) : Z x = ψ.χ (span {a}) * Z (x + res (lg (a : K))) := by
    have := ψ.summand_mul h (join 0 x) 0
    rwa [mul_zero, join_add h, show ((0 : 𝓞 K) : K) = 0 from rfl, ψ.bell_zero t (_ + _)] at this
  have R := integral_reflect T (g := Z) fun l m x => by
    obtain ⟨u, rfl⟩ : ∃ u, logEmbedding K (.ofMul u) = l := m.imp fun _ => And.right
    rw [e u.ne_zero x, span_singleton_eq_top.2 u.isUnit, χ_top, one_mul]; rfl
  refine .trans ?_ (R 0)
  rw [← R (res (lg (a : K))), ← integral_const_mul]
  congr; ext x; rw [e h (0 - x), zero_sub, neg_add_eq_sub]

omit T

def smooth (y : ℝ) : ℂ := ∑' 𝔟 : Ideal (𝓞 K), ψ.χ 𝔟 * ψ.kernel (y + Real.log 𝔟.absNorm)

theorem exists_classes (t : ψ.t w₀ = 0) : ∃ (D : Set (logSpace K)) (c : ℂ), Tiles (Subtype.val : unitLattice K → _) D ∧
    (c ≠ 0 → ψ.IsPower 0 ∧ ψ.order w₀ = 0) ∧ ∀ r : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰, (∀ i, IsCoprime (r i).1 ψ.𝔪) →
      Function.Bijective (mk0 ∘ r) → ∀ y, ∑ i, conj (ψ.χ (r i)) *
        ∫ x in D, ψ.theta (r i) (join (y - Real.log (r i).1.absNorm) x) = Nat.card (torsion K) * (c + ψ.smooth y) := by
  obtain ⟨D, T, bd⟩ := exists_tile K
  let c := ∫ x in D, ψ.fin 0 * ψ.bell (join 0 x) 0
  have w : (Nat.card (torsion K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨D, (if ψ.IsPower 0 then ∑ _i : ClassGroup (𝓞 K), c else 0) / Nat.card (torsion K), T, fun h => ?_, fun r cop bij y => ?_⟩
  · contrapose! h
    refine div_eq_zero_iff.2 (.inl (ite_eq_right_iff.2 fun p => ?_))
    have this (x) : ψ.bell x 0 = 0 := mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [harmonic, h p]))
    simp [c, this]
  have ne (i) : (r i).1 ≠ ⊥ := nonZeroDivisors.coe_ne_zero _
  have u (i) : conj (ψ.χ (r i)) * ψ.χ (r i) = 1 := by simp [conj_mul', ψ.norm_eq _ (ne i) (cop i)]
  simp only [ψ.integral_theta T bd, sub_add_cancel, ψ.bell_zero t (_ - _), mul_add, Finset.sum_add_distrib, mul_div_cancel₀ _ w]
  congr 1
  · split_ifs with p
    · exact Finset.sum_congr rfl fun i _ => by simp [p _ (ne i) (cop i), c]
    contrapose! p
    intro 𝔟 hb _
    let b : (Ideal (𝓞 K))⁰ := ⟨𝔟, mem_nonZeroDivisors_of_ne_zero hb⟩
    have key (b : (Ideal (𝓞 K))⁰) : ∑ i, conj (ψ.χ (r i)) * c = ψ.χ b * ∑ i, ψ.χ (r i) * c := by
      let e := Equiv.ofBijective _ bij
      let f := e.trans ((Equiv.mulRight (mk0 b)).trans ((Equiv.inv _).trans e.symm))
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv f _ _ fun i => ?_
      obtain ⟨a, h, k⟩ := (ClassGroup.mk0_eq_mk0_inv_iff (I := r (f i)) (J := r i * b)).1 ((e.apply_symm_apply _).trans (by simp [e]))
      have : _ * c = c := ψ.constant_eq T t h
      simp only [← k, Submonoid.coe_mul, map_mul] at this
      linear_combination -conj (ψ.χ (r i)) * this + ψ.χ b * ψ.χ (r (f i)) * c * u i
    have k := key 1
    rw [Submonoid.coe_one, map_one, one_mul] at k
    exact ((mul_eq_right₀ p).1 (k ▸ (key b).symm)).trans (cpow_zero _).symm
  simp only [← mul_assoc, u, one_mul, ← Finset.mul_sum]
  have := ((Subtype.val_injective (p := (· ∈ (Ideal (𝓞 K))⁰)).hasSum_iff fun 𝔟 h => by
    simp [show 𝔟 = ⊥ by simpa using h]).2
    ((ψ.decays_kernel two_pos).summable (ψ.summable_abs one_lt_two) y).hasSum).tsum_fiberwise mk0
  exact congrArg _ (((inv_bijective.comp bij).sum_comp _).trans ((hasSum_fintype _).unique this) :)

theorem level_pos : 0 < ψ.level := mul_pos (Int.natAbs_pos.2 (discr_ne_zero K)) ψ.absNorm_pos

theorem smooth_law (p : ψ.Primitive) (t : ψ.t w₀ = 0) : ∃ W c : ℂ, (c ≠ 0 → ψ.IsPower 0 ∧ ψ.order w₀ = 0) ∧
    ∀ y : ℝ, c + ψ.smooth y = W / Real.exp y * conj (c + ψ.smooth (-y - Real.log ψ.level)) := by
  obtain ⟨W, law⟩ := ψ.theta_law p
  obtain ⟨D, c, T, pole, H⟩ := ψ.exists_classes t
  have ex (𝔞 : (Ideal (𝓞 K))⁰) : ∃ 𝔟 : (Ideal (𝓞 K))⁰, IsCoprime 𝔟.1 ψ.𝔪 ∧ mk0 𝔞 = (mk0 𝔟)⁻¹ := by
    obtain ⟨a, 𝔟, h, -, c, e⟩ := exists_partner (nonZeroDivisors.coe_ne_zero 𝔞) (coprime_top _) ψ.ne_bot le_top
    exact ⟨⟨𝔟, mem_nonZeroDivisors_of_ne_zero (ne_bot_of_mul e h).2⟩, c, ClassGroup.mk0_eq_mk0_inv_iff.2 ⟨a, h, e⟩⟩
  choose i cop e using ex
  have N : (ψ.𝔪 * diff K).absNorm = ψ.level := by rw [map_mul, absNorm_differentIdeal K, level, mul_comm]
  let q : (Ideal (𝓞 K))⁰ := ⟨ψ.𝔪 * diff K, absNorm_pos_iff_mem_nonZeroDivisors.1 (N ▸ ψ.level_pos)⟩
  obtain ⟨r, rc, re⟩ : ∃ r : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰, (∀ k, IsCoprime (r k).1 ψ.𝔪) ∧ ∀ k, mk0 (r k) = k :=
    ⟨fun k => i (Function.surjInv ClassGroup.mk0_surjective k⁻¹), fun _ => cop _, fun k => inv_injective <| by
      rw [← e, Function.surjInv_eq ClassGroup.mk0_surjective]⟩
  have H' := H (fun k => i (q * r k)) (fun _ => cop _) (Finite.injective_iff_bijective.1 fun a b h => by
    simpa [← e, re] using congrArg (·⁻¹) h)
  refine ⟨W, c, pole, fun y => mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := torsion K)).ne') ?_⟩
  rw [← H r rc (by simp [Function.comp_def, re]), mul_left_comm, ← conj_natCast, ← map_mul, ← H',
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨δ, h, f⟩ := ClassGroup.mk0_eq_mk0_inv_iff.1 (e (q * r k))
  have pos (𝔞 : (Ideal (𝓞 K))⁰) : (0 : ℝ) < 𝔞.1.absNorm := mod_cast absNorm_pos_of_nonZeroDivisors 𝔞
  have j (x) : -join (y - Real.log (r k).1.absNorm) x - lg (δ : K) =
      join (-y - Real.log ψ.level - Real.log (i (q * r k)).1.absNorm) (-res (lg (δ : K)) - x) := by
    rw [← join_res (-_ - _)]
    simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_join, sum_log_eq_log_absNorm h, map_sub, map_neg,
      res_join, ← f, Submonoid.coe_mul, map_mul, Nat.cast_mul]
    rw [Real.log_mul (mul_pos (pos _) (pos _)).ne' (pos _).ne', Real.log_mul (pos _).ne' (pos _).ne', N]
    congr 1 <;> abel
  have L (x) : ψ.theta _ _ = _ := (law h ((mul_assoc ..).symm.trans f) (rc k) (cop _) (join (y - Real.log (r k).1.absNorm) x)).tsum_eq
  simp only [L, j, sum_join, integral_div, integral_const_mul, integral_conj, Real.exp_sub, Real.exp_log (pos _)]
  rw [integral_reflect T (g := fun x => ψ.theta _ (join _ x)) (ψ.theta_periodic _ _), map_mul, conj_conj,
    ← inv_eq_conj (ψ.norm_eq _ (nonZeroDivisors.coe_ne_zero _) (rc k))]
  have := ψ.ne_zero_iff.2 ⟨nonZeroDivisors.coe_ne_zero _, rc k⟩
  have : ((r k).1.absNorm : ℂ) ≠ 0 := mod_cast (pos _).ne'
  push_cast; field_simp

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/LFunctions/FunctionalEquation.lean
section
noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Complex ComplexConjugate MeasureTheory HeckeCharacters₂
open Units.dirichletUnitTheorem (w₀)

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {s : ℂ}

def factor (s : ℂ) : ℂ := exp (Real.log ψ.level / 2 * s) * ψ.gamma s

theorem gamma_ne_zero (h : 0 < s.re) : ψ.gamma s ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => ψ.gammaAt_ne_zero v h

theorem factor_ne_zero (h : 0 < s.re) : ψ.factor s ≠ 0 := mul_ne_zero (exp_ne_zero _) (ψ.gamma_ne_zero h)

structure IsXi (m : ℕ) (τ : ℝ) (ξ : ℂ → ℂ) : Prop where
  le : m ≤ 1
  power : m ≠ 0 → ψ.IsPower (τ * I) ∧ ∃ v, τ * I + ψ.shift v = 0
  entire : Differentiable ℂ ξ
  growth (b : ℝ) : ∃ C, ∀ s : ℂ, |s.re| ≤ b → ‖ξ s‖ ≤ C * (1 + ‖s - τ * I‖) ^ 2
  symm : ∃ ε, ∀ s, ξ s = ε * conj (ξ (1 - conj s))
  eq {s : ℂ} : 1 < s.re → ξ s = ((s - τ * I) * (s - τ * I - 1)) ^ m * (ψ.factor s * ψ.series s)

theorem exists_xi_zero (p : ψ.Primitive) (t : ψ.t w₀ = 0) : ∃ m ξ, ψ.IsXi m 0 ξ := by
  obtain ⟨W, c, pole, law⟩ := ψ.smooth_law p t
  generalize he : W * exp (Real.log ψ.level / 2) = ε
  obtain ⟨M, dM, bM, eq⟩ := riemann (f := fun y => ψ.smooth (y + -(Real.log ψ.level / 2))) (ε := ε) (c := c)
    (fun σ h => ((ψ.decays_kernel (zero_lt_one.trans h)).tsum (ψ.summable_abs h)).add _) fun y => by
      rw [law, ← he, ← neg_add, Real.exp_neg, ofReal_inv, div_inv_eq_mul, Real.exp_add]; push_cast; ring_nf
  have : Countable (Ideal (𝓞 K)) := Set.countable_univ_iff.1
    ((Set.countable_iUnion fun n => (ofNorm K n).countable_toSet).mono fun _ _ => by simp)
  let r : ℂ := 2 ^ Fintype.card (InfinitePlace K)
  let Λ (s) := M s + ε * conj (M (1 - conj s))
  have eq {s : ℂ} (h : 1 < s.re) : ψ.factor s * ψ.series s = r * (Λ s + ε * conj c / (s - 1) - c / s) := by
    have k := ψ.lap_kernel (zero_lt_one.trans h)
    have l : lap ψ.smooth s = _ := hasSum_lap (.of_integral_ne_zero (k.trans_ne (by simpa using ψ.gamma_ne_zero (zero_lt_one.trans h))))
      (ψ.summable_exp h)
    rw [← eq s h, lap_add, l, k, factor, series]
    simp only [← term_eq, r]; push_cast; field_simp
  have one : ε * conj ε = 1 := by
    by_contra n
    have z (y) : c + ψ.smooth y = 0 := by
      have := law y
      rw [law (-y - _), show -(-y - Real.log ψ.level) - Real.log ψ.level = y by ring, map_mul, conj_conj, ← mul_assoc] at this
      refine (mul_left_eq_self₀.1 this.symm).resolve_left fun e => n (.trans ?_ e)
      simp only [← he, map_mul, map_div₀, conj_ofReal, ← exp_conj, map_ofNat]
      rw [div_mul_div_comm, mul_mul_mul_comm, div_eq_mul_inv (W * _), ofReal_exp, ofReal_exp, ← exp_add, ← exp_add, ← exp_neg]
      push_cast; ring_nf
    have k := ψ.lap_kernel (s := 2) (by simp)
    have k0 : lap ψ.kernel 2 ≠ 0 := k.trans_ne (by simpa using ψ.gamma_ne_zero (s := 2) (by simp))
    have l : lap ψ.smooth 2 = _ := hasSum_lap (.of_integral_ne_zero k0) (ψ.summable_exp (by simp))
    simp only [← term_eq] at l
    have a := lap_add (f := ψ.smooth) (s := 2) 1
    rw [show (fun y => ψ.smooth (y + 1)) = ψ.smooth from funext fun y => add_left_cancel ((z _).trans (z _).symm),
      right_eq_mul₀ (l ▸ mul_ne_zero (ψ.series_ne_zero (by simp)) k0)] at a
    simpa [norm_exp] using congrArg (‖·‖) a
  have dΛ : Differentiable ℂ Λ := dM.add (Differentiable.const_mul (fun s => by
    simpa [Function.comp_def] using ((dM.comp (differentiable_id.const_sub 1)) (conj s)).conj_conj) _)
  have bΛ (b) : ∃ C ≥ 0, ∀ s : ℂ, |s.re| ≤ b → ‖Λ s‖ ≤ C := by
    obtain ⟨C, k⟩ := bM (1 + b)
    refine ⟨|C + ‖ε‖ * C|, abs_nonneg _, fun s h => (norm_add_le_of_le (k _ ?_) (norm_mul_le_of_le le_rfl
      ((norm_conj _).trans_le (k _ ?_)))).trans (le_abs_self _)⟩
    exacts [by linarith [le_abs_self s.re], by simp; linarith [neg_le_abs s.re]]
  have sym (s) : ε * conj (Λ (1 - conj s)) = Λ s := by simp [Λ]; linear_combination M s * one
  have cr : conj r = r := by simp [r, map_ofNat]
  by_cases z : c = 0
  · refine ⟨0, fun s => r * Λ s, zero_le_one, by simp, by fun_prop, fun b => ?_, ⟨ε, fun s => ?_⟩, fun h => by simp [eq h, z]⟩
    · obtain ⟨C, _, k⟩ := bΛ b
      exact ⟨‖r‖ * C, fun s h => (norm_mul_le_of_le le_rfl (k s h)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))⟩
    · rw [← sym, map_mul, cr]; ring
  refine ⟨1, fun s => r * (s * (s - 1) * Λ s + ε * conj c * s - c * (s - 1)), le_rfl,
    fun _ => ⟨by simpa using (pole z).1, w₀, by simp [shift, t, (pole z).2]⟩, by fun_prop, fun b => ?_, ⟨ε, fun s => ?_⟩, fun {s} h => ?_⟩
  · obtain ⟨C, _, k⟩ := bΛ b
    refine ⟨‖r‖ * (C + ‖ε * conj c‖ + ‖c‖), fun s h => ?_⟩
    have a : ‖s‖ ≤ 1 + ‖s‖ := by simp
    have b : ‖s - 1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s 1
    have q : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := le_self_pow₀ (by simp) two_ne_zero
    refine (norm_mul_le_of_le le_rfl (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le a b) (k s h))
      (norm_mul_le_of_le le_rfl (a.trans q))) (norm_mul_le_of_le le_rfl (b.trans q)))).trans_eq ?_
    simp only [ofReal_zero, zero_mul, sub_zero]; ring
  · simp [cr]; linear_combination -r * s * (s - 1) * sym s + r * c * (s - 1) * one
  · have a : s ≠ 0 := ne_zero_of_one_lt_re h
    have b : s - 1 ≠ 0 := ne_zero_of_re_pos (by simpa)
    simp only [eq h, ofReal_zero, zero_mul, sub_zero]; field_simp

theorem exists_xi (p : ψ.Primitive) : ∃ m τ ξ, ψ.IsXi m τ ξ := by
  obtain ⟨τ, t⟩ : ∃ τ, (ψ.twist τ).t w₀ = 0 := ⟨-(ψ.t w₀ / (w₀ (K := K)).mult), by simp⟩
  obtain ⟨m, ξ, le, pow, d, g, ⟨ε, sym⟩, eq⟩ := exists_xi_zero _ (p.twist τ) t
  let r := exp (Real.log ψ.level / 2 * (τ * I))
  have r0 : r ≠ 0 := exp_ne_zero _
  refine ⟨m, -τ, fun s => r⁻¹ * ξ (s + τ * I), le, fun h => ⟨(ψ.twist_isPower τ).1 (by simpa using (pow h).1),
    by simpa [twist_shift, neg_add_eq_sub] using (pow h).2⟩, by fun_prop, fun b => ?_, ⟨ε * conj r / r, fun s => ?_⟩, fun {s} h => ?_⟩
  · obtain ⟨C, k⟩ := g b
    exact ⟨‖r⁻¹‖ * C, fun s h => (norm_mul_le_of_le le_rfl (k _ (by simpa))).trans_eq (by simp [mul_assoc])⟩
  · have : conj r ≠ 0 := by simpa
    rw [sym, show 1 - conj (s + τ * I) = 1 - conj s + τ * I by simp; ring, map_mul, map_inv₀]; field_simp
  · have : (ψ.twist τ).gamma (s + τ * I) = ψ.gamma s := by simp only [gamma, gammaAt, twist_shift]; congr! 3; ring
    rw [eq (by simpa), twist_series, factor, this, mul_add, exp_add, level, twist_𝔪, ← level, inv_mul_eq_iff_eq_mul₀ r0, factor]
    simp only [r, ofReal_zero, ofReal_neg]; ring

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/LFunctions/Continuation.lean
section
noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Complex Filter Topology HeckeCharacters₂
open scoped ComplexOrder

variable {K : Type} [Field K] [NumberField K] {ψ φ : Hecke K} {s s' : ℂ} {m : ℕ} {τ : ℝ} {ξ E : ℂ → ℂ}

theorem IsPower.value (h : ψ.IsPower s) (n : ℕ) :
    ψ.χ (.span {((n * ψ.𝔪.absNorm + 1 : ℕ) : 𝓞 K)}) = exp (Module.finrank ℚ K * s * Real.log (n * ψ.𝔪.absNorm + 1)) := by
  rw [h _ (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)))
    (coprime_of_sub (by simpa using ψ.𝔪.mul_mem_left n ψ.𝔪.absNorm_mem)), Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    ← ofReal_natCast, ofReal_cpow_eq (by positivity), Nat.cast_pow, Real.log_pow]
  push_cast; ring_nf

theorem IsPower.re (h : ψ.IsPower s) : s.re = 0 := by
  have n := ψ.ne_zero_iff.1 ((h.value 1).trans_ne (exp_ne_zero _))
  have := ψ.norm_eq _ n.1 n.2
  rw [h.value, norm_exp, Real.exp_eq_one_iff, re_mul_ofReal] at this
  simpa [Module.finrank_pos.ne'] using (mul_eq_zero.1 this).resolve_right (Real.log_pos (by simpa using ψ.absNorm_pos)).ne'

theorem IsPower.unique (h : ψ.IsPower s) (k : ψ.IsPower s') : s = s' := by
  by_contra ne
  have pos : (0 : ℝ) < ψ.𝔪.absNorm := mod_cast ψ.absNorm_pos
  have d := (((hasDerivAt_id' ((0 : ℝ) : ℂ)).const_mul (Module.finrank ℚ K * (s - s'))).cexp.comp_ofReal).eventually_ne (c := 1)
    (by simp [Module.finrank_pos.ne', sub_eq_zero, ne])
  have t := (Real.tendsto_log_comp_add_sub_log ψ.𝔪.absNorm).comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.atTop_mul_const pos))
  obtain ⟨n, e⟩ := ((tendsto_nhdsWithin_iff.2 ⟨t, .of_forall fun n =>
    sub_ne_zero.2 (Real.log_lt_log (by positivity) (lt_add_of_pos_right _ pos)).ne'⟩).eventually d).exists
  have v (n) := (h.value n).symm.trans (k.value n)
  have w := v (n + 1)
  rw [Nat.cast_succ, add_one_mul, add_right_comm] at w
  simp only [Function.comp, ofReal_sub, mul_sub, sub_mul, exp_sub, v, w] at e
  simp at e

theorem one_induces (h : ψ.IsPower 0) : Induces 1 ψ := ⟨le_top, fun 𝔞 c => by
  obtain rfl | n := eq_or_ne 𝔞 ⊥
  exacts [by simp, by simp [one_χ n, h _ n c]]⟩

theorem one_series (h : 1 < s.re) : (1 : Hecke K).series s = dedekindZeta K s := by
  refine (((1 : Hecke K).summable_term h).hasSum.tsum_fiberwise Ideal.absNorm).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [tsum_congr (g := fun _ => ((n : ℂ) ^ s)⁻¹), tsum_const, LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re h), nsmul_eq_mul]; rfl
  rintro ⟨𝔞, rfl⟩
  by_cases z : 𝔞 = ⊥ <;> simp [term_apply, one_χ, z, ne_zero_of_one_lt_re h]

theorem mild_term (ψ : Hecke K) (𝔞) : Mild (ψ.term · 𝔞) :=
  ((Mild.const (ψ.χ 𝔞)).mul (.exp (-Real.log 𝔞.absNorm))).congr fun s => by rw [term_eq]; ring_nf

theorem IsPower.pole (h : ψ.IsPower (s - 1)) : ∃ c ≠ 0, Tendsto (fun x : ℝ => x * ψ.series (s + x)) (𝓝[>] 0) (𝓝 c) := by
  have i := one_induces (ψ := ψ.twist (-s.im)) (by convert (ψ.twist_isPower _).2 h; apply Complex.ext; simpa using h.re.symm; simp)
  have z := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp (f := (1 + ·)) (x := 𝓝[>] 0) (by simp [Tendsto])
  have c := ((Mild.prod (ψ.twist (-s.im)).bad fun v => (Mild.const 1).sub (mild_term 1 v.asIdeal)).1.continuous.comp
    (f := fun x : ℝ => (1 + x : ℂ)) (by fun_prop)).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  refine ⟨_, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => sub_ne_zero.2 fun e => ?_)
    (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K)), (c.tendsto.mul z).congr' (eventually_nhdsWithin_of_forall fun x p => ?_)⟩
  · exact (norm_term_lt 1 (s := 1 + (0 : ℝ)) (by simp) v).ne ((congrArg _ e.symm).trans norm_one)
  have : s + x + (-s.im : ℝ) * I = 1 + x := by apply Complex.ext; simpa [sub_eq_zero] using h.re; simp
  dsimp only
  rw [← ψ.twist_series (-s.im), this, i.series_eq (by simpa), one_series (by simpa)]
  simp; ring

variable (ψ) in
structure IsPoleClearedLFunction (m : ℕ) (τ : ℝ) (E : ℂ → ℂ) : Prop where
  le : m ≤ 1
  power : m ≠ 0 → ψ.IsPower (τ * I)
  mild : Mild E
  eq {s : ℂ} : 1 < s.re → E s = (s - τ * I - 1) ^ m * ψ.series s

theorem mild_factor (ψ : Hecke K) : Mild fun s => (ψ.factor s)⁻¹ := by
  simp only [factor, gamma, gammaAt, mul_inv, ← Finset.prod_inv_distrib, ← exp_neg, ← neg_mul]
  exact (Mild.exp _).mul (.prod _ fun v => .prod _ fun i => mild_gammaℝ.translate _)

theorem IsXi.exists_E (h : ψ.IsXi m τ ξ) : ∃ E, ψ.IsPoleClearedLFunction m τ E ∧ ∀ s, (s - τ * I) ^ m * E s = ξ s / ψ.factor s := by
  have x : Mild ξ := .of_far h.entire fun b => by
    obtain ⟨C, k⟩ := h.growth b
    refine ⟨0, |C| * Real.exp (2 * ‖τ * I‖), 2, fun s m _ => (k s m).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add, ← mul_add, two_mul, Real.exp_add, ← sq]; gcongr
    exacts [le_abs_self _, by linarith [norm_sub_le s (τ * I), Real.add_one_le_exp (‖τ * I‖ + ‖s‖)]]
  obtain ⟨g, mg, e⟩ : ∃ g, Mild g ∧ ∀ s, (s - τ * I) ^ m * g s = (ψ.factor s)⁻¹ := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    · exact ⟨_, ψ.mild_factor, by simp⟩
    obtain ⟨v, e⟩ := (h.power one_ne_zero).2
    have z : ψ.factor (τ * I) = 0 := mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v)
      (Finset.prod_eq_zero (Finset.mem_range.2 v.mult_pos) (by simp [e, Gammaℝ_def])))
    exact ⟨_, ψ.mild_factor.dslope (τ * I), fun s => by rw [pow_one, ← smul_eq_mul, sub_smul_dslope, z]; simp⟩
  refine ⟨_, ⟨h.le, fun k => (h.power k).1, x.mul mg, fun {s} l => ?_⟩, fun s => by rw [mul_left_comm, e]; rfl⟩
  have := (mul_eq_one_iff_eq_inv₀ (ψ.factor_ne_zero (zero_lt_one.trans l))).2 (e s)
  rw [h.eq l, mul_pow]; linear_combination (s - τ * I - 1) ^ m * ψ.series s * this

theorem Induces.isPower (i : φ.Induces ψ) (h : φ.IsPower s) : ψ.IsPower s := fun 𝔞 n c => i.2 _ c ▸ h 𝔞 n (coprime_mono c i.1)

theorem IsPoleClearedLFunction.induces (h : φ.IsPoleClearedLFunction m τ E) (i : φ.Induces ψ) : ψ.IsPoleClearedLFunction m τ fun s => (∏ v ∈ ψ.bad, (1 - φ.term s v.asIdeal)) * E s :=
  ⟨h.le, fun k => i.isPower (h.power k), (Mild.prod _ fun _ => (Mild.const 1).sub (mild_term _ _)).mul h.mild,
    fun l => by rw [h.eq l, i.series_eq l, mul_left_comm]⟩

theorem exists_E (ψ : Hecke K) : ∃ m τ E, ψ.IsPoleClearedLFunction m τ E :=
  have ⟨φ, p, le, _, _, e⟩ := ψ.exists_primitive
  have ⟨m, τ, _, h⟩ := φ.exists_xi p
  have ⟨_, h, _⟩ := h.exists_E
  ⟨m, τ, _, h.induces ⟨le, e⟩⟩

theorem IsPoleClearedLFunction.den_ne (h : ψ.IsPoleClearedLFunction m τ E) (n : ¬ψ.IsPower (s - 1)) : (s - τ * I - 1) ^ m ≠ 0 := fun z =>
  have ⟨a, b⟩ := pow_eq_zero_iff'.1 z
  n (by convert h.power b; linear_combination a)

theorem den_ne (l : s.re ≠ 1) : (s - τ * I - 1) ^ m ≠ 0 := pow_ne_zero _ fun e => l (by simpa [sub_eq_zero] using congrArg re e)

open Classical in
theorem IsPoleClearedLFunction.limit (h : ψ.IsPoleClearedLFunction m τ E) (l : s.re = 1) :
    Tendsto (fun x : ℝ => x * ψ.series (s + x)) (𝓝[>] 0) (𝓝 (if (s - τ * I - 1) ^ m = 0 then E s else 0)) := by
  have := h.mild.1.continuous
  split_ifs with z
  · obtain ⟨a, b⟩ := pow_eq_zero_iff'.1 z
    obtain rfl : m = 1 := by have := h.le; omega
    refine tendsto_nhdsWithin_congr (f := fun x : ℝ => E (s + x)) (fun x p => ?_)
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    rw [h.eq (by simpa [l])]; linear_combination ψ.series (s + x) * a
  have c : ContinuousAt (fun x : ℝ => x * E (s + x) / (s + x - τ * I - 1) ^ m) 0 := .div (by fun_prop) (by fun_prop) (by simpa using z)
  refine tendsto_nhdsWithin_congr (fun x p => ?_) (tendsto_nhdsWithin_of_tendsto_nhds (c.tendsto.trans_eq (by simp)))
  rw [div_eq_iff (Hecke.den_ne (by simpa [l] using p.ne')), h.eq (by simpa [l])]; ring

theorem IsPoleClearedLFunction.of_power (h : ψ.IsPoleClearedLFunction m τ E) (p : ψ.IsPower (s - 1)) : (s - τ * I - 1) ^ m = 0 ∧ E s ≠ 0 := by
  obtain ⟨c, n, t⟩ := p.pole
  exact ite_ne_right_iff.1 (tendsto_nhds_unique t (h.limit (by simpa [sub_eq_zero] using p.re)) ▸ n)

theorem IsPoleClearedLFunction.isPower_iff (h : ψ.IsPoleClearedLFunction m τ E) : ψ.IsPower s ↔ m = 1 ∧ s = τ * I := by
  refine ⟨fun p => ?_, fun k => k.2 ▸ h.power (by omega)⟩
  obtain ⟨a, b⟩ := pow_eq_zero_iff'.1 (h.of_power (s := s + 1) (by simpa)).1
  exact ⟨by have := h.le; omega, by linear_combination a⟩

theorem three_four_one (ψ : Hecke K) {σ : ℝ} (h : 1 < σ) : 1 ≤ ‖(1 : Hecke K).series σ ^ 3 * ψ.series σ ^ 4 * (ψ * ψ).series σ‖ := by
  have S (ψ : Hecke K) := hasSum_re (ψ.summable_logTerm (s := σ) h).hasSum
  simp only [series_eq _ (s := σ) h, norm_mul, norm_pow, norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.one_le_exp (((((S 1).mul_left _).add ((S ψ).mul_left _)).add (S _)).nonneg fun n => ?_)
  have b := (sq_le_one_iff₀ (norm_nonneg _)).2 (map_pow ψ.χ n.1.asIdeal n.2 ▸ ψ.norm_le _)
  simp only [logTerm]
  rw [show (n.2 : ℕ) * (size n : ℂ) ^ (σ : ℂ) = ((n.2 : ℕ) * (size n : ℝ) ^ σ : ℝ) by
    rw [ofReal_mul, ofReal_cpow (by simp)]; simp]
  simp only [div_ofReal_re, ← mul_div_assoc, ← add_div, one_χ n.1.ne_bot, one_pow, mul_χ, mul_pow, mul_re, one_re] at b ⊢
  rw [Complex.sq_norm, normSq_apply] at b
  exact div_nonneg (by push_cast; nlinarith [sq_nonneg ((ψ.χ n.1.asIdeal ^ (n.2 : ℕ)).re + 1)]) (by positivity)

theorem pos_of_exp {F : ℂ → ℂ} {a : ℕ → ℂ} (d : Differentiable ℂ F) (pos : 0 ≤ a) (ab : LSeries.abscissaOfAbsConv a < (2 : ℝ))
    (e : F =ᶠ[𝓝 ((2 : ℝ) : ℂ)] fun s => exp (LSeries a s)) : 0 < F (-2) := by
  have an := LSeries_analyticOnNhd a (2 : ℝ) ab
  have alt := LSeries.iteratedDeriv_alternating pos ab
  have p : 0 < F (2 : ℝ) := by
    rw [e.eq_of_nhds, eq_re_of_ofReal_le (r := 0) (z := LSeries a _) (by simpa using alt 0), ← ofReal_exp]
    exact zero_lt_real.2 (Real.exp_pos _)
  have de : deriv F =ᶠ[𝓝 ((2 : ℝ) : ℂ)] F * deriv (LSeries a) := by
    filter_upwards [e.deriv, e, an.eventually_analyticAt] with s x y z
    rw [x, deriv_cexp z.differentiableAt, ← y]; rfl
  refine p.trans_le (d.apply_le_of_iteratedDeriv_alternating (fun n h => ?_) (by norm_num [Complex.le_def]))
  clear h
  induction n using Nat.case_strong_induction_on with
  | zero => simpa using p.le
  | succ n ih =>
    rw [iteratedDeriv_succ', de.iteratedDeriv_eq, iteratedDeriv_mul d.contDiff.contDiffAt an.deriv.contDiffAt, Finset.mul_sum]
    refine Finset.sum_nonneg fun i m => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 m)
    refine (mul_nonneg (Nat.cast_nonneg ((i + k).choose i)) (mul_nonneg (ih i (by omega)) (alt (k + 1)))).trans_eq ?_
    rw [iteratedDeriv_succ', Nat.add_sub_cancel_left]; ring

theorem IsPoleClearedLFunction.at_one (h : ψ.IsPoleClearedLFunction m τ E) : E 1 ≠ 0 := fun z => by
  have np : ¬ψ.IsPower (1 - 1) := fun p => (h.of_power p).2 z
  have d := (((h.mild.1 1).fun_div (d := fun s => (s - τ * I - 1) ^ m) (by fun_prop) (h.den_ne np)).hasDerivAt)
  have t := ((by simpa using d : HasDerivAt _ _ (1 + ((0 : ℝ) : ℂ))).comp_const_add 1 _ (f := fun s => E s / (s - τ * I - 1) ^ m)
    (f' := deriv (fun s => E s / (s - τ * I - 1) ^ m) 1)).comp_ofReal.tendsto_slope_zero_right
  obtain ⟨m₂, τ₂, E₂, h₂⟩ := (ψ * ψ).exists_E
  obtain ⟨m₁, τ₁, ξ, x⟩ := (1 : Hecke K).exists_xi (primitive_of_top _ rfl)
  obtain ⟨E₁, h₁, e₁⟩ := x.exists_E
  have sq : (ψ * ψ).IsPower (1 - 1) := by
    by_contra n
    have := ge_of_tendsto ((((h₁.limit one_re).pow 3).mul (t.pow 4)).mul (h₂.limit one_re)).norm (b := 1)
      (eventually_nhdsWithin_of_forall fun x (p : 0 < x) => (ψ.three_four_one (σ := 1 + x) (by simpa)).trans_eq (congrArg _ ?_))
    · simp only [h₂.den_ne n, ite_false, mul_zero, norm_zero] at this; linarith
    have := ofReal_ne_zero.2 p.ne'
    simp only [zero_add, ofReal_zero, add_zero, z, zero_div, sub_zero, real_smul]
    rw [h.eq (by simpa), mul_div_cancel_left₀ _ (Hecke.den_ne (by simpa using p.ne'))]; push_cast; field_simp
  obtain rfl : m = 0 := by
    by_contra n
    have := sq.unique (s' := τ * I + τ * I) fun 𝔞 b c => by
      rw [mul_χ, h.power n 𝔞 b (by simpa using c), cpow_add _ _ (by simpa [Ideal.absNorm_eq_zero_iff])]
    exact np (by convert h.power n using 1; linear_combination this / 2)
  obtain ⟨rfl, t₁⟩ := h₁.isPower_iff.1 isPower_one
  have ab (ψ : Hecke K) {s : ℂ} (l : 1 < s.re) := ψ.abscissa_lt l
  refine (pos_of_exp (a := (1 : Hecke K).logCoeff + ψ.logCoeff) (h₁.mild.mul (h.mild.dslope 1)).1 (fun n => ?_)
    ((LSeries.abscissaOfAbsConv_add_le ..).trans_lt (max_lt (ab _ (s := (2 : ℝ)) one_lt_two) (ab _ (s := (2 : ℝ)) one_lt_two)))
    (eventually_of_mem ((isOpen_re 1).mem_nhds (by simp)) fun s l => ?_)).ne' (mul_eq_zero_of_left ?_ _)
  · simp only [Pi.add_apply, Pi.zero_apply, logCoeff, ← Finset.sum_add_distrib, ← add_div]
    refine Finset.sum_nonneg fun ⟨v, j⟩ _ => div_nonneg ?_ (Nat.cast_nonneg _)
    simp only [one_χ v.ne_bot, one_pow]
    by_cases c : IsCoprime v.asIdeal ψ.𝔪
    swap; rw [ψ.eq_zero _ c, zero_pow (PNat.ne_zero _)]; simp
    have := congrArg (· ^ (j : ℕ)) (sq _ v.ne_bot (by simpa))
    simp only [mul_χ, mul_pow, sub_self, cpow_zero, one_pow] at this
    obtain e | e := mul_self_eq_one_iff.1 this <;> rw [e] <;> norm_num
  · have := sub_smul_dslope E 1 s
    rw [z, h.eq l] at this
    dsimp only
    rw [LSeries_add (LSeriesSummable_of_abscissaOfAbsConv_lt_re (ab _ l)) (LSeriesSummable_of_abscissaOfAbsConv_lt_re (ab _ l)),
      exp_add, ← series_eq_exp _ l, ← series_eq_exp _ l, h₁.eq l, ← t₁]
    linear_combination (norm := (simp only [smul_eq_mul]; ring)) (1 : Hecke K).series s * this
  · have v : InfinitePlace K := Classical.arbitrary _
    have z : (1 : Hecke K).factor (-2) = 0 := mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v)
      (Finset.prod_eq_zero (Finset.mem_range.2 v.mult_pos) (Gammaℝ_eq_zero_iff.2 ⟨1, by simp [shift, order]⟩)))
    simpa [z, ← t₁] using e₁ (-2)

theorem IsPoleClearedLFunction.twist (h : ψ.IsPoleClearedLFunction m τ E) (a : ℝ) : (ψ.twist a).IsPoleClearedLFunction m (τ + a) fun s => E (s - a * I) :=
  ⟨h.le, fun k => by simpa [add_mul] using (ψ.twist_isPower a).2 (h.power k), h.mild.translate (-(a * I)), fun {s} l => by
    rw [h.eq (by simpa), ← ψ.twist_series a, sub_add_cancel]; push_cast; ring⟩

theorem IsPoleClearedLFunction.ne_zero (h : ψ.IsPoleClearedLFunction m τ E) (l : 1 ≤ s.re) : E s ≠ 0 := by
  obtain l | l := l.lt_or_eq
  · exact h.eq l ▸ mul_ne_zero (Hecke.den_ne l.ne') (ψ.series_ne_zero l)
  convert (h.twist (-s.im)).at_one
  apply Complex.ext <;> simp [← l]

theorem IsPoleClearedLFunction.isL (h : ψ.IsPoleClearedLFunction m τ E) : ψ.IsHeckeLFunction fun s => E s / (s - τ * I - 1) ^ m where
  hasSum s l := by rw [h.eq l, mul_div_cancel_left₀ _ (Hecke.den_ne l.ne')]; exact (ψ.summable_term l).hasSum
  meromorphic s _ := (h.mild.1.analyticAt s).meromorphicAt.fun_div (by fun_prop)
  analytic s n := (h.mild.1.analyticAt s).fun_div (by fun_prop) (h.den_ne n)

theorem continuation (ψ : Hecke K) : ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 1 ≤ s.re → ¬ψ.IsPower (s - 1) → L s ≠ 0 :=
  have ⟨_, _, _, h⟩ := ψ.exists_E
  ⟨_, h.isL, fun _ l n => div_ne_zero (h.ne_zero l) (h.den_ne n)⟩

theorem IsPoleClearedLFunction.logDeriv_eq (h : ψ.IsPoleClearedLFunction m τ E) (l : 1 < s.re) : logDeriv E s = m / (s - τ * I - 1) - LSeries ψ.mangoldt s := by
  have d := (LSeries_hasDerivAt (ψ.abscissa_lt l)).cexp
  rw [(logDeriv_congr_nhds (eventually_of_mem ((isOpen_re 1).mem_nhds l) fun s l => by rw [h.eq l, ψ.series_eq_exp l] :
    E =ᶠ[𝓝 s] fun s => (s - τ * I - 1) ^ m * exp (LSeries ψ.logCoeff s))).eq_of_nhds,
    logDeriv_fun_mul s (f := fun s => (s - τ * I - 1) ^ m) (g := fun s => exp (LSeries ψ.logCoeff s))
      (Hecke.den_ne l.ne') (exp_ne_zero _) (by fun_prop) d.differentiableAt,
    logDeriv_fun_pow (by fun_prop), logDeriv_apply, logDeriv_apply, d.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  simp [mangoldt, div_eq_mul_inv, ← sub_eq_add_neg]

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/LFunctions/HigherPrimePowers.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set Asymptotics

variable {F G : ℂ → ℂ} {s : ℂ}

theorem germ (f : MeromorphicOn F {s | 1 / 2 < s.re}) (g : MeromorphicOn G {s | 1 / 2 < s.re}) (e : ∀ s : ℂ, 2 < s.re → F s = G s)
    (l : 1 / 2 < s.re) : F =ᶠ[𝓝[≠] s] G := by
  by_contra n
  refine (f.sub g).meromorphicOrderAt_ne_top_of_isPreconnected (y := 3) (convex_halfSpace_re_gt _).isPreconnected l (by norm_num) ?_ ?_
  · simpa only [ne_eq, meromorphicOrderAt_eq_top_iff, Pi.sub_apply, sub_eq_zero, EventuallyEq] using n
  · exact meromorphicOrderAt_eq_top_iff.2 (eventually_of_mem (nhdsWithin_le_nhds ((isOpen_re 2).mem_nhds (by norm_num)))
      fun s l => sub_eq_zero.2 (e s l))

def primed (a : ℕ → ℂ) (n : ℕ) : ℂ := if n.Prime then Real.log n * a n else 0

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField Complex Filter Topology HeckeCharacters₂

variable {K : Type} [Field K] [NumberField K] {ψ φ : Hecke K} {m : ℕ} {τ : ℝ} {E : ℂ → ℂ}

theorem rest_le (ψ : Hecke K) {ε : ℝ} (h : 0 < ε) (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, ‖(ψ.mangoldt - primed ψ.coeff) n‖ ≤ 2 / ε * Module.finrank ℚ K * (x : ℝ) ^ (1 / 2 + ε) := by
  obtain rfl | pos := x.eq_zero_or_pos
  · simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty]; positivity
  calc _ ≤ (Chebyshev.psi x - Chebyshev.theta x) * Module.finrank ℚ K := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Pi.sub_apply, primed]; split_ifs with p
        · rw [ψ.mangoldt_prime p]; simp
        · rw [sub_zero]; exact ψ.norm_mangoldt n
    _ ≤ 2 * √x * (x ^ ε / ε) * Module.finrank ℚ K := by
        gcongr; refine (le_abs_self _).trans ((Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (mod_cast pos)).trans ?_)
        gcongr; exact Real.log_natCast_le_rpow_div x h
    _ = _ := by rw [Real.rpow_add (by positivity), Real.sqrt_eq_rpow]; ring

theorem summable_rest (ψ : Hecke K) (s : ℂ) (l : 1 / 2 < s.re) : LSeriesSummable (ψ.mangoldt - primed ψ.coeff) s :=
  LSeriesSummable_of_sum_norm_bigO (r := 1 / 2 + (s.re - 1 / 2) / 2) (Asymptotics.isBigO_of_le' _ fun x => by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact ψ.rest_le (by linarith) x) (by linarith) (by linarith)

theorem summable_primed (ψ : Hecke K) (s : ℂ) (l : 1 < s.re) : LSeriesSummable (primed ψ.coeff) s := by
  simpa using (ψ.summable_mangoldt l).sub (ψ.summable_rest s (by linarith))

theorem IsPoleClearedLFunction.riemannHypothesis_iff_ne_zero (h : ψ.IsPoleClearedLFunction m τ E) : ψ.RiemannHypothesisForCharacter ↔ ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0 := by
  refine ⟨fun ⟨L, k, z⟩ s l => ?_, fun z => ⟨_, h.isL, fun s l n => div_ne_zero (z s l) (h.den_ne n)⟩⟩
  by_cases n : ψ.IsPower (s - 1)
  · exact (h.of_power n).2
  have := germ (k.meromorphic.mono_set (Set.subset_univ _)) (h.isL.meromorphic.mono_set (Set.subset_univ _))
    (fun s l => (k.hasSum s (one_lt_two.trans l)).unique (h.isL.hasSum s (one_lt_two.trans l))) l
  rw [(k.analytic s n).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (h.isL.analytic s n).continuousAt] at this
  exact left_ne_zero_of_mul (this.eq_of_nhds ▸ z s l n)

theorem eventually_coprime (ψ : Hecke K) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔞 : Ideal (𝓞 K), 𝔞.absNorm = p → IsCoprime 𝔞 ψ.𝔪 := by
  filter_upwards [eventually_gt_atTop ψ.𝔪.absNorm]
  rintro _ l p 𝔞 rfl
  have ⟨_, _, e⟩ := (Nat.coprime_of_lt_prime ψ.absNorm_pos.ne' l p).cast (R := 𝓞 K)
  exact Ideal.isCoprime_iff_exists.2 ⟨_, 𝔞.mul_mem_left _ 𝔞.absNorm_mem, _, ψ.𝔪.mul_mem_left _ ψ.𝔪.absNorm_mem, e⟩

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/LFunctions/Growth.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Set Filter

theorem Mild.phragmen {E Q : ℂ → ℂ} {a b : ℝ} (h : Mild E) (d : Differentiable ℂ Q) (lt : a < b)
    (one : ∀ s : ℂ, a ≤ s.re → 1 ≤ ‖Q s‖) (left : ∀ s : ℂ, s.re = a → ‖E s‖ ≤ ‖Q s‖)
    (right : ∀ s : ℂ, s.re = b → ‖E s‖ ≤ ‖Q s‖) {s : ℂ} (l : a ≤ s.re) (u : s.re ≤ b) : ‖E s‖ ≤ ‖Q s‖ := by
  have pos (s l) := one_pos.trans_le (one s l)
  have iff (s l) : ‖E s / Q s‖ ≤ 1 ↔ ‖E s‖ ≤ ‖Q s‖ := norm_div (E s) _ ▸ div_le_one (pos s l)
  obtain ⟨c, c₀, c₁⟩ := exists_between (div_pos Real.pi_pos (sub_pos.2 lt))
  obtain ⟨C, C₀, k⟩ := h.2 (|a| + |b|)
  refine (iff s l).1 (PhragmenLindelof.vertical_strip (f := fun s => E s / Q s)
    (DifferentiableOn.diffContOnCl (h.1.differentiableOn.div d.differentiableOn fun s m => norm_pos_iff.1 (pos s ?_)))
    ⟨c, c₁, C * (1 + (|a| + |b|) + c⁻¹), .of_norm_eventuallyLE (eventually_inf_principal.2 (.of_forall fun s m => ?_))⟩
    (fun s e => (iff s e.ge).2 (left s e)) (fun s e => (iff s (e ▸ lt.le)).2 (right s e)) l u)
  · rw [closure_preimage_re, closure_Ioo lt.ne] at m; exact m.1
  have r : |s.re| ≤ |a| + |b| := by grind
  refine ((norm_div ..).trans_le (div_le_self (norm_nonneg _) (one s m.1.le))).trans ((k s r).trans ?_)
  dsimp only; rw [mul_assoc, add_mul]; gcongr Real.exp (C * ?_)
  have : |s.im| ≤ c⁻¹ * Real.exp (c * |s.im|) := (le_inv_mul_iff₀ c₀).2 (by linarith [Real.add_one_le_exp (c * |s.im|)])
  linarith [norm_le_abs_re_add_abs_im s, le_mul_of_one_le_right (by positivity : 0 ≤ 1 + (|a| + |b|))
    (Real.one_le_exp (by positivity : 0 ≤ c * |s.im|))]

theorem inv_gammaℝ (z : ℂ) : ‖Gammaℝ z‖⁻¹ ≤ ‖z‖ * ‖Gammaℝ (z + 2)‖⁻¹ := by
  obtain rfl | n := eq_or_ne z 0
  · simp [Gammaℝ_def]
  have := norm_pos_iff.2 n
  refine (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)).trans_eq ?_
  simp [Gammaℝ_add_two n, abs_of_pos Real.pi_pos]; field_simp

theorem norm_logDeriv_le {E : ℂ → ℂ} {c s : ℂ} {r δ M : ℝ} (d : Differentiable ℂ E) (pos : 0 < δ) (M₀ : 0 < M)
    (ne : ∀ z ∈ Metric.ball c r, E z ≠ 0) (le : ∀ z ∈ Metric.ball c r, ‖E z‖ ≤ Real.exp M * ‖E c‖) (near : dist s c ≤ r - δ) :
    ‖logDeriv E s‖ ≤ 8 * M * r / δ ^ 2 := by
  rw [dist_eq_norm] at near
  have r₀ : 0 < r := by linarith [norm_nonneg (s - c)]
  have mem {z} (h : z ∈ Metric.ball 0 r) : c + z ∈ Metric.ball c r := by simpa using h
  have := d.deriv
  obtain ⟨g, g₀, dg⟩ := (DifferentiableOn.isExactOn_ball (f := fun z => deriv E (c + z) / E (c + z))
    (.div (by fun_prop) (by fun_prop) fun z h => ne _ (mem h))).with_val_at 0 0
  have k (z) (h : z ∈ Metric.ball 0 r) := (dg z h).fun_neg.cexp.fun_mul ((d _).hasDerivAt.comp_const_add c z)
  have Dg : DifferentiableOn ℂ g (Metric.ball 0 r) := fun z h => (dg z h).differentiableAt.differentiableWithinAt
  have re : MapsTo g (Metric.ball 0 r) {z | z.re ≤ M} := fun z h => by
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
      (fun z h => (k z h).differentiableAt.differentiableWithinAt)
      (fun z h => by have := ne _ (mem h); rw [(k z h).deriv]; field_simp; simp) h (Metric.mem_ball_self r₀)
    rw [g₀, neg_zero, exp_zero, one_mul, add_zero, exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)] at this
    simpa [this, norm_exp, ne c (Metric.mem_ball_self r₀)] using le _ (mem h)
  have small {z} (h : z ∈ Metric.closedBall (s - c) (δ / 2)) : ‖z‖ ≤ r - δ / 2 := by linarith [norm_le_of_mem_closedBall h]
  have sub : Metric.closedBall (s - c) (δ / 2) ⊆ Metric.ball 0 r := fun z h => mem_ball_zero_iff.2 (by linarith [small h])
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (C := 2 * M * r / (δ / 2)) (half_pos pos) (Dg.diffContOnCl_ball sub) fun z h =>
    (borelCaratheodory_zero M₀ Dg re r₀ (sub h.le) g₀).trans (by gcongr <;> linarith [small h.le])
  rw [(dg _ (sub (Metric.mem_closedBall_self (half_pos pos).le))).deriv, add_sub_cancel] at this
  exact this.trans_eq (by ring)

theorem norm_LSeries_le_tsum_mul {a b : ℕ → ℂ} {d : ℝ} {s : ℂ} (sum : LSeriesSummable b (3 / 2)) (le : ∀ n, ‖a n‖ ≤ ‖b n‖ * d)
    (l : 3 / 2 ≤ s.re) : ‖LSeries a s‖ ≤ (∑' n, ‖LSeries.term b (3 / 2) n‖) * d :=
  tsum_of_norm_bounded (sum.norm.hasSum.mul_right d) fun n => (LSeries.norm_term_le_of_re_le_re a (s := 3 / 2) (by simpa) n).trans <| by
    simp only [LSeries.norm_term_eq]; split_ifs
    · simp
    · rw [div_mul_eq_mul_div]; gcongr; exact le n

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField Complex ComplexConjugate Set HeckeCharacters₂

variable {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {m : ℕ} {τ : ℝ} {ξ E : ℂ → ℂ} {s : ℂ}

theorem den_ne' (l : 1 < s.re) : (s - τ * I) * (s - τ * I - 1) ≠ 0 :=
  mul_ne_zero (ne_zero_of_one_lt_re (by simpa)) (ne_zero_of_re_pos (by simpa))

theorem sum_mult : ∑ v : InfinitePlace K, (v.mult : ℝ) = Module.finrank ℚ K := mod_cast InfinitePlace.sum_mult_eq

theorem finrank_le (ψ : Hecke K) (s) : Module.finrank ℚ K ≤ 2 * (ψ.logCond s - Real.log ψ.level) := by
  rw [logCond, add_sub_cancel_left, ← sum_mult, Finset.mul_sum]; gcongr with v
  have : Real.log 2 ≤ Real.log (2 + ‖s + ψ.shift v‖) := by gcongr; simp
  nlinarith [Real.log_two_gt_d9, v.one_le_mult]

theorem logCond_le {φ : Hecke K} (le : ψ.𝔪 ≤ φ.𝔪) (t : φ.t = ψ.t) (n : φ.n = ψ.n) (s) : φ.logCond s ≤ ψ.logCond s := by
  simp only [logCond, shift, order, t, n]; gcongr
  exacts [mod_cast φ.level_pos, Nat.mul_le_mul_left _ (Nat.le_of_dvd ψ.absNorm_pos (Ideal.absNorm_dvd_absNorm_of_le le))]

theorem series_near : ∃ C ≥ 0, ∀ {K : Type} [Field K] [NumberField K] (ψ : Hecke K) (s : ℂ), 3 / 2 ≤ s.re →
    ‖ψ.series s‖ ≤ Real.exp (C * Module.finrank ℚ K) ∧ 1 ≤ Real.exp (C * Module.finrank ℚ K) * ‖ψ.series s‖ := by
  refine ⟨∑' n, ‖LSeries.term 1 (3 / 2) n‖, by positivity, fun {K _ _} ψ s l => ?_⟩
  have := abs_le.1 ((abs_re_le_norm _).trans (norm_LSeries_le_tsum_mul (a := ψ.logCoeff) (d := Module.finrank ℚ K)
    (LSeriesSummable_one_iff.2 (by norm_num)) (fun n => by simpa using ψ.norm_logCoeff n) l))
  rw [ψ.series_eq_exp (by linarith), norm_exp, ← Real.exp_add, Real.exp_le_exp, Real.one_le_exp_iff]
  constructor <;> linarith [this.1, this.2]

def poly (ψ : Hecke K) (s : ℂ) : ℂ := ∏ v, (s + ψ.shift v + 3) ^ v.mult

theorem one_le_shift (ψ : Hecke K) (l : -1 / 2 ≤ s.re) (v) : 1 ≤ ‖s + ψ.shift v + 3‖ :=
  le_trans (by simp; linarith [ψ.shift_re v]) (re_le_norm _)

theorem le_shift (ψ : Hecke K) (l : -1 / 2 ≤ s.re) (v) {r : ℝ} (h : |r| ≤ 2) : ‖s + ψ.shift v + r‖ ≤ ‖s + ψ.shift v + 3‖ := by
  have := ψ.shift_re v
  simp only [norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_sqrt (add_le_add (sq_le_sq.2 (by simp; grind)) (by simp))

theorem le_poly (ψ : Hecke K) (l : -1 / 2 ≤ s.re) (v) : ‖s + ψ.shift v + 3‖ ≤ ‖ψ.poly s‖ := by
  classical
  simp only [poly, norm_prod, norm_pow]
  rw [Fintype.prod_eq_mul_prod_compl v]
  exact (le_self_pow₀ (ψ.one_le_shift l v) v.mult_ne_zero).trans (le_mul_of_one_le_right (by positivity)
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v _ => one_le_pow₀ (ψ.one_le_shift l v)))

theorem one_le_poly (ψ : Hecke K) (l : -1 / 2 ≤ s.re) : 1 ≤ ‖ψ.poly s‖ :=
  (ψ.one_le_shift l (Classical.arbitrary _)).trans (ψ.le_poly l _)

theorem IsXi.norm_symm (h : ψ.IsXi m τ ξ) (s) : ‖ξ s‖ = ‖ξ (1 - conj s)‖ := by
  obtain ⟨ε, e⟩ := h.symm
  have e (s) : ‖ξ s‖ = ‖ε‖ * ‖ξ (1 - conj s)‖ := by rw [e s]; simp
  have l : 1 < (2 : ℂ).re := by simp
  have n : 0 < ‖ξ 2‖ := norm_pos_iff.2 (h.eq l ▸ mul_ne_zero (pow_ne_zero _ (den_ne' l))
    (mul_ne_zero (ψ.factor_ne_zero (by simp)) (ψ.series_ne_zero l)))
  have := e 2
  rw [e (1 - _), map_sub, map_one, conj_conj, sub_sub_cancel, ← mul_assoc, right_eq_mul₀ n.ne'] at this
  rw [e s, show ‖ε‖ = 1 by nlinarith [norm_nonneg ε], one_mul]

theorem IsXi.norm_le (h : ψ.IsXi m τ ξ) (k : ψ.IsPoleClearedLFunction m τ E) (e : ∀ s, (s - τ * I) ^ m * E s = ξ s / ψ.factor s) {B : ℝ}
    (one : 1 ≤ B) (b : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖ψ.series s‖ ≤ B) (l : -1 / 2 ≤ s.re) (u : s.re ≤ 4) :
    ‖E s‖ ≤ 2 * ψ.level * B * ‖ψ.poly s‖ ^ 3 := by
  have lv : (1 : ℝ) ≤ ψ.level := mod_cast ψ.level_pos
  have big : B ≤ 2 * ψ.level * B := by nlinarith
  have N (s) : ‖(2 * ψ.level * B : ℝ) * ψ.poly s ^ 3‖ = 2 * ψ.level * B * ‖ψ.poly s‖ ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by linarith)]
  have pole {s : ℂ} (l : -1 / 2 ≤ s.re) (r : ℝ) (a : |r| ≤ 2) {z} (hz : z = s - τ * I + r) : ‖z ^ m‖ ≤ ‖ψ.poly s‖ := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    · simpa using ψ.one_le_poly l
    obtain ⟨v, f⟩ := (h.power one_ne_zero).2
    exact (congrArg _ (by linear_combination hz - f)).trans_le ((ψ.le_shift l v a).trans (ψ.le_poly l v))
  rw [← N]
  refine k.mild.phragmen (Q := fun s => (2 * ψ.level * B : ℝ) * ψ.poly s ^ 3) (by unfold poly; fun_prop) (by norm_num)
    (fun s l => ?_) (fun s l => ?_) (fun s u => ?_) l u <;> rw [N]
  · exact one_le_mul_of_one_le_of_one_le (one.trans big) (one_le_pow₀ (ψ.one_le_poly l))
  swap
  · have l : -1 / 2 ≤ s.re := by linarith
    rw [k.eq (by linarith), mul_comm]
    exact norm_mul_le_of_le ((b s (by linarith)).trans big)
      ((pole l (-1) (by simp) (by simp; ring)).trans (le_self_pow₀ (ψ.one_le_poly l) (by simp)))
  have f : ‖ψ.factor s‖⁻¹ ≤ ψ.level * ‖ψ.poly s‖ * ‖ψ.factor (s + 2)‖⁻¹ := by
    simp only [factor, gamma, gammaAt, poly, norm_mul, norm_prod, norm_pow, mul_inv, ← Finset.prod_inv_distrib]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    gcongr ?_ * ∏ v, ?_ with v
    · rw [mul_add, exp_add, div_mul_cancel₀ _ two_ne_zero, norm_mul, norm_exp_ofReal, Real.exp_log (by linarith)]
      exact le_of_eq (by field_simp)
    rw [Finset.pow_eq_prod_const, ← Finset.prod_mul_distrib]
    gcongr with i hi
    rw [add_right_comm s 2]
    refine (inv_gammaℝ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa [add_assoc] using ψ.le_shift l.ge v (r := i) (by simp; unfold InfinitePlace.mult at hi; grind)
  have half : 1 ≤ 2 * ‖(s - τ * I) ^ m‖ := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    · simp
    have := (abs_le.1 (abs_re_le_norm (s - τ * I))).1
    simp at this ⊢; linarith
  have l' : 3 / 2 ≤ (s + 2).re := by simp; linarith
  calc _ ≤ 2 * ‖(s - τ * I) ^ m * E s‖ := by rw [norm_mul, ← mul_assoc]; exact le_mul_of_one_le_left (norm_nonneg _) half
    _ ≤ 2 * (‖ξ (s + 2)‖ * (ψ.level * ‖ψ.poly s‖ * ‖ψ.factor (s + 2)‖⁻¹)) := by
      rw [e, norm_div, div_eq_mul_inv, h.norm_symm s, show 1 - conj s = s + 2 by apply Complex.ext <;> norm_num [l]]; gcongr
    _ = 2 * ψ.level * ‖ψ.poly s‖ * ‖(s + 2 - τ * I) ^ m * E (s + 2)‖ := by rw [e, norm_div]; ring
    _ ≤ 2 * ψ.level * ‖ψ.poly s‖ * (‖ψ.poly s‖ * (‖ψ.poly s‖ * B)) := by
      rw [k.eq (by linarith)]; gcongr
      exact norm_mul_le_of_le (pole l.ge 2 (by simp) (by simp; ring)) (norm_mul_le_of_le (pole l.ge 1 (by simp) (by simp; ring)) (b _ l'))
    _ = _ := by ring

theorem two_pow_bad (ψ : Hecke K) : 2 ^ ψ.bad.card ≤ ψ.level := by
  have : ∏ v ∈ ψ.bad, v.asIdeal ∣ ψ.𝔪 := Finset.prod_dvd_of_coprime
    (fun v _ w _ n => Ideal.isCoprime_of_isMaximal (mt IsDedekindDomain.HeightOneSpectrum.ext n)) (by simp [bad])
  refine (Finset.pow_card_le_prod _ _ _ fun v _ => HeightOneSpectrum.one_lt_absNorm v).trans ?_
  rw [← map_prod]
  exact Nat.le_of_dvd ψ.level_pos ((map_dvd Ideal.absNorm this).mul_left _)

theorem half_le_logCond (ψ : Hecke K) (s) : 1 ≤ 2 * ψ.logCond s := by
  have : (1 : ℝ) ≤ Module.finrank ℚ K := mod_cast Module.finrank_pos
  linarith [ψ.finrank_le s, Real.log_natCast_nonneg ψ.level]

theorem exists_growth : ∃ C > 0, ∀ {K : Type} [Field K] [NumberField K] (ψ : Hecke K), ∃ m τ E, ψ.IsPoleClearedLFunction m τ E ∧
    ∀ (s c : ℂ) (T : ℝ), s.re ∈ Ioc 0 4 → c.re = 2 → 3 + ‖s‖ ≤ T → ‖E s‖ ≤ Real.exp (C * ψ.logCond 0 * Real.log T) * ‖E c‖ := by
  obtain ⟨C, C₀, S⟩ := series_near
  refine ⟨4 * C + 13, by positivity, fun {K _ _} ψ => ?_⟩
  obtain ⟨φ, p, le, t, n, i⟩ := ψ.exists_primitive
  obtain ⟨m, τ, ξ, h⟩ := φ.exists_xi p
  obtain ⟨E, k, e⟩ := h.exists_E
  have k' := k.induces ⟨le, i⟩
  refine ⟨m, τ, _, k', fun s c T hs hc hT => ?_⟩
  have l : -1 / 2 ≤ s.re := by linarith [hs.1]
  have a : ‖∏ v ∈ ψ.bad, (1 - φ.term s v.asIdeal)‖ ≤ ψ.level := by
    refine le_trans ?_ (Nat.cast_le.2 ψ.two_pow_bad)
    rw [norm_prod, Nat.cast_pow, ← Finset.prod_const]; gcongr with v
    exact (norm_sub_le_of_le norm_one.le (φ.norm_term_lt hs.1 v).le).trans (by norm_num)
  have b := h.norm_le k e (Real.one_le_exp (by positivity)) (fun s l => (S φ s l).1) l hs.2
  have T₁ : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by linarith [norm_nonneg s])).2 (by linarith [Real.exp_one_lt_three, norm_nonneg s])
  have P := one_pos.trans_le (φ.one_le_poly l)
  have Q : Real.log ‖φ.poly s‖ ≤ Module.finrank ℚ K * Real.log T + (φ.logCond 0 - Real.log φ.level) := by
    have pos (v) := one_pos.trans_le (φ.one_le_shift l v)
    simp only [poly, norm_prod, norm_pow]
    rw [Real.log_prod fun v _ => (pow_pos (pos v) _).ne', logCond, add_sub_cancel_left, ← sum_mult, Finset.sum_mul, ← Finset.sum_add_distrib]
    gcongr with v
    rw [Real.log_pow, ← mul_add, ← Real.log_mul (by linarith [norm_nonneg s]) (by positivity), zero_add]; gcongr
    exacts [pos v, (norm_add₃_le ..).trans (by simp; nlinarith [norm_nonneg s, norm_nonneg (φ.shift v)])]
  have lv (ψ : Hecke K) : (ψ.level : ℝ) = Real.exp (Real.log ψ.level) := (Real.exp_log (mod_cast ψ.level_pos)).symm
  refine (norm_mul_le_of_le a b).trans ((le_mul_of_one_le_right (by positivity) (S ψ c (by linarith)).2).trans ?_)
  rw [← mul_assoc _ _ ‖ψ.series c‖]
  gcongr ?_ * ?_
  · rw [lv ψ, lv φ, ← Real.exp_log two_pos, ← Real.exp_log P, ← Real.exp_nat_mul]
    simp only [← Real.exp_add, Real.exp_le_exp, Nat.cast_ofNat]
    have o := ψ.half_le_logCond 0
    have x := Real.log_natCast_nonneg ψ.level
    have y := ψ.finrank_le 0
    have d : Module.finrank ℚ K ≤ 2 * ψ.logCond 0 := by linarith
    have u := le_mul_of_one_le_right (by linarith : 0 ≤ ψ.logCond 0) T₁
    linarith [Real.log_two_lt_d9, logCond_le le t n 0, Real.log_natCast_nonneg φ.level, mul_le_mul_of_nonneg_left d C₀,
      mul_le_mul_of_nonneg_left u C₀, mul_le_mul_of_nonneg_right d (zero_le_one.trans T₁), (Module.finrank ℚ K).cast_nonneg (α := ℝ)]
  rw [k'.eq (by linarith), norm_mul, norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_trans (by norm_num [hc]) (re_le_norm _)))

theorem logDeriv_le {δ : ℝ} (pos : 0 < δ) (le : δ ≤ 1 / 2) : ∃ C ≥ 0, ∀ {K : Type} [Field K] [NumberField K] {ψ : Hecke K}, ψ.RiemannHypothesisForCharacter →
    ∃ m τ E, ψ.IsPoleClearedLFunction m τ E ∧ ∀ s : ℂ, s.re ∈ Icc (1 / 2 + δ) 2 → ‖-logDeriv E s - m‖ ≤ C * ψ.logCond 0 * (1 + |s.im|) ^ δ := by
  obtain ⟨C, C₀, G⟩ := exists_growth
  refine ⟨12 / δ ^ 2 * C * (7 ^ δ / δ) + 2, by positivity, fun {K _ _ ψ} rh => ?_⟩
  obtain ⟨m, τ, E, h, G⟩ := G ψ
  refine ⟨m, τ, E, h, fun s hs => ?_⟩
  have o := ψ.half_le_logCond 0
  have p : 0 < ψ.logCond 0 := by linarith
  have ball {z} (k : z ∈ Metric.ball (2 + s.im * I) (3 / 2)) : |z.re - 2| < 3 / 2 ∧ ‖z‖ ≤ 4 + |s.im| := by
    rw [mem_ball_iff_norm] at k
    have : ‖2 + s.im * I‖ ≤ 2 + |s.im| := (norm_add_le ..).trans (by simp)
    exact ⟨by simpa using (abs_re_le_norm _).trans_lt k, by linarith [norm_sub_norm_le z (2 + s.im * I)]⟩
  have := norm_logDeriv_le (r := 3 / 2) (c := 2 + s.im * I) (s := s) h.mild.1 pos
    (mul_pos (mul_pos C₀ p) (Real.log_pos (x := 7 * (1 + |s.im|)) (by grind)))
    (fun z k => h.riemannHypothesis_iff_ne_zero.1 rh z (by grind)) (fun z k => G z _ _ (by grind) (by simp) (by grind)) <| by
      rw [dist_of_im_eq (by simp), Real.dist_eq]; simp; grind
  have a : ‖(m : ℂ)‖ ≤ 2 * ψ.logCond 0 * (1 + |s.im|) ^ δ :=
    le_trans (by simpa using h.le) (one_le_mul_of_one_le_of_one_le o (Real.one_le_rpow (by simp) pos.le))
  grw [norm_sub_le, norm_neg, this, a, Real.log_le_rpow_div (by positivity) pos, Real.mul_rpow (by simp) (by positivity)]
  exact le_of_eq (by ring)

end GaussianFoundations.Statement.Hecke
end
end

-- Statement/ChargedCategory.lean
section
namespace GaussianFoundations.Statement
open Equiv MeasureTheory

structure BitPermutationGraphs (L : Lin) [World L] where
  gate : Perm (Site → Bool) → AddMonoid.End L.M
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  graph : Perm (Site → Bool) → L.Sub (Unit ⊕ Unit)
  mem_graph (γ x) : x ∈ graph γ ↔ gate γ (x (.inl ())) = x (.inr ())
  const_graph {I : Finset Site} {γ} : IsGate ↑I γ → On I (graph γ) ∧ Bdl (graph γ) ∧ ht (graph γ) = 0
  gatePreservesOfSupportedCompl {ι : Type} [Finite ι] {I : Finset Site} {γ} {X : L.Sub ι} : IsGate ↑I γ → On (↑I)ᶜ X → ∀ x ∈ X, (fun i => gate γ (x i)) ∈ X
  perm_graph {I : Finset Site} {γ δ} (g : Perm Site) : IsGate ↑I γ → (∀ x, δ x ∘ g = γ (x ∘ g)) → perm g (graph γ) = graph δ
  q : (Site →₀ ℝ) → Flag (L.Sub Unit)
  const_q (ξ t) : On ξ.support (q ξ t) ∧ Bdl (q ξ t) ∧ ht (q ξ t) = 0
  perm_q (g : Perm Site) (ξ t) : perm g (q ξ t) = q (ξ.equivMapDomain g) t
  q_add (ξ η) : q (ξ + η) = q ξ + q η
  mean_q (ξ) : (q ξ).mean = 0
  pair_q (ξ η) : (q ξ).pair (q η) = ξ.sum fun s x => x * η s
  gate_q {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q ξ t
  move_q {I : Finset Site} {g : Perm Site} {γ : Perm (Site → Bool)} (ξ t) : (∀ s ∉ I, g s = s) → (∀ x, γ x ∘ g = x) →
    ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q (ξ.equivMapDomain g) t

def BitModelWithMatricesExists : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ (L : Lin) (_ : World L), Nonempty (LargeMatrices K L) ∧ Nonempty (BitPermutationGraphs L)

end GaussianFoundations.Statement
end

