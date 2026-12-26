import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Density
import Conjectures.Goldbach.B13BilateralVaughanReduction

section

/-! Cost of a primitive-character bound, after exact cancellation in the
Möbius weight.  The constant and logarithmic coefficients obey the same
two-term recurrence on squarefree moduli. -/

open Finset ArithmeticFunction AquilaHinge

namespace CentralRamp.Explicit
noncomputable section

def phiReal : ArithmeticFunction ℝ where
  toFun n := n.totient
  map_zero' := by simp

theorem phi_mult : phiReal.IsMultiplicative := by
  refine ⟨by simp [phiReal], ?_⟩
  intro m n hc
  simp [phiReal, Nat.totient_mul hc]

/-- The number of primitive Dirichlet characters. -/
def primitiveCount : ArithmeticFunction ℝ := phiReal * (moebius : ArithmeticFunction ℝ)

theorem primitive_mult : primitiveCount.IsMultiplicative :=
  phi_mult.mul isMultiplicative_moebius.intCast

theorem count_sum (d : ℕ) : ∑ q ∈ d.divisors, primitiveCount q = (d.totient:ℝ) := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, primitiveCount, mul_assoc,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  rfl

theorem primitive_at_prime {p : ℕ} (hp : p.Prime) : primitiveCount p = p - (2:ℝ) := by
  have h := count_sum (p^1)
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ, sum_range_one, pow_zero, pow_one,
    primitive_mult.map_one, Nat.totient_prime hp, Nat.cast_sub hp.pos, Nat.cast_one] at h
  linarith

theorem primitive_count_unique (f : ℕ → ℝ)
    (h : ∀ d : ℕ, 0 < d → ∑ q ∈ d.divisors, f q = (d.totient:ℝ))
    {n : ℕ} (hn : 0 < n) : f n = primitiveCount n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have he := (h n hn).trans (count_sum n).symm
    rw [← sub_eq_zero, ← sum_sub_distrib,
      sum_eq_single_of_mem n (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)] at he
    · exact sub_eq_zero.mp he
    · intro b hb hne
      have hb' := lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hb)) hne
      exact sub_eq_zero.mpr (ih b hb' (Nat.pos_of_mem_divisors hb))

theorem divisor_sum_prime_step {R : Type*} [AddCommMonoid R] {p n : ℕ}
    (hp : p.Prime) (hc : p.Coprime n) (hn : 0 < n) (f : ℕ → R) :
    ∑ d ∈ (p*n).divisors, f d = ∑ k ∈ n.divisors, (f k + f (p*k)) := by
  have hu : (p*n).divisors = n.divisors ∪ n.divisors.image (fun k => p*k) := by
    ext d
    simp only [Nat.mem_divisors, mem_union, mem_image]
    constructor
    · rintro ⟨hd, _⟩
      by_cases h : p ∣ d
      · obtain ⟨k,rfl⟩ := h
        exact Or.inr ⟨k, ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd,hn.ne'⟩,rfl⟩
      · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_mul_left.mp hd, hn.ne'⟩
    · rintro (⟨hd,_⟩ | ⟨k, ⟨hk,_⟩,rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hd _,mul_ne_zero hp.ne_zero hn.ne'⟩
      · exact ⟨Nat.mul_dvd_mul_left _ hk,mul_ne_zero hp.ne_zero hn.ne'⟩
  have hd : Disjoint n.divisors (n.divisors.image (fun k => p*k)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨k,_,rfl⟩ := mem_image.mp h2
    exact hp.coprime_iff_not_dvd.mp hc ((dvd_mul_right p k).trans (Nat.dvd_of_mem_divisors h1))
  rw [hu, sum_union hd, sum_image (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp.pos),
    sum_add_distrib]

def projection (d : ℕ) (f : ℕ → ℝ) :=
  (moebius d:ℝ) * ∑ q ∈ d.divisors, (moebius q:ℝ) * (primitiveCount q * f q)

def vFactor (d : ℕ) := projection d (fun _ => 1)

def tFactor (d : ℕ) := projection d (fun q => Real.log q)

theorem projection_linear (d : ℕ) (a b : ℝ) :
    projection d (fun q => a * Real.log q + b) = a * tFactor d + b * vFactor d := by
  unfold tFactor vFactor projection
  simp_rw [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  ring

theorem factors_one : vFactor 1 = 1 ∧ tFactor 1 = 0 := by
  simp [vFactor,tFactor,projection,primitive_mult.map_one]

theorem factors_mul {p n : ℕ} (hp : p.Prime) (hc : p.Coprime n) (hn : 0 < n) :
    vFactor (p*n) = ((p:ℝ)-3) * vFactor n ∧
    tFactor (p*n) = ((p:ℝ)-3) * tFactor n + ((p:ℝ)-2) * Real.log p * vFactor n := by
  have h (q : ℕ) (hq : q ∈ n.divisors) : p.Coprime q :=
    hc.of_dvd_right (Nat.dvd_of_mem_divisors hq)
  have ep : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold vFactor tFactor projection
  rw [isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul,
    moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
  constructor
  · rw [divisor_sum_prime_step hp hc hn, mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [isMultiplicative_moebius.map_mul_of_coprime (h q hq),Int.cast_mul,
      moebius_apply_prime hp,Int.cast_neg,Int.cast_one,primitive_mult.map_mul_of_coprime (h q hq),
      primitive_at_prime hp]
    ring
  · rw [divisor_sum_prime_step hp hc hn, mul_sum,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have eq : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hq).ne'
    dsimp only
    rw [isMultiplicative_moebius.map_mul_of_coprime (h q hq),Int.cast_mul,
      moebius_apply_prime hp,Int.cast_neg,Int.cast_one,primitive_mult.map_mul_of_coprime (h q hq),
      primitive_at_prime hp,Nat.cast_mul,Real.log_mul ep eq]
    ring

theorem factors_bounds (d : ℕ) (hs : Squarefree d) (ho : ¬ 2 ∣ d) :
    0 ≤ vFactor d ∧ vFactor d ≤ (d.totient:ℝ) ∧
    0 ≤ tFactor d ∧ tFactor d ≤ (d.totient:ℝ)*Real.log d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd : d = 1
    · subst d
      simp [factors_one.1,factors_one.2]
    obtain ⟨p,hp,n,rfl⟩ := Nat.exists_prime_and_dvd hd
    have hc := Nat.coprime_of_squarefree_mul hs
    have hn := hs.squarefree_of_dvd (dvd_mul_left n p)
    have hn' := Nat.pos_of_ne_zero hn.ne_zero
    have hl : n < p*n := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hn'
    obtain ⟨hv,hv',ht,ht'⟩ := ih n hl hn (fun h => ho (dvd_mul_of_dvd_right h p))
    have hp2 : p ≠ 2 := fun h => ho (h ▸ dvd_mul_right p n)
    have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    have hp' : 0 < (p:ℝ) := by positivity
    have hn0 : 0 < (n:ℝ) := by positivity
    have hlp := Real.log_nonneg (by linarith : 1 ≤ (p:ℝ))
    have hln := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn')
    have h3 : 0 ≤ (p:ℝ)-3 := by linarith
    have h2 : 0 ≤ (p:ℝ)-2 := by linarith
    obtain ⟨a,b⟩ := factors_mul hp hc hn'
    rw [a,b,Nat.totient_mul hc,Nat.cast_mul,Nat.totient_prime hp,Nat.cast_sub hp.pos,
      Nat.cast_one,Nat.cast_mul,Real.log_mul hp'.ne' hn0.ne']
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · exact mul_le_mul (by linarith only : (p:ℝ)-3 ≤ p-1) hv' hv (by linarith)
    · have hlin := mul_le_mul (by linarith only : (p:ℝ)-3 ≤ p-1) ht' ht (by linarith)
      have hcon := mul_le_mul (by linarith only : (p:ℝ)-2 ≤ p-1) hv' hv (by linarith)
      linarith only [hlin, mul_le_mul_of_nonneg_right hcon hlp]

end
end CentralRamp.Explicit

end

section

-- SPDX-License-Identifier: Apache-2.0
/-!
Conductor grouping for a common test function.  The finite partition,
the primitive character finset and evaluation on units come from the
indexed B13BilateralVaughanReduction (SHA256 d4e74469dc8b754ef263284db6d8902023de0cd60aecf082ff759c599ee91b2f).
No squarefreeness of the modulus is needed for the regrouping.
-/

open Finset DirichletCharacter
open B13BilateralVaughanReductionProof
open B13BilateralVaughanReductionProof.BombieriVinogradov.LargeSieve
open AquilaHinge CentralRamp.Explicit

namespace CentralRamp.Hybrid
noncomputable section

abbrev chars (q : ℕ) := DirichletCharacter ℂ q

abbrev prim (q : ℕ) := primitiveCharacters q

theorem mem_prim {q : ℕ} {χ : chars q} : χ ∈ prim q ↔ χ.IsPrimitive := by
  classical
  simp only [prim, primitiveCharacters, mem_filter, mem_univ, true_and]

/-- The lifted character has exactly the primitive value on units. -/
theorem changeLevel_nat {d q a : ℕ} (hd : q ∣ d) (ha : a.Coprime d) (χ : chars q) :
    changeLevel hd χ (a : ZMod d) = χ (a : ZMod q) := by
  rw [DyadicMixedB4MoebiusGauss.changeLevel_nat_indicator, ite_eq_left ha, one_mul]

theorem primitive_nat {d a : ℕ} (ha : a.Coprime d) (χ : chars d) :
    χ.primitiveCharacter (a : ZMod χ.conductor) = χ (a : ZMod d) := by
  have h := changeLevel_nat χ.conductor_dvd_level ha χ.primitiveCharacter
  rw [χ.changeLevel_primitiveCharacter] at h
  exact h.symm

/-- A generic partition, allowing the summand to depend on the ambient level. -/
theorem sum_lifts {A : Type*} [AddCommMonoid A] {d : ℕ} [NeZero d]
    (f : chars d → A) :
    (∑ χ : chars d, f χ) =
      ∑ q ∈ d.divisors.attach, ∑ ψ ∈ prim q.1,
        f (changeLevel (Nat.dvd_of_mem_divisors q.2) ψ) :=
  DyadicMixedB4ConductorPartition.sum_conductor_partition f

private theorem evaluate_primitive {A : Type*} {d q : ℕ} [NeZero d]
    (F : ∀ r, chars r → A) {χ : chars d} {ψ : chars q} (h : q ∣ d)
    (hc : χ.conductor = q) (he : changeLevel h ψ = χ) :
    F χ.conductor χ.primitiveCharacter = F q ψ := by
  subst q
  have eq : χ.primitiveCharacter = ψ :=
    changeLevel_injective h (χ.changeLevel_primitiveCharacter.trans he.symm)
  rw [eq]

/-- Eliminate the dependent transport before summing over divisors. -/
theorem sum_by_conductor {A : Type*} [AddCommMonoid A] {d : ℕ} [NeZero d]
    (F : ∀ q, chars q → A) :
    (∑ χ : chars d, F χ.conductor χ.primitiveCharacter) =
      ∑ q ∈ d.divisors, ∑ ψ ∈ prim q, F q ψ := by
  rw [sum_lifts, ← sum_attach d.divisors (fun q => ∑ ψ ∈ prim q, F q ψ)]
  refine sum_congr rfl fun q _ => sum_congr rfl fun ψ hψ => ?_
  have h := Nat.dvd_of_mem_divisors q.2
  exact evaluate_primitive F (χ := changeLevel h ψ) (ψ := ψ) h
    ((conductor_changeLevel ψ h).trans (mem_prim.mp hψ)) rfl

def primitiveBlock (a : ℕ) (F : ∀ q, chars q → ℂ) (q : ℕ) :=
  ∑ ψ ∈ prim q, star (ψ (a : ZMod q)) * F q ψ

def liftedBlock (a : ℕ) (F : ∀ q, chars q → ℂ) (d : ℕ) :=
  ∑ χ : chars d, star (χ (a : ZMod d)) * F χ.conductor χ.primitiveCharacter

theorem liftedBlock_eq {a d : ℕ} [NeZero d] (ha : a.Coprime d)
    (F : ∀ q, chars q → ℂ) :
    liftedBlock a F d = ∑ q ∈ d.divisors, primitiveBlock a F q := by
  unfold liftedBlock primitiveBlock
  rw [← sum_by_conductor (d := d) (fun q ψ => star (ψ (a : ZMod q)) * F q ψ)]
  exact sum_congr rfl fun χ _ => by rw [primitive_nat ha χ]

private theorem off_support {m d : ℕ} (hc : ¬ d.Coprime m) :
    sievedCoefficient m d = 0 := by
  change (if d.Coprime m then (ArithmeticFunction.moebius d : ℝ) / d.totient else 0) = 0
  exact ite_eq_right hc

/-- The test F depends only on the primitive character. Keep the real
    conductorCoeff intact until after the cancellation of the Möbius weights. -/
theorem weighted_conductor (m : ℕ) (y : ℝ) (F : ∀ q, chars q → ℂ) :
    (∑ d ∈ Icc 1 ⌊y⌋₊, (sievedCoefficient m d * (Real.log y - Real.log d)) •
      liftedBlock m F d) =
      ∑ q ∈ Icc 1 ⌊y⌋₊, conductorCoeff m y q • primitiveBlock m F q := by
  rw [← conductor_exchange m y (primitiveBlock m F)]
  refine sum_congr rfl fun d hd => ?_
  haveI : NeZero d := ⟨(show 0 < d from (mem_Icc.mp hd).1).ne'⟩
  by_cases hc : d.Coprime m
  · rw [liftedBlock_eq hc.symm]
  · simp only [off_support hc, zero_mul, zero_smul]

/-- No coprimality hypothesis on n. A nonunit cannot hit a unit class. -/
theorem character_orthogonality {a d : ℕ} [NeZero d] (ha : a.Coprime d) (n : ℕ) :
    (∑ χ : chars d, star (χ (a : ZMod d)) * χ (n : ZMod d)) =
      if Nat.ModEq d n a then (d.totient : ℂ) else 0 := by
  have hu := (ZMod.isUnit_iff_coprime a d).mpr ha
  have hstar (χ : chars d) : star (χ (a : ZMod d)) = χ ((a : ZMod d)⁻¹) := by
    simpa only [ZMod.coe_unitOfCoprime] using
      star_character_apply_unit χ (ZMod.unitOfCoprime a ha)
  simp_rw [hstar]
  rw [sum_char_inv_mul_char_eq ℂ hu]
  by_cases hm : Nat.ModEq d n a
  · have he : (a : ZMod d) = n := ((ZMod.natCast_eq_natCast_iff n a d).mpr hm).symm
    rw [ite_eq_left he, ite_eq_left hm]
  · have he : (a : ZMod d) ≠ n := fun h => hm ((ZMod.natCast_eq_natCast_iff n a d).mp h.symm)
    rw [ite_eq_right he, ite_eq_right hm]

def twist (s : Finset ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : chars q) :=
  ∑ n ∈ s, f n * χ (n : ZMod q)

def ap (s : Finset ℕ) (f : ℕ → ℂ) (a d : ℕ) :=
  ∑ n ∈ s.filter (fun n => Nat.ModEq d n a), f n

theorem orthogonality {a d : ℕ} [NeZero d] (ha : a.Coprime d)
    (s : Finset ℕ) (f : ℕ → ℂ) :
    (d.totient : ℂ) * ap s f a d =
      ∑ χ : chars d, star (χ (a : ZMod d)) * twist s f d χ := by
  unfold ap twist
  rw [sum_filter]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = (∑ χ : chars d, star (χ (a : ZMod d)) * χ (n : ZMod d)) * f n := by
      rw [character_orthogonality ha n]
      split <;> simp
    _ = _ := by
      rw [sum_mul]
      exact sum_congr rfl fun χ _ => by ring

/-- Exact correction to the lifted primitive sum. Only nonunits contribute.
At prime arguments exceeding the ambient modulus the correction vanishes. -/
def nonunitBlock (s : Finset ℕ) (f : ℕ → ℂ) (a d : ℕ) :=
  liftedBlock a (twist (s.filter fun n => ¬ n.Coprime d) f) d

theorem liftedBlock_twist {a d : ℕ} [NeZero d] (ha : a.Coprime d)
    (s : Finset ℕ) (f : ℕ → ℂ) :
    liftedBlock a (twist s f) d =
      (d.totient : ℂ) * ap s f a d + nonunitBlock s f a d := by
  rw [orthogonality ha]
  unfold nonunitBlock liftedBlock
  rw [← sum_add_distrib]
  refine sum_congr rfl fun χ _ => ?_
  rw [← mul_add]
  refine congrArg (fun z : ℂ => star (χ (a : ZMod d)) * z) ?_
  unfold twist
  rw [sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hc : n.Coprime d
  · rw [ite_eq_right (not_not.mpr hc), add_zero, primitive_nat hc χ]
  · have hzero : χ (n : ZMod d) = 0 :=
      MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n d).mp h))
    rw [ite_eq_left hc, hzero, mul_zero, zero_add]

theorem weighted_ap_with_correction (s : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) (y : ℝ) :
    (∑ d ∈ Icc 1 ⌊y⌋₊, (sievedCoefficient m d * (Real.log y - Real.log d)) •
      ((d.totient : ℂ) * ap s f m d + nonunitBlock s f m d)) =
      ∑ q ∈ Icc 1 ⌊y⌋₊, conductorCoeff m y q • primitiveBlock m (twist s f) q := by
  rw [← weighted_conductor m y (twist s f)]
  refine sum_congr rfl fun d hd => ?_
  haveI : NeZero d := ⟨(show 0 < d from (mem_Icc.mp hd).1).ne'⟩
  by_cases hc : d.Coprime m
  · rw [liftedBlock_twist hc.symm]
  · simp only [off_support hc, zero_mul, zero_smul]

theorem weighted_ap (s : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) (y : ℝ)
    (hs : ∀ d ∈ Icc 1 ⌊y⌋₊, ∀ n ∈ s, n.Coprime d) :
    (∑ d ∈ Icc 1 ⌊y⌋₊, (sievedCoefficient m d * (Real.log y - Real.log d)) •
      ((d.totient : ℂ) * ap s f m d)) =
      ∑ q ∈ Icc 1 ⌊y⌋₊, conductorCoeff m y q • primitiveBlock m (twist s f) q := by
  rw [← weighted_ap_with_correction s f m y]
  refine sum_congr rfl fun d hd => ?_
  have hempty : s.filter (fun n => ¬ n.Coprime d) = ∅ := by
    ext n
    simp only [mem_filter, notMem_empty, iff_false]
    exact fun h => h.2 (hs d hd n h.1)
  simp [nonunitBlock, liftedBlock, hempty, twist]

theorem cancel_totient (m : ℕ) (y : ℝ) (G : ℕ → ℂ) :
    (∑ d ∈ Icc 1 ⌊y⌋₊, (sievedCoefficient m d * (Real.log y - Real.log d)) •
      ((d.totient : ℂ) * G d)) =
      ∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d.Coprime m),
        ((ArithmeticFunction.moebius d : ℝ) * (Real.log y - Real.log d)) • G d := by
  rw [sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases hc : d.Coprime m
  · have hp : 0 < d := (mem_Icc.mp hd).1
    have hφ : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp).ne'
    have hmul : (d.totient : ℂ) * G d = (d.totient : ℝ) • G d := by
      rw [Complex.real_smul, Complex.ofReal_natCast]
    have hcoef : sievedCoefficient m d = (ArithmeticFunction.moebius d : ℝ) / d.totient := by
      simp only [sievedCoefficient, ArithmeticFunction.coe_mk, ite_eq_left hc]
    rw [ite_eq_left hc, hmul, ← mul_smul, hcoef, mul_right_comm, div_mul_cancel₀ _ hφ]
  · rw [ite_eq_right hc, off_support hc, zero_mul, zero_smul]

/-- With an arbitrary finite weight, add the indicated correction to the
    progression sum before comparing it to the primitive sum. -/
theorem weighted_sieve (s : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) (y : ℝ) :
    (∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d.Coprime m),
      ((ArithmeticFunction.moebius d : ℝ) * (Real.log y - Real.log d)) • ap s f m d) +
    (∑ d ∈ Icc 1 ⌊y⌋₊, (sievedCoefficient m d * (Real.log y - Real.log d)) •
      nonunitBlock s f m d) =
      ∑ q ∈ Icc 1 ⌊y⌋₊, conductorCoeff m y q • primitiveBlock m (twist s f) q := by
  rw [← weighted_ap_with_correction s f m y]
  simp_rw [smul_add]
  rw [sum_add_distrib, cancel_totient m y (ap s f m)]

theorem weighted_primes (s : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) (y : ℝ)
    (hs : ∀ p ∈ s, p.Prime ∧ ⌊y⌋₊ < p) :
    (∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d.Coprime m),
      ((ArithmeticFunction.moebius d : ℝ) * (Real.log y - Real.log d)) • ap s f m d) =
      ∑ q ∈ Icc 1 ⌊y⌋₊, conductorCoeff m y q • primitiveBlock m (twist s f) q := by
  have hu : ∀ d ∈ Icc 1 ⌊y⌋₊, ∀ p ∈ s, p.Coprime d := by
    intro d hd p hp
    obtain ⟨hl, hr⟩ := mem_Icc.mp hd
    exact Nat.coprime_of_lt_prime (by omega) (hr.trans_lt (hs p hp).2) (hs p hp).1
  rw [← weighted_ap s f m y hu, cancel_totient m y (ap s f m)]

/-- The sharp prime window in the frozen statement. -/
theorem short_conductor {X : ℕ} (hx : 128 ≤ X) :
    (total X (short X) : ℂ) =
      ∑ q ∈ Icc 1 ⌊root X⌋₊, conductorCoeff X (root X) q •
        primitiveBlock X (twist (window X) (fun p => (Real.log p : ℂ))) q := by
  have hs : ∀ p ∈ window X, p.Prime ∧ ⌊root X⌋₊ < p := by
    intro p hp
    obtain ⟨hp', _, _, hgt⟩ := central hx hp
    exact ⟨hp', lt_of_not_ge fun h => hgt.not_ge ((root_cut X p).mp h)⟩
  rw [exchange hx, Complex.ofReal_sum,
    ← weighted_primes (window X) (fun p => (Real.log p : ℂ)) X (root X) hs]
  refine sum_congr rfl fun d _ => ?_
  rw [weight, log_root (show 0 < X by omega), theta, ap, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_sum]

theorem norm_nonunitBlock_le (s : Finset ℕ) (f : ℕ → ℂ) (m d : ℕ) [NeZero d] :
    ‖nonunitBlock s f m d‖ ≤
      (d.totient : ℝ) * ∑ n ∈ s.filter (fun n => ¬ n.Coprime d), ‖f n‖ := by
  let E := s.filter (fun n => ¬ n.Coprime d)
  have hc : (univ : Finset (chars d)).card = d.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  unfold nonunitBlock liftedBlock
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _χ : chars d, ∑ n ∈ E, ‖f n‖ := by
      refine sum_le_sum fun χ _ => ?_
      rw [norm_mul, norm_star]
      refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      unfold twist
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc]

theorem norm_primitiveBlock_le (m : ℕ) (F : ∀ q, chars q → ℂ) (q : ℕ) :
    ‖primitiveBlock m F q‖ ≤ ∑ ψ ∈ prim q, ‖F q ψ‖ := by
  unfold primitiveBlock
  refine (norm_sum_le _ _).trans (sum_le_sum fun ψ _ => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)

end
end CentralRamp.Hybrid

end

section

/-! Primitive traces with a common principal term.
Prices are affine in log q. The final surcharge is once per conductor. -/

open Finset ArithmeticFunction AquilaHinge CentralRamp.Hybrid

namespace CentralRamp.Explicit
noncomputable section

theorem card_prim {q : ℕ} (hq : 0 < q) : ((prim q).card:ℝ) = primitiveCount q := by
  refine primitive_count_unique (fun q => ((prim q).card:ℝ)) ?_ hq
  intro d hd
  haveI : NeZero d := ⟨hd.ne'⟩
  have h := sum_by_conductor (d := d) (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at h
  rw [← h, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

theorem count_pos {q : ℕ} (hq : 0 < q) : 0 ≤ primitiveCount q := by
  rw [← card_prim hq]
  positivity

def prices (y a b : ℝ) :=
  ∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
    (a*tFactor d + b*vFactor d) / (d.totient:ℝ) * (Real.log y - Real.log d)

theorem projection_cost {m : ℕ} {y a b : ℝ} (he : Even m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑ q ∈ Icc 1 ⌊y⌋₊, |conductorCoeff m y q| *
      (primitiveCount q * (a * Real.log q + b))) ≤ prices y a b := by
  rw [conductor_cost he, prices, sum_filter]
  refine sum_le_sum fun d hd => ?_
  have hh : 0 ≤ Real.log y - Real.log d := by
    obtain ⟨hp,hy,_⟩ := real_column_mem hd
    exact sub_nonneg.mpr (Real.log_le_log (by positivity)
      ((Nat.le_floor_iff hy.le).mp (mem_Icc.mp hd).2))
  by_cases hs : ¬ 2 ∣ d ∧ Squarefree d
  · rw [ite_eq_left hs]
    by_cases hc : d.Coprime m
    · have h := projection_linear d a b
      unfold projection at h
      rw [← h]
      change (if d.Coprime m then (moebius d:ℝ) / (d.totient:ℝ) else 0) * _ * _ ≤ _
      rw [ite_eq_left hc]
      dsimp only
      exact le_of_eq (by ring)
    · obtain ⟨h0,_,h1,_⟩ := factors_bounds d hs.2 hs.1
      simp only [sievedCoefficient, ArithmeticFunction.coe_mk, ite_eq_right hc,zero_mul]
      positivity
  · have hz : sievedCoefficient m d = 0 := by
      by_cases hc : d.Coprime m
      · have ho : ¬ 2 ∣ d := by
          intro h
          have := Nat.eq_one_of_dvd_coprimes hc h (even_iff_two_dvd.mp he)
          omega
        have hn : ¬ Squarefree d := fun h => hs ⟨ho,h⟩
        simp [sievedCoefficient, moebius_eq_zero_of_not_squarefree hn]
      · simp [sievedCoefficient, hc]
    rw [ite_eq_right hs, hz,zero_mul,zero_mul]

theorem prices_rough {y a b : ℝ} (hy : 1 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    prices y a b ≤ (a * Real.log y + b) * ((y + Real.log y)/2) := by
  let S := (Icc 1 ⌊y⌋₊).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d)
  have sub : S ⊆ Icc 1 ⌊y⌋₊ := filter_subset _ _
  have hsum := odd_log_sum_le (Nat.floor_le (zero_le_one.trans hy)) hy sub
    (fun d hd hed => (mem_filter.mp hd).2.1 (even_iff_two_dvd.mp hed))
  have hl := Real.log_nonneg hy
  calc
    _ ≤ ∑ d ∈ S, (a * Real.log y + b) * (Real.log y - Real.log d) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd',ho,hs⟩ := mem_filter.mp hd
      obtain ⟨hp,hu⟩ := mem_Icc.mp hd'
      have hlog := Real.log_le_log (by exact_mod_cast (show 0 < d from hp) : 0 < (d:ℝ))
        ((Nat.le_floor_iff (zero_le_one.trans hy)).mp hu)
      have hp' : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hp
      obtain ⟨_,hv,_,ht⟩ := factors_bounds d hs ho
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hlog)
      rw [div_le_iff₀ hp']
      have htt := ht.trans (mul_le_mul_of_nonneg_left hlog hp'.le)
      linarith only [mul_le_mul_of_nonneg_left htt ha, mul_le_mul_of_nonneg_left hv hb]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith only [hsum]) (by positivity)

def traces (m : ℕ) (y : ℝ) (F : ∀ q, chars q → ℂ) :=
  ∑ q ∈ Icc 1 ⌊y⌋₊, conductorCoeff m y q • primitiveBlock m F q

theorem conductor_one (m : ℕ) {y : ℝ} (hy : 1 ≤ y) : conductorCoeff m y 1 = mass m y := by
  rw [conductor_factor _ (mem_Icc.mpr ⟨le_rfl,(Nat.one_le_floor_iff y).mpr hy⟩)]
  simp [sievedCoefficient]

theorem principal_trace (m : ℕ) {y : ℝ} (hy : 1 ≤ y) (M : ℂ) :
    traces m y (fun q _ => if q = 1 then M else 0) = mass m y • M := by
  unfold traces
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,(Nat.one_le_floor_iff y).mpr hy⟩)]
  · have h : prim 1 = {1} := by
      ext χ
      rw [mem_prim, mem_singleton]
      have he : χ = 1 := DirichletCharacter.level_one _
      rw [he]
      exact iff_of_true DirichletCharacter.conductor_one rfl
    have hm : (m : ZMod 1) = 1 := Subsingleton.elim _ _
    simp [primitiveBlock, h, hm, conductor_one m hy]
  · intro q _ hq
    simp [primitiveBlock, hq]

theorem traces_sub (m : ℕ) (y : ℝ) (F G : ∀ q, chars q → ℂ) :
    traces m y F - traces m y G = traces m y (fun q χ => F q χ - G q χ) := by
  simp only [traces, primitiveBlock, mul_sub, sum_sub_distrib, smul_sub]

theorem traces_bound {m : ℕ} {y a b c : ℝ} (he : Even m) (hy : 1 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (F : ∀ q, chars q → ℂ) (M : ℂ)
    (h : ∀ q ∈ Icc 1 ⌊y⌋₊,
      (∑ χ ∈ prim q, ‖F q χ - (if q = 1 then M else 0)‖) ≤
        primitiveCount q * (a * Real.log q + b) + c) :
    ‖traces m y F - mass m y • M‖ ≤ prices y a b + Real.log y * c := by
  rw [← principal_trace m hy M, traces_sub]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (add_le_add_left (projection_cost he ha hb) _)
  rw [← conductor_l1 he hy, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [norm_smul, Real.norm_eq_abs, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_primitiveBlock_le _ _ _).trans (h q hq)) (abs_nonneg _)

theorem traces_bound_pointwise {m : ℕ} {y a b c : ℝ} (he : Even m) (hy : 1 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (F : ∀ q, chars q → ℂ) (M : ℂ)
    (h : ∀ q ∈ Icc 1 ⌊y⌋₊, ∀ χ ∈ prim q,
      ‖F q χ - (if q = 1 then M else 0)‖ ≤ a * Real.log q + b + (if q = 1 then c else 0)) :
    ‖traces m y F - mass m y • M‖ ≤ prices y a b + Real.log y * c := by
  apply traces_bound he hy ha hb F M
  intro q hq
  refine (sum_le_sum (h q hq)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_prim (real_column_mem hq).1, mul_add]
  by_cases e : q = 1
  · subst q
    simp [primitive_mult.map_one]
  · simp [e,hc]

end
end CentralRamp.Explicit

end

section

/-! Exact positive integral of the projected character prices.
This form also controls the price at a smaller cutoff by monotonicity. -/
open Finset ArithmeticFunction AquilaHinge

namespace CentralRamp.Explicit
noncomputable section

theorem prices_projected (y a b : ℝ) :
    prices y a b = ∑ q ∈ Icc 1 ⌊y⌋₊, |conductorCoeff 2 y q| *
      (primitiveCount q * (a*Real.log q+b)) := by
  rw [conductor_cost (by decide : Even 2), prices, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  have hc : d.Coprime 2 ↔ ¬ 2 ∣ d := by
    rw [Nat.coprime_two_right, ← even_iff_two_dvd, Nat.not_even_iff_odd]
  by_cases hs : Squarefree d
  · rw [← projection_linear]
    simp only [sievedCoefficient,ArithmeticFunction.coe_mk,hc,hs,and_true,projection]
    split <;> ring
  · simp [sievedCoefficient,hs,moebius_eq_zero_of_not_squarefree hs]

theorem prices_scale (y a b u : ℝ) : prices y (u*a) (u*b) = u * prices y a b := by
  rw [prices,prices,mul_sum]
  exact sum_congr rfl fun d _ => by ring

theorem prices_monotone (y : ℝ) {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    prices y a b ≤ prices y a' b' := by
  rw [prices_projected, prices_projected]
  refine sum_le_sum fun d hd => ?_
  have hp := (real_column_mem hd).1
  have hl := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hp)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right ha hl) hb) (count_pos hp)) (abs_nonneg _)

theorem prices_nonneg (y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ prices y a b := by
  have hz : prices y 0 0 = 0 := by simp [prices]
  exact hz.symm.trans_le (prices_monotone y ha hb)

theorem prices_log_bound {y a b : ℝ} (ha : 0 ≤ a) :
    prices y a b ≤ (a * Real.log y+b) * prices y 0 1 := by
  rw [prices_projected,prices_projected,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hy,_⟩ := real_column_mem hd
  have hl := Real.log_le_log (by positivity : 0 < (d:ℝ))
    ((Nat.le_floor_iff hy.le).mp (mem_Icc.mp hd).2)
  rw [zero_mul,zero_add,mul_one,← mul_assoc,mul_comm (a*Real.log y+b)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hl ha) le_rfl)
    (mul_nonneg (abs_nonneg _) (count_pos hp))

end
end CentralRamp.Explicit

end

section

-- SPDX-License-Identifier: Apache-2.0
/-!
Primitive character traces and counts. Möbius inversion is used only on
divisors of the target modulus, where a unit at the top is still a unit.
The bound n - 1 on a primitive trace needs no squarefreeness assumption.
-/

open Finset ArithmeticFunction
open scoped Classical

namespace CentralRamp.Hybrid
noncomputable section

private theorem primitive_inversion {q : ℕ} [NeZero q]
    (F : ∀ d, chars d → ℂ) (g : ℕ → ℂ)
    (hg : ∀ d > 0, d ∣ q →
      (∑ χ : chars d, F χ.conductor χ.primitiveCharacter) = g d) :
    (∑ ψ ∈ prim q, F q ψ) =
      ∑ d ∈ q.divisors, (moebius (q / d) : ℂ) * g d := by
  let s : Set ℕ := {d | d ∣ q}
  have hs : ∀ m n, m ∣ n → n ∈ s → m ∈ s := fun _ _ h hn => dvd_trans h hn
  have ht : ∀ d > 0, d ∈ s → (∑ r ∈ d.divisors, ∑ ψ ∈ prim r, F r ψ) = g d := by
    intro d hd h
    have : NeZero d := ⟨hd.ne'⟩
    rw [← sum_by_conductor F]
    exact hg d hd h
  have hinv := (sum_eq_iff_sum_mul_moebius_eq_on
    (f := fun r => ∑ ψ ∈ prim r, F r ψ) (g := g) s hs).mp ht q (NeZero.pos q) (dvd_refl q)
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (moebius a : ℂ) * g b)] at hinv
  exact hinv.symm

theorem primitive_trace_unit {n q : ℕ} [NeZero q] (hn : n.Coprime q) :
    (∑ ψ ∈ prim q, ψ (n : ZMod q)) =
      ∑ d ∈ q.divisors, (moebius (q / d) : ℂ) *
        (if Nat.ModEq d n 1 then (d.totient : ℂ) else 0) := by
  refine primitive_inversion (fun r ψ => ψ (n : ZMod r))
    (fun d => if Nat.ModEq d n 1 then (d.totient : ℂ) else 0) ?_
  intro d hd h
  have : NeZero d := ⟨hd.ne'⟩
  have he : (n : ZMod d) = 1 ↔ Nat.ModEq d n 1 := by
    simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff n 1 d
  simp_rw [primitive_nat (Nat.Coprime.of_dvd_right h hn)]
  rw [DirichletCharacter.sum_characters_eq ℂ]
  simp only [he]

theorem primitive_trace_nonunit {n q : ℕ} (hn : ¬ n.Coprime q) :
    (∑ ψ ∈ prim q, ψ (n : ZMod q)) = 0 := by
  exact sum_eq_zero fun ψ _ => ψ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))

theorem norm_primitive_trace_le {n q : ℕ} [NeZero q] (hn : 2 ≤ n) :
    ‖∑ ψ ∈ prim q, ψ (n : ZMod q)‖ ≤ (n : ℝ) - 1 := by
  have he : ((n-1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← he]
  by_cases hu : n.Coprime q
  · rw [primitive_trace_unit hu]
    let T := q.divisors.filter fun d => Nat.ModEq d n 1
    have hsub : T ⊆ (n-1).divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2.symm.dvd', by omega⟩
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    calc
      _ ≤ ∑ d ∈ T, (d.totient : ℝ) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_of_le_one_left (Nat.cast_nonneg d.totient)
          (B13BilateralVaughanReductionProof.DyadicMixedB4MoebiusGauss.norm_moebiusComplex_le_one
            (q / d))
      _ ≤ ∑ d ∈ (n-1).divisors, (d.totient : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ = _ := by rw [← Nat.cast_sum, Nat.sum_totient]
  · rw [primitive_trace_nonunit hu, norm_zero]
    exact Nat.cast_nonneg _

theorem abs_re_primitive_trace_le {n q : ℕ} [NeZero q] (hn : 2 ≤ n) :
    |∑ ψ ∈ prim q, (ψ (n : ZMod q)).re| ≤ (n : ℝ) - 1 := by
  rw [← Complex.re_sum]
  exact (Complex.abs_re_le_norm _).trans (norm_primitive_trace_le hn)

/-- For odd q, the number of even primitive characters minus the number
    of odd primitive characters equals μ(q), including at q = 1. -/
theorem primitive_trace_neg_one {q : ℕ} [NeZero q] (ho : Odd q) :
    (∑ ψ ∈ prim q, ψ (-1)) = (moebius q : ℂ) := by
  let g : ℕ → ℂ := fun d => if d = 1 then 1 else 0
  have hg : ∀ d > 0, d ∣ q →
      (∑ χ : chars d, χ.primitiveCharacter (-1)) = g d := by
    intro d hd hdq
    have : NeZero d := ⟨hd.ne'⟩
    have hneg (χ : chars d) : χ.primitiveCharacter (-1) = χ (-1) := by
      have hu : IsCoprime (-1 : ℤ) (d : ℤ) := ⟨-1, 0, by ring⟩
      simpa using χ.primitiveCharacter_apply_of_isCoprime hu
    simp_rw [hneg]
    rw [DirichletCharacter.sum_characters_eq ℂ]
    by_cases he : d = 1
    · subst d
      have h : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
      simp [g, h]
    · have h : (-1 : ZMod d) ≠ 1 := by
        intro hz
        have htwo : (2 : ZMod d) = 0 := by linear_combination -hz
        have hd2 := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using htwo)
        exact he (Nat.eq_one_of_dvd_coprimes ho.coprime_two_right hdq hd2)
      rw [ite_eq_right h]
      simp [g, he]
  rw [primitive_inversion (fun _ ψ => ψ (-1)) g hg,
    sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr (NeZero.ne q))]
  · simp [g]
  · intro d _ hd
    simp [g, hd]

/-- Average any two parity constants without counting parity subtypes. -/
theorem sum_primitive_parity {q : ℕ} [NeZero q] (ho : Odd q) (E O : ℝ) :
    (∑ ψ ∈ prim q, if ψ.Even then E else O) =
      (prim q).card * ((E + O) / 2) + (moebius q : ℝ) * ((E - O) / 2) := by
  have hsum : (∑ ψ ∈ prim q, (ψ (-1)).re) = (moebius q : ℝ) := by
    rw [← Complex.re_sum, primitive_trace_neg_one ho, Complex.intCast_re]
  calc
    _ = ∑ ψ ∈ prim q, ((E + O) / 2 + (ψ (-1)).re * ((E - O) / 2)) := by
      refine sum_congr rfl fun ψ _ => ?_
      rcases ψ.even_or_odd with he | hodd
      · rw [ite_eq_left he, show ψ (-1) = 1 from he, Complex.one_re]
        ring
      · rw [ite_eq_right hodd.not_even, show ψ (-1) = -1 from hodd, Complex.neg_re, Complex.one_re]
        ring
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, hsum]

end
end CentralRamp.Hybrid

end
