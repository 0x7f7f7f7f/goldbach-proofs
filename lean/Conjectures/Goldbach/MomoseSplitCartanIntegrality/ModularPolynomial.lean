import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M032

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ModularPolynomial in the Goldbach archive (Apache-2.0).

section PhiPrimeJ

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
via CGandGameEngineLearner/goldbach-proofs at c5da554a9fe50e81035c99b22e0c75c63a87eb54.
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
LevelOne.lean and JInvariant.lean (SerreTorsionUniform.S09LevelOne and
S08JInvariant). Restricted to the QSeriesFunction API and the integer
coefficient descent required for the prime modular polynomial.
-/

open Modular
namespace PhiPrime
section LevelOne
open UpperHalfPlane ModularForm Derivative Real LaurentSeries
open Function.Periodic (qParam)
open scoped PowerSeries MatrixGroups ArithmeticFunction.sigma

theorem hasQExpansion_modularForm {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    HasQExpansion 1 F (qExpansion 1 F) :=
  hasQExpansion_ofPowerSeries_iff.2 fun τ => by
    simpa using ModularForm.hasSum_qExpansion F one_pos one_mem_strictPeriods_SL τ

theorem qExpansion_E₄_coeff (n : ℕ) :
    (qExpansion 1 E₄).coeff n = if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
  norm_num [E₄, EisensteinSeries.E_qExpansion_coeff _ (show Even 4 by decide),
    show bernoulli 4 = -1 / 30 by decide +kernel]

theorem qExpansion_E₆_coeff (n : ℕ) :
    (qExpansion 1 E₆).coeff n = if n = 0 then 1 else -504 * (σ 5 n : ℂ) := by
  norm_num [E₆, EisensteinSeries.E_qExpansion_coeff _ (show Even 6 by decide),
    show bernoulli 6 = 1 / 42 by decide +kernel]

theorem hasQExpansion_eulerFunction : HasQExpansion 1 (fun τ => eulerFunction (qParam 1 τ))
    (HahnSeries.ofPowerSeries ℤ ℂ (.pentagonalSeries ℂ)) :=
  hasQExpansion_ofPowerSeries_iff.2 fun τ => by
    simpa using hasSum_eulerFunction_pentagonalSeries (norm_qParam_lt_one 1 τ)

theorem discriminant_eq_mul_eulerFunction (τ : ℍ) :
    discriminant τ = qParam 1 τ * eulerFunction (qParam 1 τ) ^ 24 := by
  simpa [discriminant_eq_q_prod, eta_q, Function.Periodic.qParam_ne_zero] using
    ((hasProd_eulerFunction (norm_qParam_lt_one 1 τ)).pow 24).tprod_eq

theorem hasQExpansion_discriminant : HasQExpansion 1 discriminant (qExpansion 1 discriminant) :=
  hasQExpansion_modularForm (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

theorem qExpansion_discriminant : (qExpansion 1 discriminant : ℂ⸨X⸩) =
    .single 1 1 * (PowerSeries.pentagonalSeries ℂ : ℂ⸨X⸩) ^ 24 :=
  hasQExpansion_discriminant.unique <| by
    simpa [Pi.mul_def, ← discriminant_eq_mul_eulerFunction] using
      (hasQExpansion_single 1 1).mul (hasQExpansion_eulerFunction.pow 24)

theorem coeff_zero_pentagonalSeries : (PowerSeries.pentagonalSeries ℂ).coeff 0 = 1 := by
  simpa [pentagonal] using PowerSeries.coeff_pentagonalSeries_pentagonal ℂ 0

theorem startsWith_discriminant : StartsWith (qExpansion 1 discriminant : ℂ⸨X⸩) 1 1 := by
  rw [qExpansion_discriminant]
  generalize 24 = k
  simpa [↓coeff_zero_pentagonalSeries] using
    (startsWith_single 1 1).mul ((startsWith_ofPowerSeries (.pentagonalSeries ℂ)).pow k)

variable (N : ℕ) [NeZero N] (a b : ℕ) (n : ℤ)

theorem hasQExpansion_monomial : HasQExpansion N (⇑E₄ ^ a * ⇑E₆ ^ b * discriminant ^ n)
    (substXPow N
      (qExpansion 1 E₄ ^ a * qExpansion 1 E₆ ^ b * qExpansion 1 discriminant ^ n)) := by
  have product :=
    (((hasQExpansion_modularForm E₄).pow a).mul ((hasQExpansion_modularForm E₆).pow b)).mul
    (hasQExpansion_discriminant.zpow discriminant_ne_zero n)
  exact (hasQExpansion_substXPow_iff (one_mul N)).2 product

noncomputable def levelOneMonomial : QSeriesFunction N :=
  (hasQExpansion_monomial N a b n).toQSeriesFunction

@[simp] theorem levelOneMonomial_apply (τ : ℍ) :
    levelOneMonomial N a b n τ = E₄ τ ^ a * E₆ τ ^ b * discriminant τ ^ n := (rfl)

theorem startsWith_levelOneMonomial : StartsWith (levelOneMonomial N a b n).series (N * n) 1 := by
  have numerator := ((startsWith_ofPowerSeries (qExpansion 1 E₄)).pow a).mul
    ((startsWith_ofPowerSeries (qExpansion 1 E₆)).pow b)
  rw [qExpansion_E₄_coeff, qExpansion_E₆_coeff] at numerator
  simpa [levelOneMonomial] using (numerator.mul (startsWith_discriminant.zpow n)).substXPow N

variable {N a b n} in

theorem levelOneMonomial_mem_coeffSubring (S : Subring ℂ) :
    (levelOneMonomial N a b n).series ∈ coeffSubring S := by
  have h₄ : ↑(qExpansion 1 E₄) ∈ coeffSubring S :=
    ofPowerSeries_mem_coeffSubring fun n => by simp [qExpansion_E₄_coeff, ite_mem, mul_mem]
  have h₆ : ↑(qExpansion 1 E₆) ∈ coeffSubring S :=
    ofPowerSeries_mem_coeffSubring fun n => by simp [qExpansion_E₆_coeff, ite_mem, mul_mem]
  have euler : HahnSeries.ofPowerSeries ℤ ℂ (.pentagonalSeries ℂ) ∈ coeffSubring S :=
    ofPowerSeries_mem_coeffSubring fun n => by
      simp only [PowerSeries.pentagonalSeries, PowerSeries.coeff_mk]
      split_ifs <;> simp [pow_mem]
  have hΔ : ↑(qExpansion 1 discriminant) ∈ coeffSubring S := by
    rw [qExpansion_discriminant]
    generalize 24 = k
    exact mul_mem (single_mem_coeffSubring 1 S.one_mem) (pow_mem euler k)
  exact substXPow_mem_coeffSubring N (mul_mem (mul_mem (pow_mem h₄ a) (pow_mem h₆ b))
    (startsWith_discriminant.zpow_mem_coeffSubring hΔ n))

end LevelOne

open UpperHalfPlane ModularForm Polynomial Real LaurentSeries
open ModularGroup (sl_moeb)
open scoped MatrixGroups Manifold Modular

variable (N : ℕ) [NeZero N]

noncomputable def jFunction : QSeriesFunction N := levelOneMonomial N 3 0 (-1)

@[simp] theorem coe_jFunction : jFunction N = jInvariant := by
  simp [funext_iff, jFunction, jInvariant, div_eq_mul_inv]

theorem startsWith_jFunction : StartsWith (jFunction N).series (-N) 1 := by
  simpa [jFunction] using startsWith_levelOneMonomial N 3 0 (-1)

variable {N} in

theorem coeff_smul_jFunction_pow_mem {S : AddSubgroup ℂ} {c : ℂ} (hc : c ∈ S) (k : ℕ) (n : ℤ) :
    (c • jFunction N ^ k).series.coeff n ∈ S := by
  have integral : (jFunction N).series ^ k ∈ coeffSubring ⊥ :=
    pow_mem (levelOneMonomial_mem_coeffSubring ⊥) k
  obtain ⟨m, hm⟩ := Subring.mem_bot.1 (integral n)
  simpa [← hm, mul_comm c] using zsmul_mem hc m

variable {N} {f : QSeriesFunction N}

section Invariant

variable (hf : ∀ (g : SL(2, ℤ)) τ, f (g • τ) = f τ)
include hf

theorem exists_eq_algebraMap_of_zero_le_orderTop (pole_le : 0 ≤ f.series.orderTop) :
    ∃ c, f = algebraMap ℂ _ c := by

  obtain ⟨u, -, largest⟩ := f.hasQExpansion.exists_norm_le pole_le ⟨⟨0, 1 / 2⟩, one_half_pos⟩
  have isMaxOn : IsMaxOn (norm ∘ f) .univ u := fun z _ => by
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_one_half_le_im_smul z
    simpa only [hf] using! largest _ hγ
  exact ⟨f u, QSeriesFunction.ext fun z =>
    f.mdifferentiable.mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_univ
      isOpen_univ trivial isMaxOn trivial⟩

variable {S : AddSubgroup ℂ}

theorem exists_eq_aeval_jFunction {A : ℕ} (pole_le : (-A : ℤ) ≤ f.series.orderTop)
    (mem : ∀ n ≤ 0, f.series.coeff n ∈ S) :
    ∃ P : ℂ[X], P.natDegree ≤ A / N ∧ (∀ n, P.coeff n ∈ S) ∧ f = P.aeval (jFunction N) := by
  induction A generalizing f with
  | zero =>

    obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_zero_le_orderTop hf pole_le
    have c_mem : c ∈ S := by simpa using mem 0 le_rfl
    exact ⟨C c, by simp, by simp [coeff_C, ite_mem, c_mem], by simp⟩
  | succ A ih =>

    set c := f.series.coeff (-(A + 1 : ℕ))
    set k := (A + 1) / N
    have c_mem : c ∈ S := mem _ (by omega)
    have leading : StartsWith (c • jFunction N ^ k).series (-(A + 1 : ℕ)) c := by
      by_cases dvd : N ∣ A + 1
      · rw [← Nat.div_mul_cancel dvd]
        simpa [k] using ((startsWith_jFunction N).pow k).smul c
      · have zero : c = 0 :=
          f.hasQExpansion.coeff_eq_zero_of_not_dvd (hf _) (dvd_neg.not.2 (mod_cast dvd))
        simpa [zero] using startsWith_single _ (0 : ℂ)
    obtain ⟨P, degree_le, P_mem, eq⟩ := ih (f := f - c • jFunction N ^ k)
      (by simp [hf, jInvariant_smul, -sl_moeb])
      (by simpa using StartsWith.le_orderTop_sub (k := -A) ⟨pole_le, rfl⟩ leading) fun n hn => by
      simpa using sub_mem (mem n hn) (coeff_smul_jFunction_pow_mem c_mem k n)
    refine ⟨P + c • X ^ k, ?_, fun n => ?_, by simp [← eq]⟩
    · compute_degree!
      grw [degree_le, A.le_succ]
    · simpa using add_mem (P_mem n) (ite_mem.2 ⟨fun _ => c_mem, fun _ => zero_mem S⟩)

end Invariant

/-- Classical j-series in the level-one variable. -/
noncomputable def J : ℂ⸨X⸩ := (jFunction 1).series

theorem J_expansion : HasQExpansion 1 jInvariant J := by
  simpa only [J, coe_jFunction] using (jFunction 1).hasQExpansion

theorem J_start : StartsWith J (-1) 1 := by
  simpa [J] using startsWith_jFunction 1

theorem J_mem (S : Subring ℂ) : J ∈ coeffSubring S :=
  levelOneMonomial_mem_coeffSubring S

theorem series_level (q : ℕ) [NeZero q] :
    (jFunction q).series = substXPow q J := by
  apply (jFunction q).hasQExpansion.unique
  exact (hasQExpansion_substXPow_iff (one_mul q)).mpr (by simpa using J_expansion)

/-- Analytically invariant coefficients with integral expansion descend to ℤ[j]. -/
theorem lift_invariant (hf : ∀ (g : SL(2, ℤ)) τ, f (g • τ) = f τ)
    (hint : f.series ∈ coeffSubring (⊥ : Subring ℂ)) :
    ∃ P : ℤ[X], P.aeval (jFunction N) = f := by
  obtain ⟨a, ha⟩ := exists_neg_le_orderTop f.series
  obtain ⟨P, _, hP, e⟩ := exists_eq_aeval_jFunction (S := (⊥ : Subring ℂ).toAddSubgroup)
    hf ha (fun n _ => hint n)
  have hl : P ∈ lifts (algebraMap ℤ ℂ) := by
    refine (lifts_iff_coeff_lifts P).2 fun i => ?_
    obtain ⟨z, hz⟩ := Subring.mem_bot.mp (show P.coeff i ∈ (⊥ : Subring ℂ) from hP i)
    exact ⟨z, by simpa using hz⟩
  obtain ⟨Q, rfl⟩ := hl
  exact ⟨Q, (aeval_map_algebraMap ℂ (jFunction N) Q).symm.trans e.symm⟩

end PhiPrime

end PhiPrimeJ

section PhiPrimeMatrices

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
via CGandGameEngineLearner/goldbach-proofs at c5da554a9fe50e81035c99b22e0c75c63a87eb54.
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
The triangular reduction and action are adapted from S31IntegerMatrix
and S32Isogeny. We use products, enumerate the prime representatives
by Option (ZMod q), and retain neither of the original dependency chains.
-/

open Matrix Finset
open scoped MatrixGroups

namespace PhiPrime

abbrev MatInt := Matrix (Fin 2) (Fin 2) ℤ

abbrev MatMod (N : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod N)

variable {X Y : MatInt}

section Reduction

variable {N : ℕ}

def reduce (N : ℕ) : MatInt →+* MatMod N := (Int.castRingHom (ZMod N)).mapMatrix

@[simp] theorem reduce_apply (X : MatInt) (i j) : reduce N X i j = X i j := rfl

theorem det_reduce (X : MatInt) : (reduce N X).det = X.det := (Int.cast_det X).symm

theorem isUnit_reduce (N : ℕ) (g : SL(2, ℤ)) : IsUnit (reduce N g) := by
  simp [isUnit_iff_isUnit_det, det_reduce]

theorem exists_eq_mul_triangular (hX : X.det ≠ 0) : ∃ (g : SL(2, ℤ)) (a b d : ℤ),
    X = g * !![a, b; 0, d] ∧ 0 < a ∧ b ∈ Set.Ico 0 |d| := by
  let C (A : FixedDetMatrix (Fin 2) ℤ X.det) := ∃ (g : SL(2, ℤ)) (a b d : ℤ),
    A.1 = g * !![a, b; 0, d] ∧ 0 < a ∧ b ∈ Set.Ico 0 |d|
  have smul (γ : SL(2, ℤ)) (A) : C A → C (γ • A) := fun ⟨g, a, b, d, eq, bounds⟩ =>
    ⟨γ * g, a, b, d, by simp [FixedDetMatrices.smul_coe, eq, Matrix.mul_assoc], bounds⟩
  refine FixedDetMatrices.induction_on (C := C) (A := ⟨X, rfl⟩) hX ?_ (smul _) (smul _)
  exact fun A hc ha hb hd =>
    ⟨1, _, _, _, by simpa [hc] using A.1.eta_fin_two, ha, hb, lt_of_abs_lt hd⟩

end Reduction

section Hecke

variable {m : ℕ} {Z : MatInt}

def heckeReps (m : ℕ) : Finset MatInt :=
  (m.divisorsAntidiagonal.sigma fun x => range x.2).image fun ⟨(a, d), b⟩ => !![a, b; 0, d]

theorem mem_heckeReps : Z ∈ heckeReps m ↔
    ∃ a b d : ℕ, 0 < a ∧ b < d ∧ a * d = m ∧ Z = !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] := by
  simp only [heckeReps, mem_image, mem_sigma, Nat.mem_divisorsAntidiagonal, mem_range, Sigma.exists,
    Prod.exists]
  grind [mul_eq_zero]

theorem pos_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : 0 < m :=
  Nat.pos_of_ne_zero fun zero => by simp [heckeReps, zero] at hZ

theorem det_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : Z.det = m := by
  obtain ⟨a, b, d, -, -, rfl, rfl⟩ := mem_heckeReps.1 hZ
  simp

theorem det_pos_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : 0 < Z.det := by
  simpa [det_of_mem_heckeReps hZ] using pos_of_mem_heckeReps hZ

theorem exists_eq_mul_heckeReps (hm : 0 < m) (hX : X.det = m) :
    ∃ Z ∈ heckeReps m, ∃ g : SL(2, ℤ), X = g * Z := by
  obtain ⟨g, a, b, d, rfl, ha, hb, hd⟩ := exists_eq_mul_triangular (X := X) (by omega)
  have det_eq : a * d = m := by simpa using hX
  have d_pos : 0 < d := pos_of_mul_pos_right (by omega) ha.le
  lift a to ℕ using ha.le
  lift b to ℕ using hb
  lift d to ℕ using d_pos.le
  exact ⟨_, mem_heckeReps.2 ⟨a, b, d, mod_cast ha, by simpa using hd, mod_cast det_eq, rfl⟩, g, rfl⟩

theorem mul_adjugate_eq_zero_iff (hX : X ∈ heckeReps m) (hZ : Z ∈ heckeReps m) :
    reduce m X * reduce m Z.adjugate = 0 ↔ X = Z := by
  refine ⟨fun kills => ?_,
    fun eq => by simp [eq, ← map_mul, mul_adjugate, det_of_mem_heckeReps hZ]⟩
  simp only [← map_mul, ← Matrix.ext_iff, reduce_apply, Matrix.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at kills
  obtain ⟨a, b, d, ha, hb, rfl, rfl⟩ := mem_heckeReps.1 hZ
  obtain ⟨a', b', d', -, hb', det_eq, rfl⟩ := mem_heckeReps.1 hX

  have a_dvd : a ∣ a' := by
    simpa [mul_dvd_mul_iff_right, hb.pos.ne', Int.natCast_dvd_natCast] using kills 0 0
  have d_dvd : d ∣ d' := by
    simpa [mul_comm, mul_dvd_mul_iff_left, ha.ne', Int.natCast_dvd_natCast] using kills 1 1

  obtain rfl : a = a' := Nat.dvd_antisymm a_dvd <|
    Nat.dvd_of_mul_dvd_mul_right hb.pos ((mul_dvd_mul_left a' d_dvd).trans det_eq.dvd)
  obtain rfl : d = d' := (mul_left_cancel₀ ha.ne' det_eq).symm

  have congruent : b ≡ b' [MOD d] := by
    simpa [Nat.modEq_iff_dvd, mul_comm _ (a : ℤ), neg_add_eq_sub, ← mul_sub,
      mul_dvd_mul_iff_left, ha.ne'] using kills 0 1
  rw [congruent.eq_of_lt_of_lt hb hb']

theorem eq_of_mem_heckeReps_of_mul_eq_mul {Z' : MatInt} (hZ : Z ∈ heckeReps m)
    (hZ' : Z' ∈ heckeReps m) {γ γ' : SL(2, ℤ)} (h : γ * Z = γ' * Z') : Z = Z' := by
  rw [← mul_adjugate_eq_zero_iff hZ hZ', ← (isUnit_reduce m γ).mul_right_eq_zero, ← mul_assoc,
    ← map_mul, h, map_mul, mul_assoc, (mul_adjugate_eq_zero_iff hZ' hZ').2 rfl, mul_zero]

theorem prod_heckeReps_mul {β : Type*} [CommMonoid β] {Φ : MatInt → β}
    (hΦ : ∀ γ : SL(2, ℤ), ∀ Z ∈ heckeReps m, Φ (γ * Z) = Φ Z) (g : SL(2, ℤ)) :
    ∏ Z ∈ heckeReps m, Φ (Z * g) = ∏ Z ∈ heckeReps m, Φ Z := by
  choose! ρ mem γ hρ using fun Z (hZ : Z ∈ heckeReps m) => exists_eq_mul_heckeReps
    (X := Z * g) (pos_of_mem_heckeReps hZ) (by simp [det_of_mem_heckeReps hZ])
  have injOn : Set.InjOn ρ (heckeReps m) := fun Z hZ Z' hZ' eq => by

    refine eq_of_mem_heckeReps_of_mul_eq_mul hZ hZ' (γ := (γ Z)⁻¹) (γ' := (γ Z')⁻¹)
      (g.toGL.mul_left_inj.1 ?_)
    simp [hρ Z hZ, hρ Z' hZ', eq, Matrix.mul_assoc, ← Matrix.mul_assoc (adjugate _), adjugate_mul]
  refine prod_nbij ρ mem injOn (surjOn_of_injOn_of_card_le ρ mem injOn le_rfl) fun Z hZ => ?_
  rw [hρ Z hZ, hΦ _ _ (mem Z hZ)]

end Hecke

section Prime

variable (q : ℕ) [NeZero q]

/-- The exceptional representative sends τ to qτ. The others send τ to (τ+b)/q. -/
def primeRep : Option (ZMod q) → MatInt
  | none => !![(q : ℤ), 0; 0, 1]
  | some b => !![1, (b.val : ℤ); 0, q]

theorem primeRep_mem (i : Option (ZMod q)) : primeRep q i ∈ heckeReps q := by
  cases i with
  | none => exact mem_heckeReps.mpr ⟨q, 0, 1, NeZero.pos q, one_pos, mul_one q, rfl⟩
  | some b => exact mem_heckeReps.mpr ⟨1, b.val, q, one_pos, ZMod.val_lt b, one_mul q, rfl⟩

end Prime

section PrimeEnumeration

variable (q : ℕ) [hq : Fact q.Prime]

theorem primeRep_injective : Function.Injective (primeRep q) := by
  rintro (_ | b) (_ | c) h
  · rfl
  · have e : (q : ℤ) = 1 := congrArg (fun Z : MatInt => Z 0 0) h
    exact (hq.out.ne_one (by exact_mod_cast e)).elim
  · have e : (q : ℤ) = 1 := congrArg (fun Z : MatInt => Z 0 0) h.symm
    exact (hq.out.ne_one (by exact_mod_cast e)).elim
  · have e : (b.val : ℤ) = c.val := congrArg (fun Z : MatInt => Z 0 1) h
    exact congrArg some (ZMod.val_injective q (by exact_mod_cast e))

theorem exists_primeRep {Z : MatInt} (hZ : Z ∈ heckeReps q) :
    ∃ i, primeRep q i = Z := by
  obtain ⟨a, b, d, _, hb, eq, rfl⟩ := mem_heckeReps.mp hZ
  rcases hq.out.eq_one_or_self_of_dvd a (dvd_of_mul_right_eq d eq) with rfl | ea
  · rw [one_mul] at eq
    subst d
    exact ⟨some (b : ZMod q), by simp [primeRep, ZMod.val_natCast_of_lt hb]⟩
  · subst a
    have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hq.out.pos (by simpa using eq)
    have hb' : b = 0 := by omega
    subst d b
    exact ⟨none, rfl⟩

theorem prod_primeRep {β : Type*} [CommMonoid β] (F : MatInt → β) :
    ∏ i : Option (ZMod q), F (primeRep q i) = ∏ Z ∈ heckeReps q, F Z := by
  refine prod_nbij (primeRep q) (fun i _ => primeRep_mem q i) (primeRep_injective q).injOn
    ?_ (fun _ _ => rfl)
  intro Z hZ
  obtain ⟨i, e⟩ := exists_primeRep q hZ
  exact ⟨i, mem_univ i, e⟩

end PrimeEnumeration

open UpperHalfPlane Real

@[simp] noncomputable abbrev rowValue (X : MatInt) (i : Fin 2) (τ : ℍ) : ℂ := X i 0 * τ + X i 1

noncomputable def moebiusAct (X : MatInt) (τ : ℍ) : ℍ := ofComplex (rowValue X 0 τ / rowValue X 1 τ)

section Action

theorem im_div_pos_iff (X : MatInt) (τ : ℍ) :
    0 < (rowValue X 0 τ / rowValue X 1 τ).im ↔ 0 < X.det := by
  have im_eq : (rowValue X 0 τ / rowValue X 1 τ).im =
      X.det * τ.im / Complex.normSq (rowValue X 1 τ) := by
    simp [Complex.div_im, det_fin_two]
    ring
  by_cases zero : rowValue X 1 τ = 0
  · have c_eq : X 1 0 = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im zero
    simp_all [det_fin_two]
  · simp [im_eq, div_pos_iff_of_pos_right (Complex.normSq_pos.2 zero), τ.im_pos]

theorem denom_ne_zero_of_det_pos (hX : 0 < X.det) (τ : ℍ) : rowValue X 1 τ ≠ 0 :=
  fun zero => by simpa [zero] using (im_div_pos_iff X τ).2 hX

theorem coe_moebiusAct (hX : 0 < X.det) (τ : ℍ) :
    (moebiusAct X τ : ℂ) = rowValue X 0 τ / rowValue X 1 τ := by
  rw [moebiusAct, ofComplex_apply_of_im_pos ((im_div_pos_iff X τ).2 hX)]

theorem moebiusAct_coe (g : SL(2, ℤ)) (τ : ℍ) : moebiusAct g τ = g • τ := by
  ext
  rw [coe_moebiusAct (by simp), coe_specialLinearGroup_apply]
  simp

theorem row_mul_of_det_pos (X : MatInt) (hY : 0 < Y.det) (τ : ℍ) (i : Fin 2) :
    rowValue (X * Y) i τ = rowValue X i (moebiusAct Y τ) * rowValue Y 1 τ := by
  simp [coe_moebiusAct hY, Matrix.mul_apply]
  field [denom_ne_zero_of_det_pos hY τ]

theorem moebiusAct_mul (X : MatInt) (hY : 0 < Y.det) (τ : ℍ) :
    moebiusAct (X * Y) τ = moebiusAct X (moebiusAct Y τ) := by
  rw [moebiusAct, row_mul_of_det_pos X hY, row_mul_of_det_pos X hY,
    mul_div_mul_right _ _ (denom_ne_zero_of_det_pos hY τ), ← moebiusAct]

theorem moebiusAct_coe_mul (g : SL(2, ℤ)) (hX : 0 < X.det) (τ : ℍ) :
    moebiusAct (g * X) τ = g • moebiusAct X τ := by
  rw [moebiusAct_mul _ hX, moebiusAct_coe]

open Function.Periodic in

theorem qParam_moebiusAct_upperTriangular {N M a d e : ℕ} [NeZero M] (ha : 0 < a)
    (level_eq : N * (e * d) = M) (b : ℤ) (τ : ℍ) :
    qParam N (moebiusAct !![(a : ℤ), b; 0, (d : ℤ)] τ) =
      ZMod.stdAddChar (e * b : ZMod M) * qParam M τ ^ (e * a) := by
  subst level_eq
  obtain ⟨hN, he, hd⟩ : 0 < N ∧ 0 < e ∧ 0 < d := by simpa using NeZero.pos (N * (e * d))
  rw [← Int.cast_natCast e, ← Int.cast_mul, ZMod.stdAddChar_coe, coe_moebiusAct (by simp [ha, hd]),
    qParam, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  refine congrArg _ ?_
  simp
  field [show (e : ℂ) ≠ 0 from mod_cast he.ne']

variable (q : ℕ) [NeZero q]

theorem coe_large (τ : ℍ) : (moebiusAct (primeRep q none) τ : ℂ) = (q : ℂ) * τ := by
  rw [coe_moebiusAct (det_pos_of_mem_heckeReps (primeRep_mem q none))]
  simp [primeRep]

/-- Fricke substitution on the upper half-plane. -/
noncomputable def fricke (τ : ℍ) : ℍ := ModularGroup.S • moebiusAct (primeRep q none) τ

theorem large_fricke (τ : ℍ) :
    moebiusAct (primeRep q none) (fricke q τ) = ModularGroup.S • τ := by
  apply UpperHalfPlane.ext
  rw [coe_large, fricke, modular_S_smul, modular_S_smul]
  change (q : ℂ) * (-(moebiusAct (primeRep q none) τ : ℂ))⁻¹ = (-(τ : ℂ))⁻¹
  rw [coe_large]
  field [NeZero.ne (q : ℂ), τ.ne_zero]

end Action
end PhiPrime

end PhiPrimeMatrices

section PhiPrimeBranches

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
via CGandGameEngineLearner/goldbach-proofs at c5da554a9fe50e81035c99b22e0c75c63a87eb54.
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
The two q-parameter calculations specialize CMExpansion to the
individual standard additive characters, with the labels kept in the product.
-/

open UpperHalfPlane Modular LaurentSeries Polynomial
open Function.Periodic (qParam)
open scoped MatrixGroups

noncomputable section
namespace PhiPrime

section Branches
variable (q : ℕ) [NeZero q]

def ζ (b : ZMod q) : ℂˣ := (ZMod.stdAddChar.val_isUnit b).unit

@[simp] theorem coe_ζ (b : ZMod q) : (ζ q b : ℂ) = ZMod.stdAddChar b := rfl

theorem ζ_pow (b : ZMod q) : ζ q b ^ q = 1 := by
  apply Units.ext
  simpa using stdAddChar_pow_eq_one b

theorem ζ_injective : Function.Injective (ζ q) :=
  fun _ _ e => ZMod.injective_stdAddChar (congrArg Units.val e)

/-- Use X = exp(2πiτ/q). Then T = X^q is the level-one parameter. -/
def branchSeries : Option (ZMod q) → ℂ⸨X⸩
  | none => substXPow q (substXPow q J)
  | some b => rescale (ζ q b) J

theorem large_expansion :
    HasQExpansion q (fun z => jInvariant (moebiusAct (primeRep q none) z))
      (substXPow q (substXPow q J)) := by
  rw [← series_level q]
  intro z
  have hv : qParam q (moebiusAct (primeRep q none) z) = qParam q z ^ q := by
    simpa [primeRep] using qParam_moebiusAct_upperTriangular (N := q) (M := q)
      (d := 1) (e := 1) (NeZero.pos q) (by simp) 0 z
  rw [hasSum_substXPow_iff]
  simpa only [hv, coe_jFunction] using (jFunction q).hasQExpansion (moebiusAct (primeRep q none) z)

theorem small_expansion (b : ZMod q) :
    HasQExpansion q (fun z => jInvariant (moebiusAct (primeRep q (some b)) z))
      (rescale (ζ q b) J) := by
  intro z
  have hv : qParam 1 (moebiusAct (primeRep q (some b)) z) =
      (ζ q b : ℂ) * qParam q z := by
    simpa [primeRep] using qParam_moebiusAct_upperTriangular (N := 1) (M := q)
      (d := q) (e := 1) (a := 1) one_pos (by simp) (b.val : ℤ) z
  simpa [hv, mul_zpow, mul_assoc, mul_left_comm] using
    J_expansion (moebiusAct (primeRep q (some b)) z)

theorem branch_expansion (i : Option (ZMod q)) :
    HasQExpansion q (fun z => jInvariant (moebiusAct (primeRep q i) z)) (branchSeries q i) := by
  cases i with
  | none => exact large_expansion q
  | some b => exact small_expansion q b

def branch (i : Option (ZMod q)) : QSeriesFunction q :=
  (branch_expansion q i).toQSeriesFunction

@[simp] theorem branch_apply (i : Option (ZMod q)) (τ : ℍ) :
    branch q i τ = jInvariant (moebiusAct (primeRep q i) τ) := rfl

@[simp] theorem branch_series (i : Option (ZMod q)) :
    (branch q i).series = branchSeries q i := rfl

def branchPolynomial : Polynomial (QSeriesFunction q) :=
  ∏ i : Option (ZMod q), (X - C (branch q i))

theorem branchPolynomial_monic : (branchPolynomial q).Monic :=
  monic_prod_X_sub_C (branch q) Finset.univ

theorem branchPolynomial_natDegree : (branchPolynomial q).natDegree = q + 1 := by
  rw [branchPolynomial, natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C (branch q i))]
  simp [ZMod.card]

theorem branchPolynomial_series :
    (branchPolynomial q).map QSeriesFunction.series =
      (X - C (substXPow q (substXPow q J))) *
        ∏ b : ZMod q, (X - C (rescale (ζ q b) J)) := by
  simp only [branchPolynomial, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, branch_series]
  simp only [Fintype.prod_option, branchSeries]

end Branches

section Invariance
variable (q : ℕ) [Fact q.Prime]

theorem branchPolynomial_value (τ : ℍ) :
    (branchPolynomial q).map (QSeriesFunction.value τ) =
      ∏ Z ∈ heckeReps q, (X - C (jInvariant (moebiusAct Z τ))) := by
  simp only [branchPolynomial, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  exact prod_primeRep q (fun Z => X - C (jInvariant (moebiusAct Z τ)))

theorem branchPolynomial_invariant (g : SL(2, ℤ)) (τ : ℍ) :
    (branchPolynomial q).map (QSeriesFunction.value (g • τ)) =
      (branchPolynomial q).map (QSeriesFunction.value τ) := by
  rw [branchPolynomial_value, branchPolynomial_value]
  let F (Z : MatInt) := X - C (jInvariant (moebiusAct Z τ))
  have hF : ∀ γ : SL(2, ℤ), ∀ Z ∈ heckeReps q, F (γ * Z) = F Z := by
    intro γ Z hZ
    unfold F
    rw [moebiusAct_coe_mul γ (det_pos_of_mem_heckeReps hZ), jInvariant_smul]
  have e := prod_heckeReps_mul hF g
  simpa only [F, moebiusAct_mul _ (show 0 < g.val.det by simp), moebiusAct_coe] using e

theorem coeff_invariant (n : ℕ) (g : SL(2, ℤ)) (τ : ℍ) :
    (branchPolynomial q).coeff n (g • τ) = (branchPolynomial q).coeff n τ := by
  have e := congrArg (fun P : ℂ[X] => P.coeff n) (branchPolynomial_invariant q g τ)
  simp only [coeff_map] at e
  exact e

end Invariance
end PhiPrime

end
end PhiPrimeBranches

section PhiPrimeIntegral

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
via CGandGameEngineLearner/goldbach-proofs at c5da554a9fe50e81035c99b22e0c75c63a87eb54.
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
The action on the standard additive character is adapted from
S33RootsOfUnity. The coefficient argument uses M000, M006, M009,
M010 and M011 through M029.
-/

open Modular LaurentSeries Polynomial
noncomputable section
namespace PhiPrime

variable (q : ℕ) [NeZero q]

/-- Every branch already has coefficients in the cyclotomic integers. -/
theorem branch_mem (i : Option (ZMod q)) :
    branchSeries q i ∈ coeffSubring (cyclotomicIntegers q) := by
  cases i with
  | none => exact substXPow_mem_coeffSubring q (substXPow_mem_coeffSubring q (J_mem _))
  | some b =>
    intro n
    have hζ : ((ζ q b ^ n : ℂˣ) : ℂ) ∈ cyclotomicIntegers q := by
      apply Algebra.subset_adjoin
      change ((ζ q b ^ n : ℂˣ) : ℂ) ^ q = 1
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul,
        zpow_natCast, ζ_pow, one_zpow, Units.val_one]
    exact mul_mem hζ (J_mem (cyclotomicIntegers q) n)

theorem coeff_cyclotomic (n : ℕ) :
    ((branchPolynomial q).coeff n).series ∈ coeffSubring (cyclotomicIntegers q) := by
  let S := coeffSubring (cyclotomicIntegers q)
  have h : (branchPolynomial q).map QSeriesFunction.series ∈ lifts S.subtype := by
    simp only [branchPolynomial, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, branch_series]
    exact prod_mem fun i _ => ⟨X - C ⟨branchSeries q i, branch_mem q i⟩, by simp⟩
  simpa [S] using (lifts_iff_coeff_lifts _).mp h n

theorem map_J (ρ : ℂ →+* ℂ) : LaurentSeries.mapRingHom ρ J = J := by
  ext n
  exact J_mem (ρ.eqLocus (.id ℂ)) n

open ZMod ProfiniteInt in
theorem map_stdAddChar (σ : ℂ ≃+* ℂ) (b : ZMod q) :
    σ (stdAddChar b) = stdAddChar (ProfiniteInt.reduce q (cyclotomic σ) * b) := by
  simp [map_eq_pow_cyclotomic σ (stdAddChar_pow_eq_one b), ← AddChar.map_nsmul_eq_pow]

theorem map_rescale_J (σ : ℂ ≃+* ℂ) (b : ZMod q) :
    LaurentSeries.mapRingHom σ.toRingHom (rescale (ζ q b) J) =
      rescale (ζ q (ProfiniteInt.reduce q (ProfiniteInt.cyclotomic σ) * b)) J := by
  ext n
  have hj : σ (J.coeff n) = J.coeff n := J_mem (σ.toRingHom.eqLocus (.id ℂ)) n
  change σ (↑(ζ q b ^ n) * J.coeff n) =
    ↑(ζ q (ProfiniteInt.reduce q (ProfiniteInt.cyclotomic σ) * b) ^ n) * J.coeff n
  rw [map_mul, hj, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀,
    coe_ζ, coe_ζ, map_stdAddChar]

/-- Galois fixes the exceptional branch and permutes all q small branches. -/
theorem series_fixed (σ : ℂ ≃+* ℂ) :
    ((branchPolynomial q).map QSeriesFunction.series).map
      (LaurentSeries.mapRingHom σ.toRingHom) = (branchPolynomial q).map QSeriesFunction.series := by
  rw [branchPolynomial_series]
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    mapRingHom_substXPow, map_J, map_rescale_J]
  have hu := (ProfiniteInt.isUnit_cyclotomic σ).map (ProfiniteInt.reduce q)
  exact congrArg (fun a => (X - C (substXPow q (substXPow q J))) * a)
    ((IsUnit.isUnit_iff_mulLeft_bijective.mp hu).prod_comp
      (fun b => X - C (rescale (ζ q b) J)))

theorem coeff_fixed (n : ℕ) (m : ℤ) (σ : ℂ ≃+* ℂ) :
    σ (((branchPolynomial q).coeff n).series.coeff m) =
      ((branchPolynomial q).coeff n).series.coeff m := by
  have e := congrArg (fun P : Polynomial ℂ⸨X⸩ => (P.coeff n).coeff m) (series_fixed q σ)
  simp only [coeff_map, coeff_mapRingHom] at e
  exact e

/-- Rationality and algebraic integrality are checked coefficient by coefficient. -/
theorem coeff_integral (n : ℕ) :
    ((branchPolynomial q).coeff n).series ∈ coeffSubring (⊥ : Subring ℂ) := by
  intro m
  have h : IsIntegral ℤ (((branchPolynomial q).coeff n).series.coeff m) :=
    isIntegral_iff_forall_mem_valuationSubring.mpr fun O _ =>
      cyclotomicIntegers_le O (coeff_cyclotomic q n m)
  obtain ⟨r, hr⟩ := Complex.mem_range_of_forall_ringEquiv_eq (algebraMap ℚ ℂ)
    (fun σ _ => coeff_fixed q n m σ)
  rw [← hr] at h ⊢
  have hq : IsIntegral ℤ r := (isIntegral_algebraMap_iff (B := ℂ)).mp h
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
  exact Subring.mem_bot.mpr ⟨a, by rw [← ha]; simp⟩

end PhiPrime

end
end PhiPrimeIntegral

section PhiPrime

/-!
# The prime modular polynomial over ℤ

The outer variable is the neighbour coordinate. The coefficient ring is
the polynomial ring in the source coordinate. The Laurent factorization
is over the common parameter X with T = X^q.
-/

open Modular LaurentSeries Polynomial UpperHalfPlane
noncomputable section
namespace PhiPrime

/-- Specialize the inner variable of a bivariate polynomial over ℤ. -/
def intEval {R : Type*} [CommRing R] (x : R) : ℤ[X] →+* R :=
  (aeval (R := ℤ) x).toRingHom

theorem comp_intEval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f.comp (intEval x) = intEval (f x) := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim ..)
  simp [intEval]

theorem map_eval_intEval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Polynomial ℤ[X]) (x y : R) :
    f ((P.map (intEval x)).eval y) = (P.map (intEval (f x))).eval (f y) := by
  rw [← eval_map_apply, Polynomial.map_map, comp_intEval]

variable (q : ℕ) [Fact q.Prime]

theorem exists_modularPolynomial :
    ∃ P : Polynomial ℤ[X], P.Monic ∧ P.natDegree = q + 1 ∧
      P.map (intEval (jFunction q)) = branchPolynomial q := by
  have hl : branchPolynomial q ∈ lifts (intEval (jFunction q)) :=
    (lifts_iff_coeff_lifts _).mpr fun n =>
      lift_invariant (coeff_invariant q n) (coeff_integral q n)
  obtain ⟨P, he, hd, hm⟩ := lifts_and_natDegree_eq_and_monic hl (branchPolynomial_monic q)
  exact ⟨P, hm, hd.trans (branchPolynomial_natDegree q), he⟩

def Φ : Polynomial ℤ[X] := Classical.choose (exists_modularPolynomial q)

theorem Φ_monic : (Φ q).Monic := (Classical.choose_spec (exists_modularPolynomial q)).1

theorem Φ_natDegree : (Φ q).natDegree = q + 1 :=
  (Classical.choose_spec (exists_modularPolynomial q)).2.1

theorem Φ_degree : (Φ q).degree = ↑(q + 1 : ℕ) := by
  rw [degree_eq_natDegree (Φ_monic q).ne_zero, Φ_natDegree]

theorem Φ_map_jFunction :
    (Φ q).map (intEval (jFunction q)) = branchPolynomial q :=
  (Classical.choose_spec (exists_modularPolynomial q)).2.2

theorem Φ_value (τ : ℍ) :
    (Φ q).map (intEval (jInvariant τ)) =
      ∏ Z ∈ heckeReps q, (X - C (jInvariant (moebiusAct Z τ))) := by
  rw [← branchPolynomial_value, ← Φ_map_jFunction, Polynomial.map_map, comp_intEval]
  change _ = (Φ q).map (intEval (jFunction q τ))
  rw [coe_jFunction]

/-- Φ_q(J(T),Y) at T = X^q, with each q-th root of T explicitly labelled. -/
theorem Φ_expansion :
    (Φ q).map (intEval (substXPow q J)) =
      (X - C (substXPow q (substXPow q J))) *
        ∏ b : ZMod q, (X - C (rescale (ζ q b) J)) := by
  rw [← branchPolynomial_series, ← Φ_map_jFunction, Polynomial.map_map, comp_intEval, series_level]

/-- The identity in the original Laurent parameter. -/
theorem Φ_root :
    ((Φ q).map (intEval J)).eval (substXPow q J) = 0 := by
  apply (substXPow q (R := ℂ)).injective
  rw [map_zero, map_eval_intEval]
  change ((Φ q).map (intEval (substXPow q J))).eval (substXPow q (substXPow q J)) = 0
  rw [Φ_expansion, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul]

end PhiPrime

end
end PhiPrime

section PhiPrimeSwap

/-!
# Fricke involution on the field generated by the prime modular pair

Evaluate relations at level q using the injective series map of M029.
The analytic substitution exchanges the coordinates. M006 and M010
extend the resulting specialization in both directions to the field.
-/

open Modular LaurentSeries UpperHalfPlane
noncomputable section
namespace PhiPrime

/-- The false coordinate is the source and the true coordinate the neighbour. -/
def pair {A : Type*} (a b : A) : Bool → A
  | false => a
  | true => b

theorem range_pair {A : Type*} (a b : A) : Set.range (pair a b) = {a, b} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    cases i <;> simp [pair]
  · intro hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact ⟨false, rfl⟩
    · exact ⟨true, (Set.mem_singleton_iff.mp h).symm⟩

theorem pair_flip {A : Type*} (a b : A) : pair a b ∘ Bool.not = pair b a := by
  funext i
  cases i <;> rfl

theorem map_pair_swap_iff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (a b : R) :
    SpecializesOver ℤ (pair (f a) (f b)) (pair (f b) (f a)) ↔
    SpecializesOver ℤ (pair a b) (pair b a) := by
  have he (x y : R) : f ∘ pair x y = pair (f x) (f y) := by
    funext i
    cases i <;> rfl
  rw [← he a b, ← he b a]
  have forward (u : Bool → R) : SpecializesOver ℤ u (f ∘ u) :=
    SpecializesOver.algHom_comp u f.toIntAlgHom
  have back (u : Bool → R) : SpecializesOver ℤ (f ∘ u) u :=
    SpecializesOver.of_injective u f.toIntAlgHom hf
  exact ⟨fun h => ((forward _).trans h).trans (back _),
    fun h => ((back _).trans h).trans (forward _)⟩

/-- A separating family of evaluations detects specialization by reindexing. -/
theorem specializes_of_values {R S ι : Type*} [CommRing R] [CommRing S]
    (v : ι → R →+* S) (sep : ∀ z, (∀ i, v i z = 0) → z = 0) (w : ι → ι)
    (x y : Bool → R) (hv : ∀ i, v i ∘ y = v (w i) ∘ x) : SpecializesOver ℤ x y := by
  intro P hP
  refine sep _ (fun i => ?_)
  calc
    _ = MvPolynomial.aeval (v i ∘ y) P := RingHom.map_aeval (v i) y P
    _ = MvPolynomial.aeval (v (w i) ∘ x) P := by rw [hv i]
    _ = v (w i) (MvPolynomial.aeval x P) := (RingHom.map_aeval (v (w i)) x P).symm
    _ = 0 := by rw [hP, map_zero]

section Analytic
variable (q : ℕ) [NeZero q]

theorem fricke_pair (τ : ℍ) :
    QSeriesFunction.value τ ∘ pair (branch q none) (jFunction q) =
      QSeriesFunction.value (fricke q τ) ∘ pair (jFunction q) (branch q none) := by
  funext i
  cases i
  · change branch q none τ = jFunction q (fricke q τ)
    rw [branch_apply, coe_jFunction, fricke, jInvariant_smul]
  · change jFunction q τ = branch q none (fricke q τ)
    rw [branch_apply, coe_jFunction, large_fricke, jInvariant_smul]

theorem analytic_swap :
    SpecializesOver ℤ (pair (jFunction q) (branch q none)) (pair (branch q none) (jFunction q)) := by
  refine specializes_of_values (QSeriesFunction.value (N := q)) ?_ (fricke q)
    (pair (jFunction q) (branch q none)) (pair (branch q none) (jFunction q)) (fricke_pair q)
  exact fun _ hz => QSeriesFunction.ext fun τ => hz τ

/-- Use the integer algebra of the underlying ring, as in the abstract
transport lemmas and SpecializesOver.of_int. The default Hahn series
instance factors through power series and is only propositionally equal. -/
theorem swap_int :
    @SpecializesOver ℤ ℂ⸨X⸩ ℂ⸨X⸩ Bool _ _ _
      (Ring.toIntAlgebra ℂ⸨X⸩) (Ring.toIntAlgebra ℂ⸨X⸩)
      (pair J (substXPow q J)) (pair (substXPow q J) J) := by
  have h := (map_pair_swap_iff QSeriesFunction.series QSeriesFunction.series_injective
    (jFunction q) (branch q none)).mpr (analytic_swap q)
  have large : branchSeries q none = substXPow q (substXPow q J) := rfl
  rw [series_level, branch_series, large] at h
  exact (map_pair_swap_iff (substXPow q (R := ℂ)).toRingHom
    (substXPow q (R := ℂ)).injective J (substXPow q J)).mp h

theorem swap_rat :
    SpecializesOver ℚ (pair J (substXPow q J)) (pair (substXPow q J) J) :=
  SpecializesOver.of_int (x := pair J (substXPow q J)) (y := pair (substXPow q J) J) (swap_int q)

/-- Convert a relation of iterated univariate polynomials using only the
two variable evaluations in an abstract commutative ring. -/
theorem swap_relation_of_specializes {R : Type*} [CommRing R] {x y : R}
    (hs : SpecializesOver ℤ (pair x y) (pair y x)) (P : Polynomial (Polynomial ℤ))
    (hP : (P.map (intEval x)).eval y = 0) : (P.map (intEval y)).eval x = 0 := by
  let Q : MvPolynomial Bool ℤ :=
    (P.map (intEval (MvPolynomial.X false : MvPolynomial Bool ℤ))).eval (MvPolynomial.X true)
  have eval (a b : R) : MvPolynomial.aeval (pair a b) Q = (P.map (intEval a)).eval b := by
    have h := map_eval_intEval (MvPolynomial.aeval (R := ℤ) (pair a b)).toRingHom
      P (MvPolynomial.X false) (MvPolynomial.X true)
    change MvPolynomial.aeval (pair a b) Q =
      (P.map (intEval (MvPolynomial.aeval (pair a b) (MvPolynomial.X false : MvPolynomial Bool ℤ)))).eval
        (MvPolynomial.aeval (pair a b) (MvPolynomial.X true : MvPolynomial Bool ℤ)) at h
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h
    exact h
  exact (eval y x).symm.trans (hs Q ((eval x y).trans hP))

theorem swap_relation (P : Polynomial (Polynomial ℤ))
    (hP : (P.map (intEval J)).eval (substXPow q J) = 0) :
    (P.map (intEval (substXPow q J))).eval J = 0 :=
  swap_relation_of_specializes (x := J) (y := substXPow q J) (swap_int q) P hP

end Analytic

theorem Φ_root_swap (q : ℕ) [Fact q.Prime] :
    ((Φ q).map (intEval (substXPow q J))).eval J = 0 :=
  swap_relation q (Φ q) (Φ_root q)

section FunctionField

variable {K : Type*} [Field K] [Algebra ℚ K] {x y : K}

/-- Any generating pair whose polynomial relations are preserved by the
transposition defines an involutive automorphism of its field. -/
theorem exists_swap_of_specializes (h : SpecializesOver ℚ (pair x y) (pair y x))
    (gen : IntermediateField.adjoin ℚ ({x, y} : Set K) = ⊤) :
    ∃ w : K ≃ₐ[ℚ] K, w x = y ∧ w y = x ∧ Function.Involutive w := by
  have rev := h.comp Bool.not
  rw [pair_flip, pair_flip] at rev
  obtain ⟨w, hw⟩ := h.exists_algHom_comp_eq rev (by rwa [range_pair])
  have hx : w x = y := congrFun hw false
  have hy : w y = x := congrFun hw true
  have hs : w.comp w = AlgHom.id ℚ K := by
    refine IntermediateField.algHom_ext_of_adjoin_eq_top gen ?_
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact (congrArg w hx).trans hy
    · exact (congrArg w hy).trans hx
  exact ⟨AlgEquiv.ofAlgHom w w hs hs, hx, hy, fun a => DFunLike.congr_fun hs a⟩

/-- This interface is independent of the choice of model for the generated
field. The embedding only needs to carry its coordinates to the two series. -/
theorem exists_fricke (q : ℕ) [NeZero q] (ι : K →+* ℂ⸨X⸩)
    (hx : ι x = J) (hy : ι y = substXPow q J)
    (gen : IntermediateField.adjoin ℚ ({x, y} : Set K) = ⊤) :
    ∃ w : K ≃ₐ[ℚ] K, w x = y ∧ w y = x ∧ Function.Involutive w := by
  refine exists_swap_of_specializes ?_ gen
  apply SpecializesOver.of_int
  apply (map_pair_swap_iff ι ι.injective x y).mp
  rw [hx, hy]
  exact swap_int q

end FunctionField
end PhiPrime

end
end PhiPrimeSwap

section PhiPrimeBaseChange

/-!
# Integral model of the classical Laurent series

All coefficient changes use the single integer lift of J. The swap
theorem therefore applies to a model in ℚ((T)) as well as in ℂ((T)).
-/

open Modular LaurentSeries
noncomputable section
namespace PhiPrime

theorem exists_JInt :
    ∃ j : ℤ⸨X⸩, LaurentSeries.mapRingHom (algebraMap ℤ ℂ) j = J :=
  exists_mapRingHom_eq (J_mem (algebraMap ℤ ℂ).range)

def JInt : ℤ⸨X⸩ := Classical.choose exists_JInt

theorem JInt_map : LaurentSeries.mapRingHom (algebraMap ℤ ℂ) JInt = J :=
  Classical.choose_spec exists_JInt

theorem JInt_start : StartsWith JInt (-1) 1 := by
  have h : StartsWith (LaurentSeries.mapRingHom (algebraMap ℤ ℂ) JInt) (-1) 1 := by
    rw [JInt_map]
    exact J_start
  have hi : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  refine ⟨le_orderTop_iff.mpr (fun n hn => hi ?_), hi ?_⟩
  · rw [← coeff_mapRingHom, h.eq_zero n hn, map_zero]
  · rw [← coeff_mapRingHom, h.coeff_eq, map_one]

def JOver (R : Type*) [CommRing R] : R⸨X⸩ :=
  LaurentSeries.mapRingHom (algebraMap ℤ R) JInt

theorem JOver_complex : JOver ℂ = J := JInt_map

theorem map_JOver {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S) :
    LaurentSeries.mapRingHom e (JOver R) = JOver S := by
  ext n
  simp [JOver]

theorem JOver_start (R : Type*) [CommRing R] : StartsWith (JOver R) (-1) 1 := by
  simpa only [JOver, map_one] using JInt_start.map (algebraMap ℤ R)

theorem JOver_substXPow_start (R : Type*) [CommRing R] (q : ℕ) [NeZero q] :
    StartsWith (substXPow q (JOver R)) (-(q : ℤ)) 1 := by
  simpa using (JOver_start R).substXPow q

/-- Any integral relation between the two series holds after arbitrary
base change, including reduction in positive characteristic. -/
theorem relation_over (q : ℕ) [NeZero q] (P : Polynomial (Polynomial ℤ))
    (h : (P.map (intEval J)).eval (substXPow q J) = 0) (R : Type*) [CommRing R] :
    (P.map (intEval (JOver R))).eval (substXPow q (JOver R)) = 0 := by
  have hi : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hiP : (P.map (intEval JInt)).eval (substXPow q JInt) = 0 := by
    apply LaurentSeries.mapRingHom_injective hi
    rw [map_eval_intEval, mapRingHom_substXPow, JInt_map, map_zero, h]
  have hr := congrArg (LaurentSeries.mapRingHom (algebraMap ℤ R)) hiP
  rw [map_eval_intEval, mapRingHom_substXPow, map_zero] at hr
  exact hr

theorem Φ_root_over (q : ℕ) [Fact q.Prime] (R : Type*) [CommRing R] :
    ((Φ q).map (intEval (JOver R))).eval (substXPow q (JOver R)) = 0 :=
  relation_over q (Φ q) (Φ_root q) R

variable {K : Type*} [Field K] [Algebra ℚ K] {x y : K}

theorem exists_fricke_rat (q : ℕ) [NeZero q] (ι : K →+* ℚ⸨X⸩)
    (hx : ι x = JOver ℚ) (hy : ι y = substXPow q (JOver ℚ))
    (gen : IntermediateField.adjoin ℚ ({x, y} : Set K) = ⊤) :
    ∃ w : K ≃ₐ[ℚ] K, w x = y ∧ w y = x ∧ Function.Involutive w := by
  refine exists_fricke q ((LaurentSeries.mapRingHom (algebraMap ℚ ℂ)).comp ι) ?_ ?_ gen
  · rw [RingHom.comp_apply, hx, map_JOver, JOver_complex]
  · rw [RingHom.comp_apply, hy, mapRingHom_substXPow, map_JOver, JOver_complex]

end PhiPrime

end
end PhiPrimeBaseChange

section PhiPrimeLeading

/-!
# Roots and the leading term at the large branch

This is the Laurent-series form of the derivative formula in
ArithmeticForms §5.1. No specialization to a valued field is needed.
-/

open Modular LaurentSeries Polynomial

noncomputable section
namespace PhiPrime

/-- In any field with all the labelled roots of unity, the small branches
run through the q-th roots of s^q once each. -/
theorem roots_param (q : ℕ) [NeZero q] {K : Type*} [Field K]
    (ξ : ZMod q → K) (hi : Function.Injective ξ) (hp : ∀ b, ξ b ^ q = 1)
    {s : K} (hs : s ≠ 0) (z : K) :
    z ^ q = s ^ q ↔ ∃! b, ξ b * s = z := by
  constructor
  · intro hz
    let f (b : ZMod q) : rootsOfUnity q K := rootsOfUnity.mkOfPowEq (ξ b) (hp b)
    have hf : Function.Injective f := fun i j e =>
      hi (congrArg (fun u : rootsOfUnity q K => ((u : Kˣ) : K)) e)
    have bij : Function.Bijective f := hf.bijective_of_nat_card_le
      (by simpa [Nat.card_eq_fintype_card, ZMod.card] using card_rootsOfUnity K q)
    have hd : (z / s) ^ q = 1 := by rw [div_pow, hz, div_self (pow_ne_zero q hs)]
    obtain ⟨b, hb⟩ := bij.surjective (rootsOfUnity.mkOfPowEq _ hd)
    have he : ξ b = z / s := congrArg (fun u : rootsOfUnity q K => ((u : Kˣ) : K)) hb
    exact ⟨b, (eq_div_iff hs).mp he, fun _ hc => hi (((eq_div_iff hs).mpr hc).trans he.symm)⟩
  · rintro ⟨b, rfl, _⟩
    rw [mul_pow, hp, one_mul]

theorem roots_param_complex (q : ℕ) [NeZero q] {s : ℂ} (hs : s ≠ 0) (z : ℂ) :
    z ^ q = s ^ q ↔ ∃! b : ZMod q, (ζ q b : ℂ) * s = z :=
  roots_param q (fun b => (ζ q b : ℂ)) ZMod.injective_stdAddChar stdAddChar_pow_eq_one hs z

theorem small_lead (q : ℕ) [NeZero q] (b : ZMod q) :
    (rescale (ζ q b) J).coeff (-1) = (ZMod.stdAddChar b)⁻¹ := by
  simpa using (J_start.rescale_unit (ζ q b)).coeff_eq

theorem intEval₂_mem {R : Type*} [CommRing R] (S : Subring R) (P : Polynomial (Polynomial ℤ))
    {x y : R} (hx : x ∈ S) (hy : y ∈ S) : (P.map (intEval x)).eval y ∈ S := by
  let a : S := ⟨x, hx⟩
  let b : S := ⟨y, hy⟩
  let z := (P.map (intEval a)).eval b
  have hz : (z : R) = (P.map (intEval x)).eval y := map_eval_intEval S.subtype P a b
  rw [← hz]
  exact z.2

variable (q : ℕ) [hq : Fact q.Prime]

theorem large_sub_small_start (b : ZMod q) :
    StartsWith (substXPow q (substXPow q J) - rescale (ζ q b) J) (-((q : ℤ) ^ 2)) 1 := by
  have hq' : 1 < (q : ℤ) := by exact_mod_cast hq.out.one_lt
  have lt : -((q : ℤ) ^ 2) < -1 := by nlinarith
  have big : StartsWith (substXPow q (substXPow q J)) (-((q : ℤ) ^ 2)) 1 := by
    simpa [pow_two] using (J_start.substXPow q).substXPow q
  have small := J_start.rescale_unit (ζ q b)
  refine ⟨LaurentSeries.le_orderTop_sub big.le (small.le_orderTop lt.le), ?_⟩
  rw [HahnSeries.coeff_sub, big.coeff_eq, small.eq_zero _ lt, sub_zero]

theorem branchSeries_injective : Function.Injective (branchSeries q) := by
  have ne (b : ZMod q) : branchSeries q none ≠ branchSeries q (some b) :=
    sub_ne_zero.mp ((large_sub_small_start q b).ne_zero one_ne_zero)
  rintro (_ | b) (_ | c) h
  · rfl
  · exact (ne c h).elim
  · exact (ne b h.symm).elim
  · have e := congrArg (fun f : ℂ⸨X⸩ => f.coeff (-1)) h
    simp only [branchSeries, small_lead] at e
    exact congrArg some (ZMod.injective_stdAddChar (inv_injective e))

/-- The derivative in the neighbour coordinate at (J(T),J(T^q)). -/
def ΦY : ℂ⸨X⸩ := ((Φ q).derivative.map (intEval J)).eval (substXPow q J)

theorem ΦY_expansion :
    substXPow q (ΦY q) =
      ∏ b : ZMod q, (substXPow q (substXPow q J) - rescale (ζ q b) J) := by
  have h := map_eval_intEval (substXPow q (R := ℂ)).toRingHom (Φ q).derivative J (substXPow q J)
  change substXPow q (ΦY q) =
    ((Φ q).derivative.map (intEval (substXPow q J))).eval (substXPow q (substXPow q J)) at h
  rw [h, ← Polynomial.derivative_map, Φ_expansion, Polynomial.derivative_mul]
  simp [Polynomial.eval_prod, derivative_X_sub_C]

theorem ΦY_start : StartsWith (ΦY q) (-((q : ℤ) ^ 2)) 1 := by
  have h : StartsWith (substXPow q (ΦY q)) ((q : ℤ) * (-((q : ℤ) ^ 2))) 1 := by
    rw [ΦY_expansion]
    simpa [ZMod.card, nsmul_eq_mul] using
      (StartsWith.prod (s := Finset.univ) (fun b _ => large_sub_small_start q b))
  exact ⟨le_orderTop_substXPow_iff.mp h.le, (coeff_substXPow q _ _).symm.trans h.coeff_eq⟩

theorem ΦY_ne_zero : ΦY q ≠ 0 := (ΦY_start q).ne_zero one_ne_zero

theorem ΦY_mem (S : Subring ℂ) : ΦY q ∈ coeffSubring S :=
  intEval₂_mem (coeffSubring S) (Φ q).derivative (J_mem S) (substXPow_mem_coeffSubring q (J_mem S))

theorem ΦY_inv_mem (S : Subring ℂ) : (ΦY q)⁻¹ ∈ coeffSubring S := by
  simpa using (ΦY_start q).zpow_mem_coeffSubring (ΦY_mem q S) (-1)

end PhiPrime

end
end PhiPrimeLeading

section PhiPrimeKernel

/-!
# The full ideal of relations and symmetry of Φ

Swapping the two series and then rescaling the parameter gives all
small branches of any vanishing relation. They and the large branch
are distinct, so their product divides the relation. Monicity descends
this divisibility from the Laurent field to the integral polynomial ring.
-/

open LaurentSeries Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace PhiPrime

theorem rescale_substXPow (q : ℕ) [NeZero q] (u : ℂˣ) (hu : u ^ q = 1) (f : ℂ⸨X⸩) :
    rescale u (substXPow q f) = substXPow q f := by
  ext n
  change ↑(u ^ n) * (substXPow q f).coeff n = (substXPow q f).coeff n
  rw [coeff_substXPow_eq_ite]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [zpow_mul, zpow_natCast, hu, one_zpow, Units.val_one, one_mul]
  · exact mul_zero _

private theorem intEval_injective_of_transcendental {A : Type*} [CommRing A] [Algebra ℂ A]
    {x : A} (hx : Transcendental ℂ x) : Function.Injective (intEval x) := by
  have hi : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  haveI : IsScalarTower ℤ ℂ A := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim ..)
  exact transcendental_iff_injective.mp (hx.restrictScalars hi)

theorem intEval_injective (q : ℕ) [NeZero q] :
    Function.Injective (intEval (substXPow q J)) :=
  intEval_injective_of_transcendental
    ((J_start.substXPow q).transcendental (by simp [NeZero.ne q]))

theorem branch_root_of_relation (q : ℕ) [NeZero q] (P : ℤ[X][Y])
    (hP : (P.map (intEval J)).eval (substXPow q J) = 0) (i : Option (ZMod q)) :
    (P.map (intEval (substXPow q J))).eval (branchSeries q i) = 0 := by
  cases i with
  | none =>
    have h := congrArg (substXPow q (R := ℂ)).toRingHom hP
    rw [map_eval_intEval, map_zero] at h
    exact h
  | some b =>
    have h := congrArg (rescale (ζ q b)).toRingHom (swap_relation q P hP)
    rw [map_eval_intEval, map_zero] at h
    change (P.map (intEval (rescale (ζ q b) (substXPow q J)))).eval (rescale (ζ q b) J) = 0 at h
    rw [rescale_substXPow q _ (ζ_pow q b)] at h
    exact h

theorem aevalAeval_int {R : Type*} [CommRing R] (x y : R) (P : ℤ[X][Y]) :
    aevalAeval x y P = (P.map (intEval x)).eval y := by
  have e : (aevalAeval (R := ℤ) x y).toRingHom =
      (evalRingHom y).comp (Polynomial.mapRingHom (intEval x)) := by
    apply Polynomial.ringHom_ext
    · intro p
      change aevalAeval x y (C p) = ((C p).map (intEval x)).eval y
      simp only [aevalAeval_C, map_C, Polynomial.eval_C, intEval, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom]
    · change aevalAeval x y (Y : ℤ[X][Y]) = ((Y : ℤ[X][Y]).map (intEval x)).eval y
      rw [aevalAeval_Y, map_X, Polynomial.eval_X]
  exact DFunLike.congr_fun e P

theorem intEval_swap {R : Type*} [CommRing R] (x y : R) (P : ℤ[X][Y]) :
    ((Bivariate.swap P).map (intEval x)).eval y = (P.map (intEval y)).eval x :=
  (aevalAeval_int x y _).symm.trans
    ((Bivariate.aevalAeval_swap x y P).trans (aevalAeval_int y x P))

variable (q : ℕ) [hq : Fact q.Prime]

theorem Φ_expansion_all :
    (Φ q).map (intEval (substXPow q J)) =
      ∏ i : Option (ZMod q), (X - C (branchSeries q i)) := by
  simp only [Φ_expansion, Fintype.prod_option, branchSeries]

/-- The integral kernel is principal, with monic generator Φ_q. -/
theorem Φ_dvd_iff (P : ℤ[X][Y]) :
    Φ q ∣ P ↔ (P.map (intEval J)).eval (substXPow q J) = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    rw [Polynomial.map_mul, Polynomial.eval_mul, Φ_root, zero_mul]
  · intro hP
    rw [← Polynomial.map_dvd_map _ (intEval_injective q) (Φ_monic q), Φ_expansion_all]
    exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (branchSeries_injective q))
      (fun i => dvd_iff_isRoot.mpr (branch_root_of_relation q P hP i))

theorem Φ_prime : Prime (Φ q) := by
  refine ⟨(Φ_monic q).ne_zero, not_isUnit_of_natDegree_pos _ (by rw [Φ_natDegree]; omega), ?_⟩
  intro P Q h
  rw [Φ_dvd_iff, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at h
  rwa [Φ_dvd_iff, Φ_dvd_iff]

theorem Φ_irreducible : Irreducible (Φ q) := (Φ_prime q).irreducible

theorem Φ_diagonal_ne_zero : (Φ q).eval (X : ℤ[X]) ≠ 0 := by
  intro h
  have hd : Y - C (X : ℤ[X]) ∣ Φ q := dvd_iff_isRoot.mpr h
  have hassoc := (prime_X_sub_C (X : ℤ[X])).associated_of_dvd (Φ_prime q) hd
  have hle := (Φ_monic q).natDegree_le_of_dvd (monic_X_sub_C (X : ℤ[X])).ne_zero hassoc.symm.dvd
  rw [Φ_natDegree, natDegree_X_sub_C] at hle
  have := hq.out.pos
  omega

/-- Exact symmetry, including the sign of the integral generator. -/
theorem Φ_symmetric : Bivariate.swap (Φ q) = Φ q := by
  have h₁ : Φ q ∣ Bivariate.swap (Φ q) := by
    rw [Φ_dvd_iff, intEval_swap]
    exact Φ_root_swap q
  have h₂ : Bivariate.swap (Φ q) ∣ Φ q := by
    obtain ⟨P, hP⟩ := h₁
    exact ⟨Bivariate.swap P, by
      have e := congrArg Bivariate.swap hP
      rwa [Bivariate.swap_swap_apply, map_mul] at e⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h₁ h₂
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hid : intEval (X : ℤ[X]) = RingHom.id _ :=
    Polynomial.ringHom_ext' (Subsingleton.elim ..) (by simp [intEval])
  have he := intEval_swap (X : ℤ[X]) X (Φ q)
  rw [hid, Polynomial.map_id, Polynomial.map_id, ← hu, Polynomial.eval_mul, ← hc,
    Polynomial.eval_C] at he
  have hc₁ := mul_left_cancel₀ (Φ_diagonal_ne_zero q) (he.trans (mul_one _).symm)
  rw [← hu, ← hc, hc₁, map_one, mul_one]

theorem Φ_swap_eval {R : Type*} [CommRing R] (x y : R) :
    ((Φ q).map (intEval x)).eval y = ((Φ q).map (intEval y)).eval x := by
  exact (congrArg (fun P : ℤ[X][Y] => (P.map (intEval x)).eval y) (Φ_symmetric q).symm).trans
    (intEval_swap x y (Φ q))

end PhiPrime

end
end PhiPrimeKernel
