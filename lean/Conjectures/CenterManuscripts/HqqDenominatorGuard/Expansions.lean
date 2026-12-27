import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.SeriesExpansion
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Lattices

/- SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach SerreTorsionUniform library. The dependency
list is reduced to the modular-form prerequisites. Declarations have distinct names. Sections are grouped
and results concerning non-CM curves and other applications omitted.
Original authors and files are identified below. Full notices in Lattices. -/

section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Group/Translation.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

def hqq_translation : AddChar R SL(2, R) where
  toFun t := ⟨!![1, t; 0, 1], by simp⟩
  map_zero_eq_one' := Subtype.ext one_fin_two.symm
  map_add_eq_mul' s t := Subtype.ext (show _ = !![1, s; 0, 1] * !![1, t; 0, 1] by simp [add_comm])

@[simp] theorem hqq_coe_translation (t : R) : (hqq_translation t).1 = !![1, t; 0, 1] := rfl

theorem hqq_inv_mul_translation_mul {γ : SL(2, R)} (zero : γ 1 0 = 0) (t : R) :
    γ⁻¹ * hqq_translation t * γ = hqq_translation (γ 1 1 ^ 2 * t) := by
  apply ext
  simp [adjugate_fin_two, vecMul, dotProduct, zero]
  grind [(det_fin_two γ.1).symm.trans γ.det_coe]

end Matrix.SpecialLinearGroup
end

section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Expansions/LevelOne.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Derivative Real LaurentSeries
open Function.Periodic (qParam)
open scoped PowerSeries MatrixGroups ArithmeticFunction.sigma

namespace Modular.HqqCM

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

theorem mapRingHom_levelOneMonomial (e : ℂ →+* ℂ) :
    mapRingHom e (levelOneMonomial N a b n).series = (levelOneMonomial N a b n).series := by
  ext m
  exact levelOneMonomial_mem_coeffSubring (e.eqLocus (.id ℂ)) m

variable {τ : ℍ}

theorem HasQExpansion.norm_sub_one_le {f : ℍ → ℂ} {P : ℂ⟦X⟧} {C : ℝ} {k : ℕ}
    (hf : HasQExpansion 1 f (HahnSeries.ofPowerSeries ℤ ℂ P)) (zero : P.coeff 0 = 1)
    (growth : ∀ n : ℕ, ‖P.coeff (n + 1)‖ ≤ C * ((n + 1) ^ k : ℕ)) (hτ : 1 / 2 ≤ τ.im) :
    ‖f τ - 1‖ ≤ C * k.factorial * ‖qParam 1 τ‖ / (1 - 1 / 20) ^ (k + 1) := by

  set q := qParam 1 τ
  have C_nonneg : 0 ≤ C := by simpa using (norm_nonneg _).trans (growth 0)
  have tail : HasSum (fun n : ℕ => P.coeff (n + 1) * q ^ (n + 1)) (f τ - 1) := by
    simpa [zero, -PowerSeries.coeff_zero_eq_constantCoeff] using
      (hasSum_nat_add_iff' 1).2 (hasQExpansion_ofPowerSeries_iff.1 hf τ)
  have binomial := (hasSum_choose_mul_geometric_of_norm_lt_one k (r := (1 / 20 : ℝ))
    (by norm_num)).mul_left (C * k.factorial * ‖q‖)
  refine (tail.norm_le_of_bounded binomial fun n : ℕ => ?_).trans_eq (by ring)
  grw [norm_mul, norm_pow, growth, Nat.pow_succ_le_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, ← Complex.norm_qParam_le hτ]
  exact le_of_eq (by push_cast; ring)

theorem norm_eisenstein_sub_one_le {w : ℤ} {F : ModularForm 𝒮ℒ w} {c : ℂ} {k : ℕ}
    (coeff_eq : ∀ n : ℕ, (qExpansion 1 F).coeff n = if n = 0 then 1 else c * (σ k n : ℂ))
    (hτ : 1 / 2 ≤ τ.im) :
    ‖F τ - 1‖ ≤ ‖c‖ * (k + 1).factorial * ‖qParam 1 τ‖ / (1 - 1 / 20) ^ (k + 2) := by
  refine HasQExpansion.norm_sub_one_le (hasQExpansion_modularForm F) (coeff_eq 0) (fun n : ℕ => ?_) hτ
  grw [coeff_eq, ite_eq_right n.succ_ne_zero, norm_mul, Complex.norm_natCast,
    ArithmeticFunction.sigma_le_pow_succ]

theorem norm_E₄_le (hτ : 1 / 2 ≤ τ.im) : ‖E₄ τ‖ ≤ exp 3 ^ 3 := by
  grw [norm_le_norm_sub_add (E₄ τ) 1, norm_eisenstein_sub_one_le qExpansion_E₄_coeff hτ,
    Complex.norm_qParam_le hτ, ← twenty_le_exp_three]
  norm_num [Nat.factorial]

theorem norm_E₆_le (hτ : 1 / 2 ≤ τ.im) : ‖E₆ τ‖ ≤ exp 3 ^ 4 := by
  grw [norm_le_norm_sub_add (E₆ τ) 1, norm_eisenstein_sub_one_le qExpansion_E₆_coeff hτ,
    Complex.norm_qParam_le hτ, ← twenty_le_exp_three]
  norm_num [Nat.factorial]

theorem norm_discriminant_mem (hτ : 1 / 2 ≤ τ.im) :
    ‖discriminant τ‖ ∈ Set.Icc (‖qParam 1 τ‖ / 20) 1 := by

  have close : ‖eulerFunction (qParam 1 τ) - 1‖ ≤ 1 / 10 := by
    grw [HasQExpansion.norm_sub_one_le hasQExpansion_eulerFunction
      (C := 1) (k := 0) coeff_zero_pentagonalSeries (fun n => ?_) hτ,
      Complex.norm_qParam_le hτ]
    · norm_num
    · simp only [PowerSeries.pentagonalSeries, PowerSeries.coeff_mk]
      split_ifs <;> simp
  obtain ⟨lower, upper⟩ : ‖eulerFunction (qParam 1 τ)‖ ∈ Set.Icc (9 / 10) (11 / 10) := by
    grind [abs_norm_sub_norm_le (eulerFunction (qParam 1 τ)) 1, norm_one]
  rw [discriminant_eq_mul_eulerFunction, norm_mul, norm_pow]
  constructor
  · grw [← lower, div_eq_mul_inv]
    gcongr
    norm_num
  · grw [upper, Complex.norm_qParam_le hτ]
    norm_num

end Modular.HqqCM
end

section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Expansions/JInvariant.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Polynomial Real LaurentSeries
open ModularGroup (sl_moeb)
open scoped MatrixGroups Manifold Modular

namespace Modular.HqqCM

variable (N : ℕ) [NeZero N]

noncomputable def jFunction : QSeriesFunction N := levelOneMonomial N 3 0 (-1)

@[simp] theorem coe_jFunction : jFunction N = jInvariant := by
  simp [funext_iff, jFunction, jInvariant, div_eq_mul_inv]

theorem startsWith_jFunction : StartsWith (jFunction N).series (-N) 1 := by
  simpa [jFunction] using startsWith_levelOneMonomial N 3 0 (-1)

theorem startsWith_jFunction_sub (z : ℂ) :
    StartsWith (jFunction N - algebraMap ℂ _ z).series (-N) 1 := by
  have ne {m : ℤ} (hm : m ≤ -N) : m ≠ 0 := by grind [NeZero.pos N]
  have start := startsWith_jFunction N
  exact ⟨le_orderTop_iff.2 fun m hm => by simp [ne hm.le, start.eq_zero m hm],
    by simp [start.coeff_eq, NeZero.ne]⟩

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

theorem exists_eq_smul_of_orderAt_le {h : QSeriesFunction N} {n : ℤ}
    (hh : ∀ (g : SL(2, ℤ)) τ, h (g • τ) = h τ)
    (h_le : h.series.orderTop ≤ n) (le_f : n ≤ f.series.orderTop)
    (le_order : ∀ τ, orderAt h τ ≤ orderAt f τ) : ∃ c : ℂ, f = c • h := by

  have ne : h.series ≠ 0 := fun zero => by simp [zero] at h_le
  obtain ⟨K, rfl⟩ := exists_eq_mul_left_of_dvd (QSeriesFunction.dvd_of_orderAt_le ne le_order)
  have invariant (γ : SL(2, ℤ)) : (fun τ => K (γ • τ)) = K :=
    h.hasQExpansion.mul_right_cancel ne (K.mdifferentiable.comp_smul γ) K.mdifferentiable <|
      funext fun τ => by simpa only [map_mul, Pi.mul_apply, hh] using hf γ τ
  have no_pole : 0 ≤ K.series.orderTop := by
    grw [← WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := n)), zero_add, ← h_le]
    rwa [map_mul, HahnSeries.orderTop_mul] at le_f
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_zero_le_orderTop (congrFun <| invariant ·) no_pole
  exact ⟨c, (Algebra.smul_def ..).symm⟩

theorem exists_eq_algebraMap_of_ne_zero (ne_zero : ∀ τ, f τ ≠ 0) : ∃ c, f = algebraMap ℂ _ c := by

  obtain nonneg | nonpos := le_total 0 f.series.orderTop
  · exact exists_eq_algebraMap_of_zero_le_orderTop hf nonneg
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, 1 = c • f := exists_eq_smul_of_orderAt_le (by simp) hf nonpos
      (by simp) fun τ => by simp [orderAt_of_ne_zero (ne_zero τ)]
    exact ⟨c⁻¹, QSeriesFunction.ext fun τ => eq_inv_of_mul_eq_one_right congr($hc τ).symm⟩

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

theorem coeff_mem_of_forall_nonpos (mem : ∀ n ≤ 0, f.series.coeff n ∈ S)
    (n : ℤ) : f.series.coeff n ∈ S := by
  obtain ⟨A, pole_le⟩ := exists_neg_le_orderTop f.series
  obtain ⟨P, -, P_mem, rfl⟩ := exists_eq_aeval_jFunction hf pole_le mem
  simp only [aeval_eq_sum_range, map_sum, HahnSeries.coeff_sum]
  exact sum_mem fun k _ => coeff_smul_jFunction_pow_mem (P_mem k) k n

end Invariant

theorem jInvariant_surjective : Function.Surjective jInvariant := fun z ↦ by

  by_contra! omits
  obtain ⟨c, hc⟩ : ∃ c, jFunction 1 - algebraMap ℂ _ z = algebraMap ℂ _ c :=
    exists_eq_algebraMap_of_ne_zero (by simp [jInvariant_smul, -sl_moeb]) (by simpa [sub_eq_zero])
  simpa [hc] using (startsWith_jFunction_sub 1 z).coeff_eq

theorem exists_three_div_four_le_im_smul (τ : ℍ) : ∃ γ : SL(2, ℤ), 3 / 4 ≤ (γ • τ).im :=
  (ModularGroup.exists_smul_mem_fd τ).imp fun γ mem ↦ by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd mem, (γ • τ).im_pos]

theorem exists_eq_jInvariant_and_le_im (z : ℂ) : ∃ τ, z = jInvariant τ ∧ 3 / 4 ≤ τ.im := by
  obtain ⟨τ, rfl⟩ := jInvariant_surjective z
  obtain ⟨γ, high⟩ := exists_three_div_four_le_im_smul τ
  exact ⟨γ • τ, (jInvariant_smul ..).symm, high⟩

variable {τ : ℍ}

theorem norm_discriminant_mul_pow_le (hτ : 1 / 2 ≤ τ.im) (i : Fin 2) :
    ‖discriminant τ * jInvariant τ ^ i.1‖ ≤ exp 27 := by
  fin_cases i
  · simpa using (norm_discriminant_mem hτ).2.trans (one_le_exp (by norm_num))
  · grw [pow_one, mul_comm, jInvariant_mul_discriminant, norm_pow, norm_E₄_le hτ]
    norm_num [← exp_nat_mul]

theorem inv_norm_discriminant_le (hτ : 1 / 2 ≤ τ.im) :
    ‖discriminant τ‖⁻¹ ≤ exp (log⁺ ‖jInvariant τ‖ + 37) := by

  have bernoulli : 1 + 3 * (‖E₄ τ‖ - 1) ≤ ‖E₄ τ‖ ^ 3 :=
    mod_cast one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (norm_nonneg _)) 3
  have cube : ‖E₄ τ‖ ^ 3 = ‖jInvariant τ‖ * ‖discriminant τ‖ := by
    rw [← norm_mul, jInvariant_mul_discriminant, norm_pow]
  have close : ‖E₄ τ - 1‖ ≤ 20 ^ 4 * ‖discriminant τ‖ := by
    grw [norm_eisenstein_sub_one_le qExpansion_E₄_coeff hτ, ← (norm_discriminant_mem hτ).1]
    norm_num [Nat.factorial]
    linarith [norm_nonneg (Function.Periodic.qParam 1 τ)]
  calc _ ≤ ‖jInvariant τ‖ + 3 * 20 ^ 4 := by
        rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (discriminant_ne_zero τ))]
        linarith [norm_le_insert (E₄ τ) 1, norm_one (α := ℂ)]
    _ ≤ max 1 ‖jInvariant τ‖ * 20 ^ 5 := by
        linarith [le_max_left 1 ‖jInvariant τ‖, le_max_right 1 ‖jInvariant τ‖]
    _ ≤ _ := by
        grw [posLog_eq_log_max_one (norm_nonneg _), exp_add, exp_log (by positivity),
          twenty_le_exp_three, ← exp_nat_mul]
        gcongr
        norm_num

theorem le_norm_intCast_mul_add {c d : ℤ} (ne : c * (τ : ℂ) + d ≠ 0) {y : ℝ} (le_one : y ≤ 1)
    (hτ : y ≤ τ.im) : y ≤ ‖c * (τ : ℂ) + d‖ := by
  have one_le {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := mod_cast Int.one_le_abs hk
  obtain rfl | hc := eq_or_ne c 0
  · simpa using le_one.trans (one_le (by simpa using ne))
  · grw [← Complex.abs_im_le_norm, hτ]
    simpa [abs_mul, abs_of_pos, τ.im_pos] using one_le hc

end Modular.HqqCM
end

section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Functions/Basic.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Polynomial Finset LaurentSeries
open Matrix.SpecialLinearGroup (hqq_translation)
open scoped MatrixGroups

namespace Modular.HqqCM

variable {N a : ℕ} {ι : Type*} [MulAction SL(2, ZMod N) ι] {k : ℤ} {f : ι → QSeriesFunction N}
  {τ τ' : ℍ} {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ}

variable (N ι) in

def forms (k : ℤ) : Submodule ℂ (ι → QSeriesFunction N) where
  carrier := {f
    | ∀ (γ : SL(2, ℤ)) i τ, f ((γ : SL(2, ZMod N)) • i) (γ • τ) = denom γ τ ^ k * f i τ}; add_mem' hf hf' γ i τ := (congrArg₂ (· + ·) (hf γ i τ) (hf' γ i τ)).trans (mul_add ..).symm
  zero_mem' _ _ _ := (mul_zero _).symm
  smul_mem' c _ hf γ i τ := (congrArg (c * ·) (hf γ i τ)).trans (mul_left_comm ..)

instance : SetLike.GradedMonoid (forms N ι) where
  one_mem _ _ _ := (one_mul _).symm
  mul_mem _ _ _ _ hf hf' γ i τ := (congrArg₂ (· * ·) (hf γ i τ) (hf' γ i τ)).trans <| by
    simp [zpow_add₀, denom_ne_zero, mul_mul_mul_comm]

theorem mem_forms_zero : f ∈ forms N ι 0 ↔
    ∀ (γ : SL(2, ℤ)) i τ, f ((γ : SL(2, ZMod N)) • i) (γ • τ) = f i τ :=
  forall₃_congr fun _ _ _ => by rw [zpow_zero, one_mul]

theorem sum_prod_apply_smul [Fintype ι] (hf : f ∈ forms N ι 0) (l : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i) (γ • τ) =
      (∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i) τ := by

  simpa [← mem_forms_zero.1 hf γ _ τ] using
    (sum_equiv (MulAction.toPerm (γ : SL(2, ZMod N))).finsetCongr (by simp) (by simp)).symm

theorem prod_apply_smul [Fintype ι] (hf : f ∈ forms N ι 0) (γ : SL(2, ℤ)) (τ : ℍ) :
    (∏ i, f i) (γ • τ) = (∏ i, f i) τ := by
  simpa only [powersetCard_self, sum_singleton] using sum_prod_apply_smul hf #(univ : Finset ι) γ τ

section

variable [NeZero N]

theorem levelOneMonomial_mem_forms (a b : ℕ) (n : ℤ) :
    (fun _ => levelOneMonomial N a b n) ∈ forms N ι (4 * a + 6 * b + 12 * n) := fun g _ τ => by
  simp only [levelOneMonomial_apply, levelOne_smul, discriminant_smul, mul_zpow, zpow_mul,
    zpow_natCast, zpow_add₀ (denom_ne_zero g τ), zpow_ofNat]
  ring

theorem coeff_series_eq_stdAddChar_mul (hf : f ∈ forms N ι k) (b : ZMod N) (i : ι) (m : ℤ) :
    (f i).series.coeff m =
      ZMod.stdAddChar (b * m : ZMod N) * (f (hqq_translation b • i)).series.coeff m := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  have power : hqq_translation (b : ZMod N) = (ModularGroup.T ^ b : SL(2, ℤ)) :=
    Subtype.ext (by simp [ModularGroup.coe_T_zpow, ← Matrix.ext_iff, -map_zpow])
  refine (f _).hasQExpansion.coeff_eq_of_T_zpow_smul (f i).hasQExpansion (fun τ => ?_) m
  simpa [power, ModularGroup.coe_T_zpow, ModularGroup.denom_apply, -map_zpow] using
    hf (ModularGroup.T ^ b) i τ

variable [Fintype ι] (hf : f ∈ forms N ι 0) (mem : ∀ i, (f i).series ∈ coeffSubring O.toSubring)
  (pole_le : ∀ i, (-(a * N) : ℤ) ≤ (f i).series.orderTop)
include hf mem pole_le

theorem valuation_apply_le_max_jInvariant_pow (i : ι) (τ : ℍ) :
    O.valuation (f i τ) ≤ max 1 (O.valuation (jInvariant τ)) ^ a := by

  refine (O.valuation.forall_le_iff_map_esymm_le (s := univ.val.map (f · τ))).2 (fun l => ?_) _
    (by simp)
  let e := ∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i
  have e_pole : (-(l * a * N : ℕ) : ℤ) ≤ e.series.orderTop := by
    simp only [e, map_sum, map_prod]
    exact (HahnSeries.addVal ℤ ℂ).map_le_sum fun t ht =>
      le_orderTop_prod (fun i _ => pole_le i) (by simp [(mem_powersetCard.1 ht).2, mul_assoc])
  have e_mem : e ∈ (coeffSubring O.toSubring).comap QSeriesFunction.series :=
    sum_mem fun t _ => prod_mem fun i _ => mem i
  obtain ⟨P, degree_le, P_mem, e_eq : e = _⟩ :=
    exists_eq_aeval_jFunction (S := O.toAddSubgroup) (sum_prod_apply_smul hf l) e_pole
      fun n _ => e_mem n
  calc _ = O.valuation (e τ) := by simp [e, esymm_map_val]
    _ = O.valuation (P.eval (jInvariant τ)) := by simp [e_eq]
    _ ≤ max 1 (O.valuation (jInvariant τ)) ^ (l * a) :=
      O.valuation.map_eval_le_pow (fun i => (O.valuation_le_one_iff _).2 (P_mem i))
        (by simpa [NeZero.pos] using degree_le) _
    _ = _ := pow_mul' ..

theorem pow_mul_apply_mem_valuationSubring {s : ℂ} (hs : s ∈ O) (hsj : s * jInvariant τ ∈ O)
    (i : ι) : s ^ a * f i τ ∈ O := by
  rw [← O.valuation_le_one_iff] at hs hsj ⊢
  grw [map_mul, map_pow, valuation_apply_le_max_jInvariant_pow hf mem pole_le, ← mul_pow, mul_max,
    mul_one, ← map_mul]
  exact pow_le_one₀ zero_le (max_le hs hsj)

omit pole_le in

theorem apply_mem_of_mem_forms (hj : jInvariant τ ∈ O) (i : ι) : f i τ ∈ O := by
  obtain ⟨a, pole_le⟩ := exists_neg_le_orderTop_of_finite fun i => (f i).series
  simpa using pow_mul_apply_mem_valuationSubring (a := a) hf mem
    (fun i => le_orderTop_mono (pole_le i) (by nlinarith [NeZero.pos N])) O.one_mem (by simpa) i

end

def QSeriesFunction.IsConjugate (F : QSeriesFunction N) (σ : ℂ ≃+* ℂ) (F' : QSeriesFunction N) :
    Prop :=
  mapRingHom (σ : ℂ →+* ℂ) F.series = F'.series

section

variable {F F' G G' : QSeriesFunction N} (hF : QSeriesFunction.IsConjugate F σ F') (hG : QSeriesFunction.IsConjugate G σ G')
include hF

theorem QSeriesFunction.IsConjugate.map_coeff (n : ℤ) :
    σ (F.series.coeff n) = F'.series.coeff n := congr(($hF).coeff n)

include hG

theorem QSeriesFunction.IsConjugate.add :
    QSeriesFunction.IsConjugate (F + G) σ (F' + G') := (map_add ..).trans congr($hF + $hG)

theorem QSeriesFunction.IsConjugate.mul :
    QSeriesFunction.IsConjugate (F * G) σ (F' * G') := (map_mul ..).trans congr($hF * $hG)

end

theorem QSeriesFunction.IsConjugate.map_apply [NeZero N] {F F' : QSeriesFunction N}
    (conj : QSeriesFunction.IsConjugate F σ F') (invariant : ∀ (γ : SL(2, ℤ)) τ, F (γ • τ) = F τ)
    (hj : σ (jInvariant τ) = jInvariant τ') : σ (F τ) = F' τ' := by

  obtain ⟨A, pole_le⟩ := exists_neg_le_orderTop F.series
  obtain ⟨Q, -, -, rfl⟩ := exists_eq_aeval_jFunction (S := ⊤) invariant pole_le fun _ _ => trivial

  obtain rfl : (Q.map (σ : ℂ →+* ℂ)).aeval (jFunction N) = F' := by
    refine QSeriesFunction.series_injective (.trans ?_ conj)
    simp [aeval_eq_sum_range, smul_eq_algebraMap_mul, mapRingHom_algebraMap, jFunction,
      mapRingHom_levelOneMonomial]
  simp [eval_eq_sum_range, hj]

theorem MonoidHom.exists_eq_of_sum_eq {A ι : Type*} [Monoid A] {s : Finset ι}
    {χ ψ : ι → A →* ℂ}
    (sum_eq : ∀ a, ∑ i ∈ s, χ i a = ∑ i ∈ s, ψ i a) {i : ι} (hi : i ∈ s) : ∃ j ∈ s, ψ j = χ i := by
  classical
  have count : ∑ k ∈ s, Finsupp.single (χ k) (1 : ℂ) = ∑ k ∈ s, Finsupp.single (ψ k) 1 :=
    linearIndependent_monoidHom A ℂ (funext fun a => by simpa using sum_eq a)
  have occurs : (∑ k ∈ s, Finsupp.single (χ k) (1 : ℂ)) (χ i) ≠ 0 := by
    simpa [Finsupp.single_apply] using ⟨i, hi, rfl⟩
  simpa [count, Finsupp.single_apply] using occurs

theorem exists_sheet_map_apply_eq_of_isConjugate [NeZero N] [Fintype ι]
    (hj : σ (jInvariant τ) = jInvariant τ') (i : ι) : ∃ i' : ι, ∀ f ∈ forms N ι 0,
      ∀ f' : ι → QSeriesFunction N, (∀ i, QSeriesFunction.IsConjugate (f i) σ (f' i)) → σ (f i τ) = f' i' τ' := by

  let pairs : Submonoid ((ι → QSeriesFunction N) × (ι → QSeriesFunction N)) :=
    { carrier :=
        {x | x.1 ∈ SetLike.GradeZero.submonoid (forms N ι) ∧ ∀ i, QSeriesFunction.IsConjugate (x.1 i) σ (x.2 i)}
      mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun i => (hx.2 i).mul (hy.2 i)⟩
      one_mem' := ⟨one_mem _, fun _ => map_one _⟩ }
  let χ (i) : pairs →* ℂ := ⟨⟨fun x => σ (x.1.1 i τ), map_one σ⟩, fun _ _ => map_mul σ _ _⟩
  let ψ (i) : pairs →* ℂ := ⟨⟨fun x => x.1.2 i τ', rfl⟩, fun _ _ => rfl⟩
  have trace (x : pairs) : σ ((∑ i, x.1.1 i) τ) = (∑ i, x.1.2 i) τ' := by
    have conj : QSeriesFunction.IsConjugate (∑ i, x.1.1 i) σ (∑ i, x.1.2 i) := by
      simpa only [QSeriesFunction.IsConjugate, map_sum] using sum_congr rfl fun i _ => x.2.2 i
    exact conj.map_apply (by simpa [powersetCard_one] using sum_prod_apply_smul x.2.1 1) hj
  obtain ⟨i', -, eq⟩ : ∃ i' ∈ univ, ψ i' = χ i :=
    MonoidHom.exists_eq_of_sum_eq (by simpa using! trace) (mem_univ i)
  exact ⟨i', fun f hf f' conj => congr($eq.symm ⟨(f, f'), hf, conj⟩)⟩

end Modular.HqqCM
end
