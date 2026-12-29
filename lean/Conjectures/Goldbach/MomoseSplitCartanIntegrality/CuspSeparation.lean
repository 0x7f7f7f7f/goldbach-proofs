import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspEvaluation

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.CuspSeparation in the Goldbach archive (Apache-2.0).

section CuspEvalUnit

/-! Integral power series and the isometry z ↦ z U(z) / V(z) for two integral units. -/

noncomputable section

open scoped LaurentSeries
open DiskDivision PrincipalPart

namespace CuspEval

section Disk

variable {L : Type*} [NormedField L] [IsUltrametricDist L] {z w : L}

private theorem power_lipschitz (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - w ^ (n + 1) =
        z ^ n * (z - w) + (z ^ n - w ^ n) * w by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans ih

variable [CompleteSpace L] {P Q : PowerSeries L}

private theorem summable_disk (hz : ‖z‖ < 1) (hP : ∀ i, ‖PowerSeries.coeff i P‖ ≤ 1) :
    Summable fun i : ℕ => PowerSeries.coeff i P * z ^ i := by
  obtain ⟨ρ, hzρ, hρ⟩ := exists_between hz
  exact summable_diskValue (Bound.of_bounded ((norm_nonneg _).trans_lt hzρ) hρ hP).restricted
    hzρ.le

theorem norm_diskValue_sub_le (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (hP : ∀ i, ‖PowerSeries.coeff i P‖ ≤ 1) :
    ‖diskValue P z - diskValue P w‖ ≤ ‖z - w‖ := by
  unfold diskValue
  rw [← (summable_disk hz hP).tsum_sub (summable_disk hw hP)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i => ?_
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hP i)).trans (power_lipschitz hz.le hw.le i)

theorem norm_diskValue_eq_one (hz : ‖z‖ < 1) (hP : ∀ i, ‖PowerSeries.coeff i P‖ ≤ 1)
    (h₀ : PowerSeries.coeff 0 P = 1) : ‖diskValue P z‖ = 1 := by
  have he : diskValue P 0 = 1 := by
    rw [diskValue, tsum_eq_single 0]
    · rw [h₀, pow_zero, one_mul]
    · intro i hi
      rw [zero_pow hi, mul_zero]
  have hlt := (norm_diskValue_sub_le hz (show ‖(0 : L)‖ < 1 by simp) hP).trans_lt
    (show ‖z - 0‖ < 1 by rwa [sub_zero])
  rw [he] at hlt
  have hne : ‖diskValue P z - 1‖ < ‖(1 : L)‖ := by rwa [norm_one]
  rw [← sub_add_cancel (diskValue P z) 1,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne.ne, max_eq_right hne.le, norm_one]

private theorem div_lipschitz {a b c d : L} {r : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hd : ‖d‖ = 1) (hac : ‖a - c‖ ≤ r) (hbd : ‖b - d‖ ≤ r) :
    ‖a / b - c / d‖ ≤ r := by
  have hb₀ : b ≠ 0 := norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero)
  have hd₀ : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  rw [div_sub_div _ _ hb₀ hd₀, norm_div, norm_mul b d, hb, hd, one_mul, div_one,
    show a * d - b * c = a * (d - b) + b * (a - c) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, ha, one_mul, norm_sub_rev]
    exact hbd
  · rw [norm_mul, hb, one_mul]
    exact hac

/-- The change of parameter by two normalized integral power series is an isometry. -/
theorem norm_unit_ratio_sub (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (hP : ∀ i, ‖PowerSeries.coeff i P‖ ≤ 1) (hP₀ : PowerSeries.coeff 0 P = 1)
    (hQ : ∀ i, ‖PowerSeries.coeff i Q‖ ≤ 1) (hQ₀ : PowerSeries.coeff 0 Q = 1) :
    ‖z * (diskValue P z / diskValue Q z) - w * (diskValue P w / diskValue Q w)‖ = ‖z - w‖ := by
  by_cases he : z = w
  · rw [he, sub_self, sub_self]
  let u := diskValue P z / diskValue Q z
  let v := diskValue P w / diskValue Q w
  have hpz := norm_diskValue_eq_one hz hP hP₀
  have hqz := norm_diskValue_eq_one hz hQ hQ₀
  have hqw := norm_diskValue_eq_one hw hQ hQ₀
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, hpz, hqz, div_one]
  have huv : ‖u - v‖ ≤ ‖z - w‖ :=
    div_lipschitz hpz hqz hqw (norm_diskValue_sub_le hz hw hP) (norm_diskValue_sub_le hz hw hQ)
  have hmain : ‖(z - w) * u‖ = ‖z - w‖ := by rw [norm_mul, hu, mul_one]
  have hsmall : ‖w * (u - v)‖ < ‖(z - w) * u‖ := by
    rw [hmain, norm_mul]
    exact (mul_le_mul_of_nonneg_left huv (norm_nonneg w)).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hw)
  change ‖z * u - w * v‖ = _
  rw [show z * u - w * v = (z - w) * u + w * (u - v) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsmall.ne', max_eq_left hsmall.le, hmain]

end Disk

variable {ℓ : ℕ} [Fact ℓ.Prime] {z w : ℂ_[ℓ]} {F G : ℚ⸨X⸩} {m : ℕ}

theorem integral_clearRat (ℓ : ℕ) [Fact ℓ.Prime] (hF : IntegralPole F m) (i : ℕ) :
    ‖PowerSeries.coeff i (clearRat ℓ m F)‖ ≤ 1 := by
  rw [coeff_clearRat]
  exact norm_integral ℓ (hF.integral _)

theorem leading_clearRat (ℓ : ℕ) [Fact ℓ.Prime] (hF : IntegralPole F m) :
    PowerSeries.coeff 0 (clearRat ℓ m F) = 1 := by
  rw [coeff_clearRat, Nat.cast_zero, zero_sub, hF.leading, map_one]

theorem norm_value_integral (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : IntegralPole F m) :
    ‖value z F‖ = (‖z‖ ^ m)⁻¹ := by
  rw [value_eq_div hz₀ hF.lower, norm_div,
    norm_diskValue_eq_one hz (integral_clearRat ℓ hF) (leading_clearRat ℓ hF), norm_pow, one_div]

theorem value_integral_ne_zero (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hF : IntegralPole F m) :
    value z F ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_value_integral hz₀ hz hF]
  exact inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hz₀))

theorem value_div_adjacent (hz₀ : z ≠ 0) (hF : PoleLE F m) (hG : PoleLE G (m + 1)) :
    value z F / value z G =
      z * (diskValue (clearRat ℓ m F) z / diskValue (clearRat ℓ (m + 1) G) z) := by
  rw [diskValue_clearRat hz₀ hF, diskValue_clearRat hz₀ hG, pow_succ, ← mul_div_assoc,
    ← mul_assoc z, mul_comm z (z ^ m), mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero m hz₀) hz₀)]

theorem norm_value_div_sub (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hw₀ : w ≠ 0) (hw : ‖w‖ < 1)
    (hF : IntegralPole F m) (hG : IntegralPole G (m + 1)) :
    ‖value z F / value z G - value w F / value w G‖ = ‖z - w‖ := by
  rw [value_div_adjacent hz₀ hF.lower hG.lower, value_div_adjacent hw₀ hF.lower hG.lower]
  exact norm_unit_ratio_sub hz hw (integral_clearRat ℓ hF) (leading_clearRat ℓ hF)
    (integral_clearRat ℓ hG) (leading_clearRat ℓ hG)

end CuspEval

end
end CuspEvalUnit

section CuspEvalSeparation

/-! Two consecutive integral monic sections give a separating coordinate on the disk. -/

noncomputable section

open PrincipalPart CuspEval

namespace CuspField.Model

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]
  (D : Model p K)

theorem exists_monic_affine (r : Relation p D.x D.y) {d : ℕ} (hd : p ^ 2 ≤ d) :
    ∃ f : D.o.affineRing, IntegralPole (D.e f.val) d := by
  obtain ⟨f, hf, _, hint⟩ := D.monic_section r hd
  exact ⟨⟨f, (D.mem_V.mp hf).1⟩, hint⟩

/-- The same two sections work simultaneously for all primes and parameters. -/
theorem evalAffine_ratio_isometry (r : Relation p D.x D.y) {d : ℕ} (hd : p ^ 2 ≤ d) :
    ∃ f g : D.o.affineRing, IntegralPole (D.e f.val) d ∧ IntegralPole (D.e g.val) (d + 1) ∧
      ∀ {ℓ : ℕ} [Fact ℓ.Prime] {z w : ℂ_[ℓ]} (hz₀ : z ≠ 0) (hz : ‖z‖ < 1)
        (hw₀ : w ≠ 0) (hw : ‖w‖ < 1),
      ‖D.evalAffine r hz₀ hz f / D.evalAffine r hz₀ hz g -
        D.evalAffine r hw₀ hw f / D.evalAffine r hw₀ hw g‖ = ‖z - w‖ := by
  obtain ⟨f, hf⟩ := D.exists_monic_affine r hd
  obtain ⟨g, hg⟩ := D.exists_monic_affine r (d := d + 1) (by omega)
  refine ⟨f, g, hf, hg, ?_⟩
  intro ℓ hℓ z w hz₀ hz hw₀ hw
  exact norm_value_div_sub hz₀ hz hw₀ hw hf hg

variable (r : Relation p D.x D.y) {ℓ : ℕ} [Fact ℓ.Prime] {z w : ℂ_[ℓ]}
  (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (hw₀ : w ≠ 0) (hw : ‖w‖ < 1)

theorem evalAffine_eq_iff :
    D.evalAffine r hz₀ hz = D.evalAffine r hw₀ hw ↔ z = w := by
  constructor
  · intro h
    obtain ⟨f, g, _, _, hfg⟩ := D.evalAffine_ratio_isometry r (d := p ^ 2) le_rfl
    have he := hfg hz₀ hz hw₀ hw
    rw [h, sub_self, norm_zero] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp he.symm)
  · rintro rfl
    rfl

theorem evalAffine_ne (hne : z ≠ w) :
    D.evalAffine r hz₀ hz ≠ D.evalAffine r hw₀ hw :=
  fun h => hne ((D.evalAffine_eq_iff r hz₀ hz hw₀ hw).mp h)

theorem evalR_eq_iff :
    D.evalR r hz₀ hz = D.evalR r hw₀ hw ↔ z = w := by
  constructor
  · intro h
    apply (D.evalAffine_eq_iff r hz₀ hz hw₀ hw).mp
    apply AlgHom.ext
    intro f
    exact DFunLike.congr_fun h (⟨f.val, ((D.affine_iff_integral r).mp f.property).1⟩ : D.R)
  · rintro rfl
    rfl

theorem evalOtherR_eq_iff :
    D.evalOtherR r hz₀ hz = D.evalOtherR r hw₀ hw ↔ z = w := by
  constructor
  · intro h
    apply (D.evalR_eq_iff r hz₀ hz hw₀ hw).mp
    apply AlgHom.ext
    intro f
    have he := DFunLike.congr_fun h (⟨D.w f.val, D.w_mem r f.property⟩ : D.R)
    change value z (D.e (D.w (D.w f.val))) = value w (D.e (D.w (D.w f.val))) at he
    rw [D.involutive] at he
    exact he
  · rintro rfl
    rfl

/-- An actual affine test distinguishing the two parameters. -/
theorem exists_evalAffine_ne (hne : z ≠ w) :
    ∃ f : D.o.affineRing, D.evalAffine r hz₀ hz f ≠ D.evalAffine r hw₀ hw f := by
  by_contra! h
  exact D.evalAffine_ne r hz₀ hz hw₀ hw hne (AlgHom.ext h)

end CuspField.Model

end
end CuspEvalSeparation
