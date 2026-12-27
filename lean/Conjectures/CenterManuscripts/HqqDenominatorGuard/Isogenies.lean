import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Expansions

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
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Hecke/Isogeny.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Real
open scoped MatrixGroups LaurentSeries

namespace Modular.HqqCM

@[simp] noncomputable abbrev rowValue (X : MatInt) (i : Fin 2) (τ : ℍ) : ℂ := X i 0 * τ + X i 1

noncomputable def moebiusAct (X : MatInt) (τ : ℍ) : ℍ := ofComplex (rowValue X 0 τ / rowValue X 1 τ)

def IsIsogeny (X : MatInt) (τ τ' : ℍ) : Prop := 0 < X.det ∧ moebiusAct X τ = τ'

def GeneratesIsogenies (X : MatInt) (τ τ' : ℍ) : Prop := ∀ Y, IsIsogeny Y τ τ' → ∃ k : ℤ, Y = k • X

def NonCM (τ : ℍ) : Prop := GeneratesIsogenies 1 τ τ

variable {X Y : MatInt} {τ τ' τ'' : ℍ}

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

open PowerSeries in

theorem HasQExpansion.comp_moebiusAct_upperTriangular {N M a d e : ℕ} [NeZero M] {f : ℍ → ℂ}
    {φ : ℂ⟦X⟧} (hf : HasQExpansion N f φ) (ne : e * a ≠ 0) (level_eq : N * (e * d) = M) (b : ℤ) :
    HasQExpansion M (fun τ => f (moebiusAct !![(a : ℤ), b; 0, (d : ℤ)] τ))
      (expand _ ne (rescale (ZMod.stdAddChar (e * b : ZMod M)) φ) : ℂ⟦X⟧) := by
  refine hasQExpansion_ofPowerSeries_iff.2 fun τ => ?_
  simp only [coeff_expand, ite_mul, zero_mul, hasSum_ite_dvd_iff ne]
  refine (hasQExpansion_ofPowerSeries_iff.1 hf _).congr_fun fun n => ?_
  rw [qParam_moebiusAct_upperTriangular (by grind) level_eq, Nat.mul_div_cancel_left _ ne.bot_lt,
    coeff_rescale]
  ring

end Action

section Isogeny

theorem isIsogeny_iff_div_eq : IsIsogeny X τ τ' ↔ rowValue X 0 τ / rowValue X 1 τ = τ' := by
  refine ⟨fun ⟨det_pos, act_eq⟩ => by rw [← act_eq, coe_moebiusAct det_pos], fun div_eq => ?_⟩
  have det_pos : 0 < X.det := (im_div_pos_iff X τ).1 (by simpa [div_eq] using τ'.im_pos)
  exact ⟨det_pos, UpperHalfPlane.ext ((coe_moebiusAct det_pos τ).trans div_eq)⟩

theorem isIsogeny_coe_iff {g : SL(2, ℤ)} : IsIsogeny g τ τ' ↔ g • τ = τ' := by
  simp [IsIsogeny, moebiusAct_coe]

theorem IsIsogeny.isRegular (hX : IsIsogeny X τ τ') : IsRegular X :=
  isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero hX.1.ne').left

theorem isIsogeny_moebiusAct {m : ℕ} (hX : X ∈ heckeReps m) (τ : ℍ) :
    IsIsogeny X τ (moebiusAct X τ) :=
  ⟨det_pos_of_mem_heckeReps hX, rfl⟩

theorem IsIsogeny.exists_mem_heckeReps (hX : IsIsogeny X τ τ') :
    ∃ m, ∃ Z ∈ heckeReps m, ∃ g : SL(2, ℤ), X = g * Z ∧ τ' = g • moebiusAct Z τ := by
  obtain ⟨pos, rfl⟩ := hX
  obtain ⟨Z, hZ, g, rfl⟩ : ∃ Z ∈ heckeReps X.det.natAbs, ∃ g : SL(2, ℤ), X = g * Z :=
    exists_eq_mul_heckeReps (by omega) (by omega)
  exact ⟨_, Z, hZ, g, rfl, moebiusAct_coe_mul g (det_pos_of_mem_heckeReps hZ) τ⟩

theorem IsIsogeny.refl (τ : ℍ) : IsIsogeny 1 τ τ := isIsogeny_iff_div_eq.2 (by simp)

theorem IsIsogeny.mul (hY : IsIsogeny Y τ' τ'') (hX : IsIsogeny X τ τ') :
    IsIsogeny (Y * X) τ τ'' := by
  obtain ⟨detY_pos, rfl⟩ := hY
  obtain ⟨detX_pos, rfl⟩ := hX
  exact ⟨by simpa using mul_pos detY_pos detX_pos, moebiusAct_mul Y detX_pos τ⟩

theorem isIsogeny_smul_iff {k : ℤ} (hk : k ≠ 0) : IsIsogeny (k • X) τ τ' ↔ IsIsogeny X τ τ' := by
  simp [isIsogeny_iff_div_eq, mul_assoc, ← mul_add, mul_div_mul_left, hk, -zsmul_eq_mul]

theorem IsIsogeny.adjugate (hX : IsIsogeny X τ τ') : IsIsogeny X.adjugate τ' τ := by
  refine ⟨by simpa [det_adjugate] using hX.1, ?_⟩
  rw [← hX.2, ← moebiusAct_mul _ hX.1, adjugate_mul]
  exact ((isIsogeny_smul_iff hX.1.ne').2 (.refl τ)).2

theorem GeneratesIsogenies.isIsogeny (h : GeneratesIsogenies X τ τ') (hY : IsIsogeny Y τ τ') :
    IsIsogeny X τ τ' := by
  obtain ⟨k, rfl⟩ := h Y hY
  exact (isIsogeny_smul_iff (left_ne_zero_of_smul hY.isRegular.ne_zero)).1 hY

theorem GeneratesIsogenies.reduce_ne_zero (h : GeneratesIsogenies X τ τ') (hX : IsIsogeny X τ τ')
    {N : ℕ} (hN : 1 < N) :
    reduce N X ≠ 0 := fun zero => by
  obtain ⟨Y, rfl⟩ := reduce_eq_zero_iff.1 zero
  rw [isIsogeny_smul_iff (by omega)] at hX
  obtain ⟨k, eq⟩ := h Y hX
  have one : k * N = 1 := smul_left_injective ℤ hX.isRegular.ne_zero
    (by simp only [mul_smul, ← eq, one_smul])
  exact hN.ne' (mod_cast Int.eq_one_of_mul_eq_one_left N.cast_nonneg one)

end Isogeny

section Lattice

theorem IsIsogeny.denom_mul_latticePoint (hX : IsIsogeny X τ τ') (v : Fin 2 → ℤ) :
    rowValue X 1 τ * latticePoint τ' v = latticePoint τ (X.adjugate *ᵥ v) := by
  have numerator : rowValue X 1 τ * τ' = rowValue X 0 τ := by
    rw [← isIsogeny_iff_div_eq.1 hX, mul_div_cancel₀ _ (denom_ne_zero_of_det_pos hX.1 τ)]
  simp [adjugate_fin_two, vecHead, vecTail]
  linear_combination -(v 1 : ℂ) * numerator

theorem exists_isIsogeny_of_mul_mem {u : ℂ} (hu : u ≠ 0)
    (h : ∀ z ∈ (periodPair τ').lattice, u * z ∈ (periodPair τ).lattice) :
    ∃ X, IsIsogeny X τ τ' ∧ rowValue X 1 τ = u := by
  obtain ⟨a, b, image : a * (τ : ℂ) + b * 1 = u * τ'⟩ :=
    PeriodPair.mem_lattice.1 (h τ' (periodPair τ').ω₁_mem_lattice)
  obtain ⟨c, d, one : c * (τ : ℂ) + d * 1 = u * 1⟩ :=
    PeriodPair.mem_lattice.1 (h 1 (periodPair τ').ω₂_mem_lattice)
  simp only [mul_one] at one image
  exact ⟨!![a, b; c, d], isIsogeny_iff_div_eq.2 (by simp [one, image, hu]), one⟩

theorem IsIsogeny.eq_smul_one (hX : IsIsogeny X τ τ) {k : ℤ} (denom_eq : rowValue X 1 τ = k) :
    X = k • 1 := by
  have adjugate_eq : X.adjugate = k • 1 := ext_iff_mulVec.2 fun v => latticePoint_injective τ <| by
    rw [← hX.denom_mul_latticePoint, denom_eq, smul_mulVec, one_mulVec, map_zsmul, zsmul_eq_mul]
  simpa [adjugate_adjugate', ↓adjugate_smul] using congr(($adjugate_eq).adjugate)

theorem weierstrassCurve_j (τ : ℍ) : (weierstrassCurve τ).j = jInvariant τ := by
  simp [WeierstrassCurve.j, jInvariant, div_eq_inv_mul]

open ModularForm WeierstrassCurve in

theorem exists_smul_eq_and_denom_eq {c : ℂ} (h₄ : c ^ 4 * E₄ τ = E₄ τ')
    (h₆ : c ^ 6 * E₆ τ = E₆ τ') : ∃ g : SL(2, ℤ), g • τ = τ' ∧ denom g τ = c := by

  have hc : c ≠ 0 := fun zero => discriminant_ne_zero τ' <| by
    simp [discriminant_eq_E₄_cube_sub_E₆_sq, ← h₄, ← h₆, zero]

  have homothetic (z) : c * z ∈ (periodPair τ).lattice ↔ z ∈ (periodPair τ').lattice := by
    have scaled : (⟨.mk0 c hc, 0, 0, 0⟩ : VariableChange ℂ) • weierstrassCurve τ' =
        weierstrassCurve τ := by
      ext <;> simp [weierstrassCurve, variableChange_def, ← h₄, ← h₆] <;> field
    obtain ⟨L, h, mem_iff⟩ := exists_isPeriodPair scaled
    obtain ⟨L', h', mem_iff'⟩ := exists_isPeriodPair (one_smul _ (weierstrassCurve τ))
    rw [← mem_iff, ← mem_iff', h.lattice_eq h']
    simp [VariableChange.one_def, mul_assoc]

  obtain ⟨X, hX, denom_X⟩ := exists_isIsogeny_of_mul_mem hc fun z => (homothetic z).2
  obtain ⟨Y, hY, denom_Y⟩ := exists_isIsogeny_of_mul_mem (τ := τ') (τ' := τ) (inv_ne_zero hc)
    fun z hz => (homothetic _).1 (by rwa [mul_inv_cancel_left₀ hc])
  have inverse : Y * X = (1 : ℤ) • 1 := (hY.mul hX).eq_smul_one <| by
    rw [row_mul_of_det_pos _ hX.1, hX.2, denom_X, denom_Y, inv_mul_cancel₀ hc, Int.cast_one]
  have det_eq : X.det = 1 :=
    Int.eq_one_of_mul_eq_one_left hX.1.le (by simpa using congr(det $inverse))
  exact ⟨⟨X, det_eq⟩, isIsogeny_coe_iff.1 hX, denom_X⟩

open WeierstrassCurve in

theorem jInvariant_eq_iff : jInvariant τ = jInvariant τ' ↔ ∃ g : SL(2, ℤ), g • τ = τ' := by
  refine ⟨fun hj => ?_, fun ⟨g, hg⟩ => by rw [← hg, jInvariant_smul]⟩
  obtain ⟨C, hC⟩ := (weierstrassCurve τ).exists_variableChange_of_j_eq (weierstrassCurve τ')
    (by simpa [weierstrassCurve_j])
  obtain ⟨g, smul_eq, -⟩ := exists_smul_eq_and_denom_eq (τ := τ) (τ' := τ') (c := ↑C.u⁻¹)
    (by simpa [variableChange_c₄] using congr(c₄ $hC))
    (by simpa [variableChange_c₆] using congr(c₆ $hC))
  exact ⟨g, smul_eq⟩

end Lattice

end Modular.HqqCM
end

section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/NumberField/Galois/RootsOfUnity.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open ZMod ProfiniteInt in

theorem Modular.HqqCM.map_stdAddChar {n : ℕ} [NeZero n] (σ : ℂ ≃+* ℂ) (t : ZMod n) :
    σ (stdAddChar t) = stdAddChar (ProfiniteInt.reduce n (cyclotomic σ) * t) := by
  simp [map_eq_pow_cyclotomic σ (stdAddChar_pow_eq_one t), ← AddChar.map_nsmul_eq_pow]
end
