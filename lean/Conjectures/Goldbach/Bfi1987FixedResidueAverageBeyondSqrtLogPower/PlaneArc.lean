import Mathlib
-- SPDX-License-Identifier: Apache-2.0

/- Selected Fourier completion lemmas by Charlie Dorsey (Raccoon Labs),
Weil Bounds Toolkit, Apache-2.0.
https://github.com/charliedorsey/weil-bounds-toolkit/tree/7adcd23667b063ae54cc0e8707c89ce259e8fd31
Via Brice Pouly, https://github.com/Vulkin-prog/kloosterman-numerators-lean
revision 10eb0438cc093ea16e70c6c03ead90046f72bcfa, which also supplies the
orthogonality and weight lemmas of FreeNumerator.Phases and Intervals.
The interval expansion is from Brice Pouly, bilinear-sampling-lean,
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af. These excerpts have been
grouped and adapted to version 4.36.0. -/
namespace RML.ExpSum.Weil
def zmodFrequencyDistance {N : ℕ} [NeZero N] (h : ZMod N) : ℕ :=
  min h.val (N - h.val)

lemma zmodFrequencyDistance_pos
    {N : ℕ} [NeZero N] {h : ZMod N} (hh : h ≠ 0) :
    0 < zmodFrequencyDistance h := by
  unfold zmodFrequencyDistance
  have hv0 : 0 < h.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero h).2 hh)
  have hvlt : h.val < N := ZMod.val_lt h
  exact lt_min hv0 (Nat.sub_pos_of_lt hvlt)

lemma two_mul_zmodFrequencyDistance_le
    {N : ℕ} [NeZero N] (h : ZMod N) :
    2 * zmodFrequencyDistance h ≤ N := by
  unfold zmodFrequencyDistance
  have h1 : min h.val (N - h.val) ≤ h.val := min_le_left _ _
  have h2 : min h.val (N - h.val) ≤ N - h.val := min_le_right _ _
  have hvlt : h.val < N := ZMod.val_lt h
  omega

lemma stdAddChar_chord_lower
    {N : ℕ} [NeZero N] {h : ZMod N} (hh : h ≠ 0) :
    (4 : ℝ) * zmodFrequencyDistance h / N ≤
      ‖ZMod.stdAddChar h - 1‖ := by
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (NeZero.pos N)
  have hkpos : (0 : ℝ) < zmodFrequencyDistance h := by
    exact_mod_cast zmodFrequencyDistance_pos hh
  have h2k : (2 : ℝ) * zmodFrequencyDistance h ≤ N := by
    exact_mod_cast two_mul_zmodFrequencyDistance_le h
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  let x : ℝ := Real.pi * (h.val : ℝ) / N
  let k : ℕ := zmodFrequencyDistance h
  have hsin :
      (2 : ℝ) * k / N ≤ |Real.sin x| := by
    by_cases hsmall : h.val ≤ N - h.val
    · have hk : k = h.val := by
        dsimp [k, zmodFrequencyDistance]
        exact min_eq_left hsmall
      have hx0 : 0 ≤ x := by
        dsimp [x]
        positivity
      have hxhalf : x ≤ Real.pi / 2 := by
        dsimp [x]
        have hv : (2 : ℝ) * h.val ≤ N := by
          exact_mod_cast (by omega : 2 * h.val ≤ N)
        apply (div_le_iff₀ hNpos).2
        nlinarith
      have hs := Real.mul_le_sin hx0 hxhalf
      have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0
        (hxhalf.trans (by linarith [Real.pi_pos]))
      rw [abs_of_nonneg hsin0, hk]
      calc
        (2 : ℝ) * h.val / N =
            (2 / Real.pi) * x := by
              dsimp [x]
              field_simp [hNpos.ne', Real.pi_ne_zero]
        _ ≤ Real.sin x := hs
    · have hbig : N - h.val ≤ h.val := by omega
      have hk : k = N - h.val := by
        dsimp [k, zmodFrequencyDistance]
        exact min_eq_right hbig
      let y : ℝ := Real.pi * ((N - h.val : ℕ) : ℝ) / N
      have hy0 : 0 ≤ y := by
        dsimp [y]
        positivity
      have hyhalf : y ≤ Real.pi / 2 := by
        dsimp [y]
        have hv : (2 : ℝ) * (N - h.val : ℕ) ≤ N := by
          exact_mod_cast (by omega : 2 * (N - h.val) ≤ N)
        apply (div_le_iff₀ hNpos).2
        nlinarith
      have hxy : y = Real.pi - x := by
        dsimp [x, y]
        have hvlt : h.val < N := ZMod.val_lt h
        rw [Nat.cast_sub (Nat.le_of_lt hvlt)]
        field_simp [hNpos.ne']
      have hs := Real.mul_le_sin hy0 hyhalf
      have hsin0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0
        (hyhalf.trans (by linarith [Real.pi_pos]))
      have hsineq : Real.sin y = Real.sin x := by
        rw [hxy, Real.sin_pi_sub]
      rw [← hsineq, abs_of_nonneg hsin0, hk]
      calc
        (2 : ℝ) * (N - h.val : ℕ) / N =
            (2 / Real.pi) * y := by
              dsimp [y]
              field_simp [hNpos.ne', Real.pi_ne_zero]
        _ ≤ Real.sin y := hs
  have hnorm :
      ‖ZMod.stdAddChar h - 1‖ =
        2 * |Real.sin x| := by
    rw [← ZMod.natCast_zmod_val h]
    have hcast :
        ((h.val : ℕ) : ZMod N) = ((h.val : ℤ) : ZMod N) := by
      norm_cast
    rw [hcast, ZMod.stdAddChar_coe]
    have hexp :
        Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * ((h.val : ℤ) : ℂ) / (N : ℂ)) =
          Complex.exp (Complex.I * ((2 * x : ℝ) : ℂ)) := by
      congr 1
      dsimp [x]
      push_cast
      ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
    simp [Real.norm_eq_abs]
  rw [hnorm]
  calc
    (4 : ℝ) * zmodFrequencyDistance h / N =
        2 * ((2 : ℝ) * k / N) := by
          dsimp [k]
          ring
    _ ≤ 2 * |Real.sin x| :=
      mul_le_mul_of_nonneg_left hsin (by norm_num)

lemma norm_stdAddChar_eq_one
    (N : ℕ) [NeZero N] (h : ZMod N) :
    ‖ZMod.stdAddChar h‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Geometric kernel bound for a nonzero Fourier frequency. This is the
finite-completion denominator estimate used after centering. -/
theorem geometricKernel_norm_le
    {N : ℕ} [NeZero N] {h : ZMod N} (hh : h ≠ 0) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, (ZMod.stdAddChar h) ^ j‖ ≤
      (N : ℝ) / (2 * zmodFrequencyDistance h) := by
  let z : ℂ := ZMod.stdAddChar h
  let S : ℂ := ∑ j ∈ Finset.range L, z ^ j
  have hz1 : ‖z‖ = 1 := by
    dsimp [z]
    exact norm_stdAddChar_eq_one N h
  have hnum : ‖z ^ L - 1‖ ≤ 2 := by
    calc
      ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz1]
  have hgeom : S * (z - 1) = z ^ L - 1 := by
    dsimp [S]
    exact geom_sum_mul z L
  have hprod : ‖S‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    exact hnum
  have hchord :
      (4 : ℝ) * zmodFrequencyDistance h / N ≤ ‖z - 1‖ := by
    dsimp [z]
    exact stdAddChar_chord_lower hh
  have hS : 0 ≤ ‖S‖ := norm_nonneg _
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hd : (0 : ℝ) < zmodFrequencyDistance h := by
    exact_mod_cast zmodFrequencyDistance_pos hh
  have haux :
      ‖S‖ * ((4 : ℝ) * zmodFrequencyDistance h / N) ≤ 2 := by
    calc
      ‖S‖ * ((4 : ℝ) * zmodFrequencyDistance h / N) ≤
          ‖S‖ * ‖z - 1‖ :=
        mul_le_mul_of_nonneg_left hchord hS
      _ ≤ 2 := hprod
  apply (le_div_iff₀ (show 0 < (2 : ℝ) * zmodFrequencyDistance h by positivity)).2
  have hscaled := mul_le_mul_of_nonneg_left haux hN.le
  field_simp [hN.ne'] at hscaled
  nlinarith


lemma sum_Ico_one_inv_le_harmonic (N : ℕ) :
    (∑ i ∈ Finset.Ico 1 N, ((i : ℝ)⁻¹)) ≤ (harmonic N : ℝ) := by
  have hsub : Finset.Ico 1 N ⊆ Finset.Icc 1 N := by
    intro i hi
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢
    exact ⟨hi.1, hi.2.le⟩
  calc
    (∑ i ∈ Finset.Ico 1 N, ((i : ℝ)⁻¹)) ≤
        ∑ i ∈ Finset.Icc 1 N, ((i : ℝ)⁻¹) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i hi hin
          positivity
    _ = (harmonic N : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
            Rat.cast_natCast]

lemma sum_Ico_reflected_inv_eq (N : ℕ) :
    (∑ i ∈ Finset.Ico 1 N, (((N - i : ℕ) : ℝ)⁻¹)) =
      ∑ i ∈ Finset.Ico 1 N, ((i : ℝ)⁻¹) := by
  apply Finset.sum_bij (fun i hi => N - i)
  · intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  · intro i hi j hj hij
    simp only [Finset.mem_Ico] at hi hj
    omega
  · intro j hj
    refine ⟨N - j, ?_, ?_⟩
    · simp only [Finset.mem_Ico] at hj ⊢
      omega
    · simp only [Finset.mem_Ico] at hj
      omega
  · intro i hi
    rfl

lemma zmod_finEquiv_val
    {N : ℕ} [NeZero N] (i : Fin N) :
    ((ZMod.finEquiv N) i).val = i.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => rfl

lemma zmod_finEquiv_eq_zero_iff
    {N : ℕ} [NeZero N] (i : Fin N) :
    (ZMod.finEquiv N) i = 0 ↔ i.val = 0 := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa [zmod_finEquiv_val] using hv
  · intro h
    have hi : i = 0 := by
      apply Fin.ext
      simpa using h
    subst i
    simp


lemma fin_sum_inv_val_eq_Ico (N : ℕ) :
    (∑ i : Fin N, if i.val = 0 then (0 : ℝ) else (i.val : ℝ)⁻¹) =
      ∑ i ∈ Finset.Ico 1 N, (i : ℝ)⁻¹ := by
  calc
    (∑ i : Fin N, if i.val = 0 then (0 : ℝ) else (i.val : ℝ)⁻¹) =
        ∑ i ∈ Finset.range N, if i = 0 then (0 : ℝ) else (i : ℝ)⁻¹ := by
          simpa using
            (Fin.sum_univ_eq_sum_range
              (fun i : ℕ => if i = 0 then (0 : ℝ) else (i : ℝ)⁻¹) N)
    _ = ∑ i ∈ (Finset.range N).filter (fun i => i ≠ 0), (i : ℝ)⁻¹ := by
          symm
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h0 : i = 0 <;> simp [h0]
    _ = ∑ i ∈ Finset.Ico 1 N, (i : ℝ)⁻¹ := by
          congr 1
          ext i
          simp
          omega

lemma fin_sum_inv_complement_eq_Ico_reflected (N : ℕ) :
    (∑ i : Fin N,
      if i.val = 0 then (0 : ℝ) else (((N - i.val : ℕ) : ℝ)⁻¹)) =
      ∑ i ∈ Finset.Ico 1 N, (((N - i : ℕ) : ℝ)⁻¹) := by
  calc
    (∑ i : Fin N,
      if i.val = 0 then (0 : ℝ) else (((N - i.val : ℕ) : ℝ)⁻¹)) =
        ∑ i ∈ Finset.range N,
          if i = 0 then (0 : ℝ) else (((N - i : ℕ) : ℝ)⁻¹) := by
            simpa using
              (Fin.sum_univ_eq_sum_range
                (fun i : ℕ =>
                  if i = 0 then (0 : ℝ)
                  else (((N - i : ℕ) : ℝ)⁻¹)) N)
    _ = ∑ i ∈ (Finset.range N).filter (fun i => i ≠ 0),
          (((N - i : ℕ) : ℝ)⁻¹) := by
            symm
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h0 : i = 0 <;> simp [h0]
    _ = ∑ i ∈ Finset.Ico 1 N, (((N - i : ℕ) : ℝ)⁻¹) := by
            congr 1
            ext i
            simp
            omega

/-- Harmonic mass of all nonzero Fourier frequencies, in the symmetric
distance normalization used by the geometric kernel. -/
theorem frequencyReciprocalMass_le_two_harmonic
    (N : ℕ) [NeZero N] :
    (∑ h : ZMod N,
      if h = 0 then (0 : ℝ)
      else ((zmodFrequencyDistance h : ℕ) : ℝ)⁻¹) ≤
      2 * (harmonic N : ℝ) := by
  have hfin :
      (∑ h : ZMod N,
        if h = 0 then (0 : ℝ)
        else ((zmodFrequencyDistance h : ℕ) : ℝ)⁻¹) =
      ∑ i : Fin N,
        if i.val = 0 then (0 : ℝ)
        else ((min i.val (N - i.val) : ℕ) : ℝ)⁻¹ := by
    symm
    apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
    intro i
    change
      (if i.val = 0 then (0 : ℝ)
       else ((min i.val (N - i.val) : ℕ) : ℝ)⁻¹) =
      (if (ZMod.finEquiv N) i = 0 then (0 : ℝ)
       else ((zmodFrequencyDistance ((ZMod.finEquiv N) i) : ℕ) : ℝ)⁻¹)
    by_cases h0 : i.val = 0
    · have hz : (ZMod.finEquiv N) i = 0 :=
        (zmod_finEquiv_eq_zero_iff i).2 h0
      simp [h0, hz]
    · have hz : (ZMod.finEquiv N) i ≠ 0 := by
        intro hz
        exact h0 ((zmod_finEquiv_eq_zero_iff i).1 hz)
      simp [h0, hz, zmodFrequencyDistance, zmod_finEquiv_val]
  rw [hfin]
  have hterm : ∀ i : Fin N,
      (if i.val = 0 then (0 : ℝ)
        else ((min i.val (N - i.val) : ℕ) : ℝ)⁻¹) ≤
      (if i.val = 0 then 0 else (i.val : ℝ)⁻¹) +
      (if i.val = 0 then 0 else (((N - i.val : ℕ) : ℝ)⁻¹)) := by
    intro i
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp only [h0, ite_false]
      have hiv : 0 < i.val := Nat.pos_of_ne_zero h0
      have hic : 0 < N - i.val := Nat.sub_pos_of_lt i.isLt
      by_cases hle : i.val ≤ N - i.val
      · rw [min_eq_left hle]
        have hnon : 0 ≤ (((N - i.val : ℕ) : ℝ)⁻¹) := by positivity
        linarith
      · have hge : N - i.val ≤ i.val := Nat.le_of_not_ge hle
        rw [min_eq_right hge]
        have hnon : 0 ≤ ((i.val : ℝ)⁻¹) := by positivity
        linarith
  calc
    (∑ i : Fin N,
      if i.val = 0 then (0 : ℝ)
      else ((min i.val (N - i.val) : ℕ) : ℝ)⁻¹) ≤
        ∑ i : Fin N,
          ((if i.val = 0 then 0 else (i.val : ℝ)⁻¹) +
           (if i.val = 0 then 0 else (((N - i.val : ℕ) : ℝ)⁻¹))) := by
            exact Finset.sum_le_sum fun i hi => hterm i
    _ = (∑ i : Fin N, if i.val = 0 then 0 else (i.val : ℝ)⁻¹) +
        (∑ i : Fin N,
          if i.val = 0 then 0 else (((N - i.val : ℕ) : ℝ)⁻¹)) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ Finset.Ico 1 N, (i : ℝ)⁻¹) +
        (∑ i ∈ Finset.Ico 1 N, (((N - i : ℕ) : ℝ)⁻¹)) := by
          rw [fin_sum_inv_val_eq_Ico, fin_sum_inv_complement_eq_Ico_reflected]
    _ = 2 * (∑ i ∈ Finset.Ico 1 N, (i : ℝ)⁻¹) := by
          rw [sum_Ico_reflected_inv_eq]
          ring
    _ ≤ 2 * (harmonic N : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (sum_Ico_one_inv_le_harmonic N) (by norm_num)

theorem frequencyReciprocalMass_le_log
    (N : ℕ) [NeZero N] :
    (∑ h : ZMod N,
      if h = 0 then (0 : ℝ)
      else ((zmodFrequencyDistance h : ℕ) : ℝ)⁻¹) ≤
      2 * (1 + Real.log N) := by
  calc
    _ ≤ 2 * (harmonic N : ℝ) :=
      frequencyReciprocalMass_le_two_harmonic N
    _ ≤ 2 * (1 + Real.log N) := by
      exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by norm_num)


noncomputable def intervalCharacterKernel
    (N : ℕ) [NeZero N] (h x : ZMod N) (L : ℕ) : ℂ :=
  ∑ j ∈ Finset.range L,
    ZMod.stdAddChar (h * (x + (j : ZMod N)))

lemma intervalCharacterKernel_eq
    (N : ℕ) [NeZero N] (h x : ZMod N) (L : ℕ) :
    intervalCharacterKernel N h x L =
      ZMod.stdAddChar (h * x) *
        (∑ j ∈ Finset.range L, (ZMod.stdAddChar h) ^ j) := by
  unfold intervalCharacterKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_add, AddChar.map_add_eq_mul]
  congr 1
  have hpow :
      ZMod.stdAddChar (h * (j : ZMod N)) =
        (ZMod.stdAddChar h) ^ j := by
    rw [mul_comm]
    simpa [nsmul_eq_mul] using
      (AddChar.map_nsmul_eq_pow (ZMod.stdAddChar (N := N)) j h)
  exact hpow

theorem intervalCharacterKernel_norm_le
    {N : ℕ} [NeZero N] {h : ZMod N} (hh : h ≠ 0)
    (x : ZMod N) (L : ℕ) :
    ‖intervalCharacterKernel N h x L‖ ≤
      (N : ℝ) / (2 * zmodFrequencyDistance h) := by
  rw [intervalCharacterKernel_eq, norm_mul, norm_stdAddChar_eq_one, one_mul]
  exact geometricKernel_norm_le hh L


end RML.ExpSum.Weil
namespace FreeNumerator
noncomputable section
open Finset ZMod RML.ExpSum.Weil
variable {q : ℕ}
theorem char_orthogonal [NeZero q] (a : ZMod q) :
    ∑ z : ZMod q, ZMod.stdAddChar (z*a) = if a = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  split <;> simp

namespace Cut
variable [NeZero q]
def weight (h : ZMod q) : ℝ := if h = 0 then 1 else (zmodFrequencyDistance h:ℝ)⁻¹

theorem weight_pos (h : ZMod q) : 0 < weight h := by
  unfold weight
  split
  · exact one_pos
  · rename_i hn; have := zmodFrequencyDistance_pos hn; positivity

theorem weight_sum (q : ℕ) [NeZero q] : ∑ h : ZMod q, weight h ≤ 1 + 2 * (1 + Real.log q) := by
  have he (h : ZMod q) : weight h = (if h = 0 then 1 else (0:ℝ)) +
      (if h = 0 then 0 else (zmodFrequencyDistance h : ℝ)⁻¹) := by
    unfold weight
    split <;> simp
  simp_rw [he]
  rw [sum_add_distrib]
  exact add_le_add (by simp) (frequencyReciprocalMass_le_log q)


end Cut
end
end FreeNumerator

/- BilinearSampling.ArcCost -/
section
/-! # Fourier expansion of an arc with arbitrary starting point -/

namespace Sampling
open Finset Real
open scoped Classical

section
noncomputable section

namespace Arc

open FreeNumerator ZMod RML.ExpSum.Weil

variable {q l d h m : ℕ} [NeZero q]

def count (z : ZMod q) (l : ℕ) (x : ZMod q) : ℂ :=
  ∑ j ∈ range l, if z + (j:ZMod q) = x then 1 else 0

def coef (z : ZMod q) (l : ℕ) (h : ZMod q) : ℂ :=
  (q:ℂ)⁻¹ * intervalCharacterKernel q h z l

def mode (h x : ZMod q) := stdAddChar (-(h*x))

def fee (q : ℕ) := 1 + 2 * (1 + log q)

theorem mode_add (h x y : ZMod q) : mode h (x+y) = mode h x * mode h y := by
  rw [mode,mode,mode,mul_add,neg_add,AddChar.map_add_eq_mul]

theorem mode_norm (h x : ZMod q) : ‖mode h x‖ = 1 := AddChar.norm_apply _ _

theorem inversion (z : ZMod q) (l : ℕ) (x : ZMod q) :
    count z l x = ∑ h : ZMod q, coef z l h * mode h x := by
  have he (h : ZMod q) (j : ℕ) :
      stdAddChar (h*(z + (j:ZMod q))) * mode h x = stdAddChar (h*((z+(j:ZMod q))-x)) := by
    rw [mode,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  simp only [coef, intervalCharacterKernel,mul_assoc,sum_mul,he,← mul_sum _ _ (q:ℂ)⁻¹]
  rw [sum_comm, mul_sum,count]
  refine sum_congr rfl fun j _ => ?_
  have hq := NeZero.pos q
  rw [char_orthogonal]
  simp only [sub_eq_zero]
  split <;> simp [hq.ne']

theorem coef_zero (z : ZMod q) (l : ℕ) : coef z l 0 = (q:ℂ)⁻¹ * l := by
  simp [coef,intervalCharacterKernel]

theorem coef_nonzero (z : ZMod q) (l : ℕ) {h : ZMod q} (hh : h ≠ 0) :
    ‖coef z l h‖ ≤ Cut.weight h := by
  have hq := NeZero.pos q
  rw [coef,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  refine (intervalCharacterKernel_norm_le hh z l).trans ?_
  have := zmodFrequencyDistance_pos hh
  rw [Cut.weight, ite_eq_right hh, ← div_eq_mul_inv]
  gcongr
  linarith

theorem coef_le (z : ZMod q) (hl : l ≤ q) (h : ZMod q) :
    ‖coef z l h‖ ≤ Cut.weight h := by
  by_cases hh : h = 0
  · have := NeZero.pos q
    subst h
    rw [coef_zero, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      Cut.weight, ite_eq_left rfl, inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast hl
  exact coef_nonzero z l hh

theorem mass (z : ZMod q) (hl : l ≤ q) : (∑ h, ‖coef z l h‖) ≤ fee q :=
  (sum_le_sum fun h _ => coef_le z hl h).trans (Cut.weight_sum q)

end Arc

end
end
end Sampling
end
