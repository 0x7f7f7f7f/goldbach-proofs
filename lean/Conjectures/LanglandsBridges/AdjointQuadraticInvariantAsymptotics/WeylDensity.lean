import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Psi

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
Fourier coefficients of the Weyl density in Jihao Liu, liuxiv 2612.0205v1,
Theorem 37.4, equation (8). The recurrence works with integral coefficients,
so the following trace calculation can be performed in any field of characteristic zero.
-/

open MeasureTheory

def coeffVol : ℝ := (2 * Real.pi) ^ 8

theorem coeffVol_pos : 0 < coeffVol := by unfold coeffVol; positivity

def weighted (s : Finset L) (b : L) (t : Ang) : ℝ :=
  (psi t b).re * ∏ a ∈ s, ‖1 - psi t a‖ ^ 2

def moment (s : Finset L) (b : L) : ℝ := ∫ t in box, weighted s b t

theorem integrable_weighted (s : Finset L) (b : L) :
    Integrable (weighted s b) (volume.restrict box) := by
  have hc : Continuous (weighted s b) :=
    (Complex.continuous_re.comp (continuous_psi b)).mul (continuous_finsetProd s fun a _ =>
      ((continuous_const.sub (continuous_psi a)).norm).pow 2)
  exact hc.integrableOn_Icc

theorem factor_psi (a : L) (t : Ang) :
    (↑(‖1 - psi t a‖ ^ 2) : ℂ) = 2 - psi t a - psi t (-a) := by
  have h : starRingEnd ℂ (psi t a) = psi t (-a) := by
    apply mul_left_cancel₀ (show psi t a ≠ 0 from Complex.exp_ne_zero _)
    rw [Complex.mul_conj', norm_psi, Complex.ofReal_one, one_pow,
      ← psi_add, add_neg_cancel, psi_zero]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_one, h]
  have e : psi t a * psi t (-a) = 1 := by rw [← psi_add, add_neg_cancel, psi_zero]
  linear_combination e

theorem weighted_insert {s : Finset L} {a : L} (ha : a ∉ s) (b : L) (t : Ang) :
    weighted (insert a s) b t = 2 * weighted s b t -
      weighted s (b+a) t - weighted s (b-a) t := by
  have h : (psi t b).re * ‖1 - psi t a‖ ^ 2 =
      2 * (psi t b).re - (psi t (b+a)).re - (psi t (b-a)).re := by
    rw [← Complex.re_mul_ofReal, factor_psi, sub_eq_add_neg b a, psi_add, psi_add,
      mul_sub, mul_sub, Complex.sub_re, Complex.sub_re]
    simp [mul_comm]
  unfold weighted
  rw [Finset.prod_insert ha, ← mul_assoc, h]
  ring

theorem moment_insert {s : Finset L} {a : L} (ha : a ∉ s) (b : L) :
    moment (insert a s) b = 2 * moment s b - moment s (b+a) - moment s (b-a) := by
  unfold moment
  simp_rw [weighted_insert ha]
  rw [integral_sub (f := fun t => 2 * weighted s b t - weighted s (b+a) t)
      (((integrable_weighted s b).const_mul 2).sub (integrable_weighted s (b+a)))
      (integrable_weighted s (b-a)),
    integral_sub ((integrable_weighted s b).const_mul 2) (integrable_weighted s (b+a)),
    integral_const_mul]

theorem moment_empty (b : L) : moment ∅ b = if b = 0 then coeffVol else 0 := by
  have hi : Integrable (fun t => psi t b) (volume.restrict box) :=
    (continuous_psi b).integrableOn_Icc
  have h : (∫ t in box, (psi t b).re) = (∫ t in box, psi t b).re :=
    Complex.reCLM.integral_comp_comm hi
  simp only [moment, weighted, Finset.prod_empty, mul_one, h, integral_psi]
  rw [← Complex.ofReal_pow]
  split <;> simp only [Complex.ofReal_re, Complex.zero_re, coeffVol]

theorem moment_integral (s : Finset L) (b : L) : ∃ m : ℤ, moment s b = m * coeffVol := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    rw [moment_empty]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m,hm⟩ := ih b
    obtain ⟨n,hn⟩ := ih (b+a)
    obtain ⟨k,hk⟩ := ih (b-a)
    refine ⟨2*m-n-k,?_⟩
    rw [moment_insert ha, hm, hn, hk]
    push_cast
    ring

def coeff (s : Finset L) (b : L) : ℤ := (moment_integral s b).choose

theorem moment_eq (s : Finset L) (b : L) : moment s b = coeff s b * coeffVol :=
  (moment_integral s b).choose_spec

theorem coeff_empty (b : L) : coeff ∅ b = if b = 0 then 1 else 0 := by
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ coeffVol_pos.ne'
  rw [← moment_eq, moment_empty]
  split <;> simp

theorem coeff_insert {s : Finset L} {a : L} (ha : a ∉ s) (b : L) :
    coeff (insert a s) b = 2 * coeff s b - coeff s (b+a) - coeff s (b-a) := by
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ coeffVol_pos.ne'
  rw [← moment_eq, moment_insert ha, moment_eq, moment_eq, moment_eq]
  push_cast
  ring

theorem W_one : W (fun _ => 1) = coeff ACG.posList.toFinset 0 * coeffVol := by
  rw [← moment_eq]
  simp only [W, moment, weighted, psi_zero, delta]

theorem W_sum {ι : Type} [Fintype ι] (μ : ι → L) :
    W (fun t => ∑ i, psi t (μ i)) =
      (∑ i, (coeff ACG.posList.toFinset (μ i) : ℝ)) * coeffVol := by
  have h (t : Ang) : (∑ i, psi t (μ i)).re * delta t =
      ∑ i, weighted ACG.posList.toFinset (μ i) t := by
    rw [Complex.re_sum,Finset.sum_mul]
    rfl
  unfold W
  simp_rw [h]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_weighted _ _), Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => moment_eq _ _)

end AQ.Weyl
