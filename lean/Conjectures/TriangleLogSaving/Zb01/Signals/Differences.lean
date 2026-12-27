import Conjectures.TriangleLogSaving.Zb01.Signals.Coordinates

noncomputable section
open Polynomial
open scoped Classical
namespace ZeroWindow.Signals

private lemma act_comp (h : ℝ) (P Q : ℂ[X]) (f : ℝ → ℂ) :
    act h 1 (P*Q) f = act h 1 P (act h 1 Q f) := by
  simp only [act, map_mul, Module.End.mul_apply]

private lemma act_factor (h y : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    act h 1 (factor h y) f x = f (x-h) - phase y (-h) * f x := by
  simp only [act, factor, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change ((1 : ℝ) : ℂ) * f (x-h) - phase y (-h) * f x = _
  rw [Complex.ofReal_one, one_mul]

private lemma phase_shift (h y x : ℝ) :
    phase y (x-h) = phase y x * phase y (-h) := by
  unfold phase
  rw [sub_eq_add_neg, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

/- In the variable z = -x/h the right shift becomes a unit forward step. -/
private lemma factor_iter {h : ℝ} (hh : 0 < h) (y : ℝ) (j n : ℕ) (x : ℝ) :
    act h 1 (factor h y ^ n) (powerPhase y j) x =
      phase y (-h)^n * phase y x * (-(h : ℂ))^j *
        ((fwdDiff (1 : ℂ))^[n] (fun z : ℂ => z^j)) (-(x : ℂ)/h) := by
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, act, map_one, Module.End.one_apply, one_mul,
      Function.iterate_zero, id_eq, powerPhase]
    have hx : (-(h : ℂ)) * (-(x : ℂ)/h) = x := by field_simp
    rw [mul_assoc (phase y x), ← mul_pow, hx, mul_comm]
  | succ n ih =>
    have hx : -((x-h : ℝ) : ℂ) / h = -(x : ℂ)/h + 1 := by
      rw [Complex.ofReal_sub]
      field_simp
      ring
    rw [pow_succ', act_comp, act_factor, ih, ih, phase_shift, pow_succ,
      Function.iterate_succ_apply']
    dsimp only [fwdDiff]
    rw [hx]
    ring

private lemma kill_powerPhase {h y : ℝ} {j n : ℕ} {P : ℂ[X]} (hh : 0 < h)
    (hj : j < n) (hp : factor h y ^ n ∣ P) : act h 1 P (powerPhase y j) = 0 := by
  have hk : act h 1 (factor h y ^ n) (powerPhase y j) = 0 := by
    funext x
    simp only [factor_iter hh, fwdDiff_iter_pow_eq_zero_of_lt (R := ℂ) hj, Pi.zero_apply,
      mul_zero]
  obtain ⟨Q, rfl⟩ := hp
  rw [mul_comm _ Q, act_comp, hk]
  exact map_zero (aeval (shift h 1) Q)

private lemma kill_coord {h y : ℝ} {j n : ℕ} {P : ℂ[X]} (hh : 0 < h) (hj : j < n)
    (hp : factor h y ^ n ∣ P ∧ factor h (-y) ^ n ∣ P) :
    act h 1 P (fun x => (coord y j x : ℂ)) = 0 := by
  have hp₁ := kill_powerPhase hh hj hp.1
  have hp₂ := kill_powerPhase hh hj hp.2
  rw [coord_pair]
  unfold act at hp₁ hp₂ ⊢
  rw [map_add, map_smul, map_smul, hp₁, hp₂, smul_zero, smul_zero, add_zero]

theorem test_annihilated {S : Finset ℝ} {h : ℝ} {P : ℂ[X]}
    (hh : 0 < h) (hp : covers S h P) (c : Index S → ℝ) :
    act h 1 P (fun x => (test c x : ℂ)) = 0 := by
  have he : (fun x => (test c x : ℂ)) =
      ∑ i, (c i : ℂ) • (fun x => (coord i.1.val i.2.val x : ℂ)) := by
    funext x
    simp only [test, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [he, act, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hk := kill_coord hh i.2.isLt (hp i.1.val i.1.property)
  unfold act at hk
  rw [map_smul, hk, smul_zero]

end ZeroWindow.Signals
