import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.Liuxiv.HeckeBalanceEnergy : (∀ (X : Type) [Fintype X] (w : X → ℝ) (K : X → X → ℝ),
  (∀ x, 0 < w x) →
  let T := fun (f : X → ℂ) x => ∑ y, (K x y : ℂ) * f y
  let P := fun f g : X → ℂ => ∑ x, (w x : ℂ) * f x * star (g x)
  let D := ∀ x y, w x * K x y = w y * K y x
  (D ↔ ∀ f g, P (T f) g = P f (T g)) ∧
  (D → ∀ f : X → ℂ,
    2 * (P (fun x => (∑ y, (K x y : ℂ)) * f x - T f x) f).re =
      ∑ x, ∑ y, w x * K x y * ‖f x - f y‖ ^ 2)) := by
  classical
  intro X _ w K _ T P D
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h f g
    simp only [P, T, Finset.mul_sum, Finset.sum_mul, map_sum,map_mul,
      Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have hh : (w y:ℂ) * K y x = (w x:ℂ) * K x y := by exact_mod_cast h y x
    linear_combination f x * (starRingEnd ℂ) (g y) * hh
  · intro h x y
    have he := h (fun z => if z = y then 1 else 0) (fun z => if z = x then 1 else 0)
    simp [P,T,mul_ite,ite_mul,Complex.star_def] at he
    exact_mod_cast he
  · intro h f
    let b := fun x y : X => ((w x:ℂ) * ((K x y:ℂ) * f x - K x y * f y) * star (f x)).re
    have hh : (P (fun x => (∑ y, (K x y:ℂ))*f x - T f x) f).re =
        ∑ x, ∑ y, b x y := by
      simp only [b,P,T, Finset.sum_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum,Complex.re_sum]
    rw [hh,two_mul]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    simp only [b, Complex.star_def,Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im, Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im, Complex.sub_re,Complex.sub_im]
    linear_combination ((f y).re^2 + (f y).im^2 - (f x).re*(f y).re -
      (f x).im*(f y).im) * (h y x)
