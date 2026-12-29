import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqHit
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqDelta

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

def mix (Z z : ℕ) (f g : ZMod P → ℝ) (x : ZMod P) : ℝ :=
  𝔼 y, kernel Z y * f (3*x + ((z : ZMod P)-1)*y) * g (2*x + (z : ZMod P)*y)

def horiz (u : ZMod P × ZMod P) : ZMod P := 3*u.1 + 2*u.2

def vert (z : ℕ) (u : ZMod P × ZMod P) : ZMod P :=
  ((z : ZMod P)-1)*u.1 + (z : ZMod P)*u.2

def times (Z z : ℕ) (f g : ZMod P → ℝ) (u : ZMod P × ZMod P) : ℂ :=
  coeff f u.1 * coeff g u.2 * coeff (kernel Z) (-(vert z u))

def band (Z z : ℕ) (m : ZMod P) : Finset (ZMod P × ZMod P) :=
  univ.filter fun u => horiz u = m ∧ Short Z (vert z u)

private theorem expand_term (Z z : ℕ) (f g : ZMod P → ℝ) (x i j : ZMod P) :
    (𝔼 y : ZMod P,
      (kernel Z y : ℂ) *
        (coeff f i * ZMod.stdAddChar (i * (3*x+((z : ZMod P)-1)*y))) *
        (coeff g j * ZMod.stdAddChar (j * (2*x+(z : ZMod P)*y)))) =
      times Z z f g (i,j) * ZMod.stdAddChar (horiz (i,j)*x) := by
  have hk (t : ZMod P) : coeff (kernel Z) t = 𝔼 y, (kernel Z y : ℂ) * ZMod.stdAddChar (-(y*t)) := rfl
  rw [times, hk, mul_expect, expect_mul]
  refine expect_congr rfl fun y _ => ?_
  have hc :
      ZMod.stdAddChar (i * (3*x+((z : ZMod P)-1)*y)) *
      ZMod.stdAddChar (j * (2*x+(z : ZMod P)*y)) =
      ZMod.stdAddChar (-(y * -(vert z (i,j)))) *
      ZMod.stdAddChar (horiz (i,j) * x) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [vert, horiz]
    ring
  calc
    _ = (coeff f i * coeff g j) * (kernel Z y : ℂ) *
        (ZMod.stdAddChar (i * (3*x+((z : ZMod P)-1)*y)) *
          ZMod.stdAddChar (j * (2*x+(z : ZMod P)*y))) := by ring
    _ = _ := by rw [hc]; ring

theorem mix_expand (Z z : ℕ) (f g : ZMod P → ℝ) (x : ZMod P) :
    (mix Z z f g x : ℂ) =
      ∑ u : ZMod P × ZMod P, times Z z f g u * ZMod.stdAddChar (horiz u*x) := by
  rw [mix, ofReal_avg, Fintype.sum_prod_type]
  have hv (y : ZMod P) :
      ((kernel Z y * f (3*x+((z : ZMod P)-1)*y) * g (2*x+(z : ZMod P)*y) : ℝ) : ℂ) =
        ∑ i, ∑ j,
          (kernel Z y : ℂ) *
            (coeff f i * ZMod.stdAddChar (i * (3*x+((z : ZMod P)-1)*y))) *
            (coeff g j * ZMod.stdAddChar (j * (2*x+(z : ZMod P)*y))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, inversion f, inversion g,
      Finset.mul_sum, sum_comm]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hv, expect_sum_comm, expand_term]

theorem mix_coeff (Z z : ℕ) (f g : ZMod P → ℝ) (m : ZMod P) :
    coeff (mix Z z f g) m =
      ∑ u ∈ band Z z m, times Z z f g u := by
  have hw (x : ZMod P) (u : ZMod P × ZMod P) :
      times Z z f g u * ZMod.stdAddChar (horiz u*x) * ZMod.stdAddChar (-(x*m)) =
      times Z z f g u * ZMod.stdAddChar ((horiz u-m)*x) := by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, show horiz u*x + -(x*m) = (horiz u-m)*x by ring]
  conv_lhs =>
    unfold coeff
    simp only [mix_expand, Finset.sum_mul, hw, expect_sum_comm, ← mul_expect, avg_wave, sub_eq_zero]
  rw [band, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : horiz u = m
  · by_cases h' : Short Z (vert z u)
    · simp [h,h']
    · have he : coeff (kernel Z) (-(vert z u)) = 0 :=
        Classical.byContradiction fun hh => h' (short_of_kernel_ne_zero Z (vert z u) hh)
      simp [h,h',times,he]
  · simp [h]

theorem box_eq_mix (Z z : ℕ) (H K : ZMod P → ℝ) :
    box (kernel Z) (form H K z) =
    𝔼 d, ∑ m, ‖coeff (mix Z z (delta H (3*d)) (delta K (2*d))) m‖ ^ 2 := by
  simp_rw [energy_coeff]
  rw [box, expect_comm (f := fun d x => (mix Z z (delta H (3*d)) (delta K (2*d)) x)^2)]
  refine expect_congr rfl fun x _ => ?_
  symm
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun d => ?_
  congr 1
  refine expect_congr rfl fun y _ => ?_
  simp only [form, delta, show (Equiv.addLeft x) d = x+d by rfl]
  rw [show 3*(x+d)+((z : ZMod P)-1)*y = 3*x+((z : ZMod P)-1)*y+3*d by ring,
    show 2*(x+d)+(z : ZMod P)*y = 2*x+(z : ZMod P)*y+2*d by ring]
  ring

end Freq

end EG02
