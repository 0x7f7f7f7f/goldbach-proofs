import Mathlib

noncomputable section
open MeasureTheory Complex
namespace ZI

def e (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*t:ℝ):ℂ))
def L (z : ℂ) (t : ℝ) : ℝ := Real.log ‖1 - z * e t‖
def cf (f : ℝ → ℝ) (m : ℕ) : ℂ :=
  ∫ t in Set.Icc (0:ℝ) 1, (f t:ℂ) * e (-(m:ℝ) * t)

@[simp] theorem e_norm (t : ℝ) : ‖e t‖ = 1 := by
  simp [e, Complex.norm_exp]
@[simp] theorem e_zero : e 0 = 1 := by simp [e]
theorem e_add (t u : ℝ) : e (t+u) = e t * e u := by
  simp [e, mul_add, Complex.exp_add]
theorem e_ne (t : ℝ) : e t ≠ 0 := Complex.exp_ne_zero _
theorem e_cont : Continuous e := by unfold e; fun_prop
end ZI
