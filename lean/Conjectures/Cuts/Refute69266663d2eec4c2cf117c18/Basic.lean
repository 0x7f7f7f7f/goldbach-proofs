import Mathlib

/- Common parameters, phases and height ranges for the annulus test. -/

open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Annulus

def e (u : ℝ) : ℂ := Complex.exp (Complex.I * (u : ℂ))
def J (T : ℝ) : Set ℝ := Set.Icc (5*T/4) (7*T/4)
def Jmid (T : ℝ) : Set ℝ := Set.Icc (4*T/3) (5*T/3)
def x (T : ℝ) (n : ℕ) : ℝ := Real.log n / Real.log T
def N (T : ℝ) : ℕ := ⌊T ^ (0.02 : ℝ)⌋₊
def width (j : ℕ) : ℝ := (2 : ℝ) ^ (80*j)
def subband : Set ℝ := Set.Icc (0.499 : ℝ) 0.501
def innerBand : Set ℝ := Set.Icc (0.4999 : ℝ) 0.5001

def Test (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.support f ⊆ Set.Icc (-0.005 : ℝ) 0.005 ∧ f 0 = 1

def Window (W : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ W ∧ Function.support W ⊆ innerBand ∧
  (∀ z : ℝ, 0 ≤ W z) ∧ W 0.5 = 1

def longWave (f W : ℝ → ℝ) (h T t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (N T), ∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
    (((ArithmeticFunction.moebius m : ℝ) * f (x T m) *
      W ((1 - x T n - x T m) / h) / (Real.sqrt m * Real.sqrt n) : ℝ) : ℂ) *
       e (-t * (Real.log n + Real.log m))

def shortWave (f W : ℝ → ℝ) (h T t a : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (N T), ∑ n ∈ Finset.Icc 1 (N T),
    (((ArithmeticFunction.moebius m : ℝ) * f (x T m) *
      W ((x T n - x T m + a) / h) / (Real.sqrt m * Real.sqrt n) : ℝ) : ℂ) *
       e (t * (Real.log n - Real.log m))

def off (T t : ℝ) : ℝ := 1 - Real.log (t / (2*Real.pi)) / Real.log T

lemma e_norm (t : ℝ) : ‖e t‖ = 1 := by
  simp [e,Complex.norm_exp]

lemma e_add (s t : ℝ) : e (s+t) = e s * e t := by
  rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma e_cont : Continuous e := by unfold e; fun_prop

lemma e_neg (s : ℝ) : e (-s) = star (e s) := by
  simp [e,← Complex.exp_conj]

end Annulus
