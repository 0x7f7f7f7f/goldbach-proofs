import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base

open Finset
noncomputable section
namespace Heads
def trunc (P : ℕ → ℕ) (n Z B : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 B, if q ∣ big Z then χ q * ram P n q / q else 0

def residual (P : ℕ → ℕ) (T B Z q r : ℕ) : ℂ :=
  (((χ q * L (B/q) / (q:ℝ) : ℝ) : ℂ) * waves P T q r) -
    if q ∣ big Z then (((T:ℝ)*L B*χ q/q : ℝ) : ℂ)*mode P q r else 0
