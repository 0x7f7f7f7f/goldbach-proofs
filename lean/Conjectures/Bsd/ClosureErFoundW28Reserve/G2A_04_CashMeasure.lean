import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C03Cash
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C03FMeasure

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Cash arithmetic rules and finite measures. -/

namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2A

theorem cash_realFloor (x : ℝ) : (⌊x⌋ : ℝ) ≤ x ∧ x < ⌊x⌋ + 1 :=
  Conjectures.Bsd.ShaInitialV2.W2.Cash.Rules.realFloor x

theorem fmeasure_mass_nonneg {I : Type*} (μ : Conjectures.Bsd.ShaInitialV2.W2.FMeasure I) :
    0 ≤ μ.mass :=
  μ.mass_nonneg

end Conjectures.Bsd.ClosureErArithmeticRoot.G2A
