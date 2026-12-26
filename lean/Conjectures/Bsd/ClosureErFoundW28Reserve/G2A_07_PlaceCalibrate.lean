import Conjectures.Bsd.ClosureErFoundW28Reserve.G2APlace.Place_Calibrate

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Place calibration: every Galois number field carries an integral chart
   whose cost is polynomial in the scale cost. -/

namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2A

theorem place_calibrates : OAI.NumberTheory.RankCircuits.Square.Calibrates :=
  OAI.NumberTheory.RankCircuits.AdFrame.calibrates

end Conjectures.Bsd.ClosureErArithmeticRoot.G2A
