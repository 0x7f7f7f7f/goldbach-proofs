import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleInterval
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
variable [band : Band]

theorem prime_intervals (h : Central) : SinglePrimeHyp :=
  single_prime_of_engines LFunction_eq_zero_re propFouvry_proved propSmallDivisor_proved
    h TripleSmooth.lemmaTripleSmooth_proved TripleRoughMain.lemmaTripleCombined
    TripleDivisor.propTripleDivisor_proved

end Conjectures.Goldbach.Maynard11over21.Single
