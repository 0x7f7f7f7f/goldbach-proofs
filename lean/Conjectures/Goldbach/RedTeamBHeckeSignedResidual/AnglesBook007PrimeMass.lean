import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook005AngleLaw
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book007PrimeMass, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- PrimeMass.Colour
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
variable (Q : Quad f)
def sigma (p : ℕ) := Q.label p = 1
end GLPrime.Mass.Quad
end
end

end Ogp01AnglesFixedProof
end SignedDelta
