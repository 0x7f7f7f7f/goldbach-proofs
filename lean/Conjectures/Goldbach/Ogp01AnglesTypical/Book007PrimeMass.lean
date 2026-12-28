import Conjectures.Goldbach.Ogp01AnglesTypical.Book003Local
import Conjectures.Goldbach.Ogp01AnglesTypical.Book005AngleLaw
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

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

end Ogp01AnglesTypicalProof
