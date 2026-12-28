import Conjectures.Goldbach.Ogp01Rms.Book002Engine
import Conjectures.Goldbach.Ogp01Rms.Book003Local
import Conjectures.Goldbach.Ogp01Rms.Book004PrimeMass
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01RmsProof

-- AngleLaw.Statements
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {X : ℝ} {N p u : ℕ} {h : ℤ}
def cap (X : ℝ) := exp (log X ^ (1/4:ℝ))
end GLPrime.Law
end
end

-- PrimeMass.Quadratic
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
structure Quad (f : ℕ) where
  pos : 0 < f
  six : 6 ∣ f
  ψ : DirichletCharacter ℂ f
  nontrivial : ψ ≠ 1
  order : ψ^2 = 1
namespace Quad
variable (Q : Quad f)
def label (n : ℕ) : ℕ := if n.Coprime f then (if Q.ψ n = 1 then 1 else 3) else 0
end Quad
end GLPrime.Mass
end
end

end Ogp01RmsProof
