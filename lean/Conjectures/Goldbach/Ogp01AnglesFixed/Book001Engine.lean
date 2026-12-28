import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesFixedProof

-- Engine.Coverage
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift
variable {k N p q H : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {X δ R α : ℝ}
  {h : ℤ} {S : Finset ℕ}
def absolute (k : ℕ) (a : ℕ → ℂ) (n : ℕ) := ‖OGP.normalized k a n‖
def extent (X : ℝ) := ⌊2*X⌋₊
lemma ext_bounds (hx : 1 ≤ X) : X ≤ (extent X:ℝ) ∧ (extent X:ℝ) ≤ 2*X :=
  ⟨by unfold extent;linarith [Nat.lt_floor_add_one (2*X)], Nat.floor_le (by linarith)⟩
lemma center_grow : Tendsto center atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
end HolShift
end
end

-- Engine.Local
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift
variable {k N H M p q j n : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {h b : ℤ} {S : Finset ℕ} {X C : ℝ}
lemma absolute_nn (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : 0 ≤ absolute k a n := norm_nonneg _
namespace Sieve
end Sieve
end HolShift
end
end

end Ogp01AnglesFixedProof
