import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook099QuotientData
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book087Riesz.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime
-- Riesz.Chain
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Riesz
variable {X A B D W ε d : ℝ} {p q k N n r h i j b m : ℕ} {f g : ℕ → ℂ}
open Real (exp log)
open GLPrime.Line Law.Trunc OGP.Gain.Pairs
variable {C : ℝ}
variable {P M : ℕ} {w : ℕ → ℕ → ℂ} {θ : ℕ → ℝ} {ω : ℕ → ℂ}
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.GalChar GLPrime.Local
open OGP HolShift
variable {ℓ : ℕ} [Fact ℓ.Prime] {c : GQ} {χ : DirichletCharacter ℂ N}
  {a : ℕ → ℂ} {ζ : ℂ → ℂ}
def values (k : ℕ) (a : ℕ → ℂ) (m p : ℕ) := a (p^m) / (root k p:ℂ)^m

theorem identify (hf : Form N k χ a) (ht : Angles k χ a ζ θ)
    (hp : p.Prime) (hn : ¬p ∣ N) (m : ℕ) :
    values k a m p = ζ (χ p)^m * U m (θ p) := by
  have hu := (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hn)
  have hz : χ p ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖χ p‖=1 from χ.unit_norm_eq_one hu.unit];norm_num)
  let ψ : DirichletCharacter ℂ 1 := 1
  have hψ : ψ p = 1 := by rw [show (p:ZMod 1) = 1 from Subsingleton.elim _ _,map_one]
  have hm := sym_formula hf hp hn m ψ
  rw [Satake.sym_eq ht,twist,ite_eq_left (And.intro hp hn),power hf hp,hψ,mul_one,mul_one,
    inv_pow] at hm
  have hv : ζ (χ p)^m = ζ (χ p)^(m % 2)*(χ p)^(m/2) := by
    rw [← (Nat.mod_add_div m 2)]
    conv_lhs => rw [pow_add,pow_mul,(ht _ hp hn).1]
    rw [Nat.mod_add_div]
  rw [values,hv,← (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hz)).mp hm]
  ring

end GLPrime.Riesz
end
end
end DeltaShadowAngles
