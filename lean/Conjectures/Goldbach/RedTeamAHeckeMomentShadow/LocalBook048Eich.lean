import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook047Eich
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book048Eich.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- Eich.Form
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {d ℓ : ℕ}
variable {H L : Subgroup GQ} {P₀ : ℕ} {a : ℕ → ℂ}
open OGP (Form wt)
lemma raise_all (hf : Form N k χ a) (l : k = w+2) :
    ∃ (ψ : DirichletCharacter ℂ (5*N))
      (f : NebentypusCuspForm (5*N) ((w:ℤ)+2) ψ), f.toCuspForm ≠ 0 ∧
        ∀ p : ℕ, 5*N < p → p.Prime → IsHeckeEigenformAtχ f p (a p) ∧ ψ p = χ p := by
  have := hf.level
  have : NeZero (5*N) := ⟨by omega⟩
  have m : N ∣ 5*N := dvd_mul_left _ _
  have u : (w:ℤ)+2 = (k:ℤ) := by omega
  rw [u]
  refine ⟨DirichletCharacter.changeLevel m χ,restrictNebentypusCuspForm m hf.neb,?_,?_⟩
  · apply OGP.Form.nonzero
    rw [coeffχ_restrictNebentypusCuspForm,hf.coeff,hf.one]
  intro p hs hp
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hs)
  refine ⟨isHeckeEigenformAtχ_restrict m hf.neb p (a p) hc (hf.eigen hp),?_⟩
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ m
    (Nat.isCoprime_iff_coprime.mpr hc)
  exact_mod_cast he
end GLPrime.Eich
end
end

end DeltaShadowAngles
