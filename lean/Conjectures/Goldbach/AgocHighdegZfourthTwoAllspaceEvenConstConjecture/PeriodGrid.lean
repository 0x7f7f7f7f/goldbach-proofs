import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.GridFour
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Levels

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from FieldSupply in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Coordinate models of the residue rings and reductions from a larger period.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Residue

open Edge Supply Qrt2.Field

abbrev Ring (m : ℕ) := O ⧸ modulus m

def res (m : ℕ) : Triple →+ Ring m :=
  (Ideal.Quotient.mk (modulus m)).toAddMonoidHom.comp ofTriple

lemma res_mul (m : ℕ) (x y : Triple) : res m (prod x y) = res m x * res m y := by
  change Ideal.Quotient.mk (modulus m) (ofTriple (prod x y)) = _
  rw [ofTriple_mul, map_mul]
  rfl

lemma res_onto (m : ℕ) : Function.Surjective (res m) :=
  Ideal.Quotient.mk_surjective.comp ofTriple_onto

lemma res_eq (m : ℕ) (x y : Triple) : res m x = res m y ↔ congruent m x y := mod_eq m x y


export GridResidue (reduce_eq lift lift_eq reduce_onto grid_card multiplyBy unitAction
  unitAction_reduce unitAction_injective)
variable {N m : ℕ} [NeZero N]

omit [NeZero N] in
lemma descends (h : period m ∣ N) {x y : Triple} (he : reduce N x = reduce N y) :
    res m x = res m y := by
  have hh := GridResidue.descends (dvd_refl N) he
  have hg := congrArg (Ideal.Quotient.factor (scalar_le h)) hh
  change Ideal.Quotient.factor _ (Ideal.Quotient.mk (scalar N) (ofTriple x)) =
    Ideal.Quotient.factor _ (Ideal.Quotient.mk (scalar N) (ofTriple y)) at hg
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk] at hg
  exact hg

def project (h : period m ∣ N) : Grid N →+ Ring m where
  toFun v := res m (lift v)
  map_zero' := by
    rw [← map_zero (res m)]
    apply descends h
    rw [lift_eq, map_zero]
  map_add' v w := by
    rw [← map_add]
    apply descends h
    rw [lift_eq, map_add, lift_eq, lift_eq]

theorem project_reduce (h : period m ∣ N) (x : Triple) : project h (reduce N x) = res m x :=
  descends h (lift_eq _)

lemma project_comp (h : period m ∣ N) : (project h).comp (reduce N) = res m :=
  AddMonoidHom.ext (project_reduce h)

lemma project_onto (h : period m ∣ N) : Function.Surjective (project h) := by
  intro x
  obtain ⟨v, rfl⟩ := res_onto m x
  exact ⟨reduce N v, project_reduce h v⟩


lemma ring_card (m : ℕ) : Nat.card (Ring m) = period m :=
  (Ideal.absNorm_eq_natCard (modulus m)).symm

lemma finite (m : ℕ) [NeZero m] : Finite (Ring m) :=
  (modulus m).finiteQuotientOfFreeOfNeBot (modulus_ne (NeZero.pos m))

theorem unitRes (m : ℕ) {g : Triple} (hg : (normForm g).natAbs = 1) : IsUnit (res m g) := by
  apply isUnit_residue
  rw [nval,hg]
  exact Nat.coprime_one_left _

end Qrt2.Residue
end
end
