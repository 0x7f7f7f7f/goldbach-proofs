import Mathlib
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup001

-- SPDX-License-Identifier: Apache-2.0

section
-- Positions
/-!
The four vertices of a square have two edge directions, 1 and ζ.
Diagonals are excluded. The two directions are linearly independent
over the real subfield.
-/

open NumberField
namespace Sixteen
noncomputable section

def positions {R : Type*} [CommRing R] (r : R) : Fin 4 → R := ![0, 1, r, 1 + r]

def first : Fin 4 → Fin 4 := ![1,0,3,2]
def second : Fin 4 → Fin 4 := ![2,3,0,1]

theorem first_inv : Function.Involutive first := by
  intro i
  fin_cases i <;> rfl

theorem second_inv : Function.Involutive second := by
  intro i
  fin_cases i <;> rfl

lemma first_delta {R : Type*} [CommRing R] (r : R) (i : Fin 4) :
    positions r (first i) - positions r i = 1 ∨
    positions r (first i) - positions r i = -1 := by
  fin_cases i <;> simp [positions,first]

lemma second_delta {R : Type*} [CommRing R] (r : R) (i : Fin 4) :
    positions r (second i) - positions r i = r ∨
    positions r (second i) - positions r i = -r := by
  fin_cases i <;> simp [positions,second]

lemma positions_units (r : O) (hr : IsUnit r) (i j : Fin 4)
    (hj : j = first i ∨ j = second i) :
    IsUnit (positions r j - positions r i) := by
  rcases hj with rfl | rfl
  · rcases first_delta r i with e | e <;> rw [e]
    · exact isUnit_one
    · exact isUnit_one.neg
  · rcases second_delta r i with e | e <;> rw [e]
    · exact hr
    · exact hr.neg

end
end Sixteen

end
