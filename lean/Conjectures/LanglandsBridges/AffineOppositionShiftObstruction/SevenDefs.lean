import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

/-!
The seven weights are zero, the three short positive roots in increasing height
and their negatives. The zero weight line is fixed in characteristic two. The
fourteen entries of a functional are Cartan, negative roots, positive roots.
-/
noncomputable section
namespace Shift.Seven
variable {F : Type} [Field F]

def op (y : Fin 14 → F) (v : Fin 7 → F) : Fin 7 → F :=
  ![y 2 * v 4 + y 4 * v 5 + y 5 * v 6 + y 8 * v 1 + y 10 * v 2 + y 11 * v 3,
    y 0 * v 1 + y 5 * v 5 + y 6 * v 6 + y 9 * v 2 + y 10 * v 3,
    y 0 * v 2 + y 1 * v 2 + y 3 * v 1 + y 5 * v 4 + y 7 * v 6 + y 8 * v 3,
    y 1 * v 3 + y 2 * v 2 + y 4 * v 1 + y 6 * v 4 + y 7 * v 5,
    y 0 * v 4 + y 3 * v 5 + y 4 * v 6 + y 11 * v 2 + y 12 * v 3,
    y 0 * v 5 + y 1 * v 5 + y 2 * v 6 + y 9 * v 4 + y 11 * v 1 + y 13 * v 3,
    y 1 * v 6 + y 8 * v 5 + y 10 * v 4 + y 12 * v 1 + y 13 * v 2]

def tr (i : Fin 6) (t : F) (v : Fin 7 → F) : Fin 7 → F :=
  ![![v 0 + t * v 4, v 1 + t ^ 2 * v 4, v 2, v 3 + t * v 2, v 4, v 5 + t * v 6, v 6],
    ![v 0, v 1, v 2 + t * v 1, v 3, v 4 + t * v 5, v 5, v 6],
    ![v 0 + t * v 5, v 1, v 2 + t ^ 2 * v 5, v 3 + t * v 1, v 4 + t * v 6, v 5, v 6],
    ![v 0 + t * v 6, v 1 + t * v 5, v 2 + t * v 4, v 3 + t ^ 2 * v 6, v 4, v 5, v 6],
    ![v 0, v 1 + t * v 6, v 2, v 3 + t * v 4, v 4, v 5, v 6],
    ![v 0, v 1, v 2 + t * v 6, v 3 + t * v 5, v 4, v 5, v 6]] i

def co (i : Fin 6) (t : F) (y : Fin 14 → F) : Fin 14 → F :=
  ![![y 0, y 1 + y 8 * t, y 2 + y 0 * t + y 8 * t ^ 2, y 3, y 4 + y 3 * t, y 5 + y 3 * t ^ 2, y 6 + y 5 * t + y 4 * t ^ 2 + y 3 * t ^ 3, y 7, y 8, y 9 + y 10 * t + y 11 * t ^ 2 + y 12 * t ^ 3, y 10 + y 12 * t ^ 2, y 11 + y 12 * t, y 12, y 13],
    ![y 0 + y 9 * t, y 1, y 2, y 3 + y 1 * t + y 9 * t ^ 2, y 4 + y 2 * t, y 5, y 6, y 7 + y 6 * t, y 8 + y 10 * t, y 9, y 10, y 11, y 12 + y 13 * t, y 13],
    ![y 0 + y 10 * t, y 1 + y 10 * t, y 2 + y 9 * t, y 3 + y 8 * t + y 11 * t ^ 2 + y 13 * t ^ 3, y 4 + y 0 * t + y 1 * t + y 10 * t ^ 2, y 5 + y 9 * t ^ 2, y 6, y 7 + y 5 * t + y 2 * t ^ 2 + y 9 * t ^ 3, y 8 + y 13 * t ^ 2, y 9, y 10, y 11 + y 13 * t, y 12, y 13],
    ![y 0 + y 11 * t, y 1, y 2 + y 13 * t ^ 2, y 3, y 4 + y 12 * t ^ 2, y 5 + y 1 * t + y 11 * t ^ 2, y 6 + y 2 * t + y 10 * t ^ 2 + y 13 * t ^ 3, y 7 + y 4 * t + y 8 * t ^ 2 + y 12 * t ^ 3, y 8 + y 12 * t, y 9, y 10 + y 13 * t, y 11, y 12, y 13],
    ![y 0 + y 12 * t, y 1 + y 12 * t, y 2 + y 11 * t, y 3, y 4, y 5 + y 8 * t, y 6 + y 0 * t + y 1 * t + y 12 * t ^ 2, y 7 + y 3 * t, y 8, y 9 + y 13 * t, y 10, y 11, y 12, y 13],
    ![y 0, y 1 + y 13 * t, y 2, y 3 + y 12 * t, y 4 + y 11 * t, y 5 + y 10 * t, y 6 + y 9 * t, y 7 + y 0 * t + y 13 * t ^ 2, y 8, y 9, y 10, y 11, y 12, y 13]] i

def Q (v : Fin 7 → F) := v 0 ^ 2 + v 1 * v 4 + v 2 * v 5 + v 3 * v 6

def rev (v : Fin 7 → F) := ![v 0, v 4, v 5, v 6, v 1, v 2, v 3]

def opp (y : Fin 14 → F) :=
  ![y 0, y 1, y 8, y 9, y 10, y 11, y 12, y 13, y 2, y 3, y 4, y 5, y 6, y 7]

omit [Field F] in
theorem rev_rev (v : Fin 7 → F) : rev (rev v) = v := by
  funext i
  fin_cases i <;> rfl

theorem Q_rev (v : Fin 7 → F) : Q (rev v) = Q v := by
  simp [Q,rev,mul_comm]

theorem op_rev (y : Fin 14 → F) (v : Fin 7 → F) :
    op (opp y) (rev v) = rev (op y v) := by
  funext i
  fin_cases i <;> simp [op,opp,rev] <;> ring

abbrev Map7 (F : Type) [Field F] := Module.End F (Fin 7 → F)

def base (i : Fin 7) : Fin 7 → F := fun j => if j = i then 1 else 0

def Moves (y z : Fin 14 → F) : Prop :=
  ∃ m : Map7 F, (∀ v, Q (m v) = Q v) ∧ m (base 0) = base 0 ∧
    ∀ v, m (op z v) = op y (m v)

def Link (y z : Fin 14 → F) := Moves y z ∧ Moves z y

end Shift.Seven
