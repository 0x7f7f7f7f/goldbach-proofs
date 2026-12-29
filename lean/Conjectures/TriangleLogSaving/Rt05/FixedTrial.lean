import Conjectures.TriangleLogSaving.Rt05.FixedIndex
import Conjectures.TriangleLogSaving.Rq10.PageCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach-Proofs Rq10/PageCore.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   Here the 120 fixed vertices contribute a constant to each row. -/

open Finset RQTenLite RQTenRefine
open RQTenData (part dose Ticket issue)

noncomputable section
namespace RTFiveFixed

def uList : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 98, 101, 105, 108, 110, 113, 115, 116, 120, 124, 126, 127, 129, 130, 134, 138, 139, 140, 147, 149, 151, 154, 163, 166, 169]

def fixed (i : ℕ) := uList.filter fun y => (incident y).testBit i
def deck (r i : ℕ) := fixed i ++ (scope r).flatMap (part i)
def pinned (x : ℕ) := (v >>> (8*x)) % 256

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem arranged : ∀ r ∈ range 64,
    (scope r).Nodup ∧ (∀ x ∈ scope r, x < 51) ∧
    (∀ y ∈ (scope r).flatMap (part (number.get r)), y ∉ uList) ∧
    number.get r < 175 ∧
    (deck r (number.get r)).Nodup ∧
    (deck r (number.get r)).toFinset = (RQTenLite.cells (number.get r)).toFinset := by
  decide +kernel

/-- Iterate over free choices alone. A repeated destination invalidates
    the branch. Every remaining short row must occur in our tuple table. -/
def trial : List (List Ticket) → ℕ → ℕ → ℕ → Bool
  | [], t, mask, _ => mask != 0 || !dose t
  | lots :: rem, t, mask, seen =>
      lots.all fun a =>
        let c := 1 <<< a.col
        seen &&& c != 0 || trial rem (t ^^^ a.prim) (mask &&& atoms.get a.atom) (seen ||| c)

def exam (r : ℕ) : Bool :=
  let i := number.get r
  trial (issue false i i i (scope r)) (RQTenLite.valTag pinned (fixed i)) (rows.get r) 0

end RTFiveFixed
end
