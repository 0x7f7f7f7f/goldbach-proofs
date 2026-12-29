import Conjectures.TriangleLogSaving.Rt02.SingleIndex
import Conjectures.TriangleLogSaving.Rq10.PageCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT02 from Goldbach-Proofs Rq10/PageCore.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   This proof checks the requirements after omitting a base row. -/

open Finset RQTenLite RQTenRefine
open RQTenData (part fixed baseline dose Ticket lost rotate issue)

noncomputable section
namespace RTTwoSingle

/- The original joint constraint on 11 and 132 would use the omitted
   row. Here 11 is tested on its own. For row 7 we keep the two nested
   rows 123 and 124, which are both required even after deleting 132. -/
def deck (r i : ℕ) := fixed i ++ (scope r).flatMap (part i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem arranged : ∀ r ∈ range 50,
    (scope r).Nodup ∧ (∀ x ∈ scope r, x < 91) ∧
    ∀ i ∈ [number.get r,nested.get r,third.get r],
      (deck r i).Nodup ∧ (deck r i).toFinset = (RQTenLite.cells i).toFinset := by decide +kernel

def trial (i j k : ℕ) :
    List ℕ → List (List Ticket) → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], [], t, u, v, mask, _ =>
      mask != 0 || !dose t || (i != j && !dose u) || (i != k && !dose v)
  | x::xs, lots :: rem, t, u, v, mask, seen =>
      (i == 7 && ((xs.length == 7 && lost k (x::xs) v) ||
                    (xs.length == 4 && lost j (x::xs) u))) ||
      lots.all fun a =>
        let c := 1 <<< a.col
        seen &&& c != 0 || trial i j k xs rem (t ^^^ a.prim) (u ^^^ a.aux) (v ^^^ a.last)
          (mask &&& atoms.get a.atom) (seen ||| c)
  | _, _, _, _, _, _, _ => false

def exam (s : Bool) (r : ℕ) : Bool :=
  let i := number.get r
  let j := nested.get r
  let k := third.get r
  let h := rotate s ∘ baseline.get
  trial i j k (scope r) (issue s i j k (scope r)) (RQTenLite.valTag h (fixed i))
    (RQTenLite.valTag h (fixed j)) (RQTenLite.valTag h (fixed k)) (rows.get r) 0

end RTTwoSingle
end
