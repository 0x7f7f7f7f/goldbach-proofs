import Conjectures.TriangleLogSaving.Rt07.Modes
import Conjectures.TriangleLogSaving.Rt07.Matrix
import Conjectures.TriangleLogSaving.Rq10.PageCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT01 from congge114's Rq10 in goldbach-proofs,
   revision c6624f7bc668728ce800d2a1e6837c8083b12056.
   RT07 uses one incidence relation for all single exchanges and
   checks each local table for the relevant changes of ranks. -/

noncomputable section
/- Adapted from Rt01.LocalTest. Each variant uses the same incidence
   table, shifted to the beginning of the current row. -/
namespace Crossing
open RQTenLite RQTenRefine
open RQTenData (xlist yindex readChoice part fixed scope number nested third baseline dose lost Ticket)
def showCard (z i j k x a : ℕ) : Ticket :=
  ⟨a,yindex.get a,RQTenLite.valTag (move z ∘ readChoice a) (part i x),
    RQTenLite.valTag (move z ∘ readChoice a) (part j x),
    RQTenLite.valTag (move z ∘ readChoice a) (part k x)⟩

def issue (z i j k : ℕ) (xs : List ℕ) : List (List Ticket) :=
  xs.map fun x => (xlist x).map (showCard z i j k x)

def trial (off i j k : ℕ) :
    List ℕ → List (List Ticket) → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], [], t, u, v, mask, _ =>
      mask != 0 || !dose t || (i != j && !dose u) || (i != k && !dose v)
  | x::xs, lots :: rem, t, u, v, mask, seen =>
      (i == 7 && ((xs.length == 7 && lost k (x::xs) v) ||
                    (xs.length == 4 && lost j (x::xs) u))) ||
      lots.all fun a =>
        let c := 1 <<< a.col
        seen &&& c != 0 || trial off i j k xs rem (t ^^^ a.prim) (u ^^^ a.aux) (v ^^^ a.last)
          (mask &&& (atoms.get a.atom >>> off)) (seen ||| c)
  | _, _, _, _, _, _, _ => false

def exam (e : ℕ) : Bool :=
  let r := nums.get e
  let z := modes.get e
  let i := number.get r
  let j := nested.get r
  let k := third.get r
  let h := move z ∘ baseline.get
  sub (region e) (area.get r) &&
    trial (starts.get e) i j k (scope r) (issue z i j k (scope r)) (RQTenLite.valTag h (fixed i))
      (RQTenLite.valTag h (fixed j)) (RQTenLite.valTag h (fixed k)) (raw.get e) 0

end Crossing
end
