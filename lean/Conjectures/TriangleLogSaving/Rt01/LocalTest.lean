import Conjectures.TriangleLogSaving.Rt01.Exchange
import Conjectures.TriangleLogSaving.Rt01.Matrix
import Conjectures.TriangleLogSaving.Rq10.PageCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT01 from congge114's Rq10 in goldbach-proofs,
   revision c6624f7bc668728ce800d2a1e6837c8083b12056.
   Modified for the exchange of paths centered at 49 and 116 and a
   single obstruction involving five rows. The case split and the
   incidence of local solutions used here were computed anew. -/

noncomputable section
namespace RTTrace
open RQTenLite RQTenRefine
open RQTenData (xlist yindex readChoice part fixed scope number nested third baseline dose lost Ticket)
def showCard (i j k x a : ℕ) : Ticket :=
  ⟨a,yindex.get a,RQTenLite.valTag (shiftRank ∘ readChoice a) (part i x),
    RQTenLite.valTag (shiftRank ∘ readChoice a) (part j x),
    RQTenLite.valTag (shiftRank ∘ readChoice a) (part k x)⟩

def issue (i j k : ℕ) (xs : List ℕ) : List (List Ticket) :=
  xs.map fun x => (xlist x).map (showCard i j k x)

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

def exam (r : ℕ) : Bool :=
  let i := number.get r
  let j := nested.get r
  let k := third.get r
  let h := shiftRank ∘ baseline.get
  trial i j k (scope r) (issue i j k (scope r)) (RQTenLite.valTag h (fixed i))
    (RQTenLite.valTag h (fixed j)) (RQTenLite.valTag h (fixed k)) (rows.get r) 0

end RTTrace
end
