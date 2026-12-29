import Conjectures.TriangleLogSaving.Rq10.Data

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT05 from Goldbach-Proofs Rq10/Data.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   Each extension preserves the path labels and reassigns the free vertices. -/

namespace RTFiveNo
open RQTenRefine RQTenData

/- Slots 0 through 42 are mandatory. Four singleton slots are redundant:
   the composite checks for 11, 10, 0, and 27 already require these rows.
   The final 17 slots correspond to the 17 exceptional columns. -/
def rowKey (r : ℕ) : ℕ := rowNo 0x8d1e2bb86f9d4468fe04882e5bb570cd9305eb96ac56a94a84e992a4448501f3c74e1b3260b15264078d182c509101c3050608080 r
def active (m r : ℕ) : Bool :=
  decide (r < 60) && (decide (r < 43) || m.testBit (r - 43))

def grid (m : ℕ) : Bank :=
  let lit := fun a => atoms.get (a % 971)
  let xm := fun a => xgroup.get (xindex.get (a % 971))
  let ym := fun a => ygroup.get (yindex.get (a % 971))
  let row := fun r => if active m r then rows.get (rowKey r) else 0
  ⟨lit,xm,ym,row,fun g => if g < 1024 then base &&& xm g
    else if g < 2048 then base &&& ym (g-1024)
    else if row (g-2048) = 0 then base &&& xm 0 else row (g-2048)⟩

end RTFiveNo
