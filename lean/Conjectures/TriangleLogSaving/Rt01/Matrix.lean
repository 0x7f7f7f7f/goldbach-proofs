import Conjectures.TriangleLogSaving.Rq10.Data
import Conjectures.TriangleLogSaving.Rt01.AtomsPage0
import Conjectures.TriangleLogSaving.Rt01.AtomsPage1
import Conjectures.TriangleLogSaving.Rt01.AtomsPage2
import Conjectures.TriangleLogSaving.Rt01.AtomsPage3
import Conjectures.TriangleLogSaving.Rt01.AtomsPage4
import Conjectures.TriangleLogSaving.Rt01.AtomsPage5
import Conjectures.TriangleLogSaving.Rt01.AtomsPage6
import Conjectures.TriangleLogSaving.Rt01.AtomsPage7
import Conjectures.TriangleLogSaving.Rt01.AtomsPage8
import Conjectures.TriangleLogSaving.Rt01.AtomsPage9
import Conjectures.TriangleLogSaving.Rt01.AtomsPage10
import Conjectures.TriangleLogSaving.Rt01.AtomsPage11
import Conjectures.TriangleLogSaving.Rt01.AtomsPage12
import Conjectures.TriangleLogSaving.Rt01.AtomsPage13
import Conjectures.TriangleLogSaving.Rt01.AtomsPage14
import Conjectures.TriangleLogSaving.Rt01.AtomsPage15
import Conjectures.TriangleLogSaving.Rt01.AtomsPage16
import Conjectures.TriangleLogSaving.Rt01.AtomsPage17
import Conjectures.TriangleLogSaving.Rt01.AtomsPage18
import Conjectures.TriangleLogSaving.Rt01.AtomsPage19
import Conjectures.TriangleLogSaving.Rt01.AtomsPage20
import Conjectures.TriangleLogSaving.Rt01.AtomsPage21
import Conjectures.TriangleLogSaving.Rt01.AtomsPage22
import Conjectures.TriangleLogSaving.Rt01.AtomsPage23
import Conjectures.TriangleLogSaving.Rt01.AtomsPage24
import Conjectures.TriangleLogSaving.Rt01.AtomsPage25
import Conjectures.TriangleLogSaving.Rt01.AtomsPage26
import Conjectures.TriangleLogSaving.Rt01.AtomsPage27
import Conjectures.TriangleLogSaving.Rt01.AtomsPage28
import Conjectures.TriangleLogSaving.Rt01.AtomsPage29
import Conjectures.TriangleLogSaving.Rt01.AtomsPage30
import Conjectures.TriangleLogSaving.Rt01.AtomsPage31
import Conjectures.TriangleLogSaving.Rt01.XgroupPage0
import Conjectures.TriangleLogSaving.Rt01.XgroupPage1
import Conjectures.TriangleLogSaving.Rt01.XgroupPage2
import Conjectures.TriangleLogSaving.Rt01.XgroupPage3
import Conjectures.TriangleLogSaving.Rt01.YgroupPage0
import Conjectures.TriangleLogSaving.Rt01.YgroupPage1
import Conjectures.TriangleLogSaving.Rt01.YgroupPage2
import Conjectures.TriangleLogSaving.Rt01.YgroupPage3
import Conjectures.TriangleLogSaving.Rt01.RowsPage0
import Conjectures.TriangleLogSaving.Rt01.RowsPage1

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT01 from congge114's Rq10 in goldbach-proofs,
   revision c6624f7bc668728ce800d2a1e6837c8083b12056.
   Modified for the exchange of paths centered at 49 and 116 and a
   single obstruction involving five rows. The case split and the
   incidence of local solutions used here were computed anew. -/

namespace RTTrace
open RQTenRefine
open RQTenData (xindex yindex rowNo)

-- The first 1024 positions are reserved for individual assignments.
-- Each further position represents one surviving tuple for a row test.
def atoms : DB :=
  (.fork (.fork (.fork (.fork (.fork atomsPage0 atomsPage16) (.fork atomsPage8 atomsPage24)) (.fork (.fork atomsPage4 atomsPage20) (.fork atomsPage12 atomsPage28))) (.fork (.fork (.fork atomsPage2 atomsPage18) (.fork atomsPage10 atomsPage26)) (.fork (.fork atomsPage6 atomsPage22) (.fork atomsPage14 atomsPage30)))) (.fork (.fork (.fork (.fork atomsPage1 atomsPage17) (.fork atomsPage9 atomsPage25)) (.fork (.fork atomsPage5 atomsPage21) (.fork atomsPage13 atomsPage29))) (.fork (.fork (.fork atomsPage3 atomsPage19) (.fork atomsPage11 atomsPage27)) (.fork (.fork atomsPage7 atomsPage23) (.fork atomsPage15 atomsPage31)))))

def xgroup : DB :=
  (.fork (.fork xgroupPage0 xgroupPage2) (.fork xgroupPage1 xgroupPage3))

def ygroup : DB :=
  (.fork (.fork ygroupPage0 ygroupPage2) (.fork ygroupPage1 ygroupPage3))

def rows : DB :=
  (.fork rowsPage0 rowsPage1)

def frame (table : ℕ) : Bank :=
  let lit := fun a => atoms.get (a % 971)
  let xm := fun a => xgroup.get (xindex.get (a % 971))
  let ym := fun a => ygroup.get (yindex.get (a % 971))
  let r := fun i => if i < 51 then rows.get (rowNo table i) else 0
  ⟨lit,xm,ym,r,fun g => if g < 1024 then base &&& xm g
    else if g < 2048 then base &&& ym (g-1024)
    else if r (g-2048) = 0 then base &&& xm 0 else r (g-2048)⟩

def layout : ℕ := 0x408106cea0416ec4a015e9002c1e6439b54ac322387c69e5ccc51360b461806853284e744a910592a00a2c110

def problem : Bank := frame layout

end RTTrace
