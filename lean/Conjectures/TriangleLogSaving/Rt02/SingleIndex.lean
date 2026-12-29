import Conjectures.TriangleLogSaving.Rq10.Geometry
import Conjectures.TriangleLogSaving.Rt02.SingleData0
import Conjectures.TriangleLogSaving.Rt02.SingleData1
import Conjectures.TriangleLogSaving.Rt02.SingleData2
import Conjectures.TriangleLogSaving.Rt02.SingleData3
import Conjectures.TriangleLogSaving.Rt02.SingleData4

namespace RTTwoSingle
open RQTenRefine
open RQTenData (xindex yindex)

/- The low 971 bits describe individual assignments. Each bit starting
   at 1024 represents a local tuple for one of the 50 selected rows. -/
def atoms : DB := (.fork (.fork (.fork tableAtomsLLL tableAtomsLLR) tableAtomsLR) (.fork tableAtomsRL tableAtomsRR))
def xgroup : DB := tableXgroup
def ygroup : DB := tableYgroup
def rows : DB := tableRows
def number : DB := (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 0x93)) (.fork (.tip 0x7a) (.tip 0xad))) (.fork (.fork (.tip 0x6f) (.tip (0xa <<< 4))) (.tip 0x85))) (.fork (.fork (.fork (.tip 0xb) (.tip 0x99)) (.tip 0x7f)) (.fork (.fork (.tip 0x73) (.tip 0xa6)) (.tip 0x8d)))) (.fork (.fork (.fork (.fork (.tip 0x7) (.tip 0x96)) (.tip 0x7c)) (.fork (.fork (.tip 0x71) (.tip 0xa3)) (.tip 0x88))) (.fork (.fork (.fork (.tip 0x6c) (.tip 0x9b)) (.tip 0x82)) (.fork (.fork (.tip 0x77) (.tip 0xa9)) (.tip 0x91))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xae))) (.fork (.fork (.tip (0x7 <<< 4)) (.tip 0xa2)) (.tip 0x86))) (.fork (.fork (.fork (.tip 0x1b) (.tip 0x9a)) (.tip 0x81)) (.fork (.fork (.tip 0x76) (.tip 0xa7)) (.tip 0x8f)))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x98)) (.tip 0x7d)) (.fork (.fork (.tip 0x72) (.tip 0xa5)) (.tip 0x89))) (.fork (.fork (.fork (.tip 0x6e) (.tip 0x9c)) (.tip 0x83)) (.fork (.fork (.tip 0x79) (.tip 0xac)) (.tip 0x92))))))
def nested : DB := (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 0x93)) (.fork (.tip 0x7a) (.tip 0xad))) (.fork (.fork (.tip 0x6f) (.tip (0xa <<< 4))) (.tip 0x85))) (.fork (.fork (.fork (.tip 0xb) (.tip 0x99)) (.tip 0x7f)) (.fork (.fork (.tip 0x73) (.tip 0xa6)) (.tip 0x8d)))) (.fork (.fork (.fork (.fork (.tip 0x7b) (.tip 0x96)) (.tip 0x7c)) (.fork (.fork (.tip 0x71) (.tip 0xa3)) (.tip 0x88))) (.fork (.fork (.fork (.tip 0x6c) (.tip 0x9b)) (.tip 0x82)) (.fork (.fork (.tip 0x77) (.tip 0xa9)) (.tip 0x91))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xae))) (.fork (.fork (.tip (0x7 <<< 4)) (.tip 0xa2)) (.tip 0x86))) (.fork (.fork (.fork (.tip 0x1b) (.tip 0x9a)) (.tip 0x81)) (.fork (.fork (.tip 0x76) (.tip 0xa7)) (.tip 0x8f)))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x98)) (.tip 0x7d)) (.fork (.fork (.tip 0x72) (.tip 0xa5)) (.tip 0x89))) (.fork (.fork (.fork (.tip 0x6e) (.tip 0x9c)) (.tip 0x83)) (.fork (.fork (.tip 0x79) (.tip 0xac)) (.tip 0x92))))))
def third : DB := (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 0x93)) (.fork (.tip 0x7a) (.tip 0xad))) (.fork (.fork (.tip 0x6f) (.tip (0xa <<< 4))) (.tip 0x85))) (.fork (.fork (.fork (.tip 0xb) (.tip 0x99)) (.tip 0x7f)) (.fork (.fork (.tip 0x73) (.tip 0xa6)) (.tip 0x8d)))) (.fork (.fork (.fork (.fork (.tip 0x7c) (.tip 0x96)) (.tip 0x7c)) (.fork (.fork (.tip 0x71) (.tip 0xa3)) (.tip 0x88))) (.fork (.fork (.fork (.tip 0x6c) (.tip 0x9b)) (.tip 0x82)) (.fork (.fork (.tip 0x77) (.tip 0xa9)) (.tip 0x91))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0x94)) (.fork (.tip 0x7b) (.tip 0xae))) (.fork (.fork (.tip (0x7 <<< 4)) (.tip 0xa2)) (.tip 0x86))) (.fork (.fork (.fork (.tip 0x1b) (.tip 0x9a)) (.tip 0x81)) (.fork (.fork (.tip 0x76) (.tip 0xa7)) (.tip 0x8f)))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x98)) (.tip 0x7d)) (.fork (.fork (.tip 0x72) (.tip 0xa5)) (.tip 0x89))) (.fork (.fork (.fork (.tip 0x6e) (.tip 0x9c)) (.tip 0x83)) (.fork (.fork (.tip 0x79) (.tip 0xac)) (.tip 0x92))))))
def scope (i : ℕ) : List ℕ :=
  ([[4, 49, 52, 71, 75, 81],
    [52, 71, 75, 81, 89],
    [3, 53, 55, 23, 50, 70, 51, 65, 79, 82, 85],
    [16, 28, 60, 61, 67, 77],
    [13, 60, 61, 62, 72, 77, 86],
    [30, 50, 51, 56, 58, 68, 72, 85],
    [4, 49, 81],
    [34, 37, 56, 58],
    [38, 41, 87],
    [1, 32, 39, 63],
    [15, 63, 72, 77, 82],
    [18, 45, 72, 77, 84],
    [47, 51, 57, 60],
    [11, 20, 73, 76],
    [2, 35, 76, 88],
    [36, 40, 74, 80, 90],
    [12, 24, 80, 90],
    [23, 50, 55, 70],
    [3, 53, 55],
    [30, 61, 67, 79, 86, 89],
    [25, 67, 68, 78, 83],
    [19, 27, 54, 69, 81],
    [7, 14, 64, 65, 66, 69],
    [16, 28, 77],
    [5, 54, 56, 75, 80, 87],
    [8, 51, 67, 71],
    [26, 50, 56, 64, 66, 87, 88],
    [32, 47, 68, 84, 85],
    [4, 46, 59, 76],
    [48, 52, 58, 72, 79],
    [15, 17, 55, 61],
    [6, 14, 57, 78],
    [10, 11, 75, 78],
    [39, 53, 74, 89],
    [24, 35, 63, 70, 73],
    [1, 40, 65, 70, 82],
    [0, 45, 84],
    [35, 37, 39, 88],
    [29, 56, 60, 63],
    [10, 25, 64],
    [36, 53, 54, 57, 68],
    [2, 18, 23, 79],
    [22, 34, 60, 78, 83],
    [9, 66, 69, 82],
    [32, 41, 65, 66],
    [8, 42, 74, 82, 90],
    [51, 72, 75, 76, 89],
    [43, 52, 59, 70, 71, 81],
    [44, 47, 59, 73, 80, 81],
    [30, 50, 58]] : List (List ℕ)).getD i []

def frame : Bank :=
  let lit := fun a => atoms.get (a % 971)
  let xm := fun a => xgroup.get (xindex.get (a % 971))
  let ym := fun a => ygroup.get (yindex.get (a % 971))
  let r := fun i => if i < 50 then rows.get i else 0
  ⟨lit,xm,ym,r,fun g => if g < 1024 then base &&& xm g
    else if g < 2048 then base &&& ym (g-1024)
    else if r (g-2048) = 0 then base &&& xm 0 else r (g-2048)⟩

end RTTwoSingle
