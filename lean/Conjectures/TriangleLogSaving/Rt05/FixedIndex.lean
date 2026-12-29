import Conjectures.TriangleLogSaving.Rq10.Geometry
import Conjectures.TriangleLogSaving.Rt05.FixedData0
import Conjectures.TriangleLogSaving.Rt05.FixedData1
import Conjectures.TriangleLogSaving.Rt05.FixedData2

namespace RTFiveFixed
open RQTenRefine
open RQTenData (xindex yindex rowNo)

/- The low 971 bits describe individual assignments. Each bit starting
   at 1024 represents a local tuple for one of the 64 test rows. -/
def atoms : DB := (.fork tableAtomsL tableAtomsR)
def xgroup : DB := tableXgroup
def ygroup : DB := tableYgroup
def rows : DB := tableRows
def number : DB := (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0) (.tip 0x94)) (.fork (.tip 0x7c) (.tip 0x6d))) (.fork (.fork (.tip 0x71) (.tip 0xa5)) (.fork (.tip 0x86) (.tip 0x97)))) (.fork (.fork (.fork (.tip 0x1b) (.tip 0x9b)) (.fork (.tip 0x82) (.tip 0x7e))) (.fork (.fork (.tip 0x77) (.tip 0xac)) (.fork (.tip 0x8f) (.tip 0xa2))))) (.fork (.fork (.fork (.fork (.tip 0xa) (.tip 0x98)) (.fork (.tip 0x7f) (.tip 0x74))) (.fork (.fork (.tip 0x73) (.tip 0xa7)) (.fork (.tip 0x89) (.tip 0x9d)))) (.fork (.fork (.fork (.tip 0x6e) (.tip (0xa <<< 4))) (.fork (.tip 0x84) (.tip (0x9 <<< 4)))) (.fork (.fork (.tip 0x7a) (.tip 0xae)) (.fork (.tip 0x92) (.tip 0xaa)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x1) (.tip 0x96)) (.fork (.tip 0x7d) (.tip (0x7 <<< 4)))) (.fork (.fork (.tip 0x72) (.tip 0xa6)) (.fork (.tip 0x88) (.tip 0x9a)))) (.fork (.fork (.fork (.tip 0x6c) (.tip 0x9c)) (.fork (.tip 0x83) (.tip 0x87))) (.fork (.fork (.tip 0x79) (.tip 0xad)) (.fork (.tip 0x91) (.tip 0xa8))))) (.fork (.fork (.fork (.fork (.tip 0xb) (.tip 0x99)) (.fork (.tip 0x81) (.tip 0x75))) (.fork (.fork (.tip 0x76) (.tip 0xa9)) (.fork (.tip 0x8d) (.tip 0xa1)))) (.fork (.fork (.fork (.tip 0x6f) (.tip 0xa3)) (.fork (.tip 0x85) (.tip 0x95))) (.fork (.fork (.tip 0x7b) (.tip 0x7)) (.fork (.tip 0x93) (.tip 0xab)))))))
def scope (i : ℕ) : List ℕ :=
  ([[4, 49],
    [],
    [16, 28],
    [13],
    [30, 50],
    [4, 49],
    [34, 37],
    [38, 41],
    [15],
    [18, 45],
    [47],
    [11, 20],
    [2, 35],
    [36, 40],
    [12, 24],
    [23, 50],
    [3],
    [30],
    [25],
    [19, 27],
    [7, 14],
    [16, 28],
    [13],
    [5],
    [8],
    [26, 50],
    [32, 47],
    [4, 46],
    [48],
    [15, 17],
    [6, 14],
    [10, 11],
    [39],
    [24, 35],
    [1, 40],
    [0, 45],
    [29],
    [10, 25],
    [36],
    [22, 34],
    [9],
    [32, 41],
    [8, 42],
    [],
    [43],
    [44, 47],
    [30, 50],
    [3, 23, 50],
    [9, 33, 46],
    [1, 32, 39],
    [5, 17, 43],
    [13, 16, 26],
    [22, 28, 31],
    [0, 31, 49],
    [25, 27, 38],
    [9, 18, 20],
    [19, 21, 45],
    [35, 37, 39],
    [14, 16, 46],
    [12, 17, 21],
    [2, 18, 23],
    [6, 27, 49],
    [1, 20, 48],
    [3, 31, 38]] : List (List ℕ)).getD i []

def frame (table : ℕ) : Bank :=
  let lit := fun a => atoms.get (a % 971)
  let xm := fun a => xgroup.get (xindex.get (a % 971))
  let ym := fun a => ygroup.get (yindex.get (a % 971))
  let r := fun i => if i < 49 then rows.get (rowNo table i) else 0
  ⟨lit,xm,ym,r,fun g => if g < 1024 then base &&& xm g
    else if g < 2048 then base &&& ym (g-1024)
    else if r (g-2048) = 0 then base &&& xm 0 else r (g-2048)⟩

def v : ℕ := 0x345a42172884139a2150157788468d85119996930f9791308e056b596a90958b6c1e097d039f24618a7c0a7486060898a8797e0712168101412056897fa033666340809b223b0c5e73297b02a42570a15fa2a77a6f694c9c520047641b6254388fa9833f875576a557724d6d7592653c68043e944a2f5d451d518c440e269e535c27a63743182d2b353d4971589d82103631322a233aaa4f4ba3480d1a5b2e4e39676e60140b2c1f19781c

end RTFiveFixed
