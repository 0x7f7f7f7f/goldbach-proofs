import Mathlib
import Conjectures.GaussianBeal.ResidualNineteen.FinalStep
import Conjectures.GaussianBeal.QuinticElevenGap.P0
import Conjectures.GaussianBeal.QuinticElevenGap.P1
import Conjectures.GaussianBeal.QuinticElevenGap.P2
import Conjectures.GaussianBeal.QuinticElevenGap.P3
import Conjectures.GaussianBeal.QuinticElevenGap.P4
import Conjectures.GaussianBeal.QuinticElevenGap.P5
import Conjectures.GaussianBeal.QuinticElevenGap.P6
import Conjectures.GaussianBeal.QuinticElevenGap.P7
import Conjectures.GaussianBeal.QuinticElevenGap.P8
import Conjectures.GaussianBeal.QuinticElevenGap.P9
import Conjectures.GaussianBeal.QuinticElevenGap.P10
import Conjectures.GaussianBeal.QuinticElevenGap.P11
import Conjectures.GaussianBeal.QuinticElevenGap.P12
import Conjectures.GaussianBeal.QuinticElevenGap.P13
import Conjectures.GaussianBeal.QuinticElevenGap.P14
import Conjectures.GaussianBeal.QuinticElevenGap.P15
import Conjectures.GaussianBeal.QuinticElevenGap.P16
import Conjectures.GaussianBeal.QuinticElevenGap.P17
import Conjectures.GaussianBeal.QuinticElevenGap.P18
import Conjectures.GaussianBeal.QuinticElevenGap.P19
import Conjectures.GaussianBeal.QuinticElevenGap.P20
import Conjectures.GaussianBeal.QuinticElevenGap.P21
import Conjectures.GaussianBeal.QuinticElevenGap.P22
import Conjectures.GaussianBeal.QuinticElevenGap.P23
import Conjectures.GaussianBeal.QuinticElevenGap.P24
import Conjectures.GaussianBeal.QuinticElevenGap.P25
import Conjectures.GaussianBeal.QuinticElevenGap.P26
import Conjectures.GaussianBeal.QuinticElevenGap.P27
import Conjectures.GaussianBeal.QuinticElevenGap.P28
import Conjectures.GaussianBeal.QuinticElevenGap.P29
import Conjectures.GaussianBeal.QuinticElevenGap.P30
import Conjectures.GaussianBeal.QuinticElevenGap.P31
import Conjectures.GaussianBeal.QuinticElevenGap.P32
import Conjectures.GaussianBeal.QuinticElevenGap.P33
import Conjectures.GaussianBeal.QuinticElevenGap.P34
import Conjectures.GaussianBeal.QuinticElevenGap.P35
import Conjectures.GaussianBeal.QuinticElevenGap.P36
import Conjectures.GaussianBeal.QuinticElevenGap.P37
import Conjectures.GaussianBeal.QuinticElevenGap.P38
import Conjectures.GaussianBeal.QuinticElevenGap.P39
import Conjectures.GaussianBeal.QuinticElevenGap.P40
import Conjectures.GaussianBeal.QuinticElevenGap.P41
import Conjectures.GaussianBeal.QuinticElevenGap.P42
import Conjectures.GaussianBeal.QuinticElevenGap.P43
import Conjectures.GaussianBeal.QuinticElevenGap.P44
import Conjectures.GaussianBeal.QuinticElevenGap.P45
import Conjectures.GaussianBeal.QuinticElevenGap.P46
import Conjectures.GaussianBeal.QuinticElevenGap.P47
import Conjectures.GaussianBeal.QuinticElevenGap.P48
import Conjectures.GaussianBeal.QuinticElevenGap.P49
import Conjectures.GaussianBeal.QuinticElevenGap.P50
import Conjectures.GaussianBeal.QuinticElevenGap.P51
import Conjectures.GaussianBeal.QuinticElevenGap.P52
import Conjectures.GaussianBeal.QuinticElevenGap.P53
import Conjectures.GaussianBeal.QuinticElevenGap.P54
import Conjectures.GaussianBeal.QuinticElevenGap.P55
import Conjectures.GaussianBeal.QuinticElevenGap.P56
import Conjectures.GaussianBeal.QuinticElevenGap.P57
import Conjectures.GaussianBeal.QuinticElevenGap.P58

/-!
# (3,5,11) with a size gap, small `N(c)`

For each of the 581 sector points `c` with `2 ≤ N(c) ≤ 1403`, the helper modules check by
kernel reduction (`decide +kernel`) a sieve by cube residues modulo split primes `p ≡ 1 (mod 12)`
(both images of `i`) over the box `|Re b|, |Im b| ≤ 13307`.  Every survivor is a multiple of `c`,
which contradicts `IsCoprime b c`.  The gate semantics and the final reduction
(`G33.packCert`, `G33.finish`, `G33.excluded`) come from the merged generic library
`Conjectures.GaussianBeal.ResidualNineteen.Base`/`.Packed`/`.FinalStep`; the gates, survivor lists,
sector cover and assembly are our own.
-/

namespace QEG

def chunk0 : List (Nat × Nat) := [(1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1)]

theorem shutChunk0 : ∀ t ∈ chunk0, G33.Shut 11 t :=
  G33.sector QEG.shut1_1 <|
  G33.sector QEG.shut2_0 <|
  G33.sector QEG.shut2_1 <|
  G33.sector QEG.shut2_2 <|
  G33.sector QEG.shut3_0 <|
  G33.sector QEG.shut3_1 <|
  G33.sector QEG.shut3_2 <|
  G33.sector QEG.shut3_3 <|
  G33.sector QEG.shut4_0 <|
  G33.sector QEG.shut4_1 <|
  (by intro t ht; simp at ht)

def chunk1 : List (Nat × Nat) := [(4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (6, 0)]

theorem shutChunk1 : ∀ t ∈ chunk1, G33.Shut 11 t :=
  G33.sector QEG.shut4_2 <|
  G33.sector QEG.shut4_3 <|
  G33.sector QEG.shut4_4 <|
  G33.sector QEG.shut5_0 <|
  G33.sector QEG.shut5_1 <|
  G33.sector QEG.shut5_2 <|
  G33.sector QEG.shut5_3 <|
  G33.sector QEG.shut5_4 <|
  G33.sector QEG.shut5_5 <|
  G33.sector QEG.shut6_0 <|
  (by intro t ht; simp at ht)

def chunk2 : List (Nat × Nat) := [(6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (7, 0), (7, 1), (7, 2), (7, 3)]

theorem shutChunk2 : ∀ t ∈ chunk2, G33.Shut 11 t :=
  G33.sector QEG.shut6_1 <|
  G33.sector QEG.shut6_2 <|
  G33.sector QEG.shut6_3 <|
  G33.sector QEG.shut6_4 <|
  G33.sector QEG.shut6_5 <|
  G33.sector QEG.shut6_6 <|
  G33.sector QEG.shut7_0 <|
  G33.sector QEG.shut7_1 <|
  G33.sector QEG.shut7_2 <|
  G33.sector QEG.shut7_3 <|
  (by intro t ht; simp at ht)

def chunk3 : List (Nat × Nat) := [(7, 4), (7, 5), (7, 6), (7, 7), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5)]

theorem shutChunk3 : ∀ t ∈ chunk3, G33.Shut 11 t :=
  G33.sector QEG.shut7_4 <|
  G33.sector QEG.shut7_5 <|
  G33.sector QEG.shut7_6 <|
  G33.sector QEG.shut7_7 <|
  G33.sector QEG.shut8_0 <|
  G33.sector QEG.shut8_1 <|
  G33.sector QEG.shut8_2 <|
  G33.sector QEG.shut8_3 <|
  G33.sector QEG.shut8_4 <|
  G33.sector QEG.shut8_5 <|
  (by intro t ht; simp at ht)

def chunk4 : List (Nat × Nat) := [(8, 6), (8, 7), (8, 8), (9, 0), (9, 1), (9, 2), (9, 3), (9, 4), (9, 5), (9, 6)]

theorem shutChunk4 : ∀ t ∈ chunk4, G33.Shut 11 t :=
  G33.sector QEG.shut8_6 <|
  G33.sector QEG.shut8_7 <|
  G33.sector QEG.shut8_8 <|
  G33.sector QEG.shut9_0 <|
  G33.sector QEG.shut9_1 <|
  G33.sector QEG.shut9_2 <|
  G33.sector QEG.shut9_3 <|
  G33.sector QEG.shut9_4 <|
  G33.sector QEG.shut9_5 <|
  G33.sector QEG.shut9_6 <|
  (by intro t ht; simp at ht)

def chunk5 : List (Nat × Nat) := [(9, 7), (9, 8), (9, 9), (10, 0), (10, 1), (10, 2), (10, 3), (10, 4), (10, 5), (10, 6)]

theorem shutChunk5 : ∀ t ∈ chunk5, G33.Shut 11 t :=
  G33.sector QEG.shut9_7 <|
  G33.sector QEG.shut9_8 <|
  G33.sector QEG.shut9_9 <|
  G33.sector QEG.shut10_0 <|
  G33.sector QEG.shut10_1 <|
  G33.sector QEG.shut10_2 <|
  G33.sector QEG.shut10_3 <|
  G33.sector QEG.shut10_4 <|
  G33.sector QEG.shut10_5 <|
  G33.sector QEG.shut10_6 <|
  (by intro t ht; simp at ht)

def chunk6 : List (Nat × Nat) := [(10, 7), (10, 8), (10, 9), (10, 10), (11, 0), (11, 1), (11, 2), (11, 3), (11, 4), (11, 5)]

theorem shutChunk6 : ∀ t ∈ chunk6, G33.Shut 11 t :=
  G33.sector QEG.shut10_7 <|
  G33.sector QEG.shut10_8 <|
  G33.sector QEG.shut10_9 <|
  G33.sector QEG.shut10_10 <|
  G33.sector QEG.shut11_0 <|
  G33.sector QEG.shut11_1 <|
  G33.sector QEG.shut11_2 <|
  G33.sector QEG.shut11_3 <|
  G33.sector QEG.shut11_4 <|
  G33.sector QEG.shut11_5 <|
  (by intro t ht; simp at ht)

def chunk7 : List (Nat × Nat) := [(11, 6), (11, 7), (11, 8), (11, 9), (11, 10), (11, 11), (12, 0), (12, 1), (12, 2), (12, 3)]

theorem shutChunk7 : ∀ t ∈ chunk7, G33.Shut 11 t :=
  G33.sector QEG.shut11_6 <|
  G33.sector QEG.shut11_7 <|
  G33.sector QEG.shut11_8 <|
  G33.sector QEG.shut11_9 <|
  G33.sector QEG.shut11_10 <|
  G33.sector QEG.shut11_11 <|
  G33.sector QEG.shut12_0 <|
  G33.sector QEG.shut12_1 <|
  G33.sector QEG.shut12_2 <|
  G33.sector QEG.shut12_3 <|
  (by intro t ht; simp at ht)

def chunk8 : List (Nat × Nat) := [(12, 4), (12, 5), (12, 6), (12, 7), (12, 8), (12, 9), (12, 10), (12, 11), (12, 12), (13, 0)]

theorem shutChunk8 : ∀ t ∈ chunk8, G33.Shut 11 t :=
  G33.sector QEG.shut12_4 <|
  G33.sector QEG.shut12_5 <|
  G33.sector QEG.shut12_6 <|
  G33.sector QEG.shut12_7 <|
  G33.sector QEG.shut12_8 <|
  G33.sector QEG.shut12_9 <|
  G33.sector QEG.shut12_10 <|
  G33.sector QEG.shut12_11 <|
  G33.sector QEG.shut12_12 <|
  G33.sector QEG.shut13_0 <|
  (by intro t ht; simp at ht)

def chunk9 : List (Nat × Nat) := [(13, 1), (13, 2), (13, 3), (13, 4), (13, 5), (13, 6), (13, 7), (13, 8), (13, 9), (13, 10)]

theorem shutChunk9 : ∀ t ∈ chunk9, G33.Shut 11 t :=
  G33.sector QEG.shut13_1 <|
  G33.sector QEG.shut13_2 <|
  G33.sector QEG.shut13_3 <|
  G33.sector QEG.shut13_4 <|
  G33.sector QEG.shut13_5 <|
  G33.sector QEG.shut13_6 <|
  G33.sector QEG.shut13_7 <|
  G33.sector QEG.shut13_8 <|
  G33.sector QEG.shut13_9 <|
  G33.sector QEG.shut13_10 <|
  (by intro t ht; simp at ht)

def chunk10 : List (Nat × Nat) := [(13, 11), (13, 12), (13, 13), (14, 0), (14, 1), (14, 2), (14, 3), (14, 4), (14, 5), (14, 6)]

theorem shutChunk10 : ∀ t ∈ chunk10, G33.Shut 11 t :=
  G33.sector QEG.shut13_11 <|
  G33.sector QEG.shut13_12 <|
  G33.sector QEG.shut13_13 <|
  G33.sector QEG.shut14_0 <|
  G33.sector QEG.shut14_1 <|
  G33.sector QEG.shut14_2 <|
  G33.sector QEG.shut14_3 <|
  G33.sector QEG.shut14_4 <|
  G33.sector QEG.shut14_5 <|
  G33.sector QEG.shut14_6 <|
  (by intro t ht; simp at ht)

def chunk11 : List (Nat × Nat) := [(14, 7), (14, 8), (14, 9), (14, 10), (14, 11), (14, 12), (14, 13), (14, 14), (15, 0), (15, 1)]

theorem shutChunk11 : ∀ t ∈ chunk11, G33.Shut 11 t :=
  G33.sector QEG.shut14_7 <|
  G33.sector QEG.shut14_8 <|
  G33.sector QEG.shut14_9 <|
  G33.sector QEG.shut14_10 <|
  G33.sector QEG.shut14_11 <|
  G33.sector QEG.shut14_12 <|
  G33.sector QEG.shut14_13 <|
  G33.sector QEG.shut14_14 <|
  G33.sector QEG.shut15_0 <|
  G33.sector QEG.shut15_1 <|
  (by intro t ht; simp at ht)

def chunk12 : List (Nat × Nat) := [(15, 2), (15, 3), (15, 4), (15, 5), (15, 6), (15, 7), (15, 8), (15, 9), (15, 10), (15, 11)]

theorem shutChunk12 : ∀ t ∈ chunk12, G33.Shut 11 t :=
  G33.sector QEG.shut15_2 <|
  G33.sector QEG.shut15_3 <|
  G33.sector QEG.shut15_4 <|
  G33.sector QEG.shut15_5 <|
  G33.sector QEG.shut15_6 <|
  G33.sector QEG.shut15_7 <|
  G33.sector QEG.shut15_8 <|
  G33.sector QEG.shut15_9 <|
  G33.sector QEG.shut15_10 <|
  G33.sector QEG.shut15_11 <|
  (by intro t ht; simp at ht)

def chunk13 : List (Nat × Nat) := [(15, 12), (15, 13), (15, 14), (15, 15), (16, 0), (16, 1), (16, 2), (16, 3), (16, 4), (16, 5)]

theorem shutChunk13 : ∀ t ∈ chunk13, G33.Shut 11 t :=
  G33.sector QEG.shut15_12 <|
  G33.sector QEG.shut15_13 <|
  G33.sector QEG.shut15_14 <|
  G33.sector QEG.shut15_15 <|
  G33.sector QEG.shut16_0 <|
  G33.sector QEG.shut16_1 <|
  G33.sector QEG.shut16_2 <|
  G33.sector QEG.shut16_3 <|
  G33.sector QEG.shut16_4 <|
  G33.sector QEG.shut16_5 <|
  (by intro t ht; simp at ht)

def chunk14 : List (Nat × Nat) := [(16, 6), (16, 7), (16, 8), (16, 9), (16, 10), (16, 11), (16, 12), (16, 13), (16, 14), (16, 15)]

theorem shutChunk14 : ∀ t ∈ chunk14, G33.Shut 11 t :=
  G33.sector QEG.shut16_6 <|
  G33.sector QEG.shut16_7 <|
  G33.sector QEG.shut16_8 <|
  G33.sector QEG.shut16_9 <|
  G33.sector QEG.shut16_10 <|
  G33.sector QEG.shut16_11 <|
  G33.sector QEG.shut16_12 <|
  G33.sector QEG.shut16_13 <|
  G33.sector QEG.shut16_14 <|
  G33.sector QEG.shut16_15 <|
  (by intro t ht; simp at ht)

def chunk15 : List (Nat × Nat) := [(16, 16), (17, 0), (17, 1), (17, 2), (17, 3), (17, 4), (17, 5), (17, 6), (17, 7), (17, 8)]

theorem shutChunk15 : ∀ t ∈ chunk15, G33.Shut 11 t :=
  G33.sector QEG.shut16_16 <|
  G33.sector QEG.shut17_0 <|
  G33.sector QEG.shut17_1 <|
  G33.sector QEG.shut17_2 <|
  G33.sector QEG.shut17_3 <|
  G33.sector QEG.shut17_4 <|
  G33.sector QEG.shut17_5 <|
  G33.sector QEG.shut17_6 <|
  G33.sector QEG.shut17_7 <|
  G33.sector QEG.shut17_8 <|
  (by intro t ht; simp at ht)

def chunk16 : List (Nat × Nat) := [(17, 9), (17, 10), (17, 11), (17, 12), (17, 13), (17, 14), (17, 15), (17, 16), (17, 17), (18, 0)]

theorem shutChunk16 : ∀ t ∈ chunk16, G33.Shut 11 t :=
  G33.sector QEG.shut17_9 <|
  G33.sector QEG.shut17_10 <|
  G33.sector QEG.shut17_11 <|
  G33.sector QEG.shut17_12 <|
  G33.sector QEG.shut17_13 <|
  G33.sector QEG.shut17_14 <|
  G33.sector QEG.shut17_15 <|
  G33.sector QEG.shut17_16 <|
  G33.sector QEG.shut17_17 <|
  G33.sector QEG.shut18_0 <|
  (by intro t ht; simp at ht)

def chunk17 : List (Nat × Nat) := [(18, 1), (18, 2), (18, 3), (18, 4), (18, 5), (18, 6), (18, 7), (18, 8), (18, 9), (18, 10)]

theorem shutChunk17 : ∀ t ∈ chunk17, G33.Shut 11 t :=
  G33.sector QEG.shut18_1 <|
  G33.sector QEG.shut18_2 <|
  G33.sector QEG.shut18_3 <|
  G33.sector QEG.shut18_4 <|
  G33.sector QEG.shut18_5 <|
  G33.sector QEG.shut18_6 <|
  G33.sector QEG.shut18_7 <|
  G33.sector QEG.shut18_8 <|
  G33.sector QEG.shut18_9 <|
  G33.sector QEG.shut18_10 <|
  (by intro t ht; simp at ht)

def chunk18 : List (Nat × Nat) := [(18, 11), (18, 12), (18, 13), (18, 14), (18, 15), (18, 16), (18, 17), (18, 18), (19, 0), (19, 1)]

theorem shutChunk18 : ∀ t ∈ chunk18, G33.Shut 11 t :=
  G33.sector QEG.shut18_11 <|
  G33.sector QEG.shut18_12 <|
  G33.sector QEG.shut18_13 <|
  G33.sector QEG.shut18_14 <|
  G33.sector QEG.shut18_15 <|
  G33.sector QEG.shut18_16 <|
  G33.sector QEG.shut18_17 <|
  G33.sector QEG.shut18_18 <|
  G33.sector QEG.shut19_0 <|
  G33.sector QEG.shut19_1 <|
  (by intro t ht; simp at ht)

def chunk19 : List (Nat × Nat) := [(19, 2), (19, 3), (19, 4), (19, 5), (19, 6), (19, 7), (19, 8), (19, 9), (19, 10), (19, 11)]

theorem shutChunk19 : ∀ t ∈ chunk19, G33.Shut 11 t :=
  G33.sector QEG.shut19_2 <|
  G33.sector QEG.shut19_3 <|
  G33.sector QEG.shut19_4 <|
  G33.sector QEG.shut19_5 <|
  G33.sector QEG.shut19_6 <|
  G33.sector QEG.shut19_7 <|
  G33.sector QEG.shut19_8 <|
  G33.sector QEG.shut19_9 <|
  G33.sector QEG.shut19_10 <|
  G33.sector QEG.shut19_11 <|
  (by intro t ht; simp at ht)

def chunk20 : List (Nat × Nat) := [(19, 12), (19, 13), (19, 14), (19, 15), (19, 16), (19, 17), (19, 18), (19, 19), (20, 0), (20, 1)]

theorem shutChunk20 : ∀ t ∈ chunk20, G33.Shut 11 t :=
  G33.sector QEG.shut19_12 <|
  G33.sector QEG.shut19_13 <|
  G33.sector QEG.shut19_14 <|
  G33.sector QEG.shut19_15 <|
  G33.sector QEG.shut19_16 <|
  G33.sector QEG.shut19_17 <|
  G33.sector QEG.shut19_18 <|
  G33.sector QEG.shut19_19 <|
  G33.sector QEG.shut20_0 <|
  G33.sector QEG.shut20_1 <|
  (by intro t ht; simp at ht)

def chunk21 : List (Nat × Nat) := [(20, 2), (20, 3), (20, 4), (20, 5), (20, 6), (20, 7), (20, 8), (20, 9), (20, 10), (20, 11)]

theorem shutChunk21 : ∀ t ∈ chunk21, G33.Shut 11 t :=
  G33.sector QEG.shut20_2 <|
  G33.sector QEG.shut20_3 <|
  G33.sector QEG.shut20_4 <|
  G33.sector QEG.shut20_5 <|
  G33.sector QEG.shut20_6 <|
  G33.sector QEG.shut20_7 <|
  G33.sector QEG.shut20_8 <|
  G33.sector QEG.shut20_9 <|
  G33.sector QEG.shut20_10 <|
  G33.sector QEG.shut20_11 <|
  (by intro t ht; simp at ht)

def chunk22 : List (Nat × Nat) := [(20, 12), (20, 13), (20, 14), (20, 15), (20, 16), (20, 17), (20, 18), (20, 19), (20, 20), (21, 0)]

theorem shutChunk22 : ∀ t ∈ chunk22, G33.Shut 11 t :=
  G33.sector QEG.shut20_12 <|
  G33.sector QEG.shut20_13 <|
  G33.sector QEG.shut20_14 <|
  G33.sector QEG.shut20_15 <|
  G33.sector QEG.shut20_16 <|
  G33.sector QEG.shut20_17 <|
  G33.sector QEG.shut20_18 <|
  G33.sector QEG.shut20_19 <|
  G33.sector QEG.shut20_20 <|
  G33.sector QEG.shut21_0 <|
  (by intro t ht; simp at ht)

def chunk23 : List (Nat × Nat) := [(21, 1), (21, 2), (21, 3), (21, 4), (21, 5), (21, 6), (21, 7), (21, 8), (21, 9), (21, 10)]

theorem shutChunk23 : ∀ t ∈ chunk23, G33.Shut 11 t :=
  G33.sector QEG.shut21_1 <|
  G33.sector QEG.shut21_2 <|
  G33.sector QEG.shut21_3 <|
  G33.sector QEG.shut21_4 <|
  G33.sector QEG.shut21_5 <|
  G33.sector QEG.shut21_6 <|
  G33.sector QEG.shut21_7 <|
  G33.sector QEG.shut21_8 <|
  G33.sector QEG.shut21_9 <|
  G33.sector QEG.shut21_10 <|
  (by intro t ht; simp at ht)

def chunk24 : List (Nat × Nat) := [(21, 11), (21, 12), (21, 13), (21, 14), (21, 15), (21, 16), (21, 17), (21, 18), (21, 19), (21, 20)]

theorem shutChunk24 : ∀ t ∈ chunk24, G33.Shut 11 t :=
  G33.sector QEG.shut21_11 <|
  G33.sector QEG.shut21_12 <|
  G33.sector QEG.shut21_13 <|
  G33.sector QEG.shut21_14 <|
  G33.sector QEG.shut21_15 <|
  G33.sector QEG.shut21_16 <|
  G33.sector QEG.shut21_17 <|
  G33.sector QEG.shut21_18 <|
  G33.sector QEG.shut21_19 <|
  G33.sector QEG.shut21_20 <|
  (by intro t ht; simp at ht)

def chunk25 : List (Nat × Nat) := [(21, 21), (22, 0), (22, 1), (22, 2), (22, 3), (22, 4), (22, 5), (22, 6), (22, 7), (22, 8)]

theorem shutChunk25 : ∀ t ∈ chunk25, G33.Shut 11 t :=
  G33.sector QEG.shut21_21 <|
  G33.sector QEG.shut22_0 <|
  G33.sector QEG.shut22_1 <|
  G33.sector QEG.shut22_2 <|
  G33.sector QEG.shut22_3 <|
  G33.sector QEG.shut22_4 <|
  G33.sector QEG.shut22_5 <|
  G33.sector QEG.shut22_6 <|
  G33.sector QEG.shut22_7 <|
  G33.sector QEG.shut22_8 <|
  (by intro t ht; simp at ht)

def chunk26 : List (Nat × Nat) := [(22, 9), (22, 10), (22, 11), (22, 12), (22, 13), (22, 14), (22, 15), (22, 16), (22, 17), (22, 18)]

theorem shutChunk26 : ∀ t ∈ chunk26, G33.Shut 11 t :=
  G33.sector QEG.shut22_9 <|
  G33.sector QEG.shut22_10 <|
  G33.sector QEG.shut22_11 <|
  G33.sector QEG.shut22_12 <|
  G33.sector QEG.shut22_13 <|
  G33.sector QEG.shut22_14 <|
  G33.sector QEG.shut22_15 <|
  G33.sector QEG.shut22_16 <|
  G33.sector QEG.shut22_17 <|
  G33.sector QEG.shut22_18 <|
  (by intro t ht; simp at ht)

def chunk27 : List (Nat × Nat) := [(22, 19), (22, 20), (22, 21), (22, 22), (23, 0), (23, 1), (23, 2), (23, 3), (23, 4), (23, 5)]

theorem shutChunk27 : ∀ t ∈ chunk27, G33.Shut 11 t :=
  G33.sector QEG.shut22_19 <|
  G33.sector QEG.shut22_20 <|
  G33.sector QEG.shut22_21 <|
  G33.sector QEG.shut22_22 <|
  G33.sector QEG.shut23_0 <|
  G33.sector QEG.shut23_1 <|
  G33.sector QEG.shut23_2 <|
  G33.sector QEG.shut23_3 <|
  G33.sector QEG.shut23_4 <|
  G33.sector QEG.shut23_5 <|
  (by intro t ht; simp at ht)

def chunk28 : List (Nat × Nat) := [(23, 6), (23, 7), (23, 8), (23, 9), (23, 10), (23, 11), (23, 12), (23, 13), (23, 14), (23, 15)]

theorem shutChunk28 : ∀ t ∈ chunk28, G33.Shut 11 t :=
  G33.sector QEG.shut23_6 <|
  G33.sector QEG.shut23_7 <|
  G33.sector QEG.shut23_8 <|
  G33.sector QEG.shut23_9 <|
  G33.sector QEG.shut23_10 <|
  G33.sector QEG.shut23_11 <|
  G33.sector QEG.shut23_12 <|
  G33.sector QEG.shut23_13 <|
  G33.sector QEG.shut23_14 <|
  G33.sector QEG.shut23_15 <|
  (by intro t ht; simp at ht)

def chunk29 : List (Nat × Nat) := [(23, 16), (23, 17), (23, 18), (23, 19), (23, 20), (23, 21), (23, 22), (23, 23), (24, 0), (24, 1)]

theorem shutChunk29 : ∀ t ∈ chunk29, G33.Shut 11 t :=
  G33.sector QEG.shut23_16 <|
  G33.sector QEG.shut23_17 <|
  G33.sector QEG.shut23_18 <|
  G33.sector QEG.shut23_19 <|
  G33.sector QEG.shut23_20 <|
  G33.sector QEG.shut23_21 <|
  G33.sector QEG.shut23_22 <|
  G33.sector QEG.shut23_23 <|
  G33.sector QEG.shut24_0 <|
  G33.sector QEG.shut24_1 <|
  (by intro t ht; simp at ht)

def chunk30 : List (Nat × Nat) := [(24, 2), (24, 3), (24, 4), (24, 5), (24, 6), (24, 7), (24, 8), (24, 9), (24, 10), (24, 11)]

theorem shutChunk30 : ∀ t ∈ chunk30, G33.Shut 11 t :=
  G33.sector QEG.shut24_2 <|
  G33.sector QEG.shut24_3 <|
  G33.sector QEG.shut24_4 <|
  G33.sector QEG.shut24_5 <|
  G33.sector QEG.shut24_6 <|
  G33.sector QEG.shut24_7 <|
  G33.sector QEG.shut24_8 <|
  G33.sector QEG.shut24_9 <|
  G33.sector QEG.shut24_10 <|
  G33.sector QEG.shut24_11 <|
  (by intro t ht; simp at ht)

def chunk31 : List (Nat × Nat) := [(24, 12), (24, 13), (24, 14), (24, 15), (24, 16), (24, 17), (24, 18), (24, 19), (24, 20), (24, 21)]

theorem shutChunk31 : ∀ t ∈ chunk31, G33.Shut 11 t :=
  G33.sector QEG.shut24_12 <|
  G33.sector QEG.shut24_13 <|
  G33.sector QEG.shut24_14 <|
  G33.sector QEG.shut24_15 <|
  G33.sector QEG.shut24_16 <|
  G33.sector QEG.shut24_17 <|
  G33.sector QEG.shut24_18 <|
  G33.sector QEG.shut24_19 <|
  G33.sector QEG.shut24_20 <|
  G33.sector QEG.shut24_21 <|
  (by intro t ht; simp at ht)

def chunk32 : List (Nat × Nat) := [(24, 22), (24, 23), (24, 24), (25, 0), (25, 1), (25, 2), (25, 3), (25, 4), (25, 5), (25, 6)]

theorem shutChunk32 : ∀ t ∈ chunk32, G33.Shut 11 t :=
  G33.sector QEG.shut24_22 <|
  G33.sector QEG.shut24_23 <|
  G33.sector QEG.shut24_24 <|
  G33.sector QEG.shut25_0 <|
  G33.sector QEG.shut25_1 <|
  G33.sector QEG.shut25_2 <|
  G33.sector QEG.shut25_3 <|
  G33.sector QEG.shut25_4 <|
  G33.sector QEG.shut25_5 <|
  G33.sector QEG.shut25_6 <|
  (by intro t ht; simp at ht)

def chunk33 : List (Nat × Nat) := [(25, 7), (25, 8), (25, 9), (25, 10), (25, 11), (25, 12), (25, 13), (25, 14), (25, 15), (25, 16)]

theorem shutChunk33 : ∀ t ∈ chunk33, G33.Shut 11 t :=
  G33.sector QEG.shut25_7 <|
  G33.sector QEG.shut25_8 <|
  G33.sector QEG.shut25_9 <|
  G33.sector QEG.shut25_10 <|
  G33.sector QEG.shut25_11 <|
  G33.sector QEG.shut25_12 <|
  G33.sector QEG.shut25_13 <|
  G33.sector QEG.shut25_14 <|
  G33.sector QEG.shut25_15 <|
  G33.sector QEG.shut25_16 <|
  (by intro t ht; simp at ht)

def chunk34 : List (Nat × Nat) := [(25, 17), (25, 18), (25, 19), (25, 20), (25, 21), (25, 22), (25, 23), (25, 24), (25, 25), (26, 0)]

theorem shutChunk34 : ∀ t ∈ chunk34, G33.Shut 11 t :=
  G33.sector QEG.shut25_17 <|
  G33.sector QEG.shut25_18 <|
  G33.sector QEG.shut25_19 <|
  G33.sector QEG.shut25_20 <|
  G33.sector QEG.shut25_21 <|
  G33.sector QEG.shut25_22 <|
  G33.sector QEG.shut25_23 <|
  G33.sector QEG.shut25_24 <|
  G33.sector QEG.shut25_25 <|
  G33.sector QEG.shut26_0 <|
  (by intro t ht; simp at ht)

def chunk35 : List (Nat × Nat) := [(26, 1), (26, 2), (26, 3), (26, 4), (26, 5), (26, 6), (26, 7), (26, 8), (26, 9), (26, 10)]

theorem shutChunk35 : ∀ t ∈ chunk35, G33.Shut 11 t :=
  G33.sector QEG.shut26_1 <|
  G33.sector QEG.shut26_2 <|
  G33.sector QEG.shut26_3 <|
  G33.sector QEG.shut26_4 <|
  G33.sector QEG.shut26_5 <|
  G33.sector QEG.shut26_6 <|
  G33.sector QEG.shut26_7 <|
  G33.sector QEG.shut26_8 <|
  G33.sector QEG.shut26_9 <|
  G33.sector QEG.shut26_10 <|
  (by intro t ht; simp at ht)

def chunk36 : List (Nat × Nat) := [(26, 11), (26, 12), (26, 13), (26, 14), (26, 15), (26, 16), (26, 17), (26, 18), (26, 19), (26, 20)]

theorem shutChunk36 : ∀ t ∈ chunk36, G33.Shut 11 t :=
  G33.sector QEG.shut26_11 <|
  G33.sector QEG.shut26_12 <|
  G33.sector QEG.shut26_13 <|
  G33.sector QEG.shut26_14 <|
  G33.sector QEG.shut26_15 <|
  G33.sector QEG.shut26_16 <|
  G33.sector QEG.shut26_17 <|
  G33.sector QEG.shut26_18 <|
  G33.sector QEG.shut26_19 <|
  G33.sector QEG.shut26_20 <|
  (by intro t ht; simp at ht)

def chunk37 : List (Nat × Nat) := [(26, 21), (26, 22), (26, 23), (26, 24), (26, 25), (26, 26), (27, 0), (27, 1), (27, 2), (27, 3)]

theorem shutChunk37 : ∀ t ∈ chunk37, G33.Shut 11 t :=
  G33.sector QEG.shut26_21 <|
  G33.sector QEG.shut26_22 <|
  G33.sector QEG.shut26_23 <|
  G33.sector QEG.shut26_24 <|
  G33.sector QEG.shut26_25 <|
  G33.sector QEG.shut26_26 <|
  G33.sector QEG.shut27_0 <|
  G33.sector QEG.shut27_1 <|
  G33.sector QEG.shut27_2 <|
  G33.sector QEG.shut27_3 <|
  (by intro t ht; simp at ht)

def chunk38 : List (Nat × Nat) := [(27, 4), (27, 5), (27, 6), (27, 7), (27, 8), (27, 9), (27, 10), (27, 11), (27, 12), (27, 13)]

theorem shutChunk38 : ∀ t ∈ chunk38, G33.Shut 11 t :=
  G33.sector QEG.shut27_4 <|
  G33.sector QEG.shut27_5 <|
  G33.sector QEG.shut27_6 <|
  G33.sector QEG.shut27_7 <|
  G33.sector QEG.shut27_8 <|
  G33.sector QEG.shut27_9 <|
  G33.sector QEG.shut27_10 <|
  G33.sector QEG.shut27_11 <|
  G33.sector QEG.shut27_12 <|
  G33.sector QEG.shut27_13 <|
  (by intro t ht; simp at ht)

def chunk39 : List (Nat × Nat) := [(27, 14), (27, 15), (27, 16), (27, 17), (27, 18), (27, 19), (27, 20), (27, 21), (27, 22), (27, 23)]

theorem shutChunk39 : ∀ t ∈ chunk39, G33.Shut 11 t :=
  G33.sector QEG.shut27_14 <|
  G33.sector QEG.shut27_15 <|
  G33.sector QEG.shut27_16 <|
  G33.sector QEG.shut27_17 <|
  G33.sector QEG.shut27_18 <|
  G33.sector QEG.shut27_19 <|
  G33.sector QEG.shut27_20 <|
  G33.sector QEG.shut27_21 <|
  G33.sector QEG.shut27_22 <|
  G33.sector QEG.shut27_23 <|
  (by intro t ht; simp at ht)

def chunk40 : List (Nat × Nat) := [(27, 24), (27, 25), (28, 0), (28, 1), (28, 2), (28, 3), (28, 4), (28, 5), (28, 6), (28, 7)]

theorem shutChunk40 : ∀ t ∈ chunk40, G33.Shut 11 t :=
  G33.sector QEG.shut27_24 <|
  G33.sector QEG.shut27_25 <|
  G33.sector QEG.shut28_0 <|
  G33.sector QEG.shut28_1 <|
  G33.sector QEG.shut28_2 <|
  G33.sector QEG.shut28_3 <|
  G33.sector QEG.shut28_4 <|
  G33.sector QEG.shut28_5 <|
  G33.sector QEG.shut28_6 <|
  G33.sector QEG.shut28_7 <|
  (by intro t ht; simp at ht)

def chunk41 : List (Nat × Nat) := [(28, 8), (28, 9), (28, 10), (28, 11), (28, 12), (28, 13), (28, 14), (28, 15), (28, 16), (28, 17)]

theorem shutChunk41 : ∀ t ∈ chunk41, G33.Shut 11 t :=
  G33.sector QEG.shut28_8 <|
  G33.sector QEG.shut28_9 <|
  G33.sector QEG.shut28_10 <|
  G33.sector QEG.shut28_11 <|
  G33.sector QEG.shut28_12 <|
  G33.sector QEG.shut28_13 <|
  G33.sector QEG.shut28_14 <|
  G33.sector QEG.shut28_15 <|
  G33.sector QEG.shut28_16 <|
  G33.sector QEG.shut28_17 <|
  (by intro t ht; simp at ht)

def chunk42 : List (Nat × Nat) := [(28, 18), (28, 19), (28, 20), (28, 21), (28, 22), (28, 23), (28, 24), (29, 0), (29, 1), (29, 2)]

theorem shutChunk42 : ∀ t ∈ chunk42, G33.Shut 11 t :=
  G33.sector QEG.shut28_18 <|
  G33.sector QEG.shut28_19 <|
  G33.sector QEG.shut28_20 <|
  G33.sector QEG.shut28_21 <|
  G33.sector QEG.shut28_22 <|
  G33.sector QEG.shut28_23 <|
  G33.sector QEG.shut28_24 <|
  G33.sector QEG.shut29_0 <|
  G33.sector QEG.shut29_1 <|
  G33.sector QEG.shut29_2 <|
  (by intro t ht; simp at ht)

def chunk43 : List (Nat × Nat) := [(29, 3), (29, 4), (29, 5), (29, 6), (29, 7), (29, 8), (29, 9), (29, 10), (29, 11), (29, 12)]

theorem shutChunk43 : ∀ t ∈ chunk43, G33.Shut 11 t :=
  G33.sector QEG.shut29_3 <|
  G33.sector QEG.shut29_4 <|
  G33.sector QEG.shut29_5 <|
  G33.sector QEG.shut29_6 <|
  G33.sector QEG.shut29_7 <|
  G33.sector QEG.shut29_8 <|
  G33.sector QEG.shut29_9 <|
  G33.sector QEG.shut29_10 <|
  G33.sector QEG.shut29_11 <|
  G33.sector QEG.shut29_12 <|
  (by intro t ht; simp at ht)

def chunk44 : List (Nat × Nat) := [(29, 13), (29, 14), (29, 15), (29, 16), (29, 17), (29, 18), (29, 19), (29, 20), (29, 21), (29, 22)]

theorem shutChunk44 : ∀ t ∈ chunk44, G33.Shut 11 t :=
  G33.sector QEG.shut29_13 <|
  G33.sector QEG.shut29_14 <|
  G33.sector QEG.shut29_15 <|
  G33.sector QEG.shut29_16 <|
  G33.sector QEG.shut29_17 <|
  G33.sector QEG.shut29_18 <|
  G33.sector QEG.shut29_19 <|
  G33.sector QEG.shut29_20 <|
  G33.sector QEG.shut29_21 <|
  G33.sector QEG.shut29_22 <|
  (by intro t ht; simp at ht)

def chunk45 : List (Nat × Nat) := [(29, 23), (30, 0), (30, 1), (30, 2), (30, 3), (30, 4), (30, 5), (30, 6), (30, 7), (30, 8)]

theorem shutChunk45 : ∀ t ∈ chunk45, G33.Shut 11 t :=
  G33.sector QEG.shut29_23 <|
  G33.sector QEG.shut30_0 <|
  G33.sector QEG.shut30_1 <|
  G33.sector QEG.shut30_2 <|
  G33.sector QEG.shut30_3 <|
  G33.sector QEG.shut30_4 <|
  G33.sector QEG.shut30_5 <|
  G33.sector QEG.shut30_6 <|
  G33.sector QEG.shut30_7 <|
  G33.sector QEG.shut30_8 <|
  (by intro t ht; simp at ht)

def chunk46 : List (Nat × Nat) := [(30, 9), (30, 10), (30, 11), (30, 12), (30, 13), (30, 14), (30, 15), (30, 16), (30, 17), (30, 18)]

theorem shutChunk46 : ∀ t ∈ chunk46, G33.Shut 11 t :=
  G33.sector QEG.shut30_9 <|
  G33.sector QEG.shut30_10 <|
  G33.sector QEG.shut30_11 <|
  G33.sector QEG.shut30_12 <|
  G33.sector QEG.shut30_13 <|
  G33.sector QEG.shut30_14 <|
  G33.sector QEG.shut30_15 <|
  G33.sector QEG.shut30_16 <|
  G33.sector QEG.shut30_17 <|
  G33.sector QEG.shut30_18 <|
  (by intro t ht; simp at ht)

def chunk47 : List (Nat × Nat) := [(30, 19), (30, 20), (30, 21), (30, 22), (31, 0), (31, 1), (31, 2), (31, 3), (31, 4), (31, 5)]

theorem shutChunk47 : ∀ t ∈ chunk47, G33.Shut 11 t :=
  G33.sector QEG.shut30_19 <|
  G33.sector QEG.shut30_20 <|
  G33.sector QEG.shut30_21 <|
  G33.sector QEG.shut30_22 <|
  G33.sector QEG.shut31_0 <|
  G33.sector QEG.shut31_1 <|
  G33.sector QEG.shut31_2 <|
  G33.sector QEG.shut31_3 <|
  G33.sector QEG.shut31_4 <|
  G33.sector QEG.shut31_5 <|
  (by intro t ht; simp at ht)

def chunk48 : List (Nat × Nat) := [(31, 6), (31, 7), (31, 8), (31, 9), (31, 10), (31, 11), (31, 12), (31, 13), (31, 14), (31, 15)]

theorem shutChunk48 : ∀ t ∈ chunk48, G33.Shut 11 t :=
  G33.sector QEG.shut31_6 <|
  G33.sector QEG.shut31_7 <|
  G33.sector QEG.shut31_8 <|
  G33.sector QEG.shut31_9 <|
  G33.sector QEG.shut31_10 <|
  G33.sector QEG.shut31_11 <|
  G33.sector QEG.shut31_12 <|
  G33.sector QEG.shut31_13 <|
  G33.sector QEG.shut31_14 <|
  G33.sector QEG.shut31_15 <|
  (by intro t ht; simp at ht)

def chunk49 : List (Nat × Nat) := [(31, 16), (31, 17), (31, 18), (31, 19), (31, 20), (31, 21), (32, 0), (32, 1), (32, 2), (32, 3)]

theorem shutChunk49 : ∀ t ∈ chunk49, G33.Shut 11 t :=
  G33.sector QEG.shut31_16 <|
  G33.sector QEG.shut31_17 <|
  G33.sector QEG.shut31_18 <|
  G33.sector QEG.shut31_19 <|
  G33.sector QEG.shut31_20 <|
  G33.sector QEG.shut31_21 <|
  G33.sector QEG.shut32_0 <|
  G33.sector QEG.shut32_1 <|
  G33.sector QEG.shut32_2 <|
  G33.sector QEG.shut32_3 <|
  (by intro t ht; simp at ht)

def chunk50 : List (Nat × Nat) := [(32, 4), (32, 5), (32, 6), (32, 7), (32, 8), (32, 9), (32, 10), (32, 11), (32, 12), (32, 13)]

theorem shutChunk50 : ∀ t ∈ chunk50, G33.Shut 11 t :=
  G33.sector QEG.shut32_4 <|
  G33.sector QEG.shut32_5 <|
  G33.sector QEG.shut32_6 <|
  G33.sector QEG.shut32_7 <|
  G33.sector QEG.shut32_8 <|
  G33.sector QEG.shut32_9 <|
  G33.sector QEG.shut32_10 <|
  G33.sector QEG.shut32_11 <|
  G33.sector QEG.shut32_12 <|
  G33.sector QEG.shut32_13 <|
  (by intro t ht; simp at ht)

def chunk51 : List (Nat × Nat) := [(32, 14), (32, 15), (32, 16), (32, 17), (32, 18), (32, 19), (33, 0), (33, 1), (33, 2), (33, 3)]

theorem shutChunk51 : ∀ t ∈ chunk51, G33.Shut 11 t :=
  G33.sector QEG.shut32_14 <|
  G33.sector QEG.shut32_15 <|
  G33.sector QEG.shut32_16 <|
  G33.sector QEG.shut32_17 <|
  G33.sector QEG.shut32_18 <|
  G33.sector QEG.shut32_19 <|
  G33.sector QEG.shut33_0 <|
  G33.sector QEG.shut33_1 <|
  G33.sector QEG.shut33_2 <|
  G33.sector QEG.shut33_3 <|
  (by intro t ht; simp at ht)

def chunk52 : List (Nat × Nat) := [(33, 4), (33, 5), (33, 6), (33, 7), (33, 8), (33, 9), (33, 10), (33, 11), (33, 12), (33, 13)]

theorem shutChunk52 : ∀ t ∈ chunk52, G33.Shut 11 t :=
  G33.sector QEG.shut33_4 <|
  G33.sector QEG.shut33_5 <|
  G33.sector QEG.shut33_6 <|
  G33.sector QEG.shut33_7 <|
  G33.sector QEG.shut33_8 <|
  G33.sector QEG.shut33_9 <|
  G33.sector QEG.shut33_10 <|
  G33.sector QEG.shut33_11 <|
  G33.sector QEG.shut33_12 <|
  G33.sector QEG.shut33_13 <|
  (by intro t ht; simp at ht)

def chunk53 : List (Nat × Nat) := [(33, 14), (33, 15), (33, 16), (33, 17), (34, 0), (34, 1), (34, 2), (34, 3), (34, 4), (34, 5)]

theorem shutChunk53 : ∀ t ∈ chunk53, G33.Shut 11 t :=
  G33.sector QEG.shut33_14 <|
  G33.sector QEG.shut33_15 <|
  G33.sector QEG.shut33_16 <|
  G33.sector QEG.shut33_17 <|
  G33.sector QEG.shut34_0 <|
  G33.sector QEG.shut34_1 <|
  G33.sector QEG.shut34_2 <|
  G33.sector QEG.shut34_3 <|
  G33.sector QEG.shut34_4 <|
  G33.sector QEG.shut34_5 <|
  (by intro t ht; simp at ht)

def chunk54 : List (Nat × Nat) := [(34, 6), (34, 7), (34, 8), (34, 9), (34, 10), (34, 11), (34, 12), (34, 13), (34, 14), (34, 15)]

theorem shutChunk54 : ∀ t ∈ chunk54, G33.Shut 11 t :=
  G33.sector QEG.shut34_6 <|
  G33.sector QEG.shut34_7 <|
  G33.sector QEG.shut34_8 <|
  G33.sector QEG.shut34_9 <|
  G33.sector QEG.shut34_10 <|
  G33.sector QEG.shut34_11 <|
  G33.sector QEG.shut34_12 <|
  G33.sector QEG.shut34_13 <|
  G33.sector QEG.shut34_14 <|
  G33.sector QEG.shut34_15 <|
  (by intro t ht; simp at ht)

def chunk55 : List (Nat × Nat) := [(35, 0), (35, 1), (35, 2), (35, 3), (35, 4), (35, 5), (35, 6), (35, 7), (35, 8), (35, 9)]

theorem shutChunk55 : ∀ t ∈ chunk55, G33.Shut 11 t :=
  G33.sector QEG.shut35_0 <|
  G33.sector QEG.shut35_1 <|
  G33.sector QEG.shut35_2 <|
  G33.sector QEG.shut35_3 <|
  G33.sector QEG.shut35_4 <|
  G33.sector QEG.shut35_5 <|
  G33.sector QEG.shut35_6 <|
  G33.sector QEG.shut35_7 <|
  G33.sector QEG.shut35_8 <|
  G33.sector QEG.shut35_9 <|
  (by intro t ht; simp at ht)

def chunk56 : List (Nat × Nat) := [(35, 10), (35, 11), (35, 12), (35, 13), (36, 0), (36, 1), (36, 2), (36, 3), (36, 4), (36, 5)]

theorem shutChunk56 : ∀ t ∈ chunk56, G33.Shut 11 t :=
  G33.sector QEG.shut35_10 <|
  G33.sector QEG.shut35_11 <|
  G33.sector QEG.shut35_12 <|
  G33.sector QEG.shut35_13 <|
  G33.sector QEG.shut36_0 <|
  G33.sector QEG.shut36_1 <|
  G33.sector QEG.shut36_2 <|
  G33.sector QEG.shut36_3 <|
  G33.sector QEG.shut36_4 <|
  G33.sector QEG.shut36_5 <|
  (by intro t ht; simp at ht)

def chunk57 : List (Nat × Nat) := [(36, 6), (36, 7), (36, 8), (36, 9), (36, 10), (37, 0), (37, 1), (37, 2), (37, 3), (37, 4)]

theorem shutChunk57 : ∀ t ∈ chunk57, G33.Shut 11 t :=
  G33.sector QEG.shut36_6 <|
  G33.sector QEG.shut36_7 <|
  G33.sector QEG.shut36_8 <|
  G33.sector QEG.shut36_9 <|
  G33.sector QEG.shut36_10 <|
  G33.sector QEG.shut37_0 <|
  G33.sector QEG.shut37_1 <|
  G33.sector QEG.shut37_2 <|
  G33.sector QEG.shut37_3 <|
  G33.sector QEG.shut37_4 <|
  (by intro t ht; simp at ht)

def chunk58 : List (Nat × Nat) := [(37, 5)]

theorem shutChunk58 : ∀ t ∈ chunk58, G33.Shut 11 t :=
  G33.sector QEG.shut37_5 <|
  (by intro t ht; simp at ht)

def secList : List (Nat × Nat) := chunk0 ++ (chunk1 ++ (chunk2 ++ (chunk3 ++ (chunk4 ++ (chunk5 ++ (chunk6 ++ (chunk7 ++ (chunk8 ++ (chunk9 ++ (chunk10 ++ (chunk11 ++ (chunk12 ++ (chunk13 ++ (chunk14 ++ (chunk15 ++ (chunk16 ++ (chunk17 ++ (chunk18 ++ (chunk19 ++ (chunk20 ++ (chunk21 ++ (chunk22 ++ (chunk23 ++ (chunk24 ++ (chunk25 ++ (chunk26 ++ (chunk27 ++ (chunk28 ++ (chunk29 ++ (chunk30 ++ (chunk31 ++ (chunk32 ++ (chunk33 ++ (chunk34 ++ (chunk35 ++ (chunk36 ++ (chunk37 ++ (chunk38 ++ (chunk39 ++ (chunk40 ++ (chunk41 ++ (chunk42 ++ (chunk43 ++ (chunk44 ++ (chunk45 ++ (chunk46 ++ (chunk47 ++ (chunk48 ++ (chunk49 ++ (chunk50 ++ (chunk51 ++ (chunk52 ++ (chunk53 ++ (chunk54 ++ (chunk55 ++ (chunk56 ++ (chunk57 ++ (chunk58 ++ ([])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem fa {P : Nat × Nat → Prop} {l1 l2 : List (Nat × Nat)} (h1 : ∀ t ∈ l1, P t)
    (h2 : ∀ t ∈ l2, P t) : ∀ t ∈ l1 ++ l2, P t := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact h1 t h
  · exact h2 t h

theorem fa0 {P : Nat × Nat → Prop} : ∀ t ∈ ([] : List (Nat × Nat)), P t := by
  intro t ht; simp at ht

theorem shutAll : ∀ t ∈ secList, G33.Shut 11 t :=
  fa shutChunk0 (fa shutChunk1 (fa shutChunk2 (fa shutChunk3 (fa shutChunk4 (fa shutChunk5 (fa shutChunk6 (fa shutChunk7 (fa shutChunk8 (fa shutChunk9 (fa shutChunk10 (fa shutChunk11 (fa shutChunk12 (fa shutChunk13 (fa shutChunk14 (fa shutChunk15 (fa shutChunk16 (fa shutChunk17 (fa shutChunk18 (fa shutChunk19 (fa shutChunk20 (fa shutChunk21 (fa shutChunk22 (fa shutChunk23 (fa shutChunk24 (fa shutChunk25 (fa shutChunk26 (fa shutChunk27 (fa shutChunk28 (fa shutChunk29 (fa shutChunk30 (fa shutChunk31 (fa shutChunk32 (fa shutChunk33 (fa shutChunk34 (fa shutChunk35 (fa shutChunk36 (fa shutChunk37 (fa shutChunk38 (fa shutChunk39 (fa shutChunk40 (fa shutChunk41 (fa shutChunk42 (fa shutChunk43 (fa shutChunk44 (fa shutChunk45 (fa shutChunk46 (fa shutChunk47 (fa shutChunk48 (fa shutChunk49 (fa shutChunk50 (fa shutChunk51 (fa shutChunk52 (fa shutChunk53 (fa shutChunk54 (fa shutChunk55 (fa shutChunk56 (fa shutChunk57 (fa shutChunk58 (fa0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem covers : ∀ x, x ≤ 37 → ∀ y, y ≤ x → 2 ≤ x * x + y * y → x * x + y * y ≤ 1403 →
    secList.contains (x, y) = true := by
  decide +kernel

theorem cbox {c : GaussianInt} (hlo : 2 ≤ c.norm.natAbs) (hhi : c.norm.natAbs ≤ 1403)
    (hs : 0 ≤ c.im ∧ c.im ≤ c.re) :
    ∃ x y : ℕ, x ≤ 37 ∧ y ≤ x ∧ 2 ≤ x * x + y * y ∧ x * x + y * y ≤ 1403 ∧
      c.re = (x : ℤ) ∧ c.im = (y : ℤ) := by
  obtain ⟨h0, h1⟩ := hs
  have hre : 0 ≤ c.re := le_trans h0 h1
  have hn : c.norm = c.re * c.re + c.im * c.im := by
    rw [Zsqrtd.norm_def]; ring
  have hN : ((c.norm.natAbs : ℕ) : ℤ) = c.re * c.re + c.im * c.im := by
    rw [Int.natAbs_of_nonneg (by rw [hn]; positivity)]; exact hn
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le hre
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hx, hy] at hN
  have hN' : c.norm.natAbs = x * x + y * y := by exact_mod_cast hN
  refine ⟨x, y, ?_, ?_, ?_, ?_, hx, hy⟩
  · nlinarith
  · rw [hx, hy] at h1; exact_mod_cast h1
  · omega
  · omega

end QEG

theorem Conjectures.GaussianBeal.QuinticElevenGap : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    2 ^ 90 < max (N b ^ 5) (N c ^ 11) →
    2 ^ 8 * N c ^ 11 < N b ^ 5 →
    N b ≤ 134217727 →
    N c ≤ 1403 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    a ^ 3 + b ^ 5 ≠ c ^ 11) := by
  intro a b c
  dsimp only
  intro _ha _hb hc _hab _hac hbc _hH _hgap hB hC hsec
  obtain ⟨x, y, hx, hyx, hlo, hhi, hxr, hyi⟩ := QEG.cbox hc hC hsec
  exact G33.excluded hxr hyi (le_trans hB (by norm_num)) hc hbc
    (QEG.shutAll _ (List.mem_of_elem_eq_true (QEG.covers x hx y hyx hlo hhi)))
