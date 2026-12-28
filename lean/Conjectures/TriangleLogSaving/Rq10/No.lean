import Conjectures.TriangleLogSaving.Rq10.Block14
import Conjectures.TriangleLogSaving.Rq10.Block15
import Conjectures.TriangleLogSaving.Rq10.Block16
import Conjectures.TriangleLogSaving.Rq10.Block17
import Conjectures.TriangleLogSaving.Rq10.Block18
import Conjectures.TriangleLogSaving.Rq10.Block19
import Conjectures.TriangleLogSaving.Rq10.Block20
import Conjectures.TriangleLogSaving.Rq10.Block21
import Conjectures.TriangleLogSaving.Rq10.Block22
import Conjectures.TriangleLogSaving.Rq10.Block23
import Conjectures.TriangleLogSaving.Rq10.Block24
import Conjectures.TriangleLogSaving.Rq10.Block25
import Conjectures.TriangleLogSaving.Rq10.Block26
import Conjectures.TriangleLogSaving.Rq10.Block27
import Conjectures.TriangleLogSaving.Rq10.Block28
import Conjectures.TriangleLogSaving.Rq10.Block29
import Conjectures.TriangleLogSaving.Rq10.Block30
import Conjectures.TriangleLogSaving.Rq10.Block31
import Conjectures.TriangleLogSaving.Rq10.Block32
import Conjectures.TriangleLogSaving.Rq10.Block33
import Conjectures.TriangleLogSaving.Rq10.Block34
import Conjectures.TriangleLogSaving.Rq10.Block35
import Conjectures.TriangleLogSaving.Rq10.Block36
import Conjectures.TriangleLogSaving.Rq10.Block37
import Conjectures.TriangleLogSaving.Rq10.Block38
import Conjectures.TriangleLogSaving.Rq10.Block39
import Conjectures.TriangleLogSaving.Rq10.Block40
import Conjectures.TriangleLogSaving.Rq10.Block41
import Conjectures.TriangleLogSaving.Rq10.Block42
import Conjectures.TriangleLogSaving.Rq10.Block43
import Conjectures.TriangleLogSaving.Rq10.Block44
import Conjectures.TriangleLogSaving.Rq10.Block45
import Conjectures.TriangleLogSaving.Rq10.Block46
import Conjectures.TriangleLogSaving.Rq10.Block47
import Conjectures.TriangleLogSaving.Rq10.Block48
import Conjectures.TriangleLogSaving.Rq10.Block49
import Conjectures.TriangleLogSaving.Rq10.Block50
import Conjectures.TriangleLogSaving.Rq10.Block51
import Conjectures.TriangleLogSaving.Rq10.Block52
import Conjectures.TriangleLogSaving.Rq10.Block53
import Conjectures.TriangleLogSaving.Rq10.Block54
import Conjectures.TriangleLogSaving.Rq10.Block55
import Conjectures.TriangleLogSaving.Rq10.Block56
import Conjectures.TriangleLogSaving.Rq10.Block57
import Conjectures.TriangleLogSaving.Rq10.Block58
import Conjectures.TriangleLogSaving.Rq10.Block59
import Conjectures.TriangleLogSaving.Rq10.Block60
import Conjectures.TriangleLogSaving.Rq10.Block61
import Conjectures.TriangleLogSaving.Rq10.Block62
import Conjectures.TriangleLogSaving.Rq10.Block63
import Conjectures.TriangleLogSaving.Rq10.Block64
import Conjectures.TriangleLogSaving.Rq10.Block65
import Conjectures.TriangleLogSaving.Rq10.Block66
import Conjectures.TriangleLogSaving.Rq10.Block67
import Conjectures.TriangleLogSaving.Rq10.Block68
import Conjectures.TriangleLogSaving.Rq10.Block69
import Conjectures.TriangleLogSaving.Rq10.Block70
import Conjectures.TriangleLogSaving.Rq10.Block71
import Conjectures.TriangleLogSaving.Rq10.Block72
import Conjectures.TriangleLogSaving.Rq10.Block73
import Conjectures.TriangleLogSaving.Rq10.Block74
import Conjectures.TriangleLogSaving.Rq10.Block75
import Conjectures.TriangleLogSaving.Rq10.Block76
import Conjectures.TriangleLogSaving.Rq10.Block77
import Conjectures.TriangleLogSaving.Rq10.Positive
import Conjectures.TriangleLogSaving.Rq10.Exam

section
open Finset RQTenRefine
namespace RQTenData

def Sealed (L : List (ℕ × ℕ)) := ∀ p ∈ L, Cleared (frame p.2) 0
lemma emptySeal : Sealed [] := by simp [Sealed]

lemma appendSeal (m z : ℕ) {L : List (ℕ × ℕ)}
    (h : Cleared (frame z) 0) (tail : Sealed L) : Sealed ((m,z)::L) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact h
  exact tail _ hp

def required : DB :=
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x40)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x20)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x1) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x200)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x100) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x2) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x1000)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x400) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x10000)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x2000) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x800) (.tip 0x0))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x10)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x8) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x4000)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x2) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x1) (.tip 0x0)))))) (.fork (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x1000)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x2000) (.tip 0x0))))) (.fork (.fork (.fork (.fork (.tip 0x0) (.tip 0x8000)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x4) (.tip 0x0)))) (.fork (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x0) (.tip 0x0))) (.fork (.fork (.tip 0x0) (.tip 0x0)) (.fork (.tip 0x80) (.tip 0x0))))))))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma required_rows : ∀ j ∈ range 73,
    ∀ i ∈ [number.get j,nested.get j,third.get j],
      i ∈ RQTenPub.bSet ∪ pick (required.get j) ∧ i < 175 := by decide +kernel

def firstRows (s : Bool) : ℕ := if s then 0xcd8b05eb96ac56a94a84e992a4448d0a03e74e1b3464b96284c911203c70c16284880e182840608080 else 0xcd9305eb96ac56a94a84e992a4448501f3c74e1b3260b962a4c911203c68c16284880e182840608080

lemma prefix_read (z r : ℕ) (hr : r < 47) : rowNo (z % 2^329) r = rowNo z r := by
  unfold rowNo
  rw [show (128 : ℕ) = 2^7 from rfl]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : j < 7
  · have hk : 7*r+j < 329 := by omega
    simp [h,hk]
  simp [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma ordinary_rows : ∀ s : Bool, ∀ r ∈ range 47, rowNo (firstRows s) r < 73 ∧
    side s (rowNo (firstRows s) r) = true ∧ required.get (rowNo (firstRows s) r) = 0 := by
  decide +kernel

def acceptedAt (s : Bool) (p : ℕ × ℕ) (r : ℕ) :=
  rowNo p.2 r < 73 ∧ side s (rowNo p.2 r) = true ∧
    required.get (rowNo p.2 r) &&& p.1 = required.get (rowNo p.2 r)

def acceptedRows (s : Bool) (p : ℕ × ℕ) :=
  p.2 % 2^329 = firstRows s ∧ ∀ j ∈ range 4, acceptedAt s p (47+j)

lemma rowCheck {s : Bool} {p : ℕ × ℕ} (hp : acceptedRows s p) (r : ℕ) (hr : r < 51) :
    acceptedAt s p r := by
  by_cases h : r < 47
  · have eq : rowNo p.2 r = rowNo (firstRows s) r :=
      (prefix_read p.2 r h).symm.trans (congrArg (fun z => rowNo z r) hp.1)
    obtain ⟨a,b,c⟩ := ordinary_rows s r (mem_range.mpr h)
    unfold acceptedAt
    rw [eq]
    exact ⟨a,b,by simp only [c,Nat.zero_and]⟩
  have hx := hp.2 (r-47) (mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le (Nat.le_of_not_lt h)] at hx
  exact hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma ruled_out {s : Bool} {L : List (ℕ × ℕ)} (h : Sealed L)
    (ok : ∀ p ∈ L, acceptedRows s p) :
    ∀ m ∈ L.map Prod.fst, ¬Can s (pick m) := by
  intro m hm hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  obtain ⟨g,ht,hs⟩ := hc
  obtain ⟨σ,inj,hx,hl,cost⟩ := lower s ht hs
  refine RQTenRefine.root (h p hp) (consistent inj hx p.2 ?_)
  intro r hr
  obtain ⟨bound,sideok,small⟩ := rowCheck (ok p hp) r hr
  refine ⟨bound,woven_of s inj hx hl bound (complete s _ bound sideok) ?_⟩
  intro i hi
  obtain ⟨hi',hi''⟩ := required_rows _ (mem_range.mpr bound) i hi
  refine cost i ?_ hi''
  rcases mem_union.mp hi' with hb|hj
  · exact mem_union.mpr (Or.inl hb)
  exact mem_union.mpr (Or.inr (pick_mono small hj))

lemma appendOK {s : Bool} {xs ys : List (ℕ × ℕ)} (hx : ∀ p ∈ xs, acceptedRows s p)
    (hy : ∀ p ∈ ys, acceptedRows s p) : ∀ p ∈ xs ++ ys, acceptedRows s p := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hx p) (hy p)

def ban0_0 : List (ℕ × ℕ) := [(8465,mode0_8465), (8528,mode0_8528), (98372,mode0_98372)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ban0_0ok : ∀ p ∈ ban0_0, acceptedRows false p := by
  unfold acceptedRows acceptedAt
  decide +kernel
def bans0 : List (ℕ × ℕ) := ban0_0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma allSealed0 : Sealed bans0 :=
  (appendSeal 8465 mode0_8465 closed0_8465
  (appendSeal 8528 mode0_8528 closed0_8528
  (appendSeal 98372 mode0_98372 closed0_98372
  emptySeal)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma negative0 : ∀ m ∈ denied0, ¬Can false (pick m) :=
  ruled_out allSealed0 ban0_0ok
def ban10_0 : List (ℕ × ℕ) := [(15,mode10_15), (29,mode10_29), (39,mode10_39), (45,mode10_45), (53,mode10_53), (57,mode10_57), (77,mode10_77), (85,mode10_85), (89,mode10_89), (92,mode10_92), (101,mode10_101), (105,mode10_105), (108,mode10_108), (113,mode10_113), (120,mode10_120), (141,mode10_141), (153,mode10_153), (269,mode10_269), (325,mode10_325), (332,mode10_332), (353,mode10_353), (389,mode10_389), (393,mode10_393), (417,mode10_417), (537,mode10_537), (1031,mode10_1031), (1037,mode10_1037), (1045,mode10_1045), (1061,mode10_1061), (1091,mode10_1091), (1105,mode10_1105), (1285,mode10_1285), (1292,mode10_1292), (1297,mode10_1297), (1541,mode10_1541), (2059,mode10_2059), (2061,mode10_2061), (2069,mode10_2069), (2073,mode10_2073), (2085,mode10_2085), (2086,mode10_2086), (2097,mode10_2097), (2100,mode10_2100), (2129,mode10_2129), (2132,mode10_2132), (2136,mode10_2136), (2145,mode10_2145), (2193,mode10_2193), (2309,mode10_2309), (2313,mode10_2313), (2321,mode10_2321), (2324,mode10_2324), (2328,mode10_2328), (2337,mode10_2337), (2384,mode10_2384), (2565,mode10_2565), (3077,mode10_3077), (3081,mode10_3081), (3344,mode10_3344), (4109,mode10_4109), (4117,mode10_4117), (4121,mode10_4121), (4133,mode10_4133), (4145,mode10_4145), (4177,mode10_4177), (4357,mode10_4357), (6168,mode10_6168), (6416,mode10_6416), (6464,mode10_6464), (8199,mode10_8199)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ban10_0ok : ∀ p ∈ ban10_0, acceptedRows true p := by
  unfold acceptedRows acceptedAt
  decide +kernel
def ban10_1 : List (ℕ × ℕ) := [(8205,mode10_8205), (8213,mode10_8213), (8217,mode10_8217), (8220,mode10_8220), (8236,mode10_8236), (8262,mode10_8262), (8265,mode10_8265), (8289,mode10_8289), (8329,mode10_8329), (8451,mode10_8451), (8481,mode10_8481), (8513,mode10_8513), (8544,mode10_8544), (9221,mode10_9221), (9281,mode10_9281), (10245,mode10_10245), (10249,mode10_10249), (10252,mode10_10252), (10260,mode10_10260), (10273,mode10_10273), (10312,mode10_10312), (10320,mode10_10320), (10504,mode10_10504), (12297,mode10_12297), (16391,mode10_16391), (16397,mode10_16397), (16405,mode10_16405), (16409,mode10_16409), (16421,mode10_16421), (16453,mode10_16453), (16468,mode10_16468), (16769,mode10_16769), (16901,mode10_16901), (17413,mode10_17413), (18437,mode10_18437), (18452,mode10_18452), (18576,mode10_18576), (18592,mode10_18592), (19488,mode10_19488), (20545,mode10_20545), (22656,mode10_22656), (26628,mode10_26628), (32775,mode10_32775), (32781,mode10_32781), (32789,mode10_32789), (32793,mode10_32793), (32805,mode10_32805), (32841,mode10_32841), (33027,mode10_33027), (33029,mode10_33029), (33030,mode10_33030), (33033,mode10_33033), (33041,mode10_33041), (33089,mode10_33089), (33092,mode10_33092), (34819,mode10_34819), (34833,mode10_34833), (34836,mode10_34836), (34840,mode10_34840), (34864,mode10_34864), (34881,mode10_34881), (34896,mode10_34896), (34912,mode10_34912), (34952,mode10_34952), (35076,mode10_35076), (35080,mode10_35080), (35088,mode10_35088), (35200,mode10_35200), (35344,mode10_35344), (35848,mode10_35848)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ban10_1ok : ∀ p ∈ ban10_1, acceptedRows true p := by
  unfold acceptedRows acceptedAt
  decide +kernel
def ban10_2 : List (ℕ × ℕ) := [(40965,mode10_40965), (40969,mode10_40969), (40972,mode10_40972), (41000,mode10_41000), (41040,mode10_41040), (41220,mode10_41220), (43016,mode10_43016), (49161,mode10_49161), (51204,mode10_51204), (51208,mode10_51208), (55296,mode10_55296), (65549,mode10_65549), (65557,mode10_65557), (65561,mode10_65561), (65573,mode10_65573), (65580,mode10_65580), (65605,mode10_65605), (65609,mode10_65609), (65617,mode10_65617), (65633,mode10_65633), (65681,mode10_65681), (65729,mode10_65729), (65797,mode10_65797), (65801,mode10_65801), (65802,mode10_65802), (65857,mode10_65857), (65860,mode10_65860), (65864,mode10_65864), (66053,mode10_66053), (66113,mode10_66113), (66625,mode10_66625), (66880,mode10_66880), (67589,mode10_67589), (67601,mode10_67601), (67604,mode10_67604), (67608,mode10_67608), (67620,mode10_67620), (67656,mode10_67656), (67680,mode10_67680), (67720,mode10_67720), (67848,mode10_67848), (67904,mode10_67904), (69637,mode10_69637), (69652,mode10_69652), (69697,mode10_69697), (71744,mode10_71744), (73733,mode10_73733), (73737,mode10_73737), (73764,mode10_73764), (73793,mode10_73793), (73860,mode10_73860), (73988,mode10_73988), (75777,mode10_75777), (75784,mode10_75784), (76032,mode10_76032), (81925,mode10_81925), (81937,mode10_81937), (81985,mode10_81985), (81992,mode10_81992), (84224,mode10_84224), (92160,mode10_92160), (98309,mode10_98309), (98321,mode10_98321), (98328,mode10_98328), (98337,mode10_98337), (98369,mode10_98369), (100360,mode10_100360), (100368,mode10_100368), (114696,mode10_114696), (114944,mode10_114944)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma ban10_2ok : ∀ p ∈ ban10_2, acceptedRows true p := by
  unfold acceptedRows acceptedAt
  decide +kernel
def bans10 : List (ℕ × ℕ) := ban10_0 ++ ban10_1 ++ ban10_2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma allSealed10 : Sealed bans10 :=
  (appendSeal 15 mode10_15 closed10_15
  (appendSeal 29 mode10_29 closed10_29
  (appendSeal 39 mode10_39 closed10_39
  (appendSeal 45 mode10_45 closed10_45
  (appendSeal 53 mode10_53 closed10_53
  (appendSeal 57 mode10_57 closed10_57
  (appendSeal 77 mode10_77 closed10_77
  (appendSeal 85 mode10_85 closed10_85
  (appendSeal 89 mode10_89 closed10_89
  (appendSeal 92 mode10_92 closed10_92
  (appendSeal 101 mode10_101 closed10_101
  (appendSeal 105 mode10_105 closed10_105
  (appendSeal 108 mode10_108 closed10_108
  (appendSeal 113 mode10_113 closed10_113
  (appendSeal 120 mode10_120 closed10_120
  (appendSeal 141 mode10_141 closed10_141
  (appendSeal 153 mode10_153 closed10_153
  (appendSeal 269 mode10_269 closed10_269
  (appendSeal 325 mode10_325 closed10_325
  (appendSeal 332 mode10_332 closed10_332
  (appendSeal 353 mode10_353 closed10_353
  (appendSeal 389 mode10_389 closed10_389
  (appendSeal 393 mode10_393 closed10_393
  (appendSeal 417 mode10_417 closed10_417
  (appendSeal 537 mode10_537 closed10_537
  (appendSeal 1031 mode10_1031 closed10_1031
  (appendSeal 1037 mode10_1037 closed10_1037
  (appendSeal 1045 mode10_1045 closed10_1045
  (appendSeal 1061 mode10_1061 closed10_1061
  (appendSeal 1091 mode10_1091 closed10_1091
  (appendSeal 1105 mode10_1105 closed10_1105
  (appendSeal 1285 mode10_1285 closed10_1285
  (appendSeal 1292 mode10_1292 closed10_1292
  (appendSeal 1297 mode10_1297 closed10_1297
  (appendSeal 1541 mode10_1541 closed10_1541
  (appendSeal 2059 mode10_2059 closed10_2059
  (appendSeal 2061 mode10_2061 closed10_2061
  (appendSeal 2069 mode10_2069 closed10_2069
  (appendSeal 2073 mode10_2073 closed10_2073
  (appendSeal 2085 mode10_2085 closed10_2085
  (appendSeal 2086 mode10_2086 closed10_2086
  (appendSeal 2097 mode10_2097 closed10_2097
  (appendSeal 2100 mode10_2100 closed10_2100
  (appendSeal 2129 mode10_2129 closed10_2129
  (appendSeal 2132 mode10_2132 closed10_2132
  (appendSeal 2136 mode10_2136 closed10_2136
  (appendSeal 2145 mode10_2145 closed10_2145
  (appendSeal 2193 mode10_2193 closed10_2193
  (appendSeal 2309 mode10_2309 closed10_2309
  (appendSeal 2313 mode10_2313 closed10_2313
  (appendSeal 2321 mode10_2321 closed10_2321
  (appendSeal 2324 mode10_2324 closed10_2324
  (appendSeal 2328 mode10_2328 closed10_2328
  (appendSeal 2337 mode10_2337 closed10_2337
  (appendSeal 2384 mode10_2384 closed10_2384
  (appendSeal 2565 mode10_2565 closed10_2565
  (appendSeal 3077 mode10_3077 closed10_3077
  (appendSeal 3081 mode10_3081 closed10_3081
  (appendSeal 3344 mode10_3344 closed10_3344
  (appendSeal 4109 mode10_4109 closed10_4109
  (appendSeal 4117 mode10_4117 closed10_4117
  (appendSeal 4121 mode10_4121 closed10_4121
  (appendSeal 4133 mode10_4133 closed10_4133
  (appendSeal 4145 mode10_4145 closed10_4145
  (appendSeal 4177 mode10_4177 closed10_4177
  (appendSeal 4357 mode10_4357 closed10_4357
  (appendSeal 6168 mode10_6168 closed10_6168
  (appendSeal 6416 mode10_6416 closed10_6416
  (appendSeal 6464 mode10_6464 closed10_6464
  (appendSeal 8199 mode10_8199 closed10_8199
  (appendSeal 8205 mode10_8205 closed10_8205
  (appendSeal 8213 mode10_8213 closed10_8213
  (appendSeal 8217 mode10_8217 closed10_8217
  (appendSeal 8220 mode10_8220 closed10_8220
  (appendSeal 8236 mode10_8236 closed10_8236
  (appendSeal 8262 mode10_8262 closed10_8262
  (appendSeal 8265 mode10_8265 closed10_8265
  (appendSeal 8289 mode10_8289 closed10_8289
  (appendSeal 8329 mode10_8329 closed10_8329
  (appendSeal 8451 mode10_8451 closed10_8451
  (appendSeal 8481 mode10_8481 closed10_8481
  (appendSeal 8513 mode10_8513 closed10_8513
  (appendSeal 8544 mode10_8544 closed10_8544
  (appendSeal 9221 mode10_9221 closed10_9221
  (appendSeal 9281 mode10_9281 closed10_9281
  (appendSeal 10245 mode10_10245 closed10_10245
  (appendSeal 10249 mode10_10249 closed10_10249
  (appendSeal 10252 mode10_10252 closed10_10252
  (appendSeal 10260 mode10_10260 closed10_10260
  (appendSeal 10273 mode10_10273 closed10_10273
  (appendSeal 10312 mode10_10312 closed10_10312
  (appendSeal 10320 mode10_10320 closed10_10320
  (appendSeal 10504 mode10_10504 closed10_10504
  (appendSeal 12297 mode10_12297 closed10_12297
  (appendSeal 16391 mode10_16391 closed10_16391
  (appendSeal 16397 mode10_16397 closed10_16397
  (appendSeal 16405 mode10_16405 closed10_16405
  (appendSeal 16409 mode10_16409 closed10_16409
  (appendSeal 16421 mode10_16421 closed10_16421
  (appendSeal 16453 mode10_16453 closed10_16453
  (appendSeal 16468 mode10_16468 closed10_16468
  (appendSeal 16769 mode10_16769 closed10_16769
  (appendSeal 16901 mode10_16901 closed10_16901
  (appendSeal 17413 mode10_17413 closed10_17413
  (appendSeal 18437 mode10_18437 closed10_18437
  (appendSeal 18452 mode10_18452 closed10_18452
  (appendSeal 18576 mode10_18576 closed10_18576
  (appendSeal 18592 mode10_18592 closed10_18592
  (appendSeal 19488 mode10_19488 closed10_19488
  (appendSeal 20545 mode10_20545 closed10_20545
  (appendSeal 22656 mode10_22656 closed10_22656
  (appendSeal 26628 mode10_26628 closed10_26628
  (appendSeal 32775 mode10_32775 closed10_32775
  (appendSeal 32781 mode10_32781 closed10_32781
  (appendSeal 32789 mode10_32789 closed10_32789
  (appendSeal 32793 mode10_32793 closed10_32793
  (appendSeal 32805 mode10_32805 closed10_32805
  (appendSeal 32841 mode10_32841 closed10_32841
  (appendSeal 33027 mode10_33027 closed10_33027
  (appendSeal 33029 mode10_33029 closed10_33029
  (appendSeal 33030 mode10_33030 closed10_33030
  (appendSeal 33033 mode10_33033 closed10_33033
  (appendSeal 33041 mode10_33041 closed10_33041
  (appendSeal 33089 mode10_33089 closed10_33089
  (appendSeal 33092 mode10_33092 closed10_33092
  (appendSeal 34819 mode10_34819 closed10_34819
  (appendSeal 34833 mode10_34833 closed10_34833
  (appendSeal 34836 mode10_34836 closed10_34836
  (appendSeal 34840 mode10_34840 closed10_34840
  (appendSeal 34864 mode10_34864 closed10_34864
  (appendSeal 34881 mode10_34881 closed10_34881
  (appendSeal 34896 mode10_34896 closed10_34896
  (appendSeal 34912 mode10_34912 closed10_34912
  (appendSeal 34952 mode10_34952 closed10_34952
  (appendSeal 35076 mode10_35076 closed10_35076
  (appendSeal 35080 mode10_35080 closed10_35080
  (appendSeal 35088 mode10_35088 closed10_35088
  (appendSeal 35200 mode10_35200 closed10_35200
  (appendSeal 35344 mode10_35344 closed10_35344
  (appendSeal 35848 mode10_35848 closed10_35848
  (appendSeal 40965 mode10_40965 closed10_40965
  (appendSeal 40969 mode10_40969 closed10_40969
  (appendSeal 40972 mode10_40972 closed10_40972
  (appendSeal 41000 mode10_41000 closed10_41000
  (appendSeal 41040 mode10_41040 closed10_41040
  (appendSeal 41220 mode10_41220 closed10_41220
  (appendSeal 43016 mode10_43016 closed10_43016
  (appendSeal 49161 mode10_49161 closed10_49161
  (appendSeal 51204 mode10_51204 closed10_51204
  (appendSeal 51208 mode10_51208 closed10_51208
  (appendSeal 55296 mode10_55296 closed10_55296
  (appendSeal 65549 mode10_65549 closed10_65549
  (appendSeal 65557 mode10_65557 closed10_65557
  (appendSeal 65561 mode10_65561 closed10_65561
  (appendSeal 65573 mode10_65573 closed10_65573
  (appendSeal 65580 mode10_65580 closed10_65580
  (appendSeal 65605 mode10_65605 closed10_65605
  (appendSeal 65609 mode10_65609 closed10_65609
  (appendSeal 65617 mode10_65617 closed10_65617
  (appendSeal 65633 mode10_65633 closed10_65633
  (appendSeal 65681 mode10_65681 closed10_65681
  (appendSeal 65729 mode10_65729 closed10_65729
  (appendSeal 65797 mode10_65797 closed10_65797
  (appendSeal 65801 mode10_65801 closed10_65801
  (appendSeal 65802 mode10_65802 closed10_65802
  (appendSeal 65857 mode10_65857 closed10_65857
  (appendSeal 65860 mode10_65860 closed10_65860
  (appendSeal 65864 mode10_65864 closed10_65864
  (appendSeal 66053 mode10_66053 closed10_66053
  (appendSeal 66113 mode10_66113 closed10_66113
  (appendSeal 66625 mode10_66625 closed10_66625
  (appendSeal 66880 mode10_66880 closed10_66880
  (appendSeal 67589 mode10_67589 closed10_67589
  (appendSeal 67601 mode10_67601 closed10_67601
  (appendSeal 67604 mode10_67604 closed10_67604
  (appendSeal 67608 mode10_67608 closed10_67608
  (appendSeal 67620 mode10_67620 closed10_67620
  (appendSeal 67656 mode10_67656 closed10_67656
  (appendSeal 67680 mode10_67680 closed10_67680
  (appendSeal 67720 mode10_67720 closed10_67720
  (appendSeal 67848 mode10_67848 closed10_67848
  (appendSeal 67904 mode10_67904 closed10_67904
  (appendSeal 69637 mode10_69637 closed10_69637
  (appendSeal 69652 mode10_69652 closed10_69652
  (appendSeal 69697 mode10_69697 closed10_69697
  (appendSeal 71744 mode10_71744 closed10_71744
  (appendSeal 73733 mode10_73733 closed10_73733
  (appendSeal 73737 mode10_73737 closed10_73737
  (appendSeal 73764 mode10_73764 closed10_73764
  (appendSeal 73793 mode10_73793 closed10_73793
  (appendSeal 73860 mode10_73860 closed10_73860
  (appendSeal 73988 mode10_73988 closed10_73988
  (appendSeal 75777 mode10_75777 closed10_75777
  (appendSeal 75784 mode10_75784 closed10_75784
  (appendSeal 76032 mode10_76032 closed10_76032
  (appendSeal 81925 mode10_81925 closed10_81925
  (appendSeal 81937 mode10_81937 closed10_81937
  (appendSeal 81985 mode10_81985 closed10_81985
  (appendSeal 81992 mode10_81992 closed10_81992
  (appendSeal 84224 mode10_84224 closed10_84224
  (appendSeal 92160 mode10_92160 closed10_92160
  (appendSeal 98309 mode10_98309 closed10_98309
  (appendSeal 98321 mode10_98321 closed10_98321
  (appendSeal 98328 mode10_98328 closed10_98328
  (appendSeal 98337 mode10_98337 closed10_98337
  (appendSeal 98369 mode10_98369 closed10_98369
  (appendSeal 100360 mode10_100360 closed10_100360
  (appendSeal 100368 mode10_100368 closed10_100368
  (appendSeal 114696 mode10_114696 closed10_114696
  (appendSeal 114944 mode10_114944 closed10_114944
  emptySeal))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma negative10 : ∀ m ∈ denied10, ¬Can true (pick m) :=
  ruled_out allSealed10 (appendOK (appendOK ban10_0ok ban10_1ok) ban10_2ok)
end RQTenData
end
