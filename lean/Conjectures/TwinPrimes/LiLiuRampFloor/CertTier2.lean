import Mathlib
import Conjectures.TwinPrimes.LiLiuRampFloor.SwarSieve
import Conjectures.TwinPrimes.LiLiuRampFloor.PrimesBase

/-! Certified twin-prime ramp lower bound on [2048, 8192) with block width W = 64. -/

open TwinRamp.Sieve TwinRamp.PrimesBase
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace TwinRamp.CertTier2

private def ps : List Nat := psUpTo 130
private def ds : List Nat := [1,3,5,7,11,13,15,17,19]
private def prefs_0 : List (List Nat) := [
  [0,0,0,0,0,0,0,0,0],
  [9,3,3,1,1,0,2,1,1],
  [17,8,6,2,2,1,4,1,1],
  [24,12,8,3,2,2,5,1,2],
  [33,17,11,5,3,3,6,2,3],
  [41,20,12,6,4,4,6,2,3],
  [51,24,15,8,4,5,7,2,4],
  [58,27,16,9,5,5,8,2,4],
  [66,32,18,10,6,5,9,3,4],
  [72,34,19,11,6,5,10,3,4],
  [81,39,22,11,7,6,11,4,5],
  [92,45,24,14,8,8,12,4,5],
  [100,49,26,16,9,9,13,5,7],
  [108,52,28,19,9,10,14,6,7],
  [115,54,29,21,9,11,14,7,7],
  [122,57,31,22,11,12,15,7,7],
  [130,62,32,22,13,12,15,8,8],
  [136,65,33,22,14,13,15,9,8],
  [143,69,34,23,14,13,16,9,8],
  [152,73,36,24,15,14,17,9,9],
  [159,78,38,25,15,15,18,10,10],
  [169,83,40,25,16,16,20,11,11],
  [173,84,42,27,16,16,21,12,11],
  [182,90,43,29,17,17,22,13,11],
  [193,96,45,31,18,18,23,13,11],
  [201,101,49,33,19,18,25,13,11],
  [209,105,50,36,19,19,26,13,11],
  [216,109,51,36,20,19,27,13,11],
  [223,111,55,36,21,20,29,14,12],
  [230,115,57,36,22,20,30,14,12],
  [240,120,59,38,23,21,31,14,13],
  [248,123,61,38,24,22,32,15,14],
  [255,126,63,41,26,23,33,15,14],
  [264,131,65,41,26,23,34,16,15],
  [269,134,65,43,27,23,34,16,15],
  [279,138,69,44,27,23,36,17,16],
  [285,141,69,45,27,24,36,17,17],
  [291,143,71,46,28,24,37,17,17],
  [298,146,73,47,28,25,38,17,18],
  [306,150,77,48,29,26,40,17,18]]
private def prefs_1 : List (List Nat) := [
  [314,156,79,50,29,27,41,17,18],
  [322,161,81,51,30,28,42,18,18],
  [330,163,85,52,31,29,43,19,20],
  [337,166,87,54,32,29,44,19,20],
  [342,170,88,54,32,29,45,19,20],
  [348,172,89,56,33,29,46,20,21],
  [358,177,92,57,34,30,47,20,22],
  [367,181,95,58,35,31,49,20,22],
  [376,187,96,61,36,33,50,21,22],
  [381,189,97,62,37,33,50,21,23],
  [388,193,98,63,37,34,51,21,23],
  [395,194,100,64,37,34,51,21,24],
  [399,196,102,64,38,34,52,21,24],
  [409,201,104,66,39,36,53,22,25],
  [418,205,107,67,40,37,55,22,25],
  [425,209,108,70,41,37,56,23,26],
  [430,212,110,71,41,37,57,24,26],
  [441,218,113,73,42,38,59,26,27],
  [448,222,114,74,42,38,60,26,28],
  [455,225,116,75,42,39,60,26,28],
  [466,231,117,77,44,40,60,26,29],
  [471,232,119,78,45,41,61,27,29],
  [476,234,120,79,45,41,62,27,29],
  [484,239,123,81,46,42,64,28,29],
  [492,242,126,81,46,43,65,29,29],
  [498,245,129,82,46,45,66,30,30],
  [507,250,130,84,47,45,66,31,31],
  [515,252,131,85,49,47,66,31,32],
  [525,259,134,87,51,47,68,32,32],
  [529,262,134,87,51,47,68,32,32],
  [534,264,135,88,52,47,68,32,32],
  [543,269,137,90,52,48,69,33,33],
  [548,272,138,91,53,48,69,33,33],
  [558,278,140,91,54,49,71,34,33],
  [564,281,142,92,55,49,73,35,34],
  [572,285,146,93,56,50,75,35,34],
  [580,288,148,94,56,50,76,36,35],
  [587,291,148,95,58,50,76,37,36],
  [596,295,150,98,60,50,76,38,36],
  [601,297,152,99,60,51,76,38,36]]
private def prefs_2 : List (List Nat) := [
  [607,299,152,100,61,52,76,39,36],
  [615,303,154,102,61,54,77,39,36],
  [620,305,157,103,62,54,78,39,37],
  [628,310,158,103,62,54,79,39,38],
  [632,314,159,105,62,55,80,40,38],
  [639,316,160,106,62,55,80,40,38],
  [649,320,161,108,63,56,80,41,39],
  [658,324,164,109,64,58,82,41,39],
  [664,327,166,111,66,58,82,41,39],
  [673,333,168,112,67,59,83,42,39],
  [678,336,170,113,68,60,84,42,39],
  [684,337,172,114,69,60,84,42,39],
  [693,341,175,116,70,60,86,42,40],
  [698,344,177,116,71,61,88,43,40],
  [704,348,178,116,73,61,89,44,40],
  [713,350,180,118,73,62,89,44,41],
  [719,354,180,119,74,62,89,44,41],
  [726,357,182,121,75,62,90,46,41],
  [735,363,185,122,75,62,92,47,42],
  [740,366,187,124,76,62,93,47,43],
  [748,370,189,126,76,62,94,48,43],
  [751,372,189,127,77,63,94,48,43],
  [759,376,193,128,77,65,95,48,43],
  [766,380,194,129,77,65,96,48,43],
  [775,384,196,130,79,66,96,48,44],
  [784,390,198,132,79,67,97,50,45],
  [791,393,200,133,80,67,98,51,45],
  [799,397,202,135,80,67,100,51,45],
  [804,400,204,137,81,68,101,52,45],
  [812,404,206,138,83,69,102,52,45],
  [818,407,207,139,84,70,103,53,45],
  [825,413,209,141,84,71,105,54,46],
  [833,417,211,143,85,71,105,55,46],
  [839,419,211,143,86,72,105,55,46],
  [848,423,215,144,88,74,107,55,46],
  [854,427,216,145,89,76,108,55,47],
  [864,431,219,146,89,76,110,57,47],
  [871,432,221,148,90,76,110,57,48],
  [875,433,221,149,90,76,110,57,48],
  [884,440,224,150,92,77,112,57,49]]
private def prefs_3 : List (List Nat) := [
  [890,443,224,152,93,77,112,57,49],
  [899,448,226,154,94,78,113,58,49],
  [906,451,228,155,94,79,113,58,49],
  [913,456,229,155,95,79,114,58,50],
  [920,460,231,157,96,79,115,58,51],
  [924,462,231,157,96,79,115,58,51],
  [933,466,233,158,96,80,116,59,51],
  [940,468,235,160,97,81,116,59,52],
  [945,469,237,161,97,82,116,60,52],
  [955,473,241,163,97,82,119,60,52],
  [962,476,244,164,97,83,120,60,52],
  [967,479,244,164,97,83,120,60,54],
  [974,482,247,166,98,84,121,62,54],
  [980,485,248,166,98,84,122,62,54],
  [986,487,249,167,99,85,122,63,54],
  [994,493,250,169,100,85,123,64,55],
  [1001,496,252,170,101,86,124,65,56],
  [1006,499,253,172,102,86,125,65,57],
  [1013,503,254,172,102,87,125,66,58],
  [1020,507,256,174,102,87,126,66,58],
  [1027,510,259,174,103,88,127,66,58],
  [1033,513,259,174,103,88,127,66,58],
  [1040,517,262,175,104,90,129,66,59],
  [1047,521,263,177,104,90,130,66,59],
  [1053,524,265,178,105,91,130,66,59],
  [1060,528,266,179,107,92,130,66,59],
  [1065,531,268,179,108,92,132,66,59],
  [1072,533,271,180,108,93,133,66,59],
  [1080,537,273,181,109,94,134,66,59],
  [1084,539,273,182,109,94,134,66,59],
  [1090,542,275,183,109,95,135,66,59],
  [1096,545,275,184,109,95,135,67,59],
  [1100,548,276,184,109,95,136,67,59],
  [1112,553,279,187,111,96,137,69,59],
  [1117,555,281,188,112,97,138,69,59],
  [1125,559,284,189,113,97,140,69,59],
  [1131,561,284,189,113,98,140,69,60],
  [1137,565,286,190,114,99,142,69,60],
  [1146,568,288,193,115,100,142,70,61],
  [1151,570,290,193,116,100,143,70,61]]
private def prefs_4 : List (List Nat) := [
  [1160,573,292,196,118,100,144,70,62],
  [1166,576,294,196,119,100,145,72,63],
  [1173,580,296,197,120,101,146,73,63],
  [1180,584,298,200,120,101,147,73,63],
  [1189,588,299,200,121,103,147,74,63],
  [1196,594,301,201,121,104,149,74,63],
  [1205,597,303,203,123,105,150,74,64],
  [1210,600,305,205,124,105,151,75,64],
  [1217,605,307,205,125,105,152,76,64],
  [1223,609,309,206,125,106,154,76,65],
  [1231,612,311,207,126,107,154,76,66],
  [1238,615,314,209,127,108,155,76,66],
  [1246,618,317,209,128,109,157,78,66],
  [1251,621,320,210,129,110,159,78,66],
  [1260,626,322,211,130,110,160,78,67],
  [1265,627,322,211,131,111,160,79,68],
  [1271,632,322,213,132,112,160,80,68],
  [1277,634,323,213,132,112,160,80,68],
  [1283,638,323,214,132,112,160,81,68],
  [1291,640,324,215,133,112,160,81,69],
  [1296,643,327,215,133,112,161,82,69],
  [1302,646,328,217,134,112,161,82,69],
  [1310,651,330,218,136,113,163,83,69],
  [1319,655,331,220,137,113,164,84,70],
  [1324,657,332,221,138,113,164,84,70],
  [1332,660,334,222,138,113,165,84,70],
  [1339,663,337,224,139,114,167,85,70],
  [1345,666,338,225,139,115,168,85,71],
  [1350,668,339,226,139,116,168,86,71],
  [1355,671,341,226,139,116,170,86,71],
  [1362,674,343,228,140,117,171,87,72],
  [1366,676,344,229,142,117,171,87,72],
  [1372,679,347,230,142,117,173,87,72],
  [1377,682,347,232,142,118,173,87,72],
  [1387,689,348,233,143,118,173,88,73],
  [1391,691,349,233,143,119,174,88,73],
  [1400,695,352,235,144,119,176,89,74],
  [1407,698,355,237,145,119,178,89,74],
  [1413,700,357,237,146,119,180,90,74],
  [1424,704,360,238,147,121,180,92,75]]
private def prefs_5 : List (List Nat) := [
  [1430,707,362,239,147,122,180,92,75],
  [1437,710,362,240,147,122,180,92,75],
  [1444,713,363,242,149,122,181,92,76],
  [1448,716,365,243,150,123,183,92,76],
  [1455,719,368,244,151,124,184,93,76],
  [1462,721,368,245,151,124,184,93,76],
  [1468,725,370,245,151,124,185,93,77],
  [1477,730,372,245,153,124,185,93,77],
  [1485,735,373,247,154,125,186,94,78],
  [1492,738,376,249,154,126,187,95,78],
  [1499,741,378,250,154,126,187,96,78],
  [1505,744,379,250,156,126,188,96,78],
  [1511,748,380,252,157,127,189,96,79],
  [1521,754,381,255,158,127,190,96,79],
  [1527,757,383,256,159,127,191,96,79],
  [1535,758,385,257,160,128,191,97,81],
  [1539,761,386,257,160,128,192,98,81],
  [1548,767,388,259,160,129,193,98,82],
  [1553,770,389,260,162,129,194,98,82],
  [1559,773,391,262,162,130,196,99,82],
  [1568,776,393,263,164,130,196,100,83],
  [1573,779,394,264,164,131,197,100,83],
  [1580,781,397,266,165,131,197,100,83],
  [1584,783,398,268,166,131,198,102,84],
  [1591,788,400,268,167,132,200,103,84]]
private def prefs : List (List Nat) := prefs_0 ++ prefs_1 ++ prefs_2 ++ prefs_3 ++ prefs_4 ++ prefs_5

private theorem ds_nodup : ds.Nodup := by decide +kernel

private theorem ds_odd : ∀ d ∈ ds, Odd d := by
  intro d hd
  have h : ds.all (fun x => x % 2 == 1) = true := by decide +kernel
  exact Nat.odd_iff.mpr (beq_iff_eq.mp ((List.all_eq_true.mp h) d hd))

private theorem ds_bounds : ∀ d ∈ ds, 1 ≤ d ∧ d < 1024 := by
  intro d hd
  have h : ds.all (fun x => decide (1 ≤ x ∧ x < 1024)) = true := by decide +kernel
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp h) d hd)

private theorem ds_cov : ∀ d : Nat, 1 ≤ d → d ^ 3 < 8192 → Odd d → Squarefree d → d ∈ ds := by
  intro d hd1 hdc hodd hsq
  have hdm : d ≤ 20 := by
    by_contra h; push Not at h
    have : (21) ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hck : ∀ x ∈ List.range 21,
      1 ≤ x → x % 2 = 1 → muFast x ≠ 0 → x ∈ ds := by decide +kernel
  have hmu : muFast d ≠ 0 := by
    rw [muFast_eq hd1 (by omega)]
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
  exact hck d (List.mem_range.mpr (by omega)) hd1 (Nat.odd_iff.mp hodd) hmu

private theorem ds_pos : ∀ d ∈ ds, ∀ b, 32 ≤ b → b < 128 → d ^ 3 ≤ b * 64 →
    3 * logHi d ≤ logLo (b * 64) := by
  intro d hd b hbl hbu hdc
  have hbck : (List.range 96).all (fun i => ds.all (fun x =>
      decide (x ^ 3 ≤ (32 + i) * 64 → 3 * logHi x ≤ logLo ((32 + i) * 64)))) = true := by
    decide +kernel
  have hbi := (List.all_eq_true.mp hbck) (b - 32) (List.mem_range.mpr (by omega))
  have hxi := (List.all_eq_true.mp hbi) d hd
  have hEq : 32 + (b - 32) = b := by omega
  have hxi' := (decide_eq_true_eq.mp hxi) (by rwa [hEq])
  rwa [hEq] at hxi'


private theorem pfx_ok_0 :
    checkPrefix 32 ps ds 32 (prefs.getD 0 []) ((prefs.drop 1).take 16) = true := by
  decide +kernel

private theorem pfx_ok_1 :
    checkPrefix 32 ps ds 48 (prefs.getD 16 []) ((prefs.drop 17).take 16) = true := by
  decide +kernel

private theorem pfx_ok_2 :
    checkPrefix 32 ps ds 64 (prefs.getD 32 []) ((prefs.drop 33).take 16) = true := by
  decide +kernel

private theorem pfx_ok_3 :
    checkPrefix 32 ps ds 80 (prefs.getD 48 []) ((prefs.drop 49).take 16) = true := by
  decide +kernel

private theorem pfx_ok_4 :
    checkPrefix 32 ps ds 96 (prefs.getD 64 []) ((prefs.drop 65).take 16) = true := by
  decide +kernel

private theorem pfx_ok_5 :
    checkPrefix 32 ps ds 112 (prefs.getD 80 []) ((prefs.drop 81).take 16) = true := by
  decide +kernel

private theorem pfx_ok_6 :
    checkPrefix 32 ps ds 128 (prefs.getD 96 []) ((prefs.drop 97).take 16) = true := by
  decide +kernel

private theorem pfx_ok_7 :
    checkPrefix 32 ps ds 144 (prefs.getD 112 []) ((prefs.drop 113).take 16) = true := by
  decide +kernel

private theorem pfx_ok_8 :
    checkPrefix 32 ps ds 160 (prefs.getD 128 []) ((prefs.drop 129).take 16) = true := by
  decide +kernel

private theorem pfx_ok_9 :
    checkPrefix 32 ps ds 176 (prefs.getD 144 []) ((prefs.drop 145).take 16) = true := by
  decide +kernel

private theorem pfx_ok_10 :
    checkPrefix 32 ps ds 192 (prefs.getD 160 []) ((prefs.drop 161).take 16) = true := by
  decide +kernel

private theorem pfx_ok_11 :
    checkPrefix 32 ps ds 208 (prefs.getD 176 []) ((prefs.drop 177).take 16) = true := by
  decide +kernel

private theorem pfx_ok_12 :
    checkPrefix 32 ps ds 224 (prefs.getD 192 []) ((prefs.drop 193).take 16) = true := by
  decide +kernel

private theorem pfx_ok_13 :
    checkPrefix 32 ps ds 240 (prefs.getD 208 []) ((prefs.drop 209).take 16) = true := by
  decide +kernel

private theorem pref_spec : ∀ j, j ≤ 224 →
    (prefs.getD j []).length = ds.length ∧
    ∀ i, i < ds.length →
      (prefs.getD j []).getD i 0 =
        ((Finset.Ico (2048) ((32 + j) * 64)).filter
          (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
  have hlen : prefs.length = 225 := by decide +kernel
  have h0 : prefs.getD 0 [] = List.replicate ds.length 0 := by decide +kernel
  have hstep : ∀ (j m : Nat), j + m ≤ 224 →
      (prefs.getD j []).length = ds.length →
      (∀ i, i < ds.length → (prefs.getD j []).getD i 0 =
        ((Finset.Ico (2048) ((32 + j) * 64)).filter
          (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card) →
      checkPrefix 32 ps ds (32 + j) (prefs.getD j []) ((prefs.drop (j + 1)).take m) = true →
      ∀ r, r ≤ m → (prefs.getD (j + r) []).length = ds.length ∧
        ∀ i, i < ds.length → (prefs.getD (j + r) []).getD i 0 =
          ((Finset.Ico (2048) ((32 + (j + r)) * 64)).filter
            (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
    intro j m hjm hjl hjq hck r hr
    have htl : ((prefs.drop (j + 1)).take m).length = m := by simp; omega
    have hs := checkPrefix_rel_sound (base := 1024) (w := 32) (ps := ps) (ds := ds)
      (k := 32 + j) (cur := prefs.getD j []) (tail := (prefs.drop (j + 1)).take m)
      (by nlinarith) (psUpTo_odd 130)
      (fun p hp => by have h := psUpTo_lt 130 p hp; refine ⟨h.1, ?_⟩; nlinarith)
      (fun q hqp hq3 hqsq => psUpTo_cov 130 16384 (by decide) (by decide) q hqp hq3 (by rw [htl] at hqsq; omega))
      (by decide) (by decide) (by nlinarith) ds_odd hjl
      (fun i hi => by simpa [show 2 * (32 * 32) = 2048 by decide, show 2 * ((32 + j) * 32) = (32 + j) * 64 by ring] using hjq i hi)
      hck r (by omega)
    have hget : (prefs.getD j [] :: (prefs.drop (j + 1)).take m).getD r [] = prefs.getD (j + r) [] := by
      cases r with
      | zero => simp
      | succ r' =>
        have hr' : r' < m := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr', List.getElem?_drop, show j + 1 + r' = j + (r' + 1) by omega]
    rw [hget] at hs
    refine ⟨hs.1, fun i hi => ?_⟩
    have := hs.2 i hi
    simpa [show 2 * (32 * 32) = 2048 by decide, show 2 * ((32 + j + r) * 32) = (32 + (j + r)) * 64 by ring] using this
  have hbase : (prefs.getD 0 []).length = ds.length ∧
      ∀ i, i < ds.length → (prefs.getD 0 []).getD i 0 =
        ((Finset.Ico (2048) ((32 + 0) * 64)).filter
          (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
    rw [h0]
    refine ⟨by simp, fun i hi => ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hc_0 := hstep 0 16 (by decide) hbase.1 hbase.2 pfx_ok_0
  have hp_1 := hc_0 16 le_rfl
  rw [show 0 + 16 = 16 by decide] at hp_1
  have hc_1 := hstep 16 16 (by decide) hp_1.1 hp_1.2 pfx_ok_1
  have hp_2 := hc_1 16 le_rfl
  rw [show 16 + 16 = 32 by decide] at hp_2
  have hc_2 := hstep 32 16 (by decide) hp_2.1 hp_2.2 pfx_ok_2
  have hp_3 := hc_2 16 le_rfl
  rw [show 32 + 16 = 48 by decide] at hp_3
  have hc_3 := hstep 48 16 (by decide) hp_3.1 hp_3.2 pfx_ok_3
  have hp_4 := hc_3 16 le_rfl
  rw [show 48 + 16 = 64 by decide] at hp_4
  have hc_4 := hstep 64 16 (by decide) hp_4.1 hp_4.2 pfx_ok_4
  have hp_5 := hc_4 16 le_rfl
  rw [show 64 + 16 = 80 by decide] at hp_5
  have hc_5 := hstep 80 16 (by decide) hp_5.1 hp_5.2 pfx_ok_5
  have hp_6 := hc_5 16 le_rfl
  rw [show 80 + 16 = 96 by decide] at hp_6
  have hc_6 := hstep 96 16 (by decide) hp_6.1 hp_6.2 pfx_ok_6
  have hp_7 := hc_6 16 le_rfl
  rw [show 96 + 16 = 112 by decide] at hp_7
  have hc_7 := hstep 112 16 (by decide) hp_7.1 hp_7.2 pfx_ok_7
  have hp_8 := hc_7 16 le_rfl
  rw [show 112 + 16 = 128 by decide] at hp_8
  have hc_8 := hstep 128 16 (by decide) hp_8.1 hp_8.2 pfx_ok_8
  have hp_9 := hc_8 16 le_rfl
  rw [show 128 + 16 = 144 by decide] at hp_9
  have hc_9 := hstep 144 16 (by decide) hp_9.1 hp_9.2 pfx_ok_9
  have hp_10 := hc_9 16 le_rfl
  rw [show 144 + 16 = 160 by decide] at hp_10
  have hc_10 := hstep 160 16 (by decide) hp_10.1 hp_10.2 pfx_ok_10
  have hp_11 := hc_10 16 le_rfl
  rw [show 160 + 16 = 176 by decide] at hp_11
  have hc_11 := hstep 176 16 (by decide) hp_11.1 hp_11.2 pfx_ok_11
  have hp_12 := hc_11 16 le_rfl
  rw [show 176 + 16 = 192 by decide] at hp_12
  have hc_12 := hstep 192 16 (by decide) hp_12.1 hp_12.2 pfx_ok_12
  have hp_13 := hc_12 16 le_rfl
  rw [show 192 + 16 = 208 by decide] at hp_13
  have hc_13 := hstep 208 16 (by decide) hp_13.1 hp_13.2 pfx_ok_13
  intro j hj
  rcases le_or_gt j 16 with hj_0 | hj_0
  · simpa using hc_0 j hj_0
  rcases le_or_gt j 32 with hj_1 | hj_1
  · have := hc_1 (j - 16) (by omega)
    rwa [show 16 + (j - 16) = j by omega] at this
  rcases le_or_gt j 48 with hj_2 | hj_2
  · have := hc_2 (j - 32) (by omega)
    rwa [show 32 + (j - 32) = j by omega] at this
  rcases le_or_gt j 64 with hj_3 | hj_3
  · have := hc_3 (j - 48) (by omega)
    rwa [show 48 + (j - 48) = j by omega] at this
  rcases le_or_gt j 80 with hj_4 | hj_4
  · have := hc_4 (j - 64) (by omega)
    rwa [show 64 + (j - 64) = j by omega] at this
  rcases le_or_gt j 96 with hj_5 | hj_5
  · have := hc_5 (j - 80) (by omega)
    rwa [show 80 + (j - 80) = j by omega] at this
  rcases le_or_gt j 112 with hj_6 | hj_6
  · have := hc_6 (j - 96) (by omega)
    rwa [show 96 + (j - 96) = j by omega] at this
  rcases le_or_gt j 128 with hj_7 | hj_7
  · have := hc_7 (j - 112) (by omega)
    rwa [show 112 + (j - 112) = j by omega] at this
  rcases le_or_gt j 144 with hj_8 | hj_8
  · have := hc_8 (j - 128) (by omega)
    rwa [show 128 + (j - 128) = j by omega] at this
  rcases le_or_gt j 160 with hj_9 | hj_9
  · have := hc_9 (j - 144) (by omega)
    rwa [show 144 + (j - 144) = j by omega] at this
  rcases le_or_gt j 176 with hj_10 | hj_10
  · have := hc_10 (j - 160) (by omega)
    rwa [show 160 + (j - 160) = j by omega] at this
  rcases le_or_gt j 192 with hj_11 | hj_11
  · have := hc_11 (j - 176) (by omega)
    rwa [show 176 + (j - 176) = j by omega] at this
  rcases le_or_gt j 208 with hj_12 | hj_12
  · have := hc_12 (j - 192) (by omega)
    rwa [show 192 + (j - 192) = j by omega] at this
  have := hc_13 (j - 208) (by omega)
  rwa [show 208 + (j - 208) = j by omega] at this

private theorem steps_ok_0 :
    checkSteps 64 32 ds prefs 32 32 = true := by
  decide +kernel

private theorem steps_ok_1 :
    checkSteps 64 32 ds prefs 64 32 = true := by
  decide +kernel

private theorem steps_ok_2 :
    checkSteps 64 32 ds prefs 96 32 = true := by
  decide +kernel

private theorem steps_ok : checkSteps 64 32 ds prefs 32 96 = true := by
  have hcat : ∀ a m1 m2, checkSteps 64 32 ds prefs a m1 = true →
      checkSteps 64 32 ds prefs (a + m1) m2 = true →
      checkSteps 64 32 ds prefs a (m1 + m2) = true := by
    intro a m1 m2
    induction m1 generalizing a with
    | zero => intro _ h2; simpa using h2
    | succ m1 ih =>
      intro h1 h2
      rw [show m1 + 1 + m2 = (m1 + m2) + 1 by omega]
      simp only [checkSteps, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih (a + 1) h1.2 (by rwa [show a + 1 + m1 = a + (m1 + 1) by omega])⟩
  have hs_0 := steps_ok_0
  have hs_1 := hcat 32 32 32 hs_0 steps_ok_1
  have hs_2 := hcat 32 64 32 hs_1 steps_ok_2
  exact hs_2


theorem tier2_bound {X : Nat} (h1 : 2048 ≤ X) (h2 : X < 8192) :
    (3 / 4 : ℝ) * X ≤ twinTarget X :=
  checkSteps_sound (W := 64) (w := 32) (b0 := 32) (n := 96)
    (by decide) (by decide) (by decide) ds_nodup ds_bounds ds_cov ds_pos
    pref_spec steps_ok X h1 h2

end TwinRamp.CertTier2
