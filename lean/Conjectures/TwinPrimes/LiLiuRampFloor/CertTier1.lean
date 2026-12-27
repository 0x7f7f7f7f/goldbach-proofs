import Mathlib
import Conjectures.TwinPrimes.LiLiuRampFloor.SwarSieve
import Conjectures.TwinPrimes.LiLiuRampFloor.PrimesBase

/-! Certified twin-prime ramp lower bound on [512, 2048) with block width W = 16. -/

open TwinRamp.Sieve TwinRamp.PrimesBase
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace TwinRamp.CertTier1

private def ps : List Nat := psUpTo 66
private def ds : List Nat := [1,3,5,7,11]
private def prefs_0 : List (List Nat) := [
  [0,0,0,0,0],
  [2,1,1,1,0],
  [3,2,1,1,0],
  [5,3,1,1,0],
  [8,4,2,1,0],
  [10,5,2,1,0],
  [14,7,3,3,0],
  [17,9,4,3,0],
  [18,10,4,3,0],
  [22,11,6,3,1],
  [24,12,6,3,1],
  [27,13,8,4,1],
  [29,14,8,5,2],
  [31,15,8,6,2],
  [33,17,9,7,2],
  [36,19,10,7,2],
  [38,20,10,8,3],
  [40,21,11,8,3],
  [42,22,11,8,3],
  [44,23,11,8,3],
  [48,25,12,8,4],
  [49,25,12,8,4],
  [53,27,14,9,4],
  [54,28,14,9,4],
  [57,29,15,10,4],
  [59,30,15,10,5],
  [60,31,15,10,5],
  [63,32,15,11,5],
  [65,32,16,11,5],
  [67,33,16,12,5],
  [70,34,17,12,6],
  [71,35,17,12,6],
  [75,37,18,13,7],
  [78,39,19,13,7],
  [80,40,19,13,7],
  [83,42,20,14,7],
  [84,43,20,14,8],
  [88,44,22,15,8],
  [90,45,22,15,9],
  [92,47,23,15,9]]
private def prefs_1 : List (List Nat) := [
  [93,47,23,15,9],
  [95,48,25,16,10],
  [97,49,25,17,10],
  [99,49,26,17,10],
  [101,51,27,17,10],
  [105,52,28,18,10],
  [106,53,28,19,10],
  [108,54,28,19,10],
  [110,55,28,20,10],
  [113,56,29,20,10],
  [117,58,30,21,11],
  [120,60,30,22,11],
  [120,60,30,22,11],
  [120,60,30,22,11],
  [123,60,31,22,12],
  [124,61,31,22,12],
  [125,62,31,22,12],
  [127,63,32,22,12],
  [131,64,33,23,13],
  [134,66,34,24,13],
  [136,68,34,24,13],
  [139,69,35,24,14],
  [142,70,36,25,14],
  [143,70,36,25,14],
  [145,71,37,26,14],
  [147,73,38,26,15],
  [150,74,39,27,15],
  [153,75,40,27,16],
  [154,76,40,27,16],
  [158,77,41,28,16],
  [161,79,41,28,16],
  [162,79,41,28,17],
  [164,81,42,29,17],
  [166,82,42,29,17],
  [167,83,43,29,17],
  [170,84,43,30,17],
  [172,85,44,30,17],
  [174,86,45,31,17],
  [177,89,46,31,18],
  [177,89,46,31,18]]
private def prefs_2 : List (List Nat) := [
  [181,92,47,32,18],
  [182,93,47,32,18],
  [184,93,48,33,18],
  [185,94,48,33,18],
  [186,94,48,33,18],
  [189,96,48,34,18],
  [192,98,49,34,19],
  [194,98,49,34,20],
  [196,98,50,34,20],
  [198,99,51,34,20],
  [200,100,51,35,20],
  [200,100,51,35,20],
  [202,100,52,36,20],
  [206,103,53,37,20],
  [208,104,54,37,21],
  [211,106,54,37,21],
  [212,106,54,37,21],
  [214,107,56,38,21],
  [215,107,56,38,21],
  [219,109,57,38,21],
  [221,109,57,38,22],
  [222,110,58,38,22],
  [227,113,59,38,23],
  [228,113,60,38,23],
  [229,114,60,39,23],
  [230,115,60,39,23],
  [232,116,61,40,23],
  [234,117,62,40,23],
  [236,118,62,40,23],
  [238,119,63,40,23],
  [240,120,63,40,23],
  [243,122,64,42,23],
  [245,123,65,42,24],
  [247,124,65,42,24],
  [248,124,66,42,24],
  [252,126,66,42,25],
  [253,126,66,43,25],
  [257,129,67,44,25],
  [260,130,68,45,25],
  [261,130,68,45,25]]
private def prefs_3 : List (List Nat) := [
  [263,130,69,45,25],
  [266,131,69,46,25],
  [267,131,69,46,25],
  [270,133,70,46,26],
  [270,133,70,46,26],
  [271,134,71,46,26],
  [272,135,71,46,26],
  [275,136,72,47,27],
  [278,138,72,47,27],
  [278,138,72,47,27],
  [280,138,72,47,27],
  [281,139,73,47,27],
  [284,140,73,48,27],
  [285,140,74,48,27],
  [286,141,74,48,27],
  [290,143,75,48,28],
  [293,145,76,48,28],
  [296,146,77,49,29],
  [300,149,78,50,29],
  [302,150,78,50,29],
  [304,151,78,51,29],
  [306,152,79,51,29],
  [307,152,79,52,29],
  [310,154,79,53,29],
  [312,155,80,53,30],
  [313,155,80,54,30],
  [316,156,82,55,30],
  [319,158,82,56,30],
  [320,158,82,56,30],
  [321,159,82,56,30],
  [324,159,83,57,30],
  [326,160,83,58,30],
  [327,160,83,58,30],
  [329,161,84,58,31],
  [332,162,85,58,31],
  [332,162,85,58,31],
  [334,163,85,59,32],
  [337,164,86,59,33],
  [338,165,86,59,33],
  [340,166,86,59,33]]
private def prefs_4 : List (List Nat) := [
  [342,168,86,59,34],
  [344,169,87,59,34],
  [345,169,87,59,35],
  [347,170,87,59,35],
  [348,171,87,59,35],
  [349,171,87,59,35],
  [351,172,88,59,35],
  [353,174,88,60,35],
  [355,175,88,60,35],
  [357,175,89,60,35],
  [360,177,89,60,36],
  [360,177,89,60,36],
  [364,179,90,61,36],
  [365,180,90,61,36],
  [365,180,90,61,36],
  [368,182,90,61,36],
  [371,184,92,62,36],
  [374,186,93,62,37],
  [376,186,93,62,37],
  [379,188,94,62,37],
  [381,189,94,62,37],
  [382,189,94,63,37],
  [383,189,95,63,37],
  [384,190,96,63,37],
  [385,190,96,64,37],
  [390,193,97,65,38],
  [390,193,97,65,38],
  [392,194,97,66,38],
  [394,196,97,66,38],
  [397,197,98,67,39],
  [400,199,98,68,39],
  [402,200,98,68,39],
  [405,202,99,68,39],
  [406,202,100,68,39],
  [408,204,101,68,39],
  [411,205,102,70,40],
  [413,207,103,70,40],
  [414,207,103,71,40],
  [417,208,104,72,40],
  [418,209,104,72,40]]
private def prefs_5 : List (List Nat) := [
  [421,211,104,73,40],
  [423,212,104,73,41],
  [425,214,105,73,41],
  [425,214,105,73,41],
  [428,215,105,73,41],
  [429,215,105,73,41],
  [432,216,107,73,42],
  [434,217,108,73,42],
  [435,217,109,73,42],
  [438,219,110,73,42],
  [439,219,111,73,42],
  [441,220,111,73,43],
  [442,221,111,73,43],
  [446,223,111,74,43],
  [449,224,112,74,43],
  [451,225,113,74,44],
  [452,226,113,75,44],
  [452,226,113,75,44],
  [453,226,113,75,44],
  [457,227,115,75,45],
  [460,229,115,75,45],
  [460,229,115,75,45],
  [463,231,115,76,46],
  [465,231,116,77,47],
  [467,232,117,78,47]]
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

private theorem ds_cov : ∀ d : Nat, 1 ≤ d → d ^ 3 < 2048 → Odd d → Squarefree d → d ∈ ds := by
  intro d hd1 hdc hodd hsq
  have hdm : d ≤ 12 := by
    by_contra h; push Not at h
    have : (13) ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hck : ∀ x ∈ List.range 13,
      1 ≤ x → x % 2 = 1 → muFast x ≠ 0 → x ∈ ds := by decide +kernel
  have hmu : muFast d ≠ 0 := by
    rw [muFast_eq hd1 (by omega)]
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
  exact hck d (List.mem_range.mpr (by omega)) hd1 (Nat.odd_iff.mp hodd) hmu

private theorem ds_pos : ∀ d ∈ ds, ∀ b, 32 ≤ b → b < 128 → d ^ 3 ≤ b * 16 →
    3 * logHi d ≤ logLo (b * 16) := by
  intro d hd b hbl hbu hdc
  have hbck : (List.range 96).all (fun i => ds.all (fun x =>
      decide (x ^ 3 ≤ (32 + i) * 16 → 3 * logHi x ≤ logLo ((32 + i) * 16)))) = true := by
    decide +kernel
  have hbi := (List.all_eq_true.mp hbck) (b - 32) (List.mem_range.mpr (by omega))
  have hxi := (List.all_eq_true.mp hbi) d hd
  have hEq : 32 + (b - 32) = b := by omega
  have hxi' := (decide_eq_true_eq.mp hxi) (by rwa [hEq])
  rwa [hEq] at hxi'


private theorem pfx_ok_0 :
    checkPrefix 8 ps ds 32 (prefs.getD 0 []) ((prefs.drop 1).take 16) = true := by
  decide +kernel

private theorem pfx_ok_1 :
    checkPrefix 8 ps ds 48 (prefs.getD 16 []) ((prefs.drop 17).take 16) = true := by
  decide +kernel

private theorem pfx_ok_2 :
    checkPrefix 8 ps ds 64 (prefs.getD 32 []) ((prefs.drop 33).take 16) = true := by
  decide +kernel

private theorem pfx_ok_3 :
    checkPrefix 8 ps ds 80 (prefs.getD 48 []) ((prefs.drop 49).take 16) = true := by
  decide +kernel

private theorem pfx_ok_4 :
    checkPrefix 8 ps ds 96 (prefs.getD 64 []) ((prefs.drop 65).take 16) = true := by
  decide +kernel

private theorem pfx_ok_5 :
    checkPrefix 8 ps ds 112 (prefs.getD 80 []) ((prefs.drop 81).take 16) = true := by
  decide +kernel

private theorem pfx_ok_6 :
    checkPrefix 8 ps ds 128 (prefs.getD 96 []) ((prefs.drop 97).take 16) = true := by
  decide +kernel

private theorem pfx_ok_7 :
    checkPrefix 8 ps ds 144 (prefs.getD 112 []) ((prefs.drop 113).take 16) = true := by
  decide +kernel

private theorem pfx_ok_8 :
    checkPrefix 8 ps ds 160 (prefs.getD 128 []) ((prefs.drop 129).take 16) = true := by
  decide +kernel

private theorem pfx_ok_9 :
    checkPrefix 8 ps ds 176 (prefs.getD 144 []) ((prefs.drop 145).take 16) = true := by
  decide +kernel

private theorem pfx_ok_10 :
    checkPrefix 8 ps ds 192 (prefs.getD 160 []) ((prefs.drop 161).take 16) = true := by
  decide +kernel

private theorem pfx_ok_11 :
    checkPrefix 8 ps ds 208 (prefs.getD 176 []) ((prefs.drop 177).take 16) = true := by
  decide +kernel

private theorem pfx_ok_12 :
    checkPrefix 8 ps ds 224 (prefs.getD 192 []) ((prefs.drop 193).take 16) = true := by
  decide +kernel

private theorem pfx_ok_13 :
    checkPrefix 8 ps ds 240 (prefs.getD 208 []) ((prefs.drop 209).take 16) = true := by
  decide +kernel

private theorem pref_spec : ∀ j, j ≤ 224 →
    (prefs.getD j []).length = ds.length ∧
    ∀ i, i < ds.length →
      (prefs.getD j []).getD i 0 =
        ((Finset.Ico (512) ((32 + j) * 16)).filter
          (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
  have hlen : prefs.length = 225 := by decide +kernel
  have h0 : prefs.getD 0 [] = List.replicate ds.length 0 := by decide +kernel
  have hstep : ∀ (j m : Nat), j + m ≤ 224 →
      (prefs.getD j []).length = ds.length →
      (∀ i, i < ds.length → (prefs.getD j []).getD i 0 =
        ((Finset.Ico (512) ((32 + j) * 16)).filter
          (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card) →
      checkPrefix 8 ps ds (32 + j) (prefs.getD j []) ((prefs.drop (j + 1)).take m) = true →
      ∀ r, r ≤ m → (prefs.getD (j + r) []).length = ds.length ∧
        ∀ i, i < ds.length → (prefs.getD (j + r) []).getD i 0 =
          ((Finset.Ico (512) ((32 + (j + r)) * 16)).filter
            (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
    intro j m hjm hjl hjq hck r hr
    have htl : ((prefs.drop (j + 1)).take m).length = m := by simp; omega
    have hs := checkPrefix_rel_sound (base := 256) (w := 8) (ps := ps) (ds := ds)
      (k := 32 + j) (cur := prefs.getD j []) (tail := (prefs.drop (j + 1)).take m)
      (by nlinarith) (psUpTo_odd 66)
      (fun p hp => by have h := psUpTo_lt 66 p hp; refine ⟨h.1, ?_⟩; nlinarith)
      (fun q hqp hq3 hqsq => psUpTo_cov 66 4096 (by decide) (by decide) q hqp hq3 (by rw [htl] at hqsq; omega))
      (by decide) (by decide) (by nlinarith) ds_odd hjl
      (fun i hi => by simpa [show 2 * (32 * 8) = 512 by decide, show 2 * ((32 + j) * 8) = (32 + j) * 16 by ring] using hjq i hi)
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
    simpa [show 2 * (32 * 8) = 512 by decide, show 2 * ((32 + j + r) * 8) = (32 + (j + r)) * 16 by ring] using this
  have hbase : (prefs.getD 0 []).length = ds.length ∧
      ∀ i, i < ds.length → (prefs.getD 0 []).getD i 0 =
        ((Finset.Ico (512) ((32 + 0) * 16)).filter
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
    checkSteps 16 32 ds prefs 32 32 = true := by
  decide +kernel

private theorem steps_ok_1 :
    checkSteps 16 32 ds prefs 64 32 = true := by
  decide +kernel

private theorem steps_ok_2 :
    checkSteps 16 32 ds prefs 96 32 = true := by
  decide +kernel

private theorem steps_ok : checkSteps 16 32 ds prefs 32 96 = true := by
  have hcat : ∀ a m1 m2, checkSteps 16 32 ds prefs a m1 = true →
      checkSteps 16 32 ds prefs (a + m1) m2 = true →
      checkSteps 16 32 ds prefs a (m1 + m2) = true := by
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


theorem tier1_bound {X : Nat} (h1 : 512 ≤ X) (h2 : X < 2048) :
    (3 / 4 : ℝ) * X ≤ twinTarget X :=
  checkSteps_sound (W := 16) (w := 8) (b0 := 32) (n := 96)
    (by decide) (by decide) (by decide) ds_nodup ds_bounds ds_cov ds_pos
    pref_spec steps_ok X h1 h2

end TwinRamp.CertTier1
