import Mathlib
import Conjectures.TwinPrimes.LiLiuRampFloor.SwarSieve
import Conjectures.TwinPrimes.LiLiuRampFloor.PrimesBase

/-! Certified twin-prime ramp lower bound on [128, 512) with block width W = 4. -/

open TwinRamp.Sieve TwinRamp.PrimesBase
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace TwinRamp.CertTier0

private def ps : List Nat := psUpTo 34
private def ds : List Nat := [1,3,5,7]
private def prefs_0 : List (List Nat) := [
  [0,0,0,0],
  [1,0,0,1],
  [1,0,0,1],
  [3,1,0,1],
  [3,1,0,1],
  [3,1,0,1],
  [5,2,0,1],
  [5,2,0,1],
  [6,3,0,1],
  [7,4,1,1],
  [8,4,1,1],
  [8,4,1,1],
  [9,4,2,2],
  [10,4,2,2],
  [11,5,2,2],
  [11,5,2,2],
  [12,5,2,2],
  [13,6,3,2],
  [15,7,3,2],
  [15,7,3,2],
  [15,7,3,2],
  [16,8,3,2],
  [16,8,3,2],
  [16,8,3,2],
  [17,9,4,2],
  [18,9,4,2],
  [19,10,4,3],
  [20,10,5,3],
  [21,10,5,3],
  [22,11,5,3],
  [22,11,5,3],
  [23,11,5,3],
  [23,11,5,3],
  [24,11,5,4],
  [25,11,6,4],
  [25,11,6,4],
  [27,12,6,5],
  [27,12,6,5],
  [28,13,6,5],
  [30,14,7,5]]
private def prefs_1 : List (List Nat) := [
  [30,14,7,5],
  [30,14,7,5],
  [31,14,8,5],
  [31,14,8,5],
  [31,14,8,5],
  [32,15,8,5],
  [33,15,8,5],
  [34,16,9,6],
  [35,16,9,6],
  [35,16,9,6],
  [35,16,9,6],
  [36,17,9,6],
  [36,17,9,6],
  [37,18,9,6],
  [37,18,9,6],
  [38,18,9,6],
  [39,19,9,6],
  [40,19,10,6],
  [41,19,10,6],
  [41,19,10,6],
  [42,20,10,6],
  [42,20,10,6],
  [43,21,11,6],
  [44,22,11,6],
  [45,22,12,7],
  [45,22,12,7],
  [46,22,12,7],
  [46,22,12,7],
  [47,23,12,8],
  [48,23,12,8],
  [48,23,12,8],
  [49,24,12,8],
  [49,24,12,8],
  [50,24,12,8],
  [51,25,12,8],
  [51,25,12,8],
  [52,25,12,8],
  [53,26,13,8],
  [54,27,13,9],
  [55,27,14,9]]
private def prefs_2 : List (List Nat) := [
  [55,27,14,9],
  [56,27,14,9],
  [56,27,14,9],
  [57,28,14,9],
  [59,29,15,9],
  [60,29,15,10],
  [60,29,15,10],
  [60,29,15,10],
  [61,29,15,10],
  [61,29,15,10],
  [62,30,15,10],
  [63,30,15,10],
  [63,30,15,10],
  [64,31,15,10],
  [65,31,16,10],
  [65,31,16,10],
  [66,31,16,11],
  [66,31,16,11],
  [66,31,16,11],
  [68,32,17,12],
  [68,32,17,12],
  [68,32,17,12],
  [68,32,17,12],
  [68,32,17,12],
  [69,33,17,12],
  [70,34,17,12],
  [70,34,17,12],
  [70,34,17,12],
  [71,34,17,12],
  [72,34,18,12],
  [72,34,18,12],
  [74,35,18,12],
  [74,35,18,12],
  [75,36,18,12],
  [75,36,18,12],
  [76,36,18,12],
  [76,36,18,12],
  [77,36,19,13],
  [78,36,19,13],
  [79,37,19,13]]
private def prefs_3 : List (List Nat) := [
  [80,38,19,14],
  [80,38,19,14],
  [81,39,20,14],
  [83,40,20,14],
  [83,40,20,14],
  [83,40,20,14],
  [84,41,20,14],
  [84,41,20,14],
  [84,41,20,14],
  [86,42,21,14],
  [87,42,21,14],
  [87,42,21,14],
  [88,42,22,14],
  [89,42,22,14],
  [90,43,22,14],
  [90,43,22,14],
  [90,43,22,14],
  [91,44,23,14],
  [92,44,23,15],
  [93,44,24,15],
  [93,44,24,15],
  [94,45,24,16],
  [94,45,24,16],
  [94,45,24,16],
  [95,45,24,16],
  [95,45,24,16],
  [96,46,24,16],
  [96,46,24,16],
  [97,46,24,17],
  [97,46,24,17],
  [98,47,24,17],
  [98,47,24,17],
  [99,48,25,18],
  [100,49,25,18],
  [101,49,26,18],
  [101,49,26,18],
  [102,50,26,18],
  [102,50,26,18],
  [103,51,26,18],
  [104,51,26,19]]
private def prefs_4 : List (List Nat) := [
  [104,51,26,19],
  [105,52,26,19],
  [106,52,27,19],
  [106,52,27,19],
  [106,52,27,19],
  [107,53,27,19],
  [107,53,27,19],
  [107,53,27,19],
  [108,53,27,19],
  [108,53,27,19],
  [108,53,27,19],
  [110,54,27,19],
  [110,54,27,19],
  [110,54,27,19],
  [112,55,28,19],
  [113,55,28,19],
  [114,56,28,19],
  [114,56,28,19],
  [115,56,28,19],
  [115,56,28,19],
  [115,56,28,19],
  [115,56,28,19],
  [116,57,29,19],
  [118,58,29,20],
  [119,58,30,20],
  [119,58,30,20],
  [119,58,30,20],
  [119,58,30,20],
  [120,59,30,20],
  [122,60,31,20],
  [123,60,31,21],
  [123,60,31,21],
  [123,60,31,21],
  [123,60,31,21],
  [123,60,31,21],
  [124,61,31,21],
  [125,61,31,21],
  [125,61,31,21],
  [126,62,31,21],
  [126,62,31,21]]
private def prefs_5 : List (List Nat) := [
  [126,62,31,21],
  [127,62,31,22],
  [127,62,31,22],
  [128,63,31,22],
  [129,63,31,22],
  [130,63,31,22],
  [130,63,31,22],
  [131,63,32,22],
  [131,63,32,22],
  [131,63,32,22],
  [132,64,32,22],
  [133,64,32,23],
  [133,64,32,23],
  [134,64,32,23],
  [135,64,33,23],
  [135,64,33,23],
  [136,65,33,23],
  [136,65,33,23],
  [137,66,33,23],
  [137,66,33,23],
  [137,66,33,23],
  [138,67,33,23],
  [139,67,34,24],
  [140,67,34,24],
  [141,68,34,24]]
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

private theorem ds_cov : ∀ d : Nat, 1 ≤ d → d ^ 3 < 512 → Odd d → Squarefree d → d ∈ ds := by
  intro d hd1 hdc hodd hsq
  have hdm : d ≤ 7 := by
    by_contra h; push Not at h
    have : (8) ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hck : ∀ x ∈ List.range 8,
      1 ≤ x → x % 2 = 1 → muFast x ≠ 0 → x ∈ ds := by decide +kernel
  have hmu : muFast d ≠ 0 := by
    rw [muFast_eq hd1 (by omega)]
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
  exact hck d (List.mem_range.mpr (by omega)) hd1 (Nat.odd_iff.mp hodd) hmu

private theorem ds_pos : ∀ d ∈ ds, ∀ b, 32 ≤ b → b < 128 → d ^ 3 ≤ b * 4 →
    3 * logHi d ≤ logLo (b * 4) := by
  intro d hd b hbl hbu hdc
  have hbck : (List.range 96).all (fun i => ds.all (fun x =>
      decide (x ^ 3 ≤ (32 + i) * 4 → 3 * logHi x ≤ logLo ((32 + i) * 4)))) = true := by
    decide +kernel
  have hbi := (List.all_eq_true.mp hbck) (b - 32) (List.mem_range.mpr (by omega))
  have hxi := (List.all_eq_true.mp hbi) d hd
  have hEq : 32 + (b - 32) = b := by omega
  have hxi' := (decide_eq_true_eq.mp hxi) (by rwa [hEq])
  rwa [hEq] at hxi'


private theorem pfx_ok_0 :
    checkPrefix 2 ps ds 32 (prefs.getD 0 []) ((prefs.drop 1).take 16) = true := by
  decide +kernel

private theorem pfx_ok_1 :
    checkPrefix 2 ps ds 48 (prefs.getD 16 []) ((prefs.drop 17).take 16) = true := by
  decide +kernel

private theorem pfx_ok_2 :
    checkPrefix 2 ps ds 64 (prefs.getD 32 []) ((prefs.drop 33).take 16) = true := by
  decide +kernel

private theorem pfx_ok_3 :
    checkPrefix 2 ps ds 80 (prefs.getD 48 []) ((prefs.drop 49).take 16) = true := by
  decide +kernel

private theorem pfx_ok_4 :
    checkPrefix 2 ps ds 96 (prefs.getD 64 []) ((prefs.drop 65).take 16) = true := by
  decide +kernel

private theorem pfx_ok_5 :
    checkPrefix 2 ps ds 112 (prefs.getD 80 []) ((prefs.drop 81).take 16) = true := by
  decide +kernel

private theorem pfx_ok_6 :
    checkPrefix 2 ps ds 128 (prefs.getD 96 []) ((prefs.drop 97).take 16) = true := by
  decide +kernel

private theorem pfx_ok_7 :
    checkPrefix 2 ps ds 144 (prefs.getD 112 []) ((prefs.drop 113).take 16) = true := by
  decide +kernel

private theorem pfx_ok_8 :
    checkPrefix 2 ps ds 160 (prefs.getD 128 []) ((prefs.drop 129).take 16) = true := by
  decide +kernel

private theorem pfx_ok_9 :
    checkPrefix 2 ps ds 176 (prefs.getD 144 []) ((prefs.drop 145).take 16) = true := by
  decide +kernel

private theorem pfx_ok_10 :
    checkPrefix 2 ps ds 192 (prefs.getD 160 []) ((prefs.drop 161).take 16) = true := by
  decide +kernel

private theorem pfx_ok_11 :
    checkPrefix 2 ps ds 208 (prefs.getD 176 []) ((prefs.drop 177).take 16) = true := by
  decide +kernel

private theorem pfx_ok_12 :
    checkPrefix 2 ps ds 224 (prefs.getD 192 []) ((prefs.drop 193).take 16) = true := by
  decide +kernel

private theorem pfx_ok_13 :
    checkPrefix 2 ps ds 240 (prefs.getD 208 []) ((prefs.drop 209).take 16) = true := by
  decide +kernel

private theorem pref_spec : ∀ j, j ≤ 224 →
    (prefs.getD j []).length = ds.length ∧
    ∀ i, i < ds.length →
      (prefs.getD j []).getD i 0 =
        ((Finset.Ico (128) ((32 + j) * 4)).filter
          (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
  have hlen : prefs.length = 225 := by decide +kernel
  have h0 : prefs.getD 0 [] = List.replicate ds.length 0 := by decide +kernel
  have hstep : ∀ (j m : Nat), j + m ≤ 224 →
      (prefs.getD j []).length = ds.length →
      (∀ i, i < ds.length → (prefs.getD j []).getD i 0 =
        ((Finset.Ico (128) ((32 + j) * 4)).filter
          (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card) →
      checkPrefix 2 ps ds (32 + j) (prefs.getD j []) ((prefs.drop (j + 1)).take m) = true →
      ∀ r, r ≤ m → (prefs.getD (j + r) []).length = ds.length ∧
        ∀ i, i < ds.length → (prefs.getD (j + r) []).getD i 0 =
          ((Finset.Ico (128) ((32 + (j + r)) * 4)).filter
            (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
    intro j m hjm hjl hjq hck r hr
    have htl : ((prefs.drop (j + 1)).take m).length = m := by simp; omega
    have hs := checkPrefix_rel_sound (base := 64) (w := 2) (ps := ps) (ds := ds)
      (k := 32 + j) (cur := prefs.getD j []) (tail := (prefs.drop (j + 1)).take m)
      (by nlinarith) (psUpTo_odd 34)
      (fun p hp => by have h := psUpTo_lt 34 p hp; refine ⟨h.1, ?_⟩; nlinarith)
      (fun q hqp hq3 hqsq => psUpTo_cov 34 1024 (by decide) (by decide) q hqp hq3 (by rw [htl] at hqsq; omega))
      (by decide) (by decide) (by nlinarith) ds_odd hjl
      (fun i hi => by simpa [show 2 * (32 * 2) = 128 by decide, show 2 * ((32 + j) * 2) = (32 + j) * 4 by ring] using hjq i hi)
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
    simpa [show 2 * (32 * 2) = 128 by decide, show 2 * ((32 + j + r) * 2) = (32 + (j + r)) * 4 by ring] using this
  have hbase : (prefs.getD 0 []).length = ds.length ∧
      ∀ i, i < ds.length → (prefs.getD 0 []).getD i 0 =
        ((Finset.Ico (128) ((32 + 0) * 4)).filter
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
    checkSteps 4 32 ds prefs 32 32 = true := by
  decide +kernel

private theorem steps_ok_1 :
    checkSteps 4 32 ds prefs 64 32 = true := by
  decide +kernel

private theorem steps_ok_2 :
    checkSteps 4 32 ds prefs 96 32 = true := by
  decide +kernel

private theorem steps_ok : checkSteps 4 32 ds prefs 32 96 = true := by
  have hcat : ∀ a m1 m2, checkSteps 4 32 ds prefs a m1 = true →
      checkSteps 4 32 ds prefs (a + m1) m2 = true →
      checkSteps 4 32 ds prefs a (m1 + m2) = true := by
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


theorem tier0_bound {X : Nat} (h1 : 128 ≤ X) (h2 : X < 512) :
    (3 / 4 : ℝ) * X ≤ twinTarget X :=
  checkSteps_sound (W := 4) (w := 2) (b0 := 32) (n := 96)
    (by decide) (by decide) (by decide) ds_nodup ds_bounds ds_cov ds_pos
    pref_spec steps_ok X h1 h2

end TwinRamp.CertTier0
