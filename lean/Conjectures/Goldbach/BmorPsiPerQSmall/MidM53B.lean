import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA08
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_53 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_53.winBase (Nat.mul 5 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_53.mBlk)
  let l1_5 := Nat.min MidBkt4_cfg.lenB len5
  runCyc21H midModCfg_53.dims midModCfg_53.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_53.1) (truncVec21H l1_5 dT1_53.1)

private def uT7_53 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_53.mBlk) (Nat.sub (Nat.mul 7 MidBkt4_cfg.off) midModCfg_53.winBase)
  let l1_7 := Nat.min MidBkt4_cfg.lenB len7
  runCyc21H midModCfg_53.dims midModCfg_53.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_53.1) (truncVec21H l1_7 dT1_53.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_53 : verifyModStagedV4_1042 99999999999 MidBkt4_cfg MidBkt4_dlog MidBkt4_ewin.1 midModCfg_53 midModGroups_53 midModSlots_53 dT1_53.1 dT2_53.1 dT3_53.1 dT4_53.1 uT5_53 dT6_53.1 uT7_53 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_53 (a n : ℕ) (ha : a < 53) (hc : a.Coprime 53) (h1 : 99999999999 < n) (h2 : n < 491000000001) :
    |Bmor10797aCore.Grid.psi 53 a n - (n : ℝ) / ((Nat.totient 53) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_53) (T5 := uT5_53) (T7 := uT7_53) MidBkt4_meta MidBkt4_micro MidBkt4_tileUnit_eq MidBkt4_tiles MidBkt4_dlog_eq MidBkt4_ewin.2 MidBkt4_chunks_ok (Bmor10797aEngine.periodOK_of_checkSortedKFast [2, 3, 5, 7, 11, 13, 17] 53 510510 92160 2776560 2684400 327497 289430880 [(9633, 39), (19265, 25), (28897, 11), (38530, 50), (48162, 36), (57794, 22), (67426, 8), (77059, 47), (86691, 33), (96323, 19), (105955, 5), (115588, 44), (125220, 30), (134852, 16), (144484, 2), (154117, 41), (163749, 27), (173381, 13), (183014, 52), (192646, 38), (202278, 24), (211910, 10), (221543, 49), (231175, 35), (240807, 21), (250439, 7), (260072, 46), (269704, 32), (279336, 18), (288968, 4), (298601, 43), (308233, 29), (317865, 15), (327497, 1), (337130, 40), (346762, 26), (356394, 12), (366027, 51), (375659, 37), (385291, 23), (394923, 9), (404556, 48), (414188, 34), (423820, 20), (433452, 6), (443085, 45), (452717, 31), (462349, 17), (471981, 3), (481614, 42), (491246, 28), (500878, 14)] BmorTaskGlue.baseOk_510510 (by decide +kernel)) dT1_53.2 dT2_53.2 dT3_53.2 dT4_53.2 rfl dT6_53.2 rfl midModOk_53 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
