import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA14
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_55 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_55.winBase (Nat.mul 5 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_55.mBlk)
  let l1_5 := Nat.min MidBkt5_cfg.lenB len5
  runCyc21H midModCfg_55.dims midModCfg_55.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_55.1) (truncVec21H l1_5 dT1_55.1)

private def uT7_55 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_55.mBlk) (Nat.sub (Nat.mul 7 MidBkt5_cfg.off) midModCfg_55.winBase)
  let l1_7 := Nat.min MidBkt5_cfg.lenB len7
  runCyc21H midModCfg_55.dims midModCfg_55.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_55.1) (truncVec21H l1_7 dT1_55.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_55 : verifyModStagedV4_1042 99999999999 MidBkt5_cfg MidBkt5_dlog MidBkt5_ewin.1 midModCfg_55 midModGroups_55 midModSlots_55 dT1_55.1 dT2_55.1 dT3_55.1 dT4_55.1 uT5_55 dT6_55.1 uT7_55 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_55 (a n : ℕ) (ha : a < 55) (hc : a.Coprime 55) (h1 : 99999999999 < n) (h2 : n < 445000000001) :
    |Bmor10797aCore.Grid.psi 55 a n - (n : ℝ) / ((Nat.totient 55) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_55) (T5 := uT5_55) (T7 := uT7_55) MidBkt5_meta MidBkt5_micro MidBkt5_tileUnit_eq MidBkt5_tiles MidBkt5_dlog_eq MidBkt5_ewin.2 MidBkt5_chunks_ok (Bmor10797aEngine.periodOK_of_checkSortedKFast [2, 3, 7, 13, 17, 23] 55 213486 50688 936282 885594 151381 100203180 [(3882, 24), (7764, 48), (11645, 17), (15527, 41), (23290, 34), (27171, 3), (31053, 27), (34935, 51), (46579, 13), (50461, 37), (54342, 6), (62106, 54), (65987, 23), (69869, 47), (73750, 16), (81513, 9), (89276, 2), (93158, 26), (100921, 19), (104803, 43), (108684, 12), (112566, 36), (120329, 29), (124211, 53), (131974, 46), (139737, 39), (143618, 8), (147500, 32), (151381, 1), (159145, 49), (163026, 18), (166908, 42), (178552, 4), (182434, 28), (186316, 52), (190197, 21), (197960, 14), (201842, 38), (205723, 7), (209605, 31)] baseOk_213486 (by decide +kernel)) dT1_55.2 dT2_55.2 dT3_55.2 dT4_55.2 rfl dT6_55.2 rfl midModOk_55 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
