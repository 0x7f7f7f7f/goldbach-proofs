import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA06
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_59 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_59.winBase (Nat.mul 5 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_59.mBlk)
  let l1_5 := Nat.min MidBkt3_cfg.lenB len5
  runCyc21H midModCfg_59.dims midModCfg_59.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_59.1) (truncVec21H l1_5 dT1_59.1)

private def uT7_59 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_59.mBlk) (Nat.sub (Nat.mul 7 MidBkt3_cfg.off) midModCfg_59.winBase)
  let l1_7 := Nat.min MidBkt3_cfg.lenB len7
  runCyc21H midModCfg_59.dims midModCfg_59.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_59.1) (truncVec21H l1_7 dT1_59.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_59 : verifyModStagedV4_1042 99999999999 MidBkt3_cfg MidBkt3_dlog MidBkt3_ewin.1 midModCfg_59 midModGroups_59 midModSlots_59 dT1_59.1 dT2_59.1 dT3_59.1 dT4_59.1 uT5_59 dT6_59.1 uT7_59 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_59 (a n : ℕ) (ha : a < 59) (hc : a.Coprime 59) (h1 : 99999999999 < n) (h2 : n < 497000000001) :
    |Bmor10797aCore.Grid.psi 59 a n - (n : ℝ) / ((Nat.totient 59) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_59) (T5 := uT5_59) (T7 := uT7_59) MidBkt3_meta MidBkt3_micro MidBkt3_tileUnit_eq MidBkt3_tiles MidBkt3_dlog_eq MidBkt3_ewin.2 MidBkt3_chunks_ok (Bmor10797aEngine.periodOK_of_checkSortedKFast [2, 3, 5, 7, 11, 13, 17] 59 510510 92160 2776560 2684400 60569 322196640 [(8653, 17), (17306, 34), (25959, 51), (34611, 9), (43264, 26), (51917, 43), (60569, 1), (69222, 18), (77875, 35), (86528, 52), (95180, 10), (103833, 27), (112486, 44), (121138, 2), (129791, 19), (138444, 36), (147097, 53), (155749, 11), (164402, 28), (173055, 45), (181707, 3), (190360, 20), (199013, 37), (207666, 54), (216318, 12), (224971, 29), (233624, 46), (242276, 4), (250929, 21), (259582, 38), (268235, 55), (276887, 13), (285540, 30), (294193, 47), (302845, 5), (311498, 22), (320151, 39), (328804, 56), (337456, 14), (346109, 31), (354762, 48), (363414, 6), (372067, 23), (380720, 40), (389373, 57), (398025, 15), (406678, 32), (415331, 49), (423983, 7), (432636, 24), (441289, 41), (449942, 58), (458594, 16), (467247, 33), (475900, 50), (484552, 8), (493205, 25), (501858, 42)] BmorTaskGlue.baseOk_510510 (by decide +kernel)) dT1_59.2 dT2_59.2 dT3_59.2 dT4_59.2 rfl dT6_59.2 rfl midModOk_59 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
