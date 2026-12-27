import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA08
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_65 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_65.winBase (Nat.mul 5 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_65.mBlk)
  let l1_5 := Nat.min MidBkt4_cfg.lenB len5
  runCyc21H midModCfg_65.dims midModCfg_65.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_65.1) (truncVec21H l1_5 dT1_65.1)

private def uT7_65 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_65.mBlk) (Nat.sub (Nat.mul 7 MidBkt4_cfg.off) midModCfg_65.winBase)
  let l1_7 := Nat.min MidBkt4_cfg.lenB len7
  runCyc21H midModCfg_65.dims midModCfg_65.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_65.1) (truncVec21H l1_7 dT1_65.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_65 : verifyModStagedV4_1042 99999999999 MidBkt4_cfg MidBkt4_dlog MidBkt4_ewin.1 midModCfg_65 midModGroups_65 midModSlots_65 dT1_65.1 dT2_65.1 dT3_65.1 dT4_65.1 uT5_65 dT6_65.1 uT7_65 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_65 (a n : ℕ) (ha : a < 65) (hc : a.Coprime 65) (h1 : 99999999999 < n) (h2 : n < 450000000001) :
    |Bmor10797aCore.Grid.psi 65 a n - (n : ℝ) / ((Nat.totient 65) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_65) (T5 := uT5_65) (T7 := uT7_65) MidBkt4_meta MidBkt4_micro MidBkt4_tileUnit_eq MidBkt4_tiles MidBkt4_dlog_eq MidBkt4_ewin.2 MidBkt4_chunks_ok (Bmor10797aEngine.periodOK_of_checkSortedKFast [2, 3, 7, 11, 17, 29] 65 227766 53760 1001700 947940 189221 126726600 [(3505, 59), (7009, 53), (10513, 47), (14017, 41), (21025, 29), (24529, 23), (28033, 17), (31537, 11), (38546, 64), (42050, 58), (49058, 46), (56066, 34), (59570, 28), (63074, 22), (66578, 16), (73586, 4), (77091, 63), (80595, 57), (84099, 51), (94611, 33), (98115, 27), (101619, 21), (108627, 9), (112131, 3), (115636, 62), (119140, 56), (126148, 44), (129652, 38), (133156, 32), (143668, 14), (147172, 8), (150676, 2), (154181, 61), (161189, 49), (164693, 43), (168197, 37), (171701, 31), (178709, 19), (185717, 7), (189221, 1), (196230, 54), (199734, 48), (203238, 42), (206742, 36), (213750, 24), (217254, 18), (220758, 12), (224262, 6)] baseOk_227766 (by decide +kernel)) dT1_65.2 dT2_65.2 dT3_65.2 dT4_65.2 rfl dT6_65.2 rfl midModOk_65 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
