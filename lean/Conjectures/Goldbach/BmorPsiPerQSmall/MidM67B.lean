import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA07
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_67 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_67.winBase (Nat.mul 5 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_67.mBlk)
  let l1_5 := Nat.min MidBkt3_cfg.lenB len5
  runCyc21H midModCfg_67.dims midModCfg_67.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_67.1) (truncVec21H l1_5 dT1_67.1)

private def uT7_67 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_67.mBlk) (Nat.sub (Nat.mul 7 MidBkt3_cfg.off) midModCfg_67.winBase)
  let l1_7 := Nat.min MidBkt3_cfg.lenB len7
  runCyc21H midModCfg_67.dims midModCfg_67.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_67.1) (truncVec21H l1_7 dT1_67.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_67 : verifyModStagedV4_1042 99999999999 MidBkt3_cfg MidBkt3_dlog MidBkt3_ewin.1 midModCfg_67 midModGroups_67 midModSlots_67 dT1_67.1 dT2_67.1 dT3_67.1 dT4_67.1 uT5_67 dT6_67.1 uT7_67 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_67 (a n : ℕ) (ha : a < 67) (hc : a.Coprime 67) (h1 : 99999999999 < n) (h2 : n < 505000000001) :
    |Bmor10797aCore.Grid.psi 67 a n - (n : ℝ) / ((Nat.totient 67) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_67) (T5 := uT5_67) (T7 := uT7_67) MidBkt3_meta MidBkt3_micro MidBkt3_tileUnit_eq MidBkt3_tiles MidBkt3_dlog_eq MidBkt3_ewin.2 MidBkt3_chunks_ok (Bmor10797aEngine.periodOK_of_checkSortedKFast [2, 3, 5, 7, 11, 13, 17] 67 510510 92160 2776560 2684400 289543 365884320 [(7620, 30), (15240, 60), (22859, 23), (30479, 53), (38098, 16), (45718, 46), (53337, 9), (60957, 39), (68576, 2), (76196, 32), (83816, 62), (91435, 25), (99055, 55), (106674, 18), (114294, 48), (121913, 11), (129533, 41), (137152, 4), (144772, 34), (152392, 64), (160011, 27), (167631, 57), (175250, 20), (182870, 50), (190489, 13), (198109, 43), (205728, 6), (213348, 36), (220968, 66), (228587, 29), (236207, 59), (243826, 22), (251446, 52), (259065, 15), (266685, 45), (274304, 8), (281924, 38), (289543, 1), (297163, 31), (304783, 61), (312402, 24), (320022, 54), (327641, 17), (335261, 47), (342880, 10), (350500, 40), (358119, 3), (365739, 33), (373359, 63), (380978, 26), (388598, 56), (396217, 19), (403837, 49), (411456, 12), (419076, 42), (426695, 5), (434315, 35), (441935, 65), (449554, 28), (457174, 58), (464793, 21), (472413, 51), (480032, 14), (487652, 44), (495271, 7), (502891, 37)] BmorTaskGlue.baseOk_510510 (by decide +kernel)) dT1_67.2 dT2_67.2 dT3_67.2 dT4_67.2 rfl dT6_67.2 rfl midModOk_67 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
