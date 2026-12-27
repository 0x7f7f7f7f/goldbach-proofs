import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA15
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_63 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_63.winBase (Nat.mul 5 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_63.mBlk)
  let l1_5 := Nat.min MidBkt5_cfg.lenB len5
  runCyc21H midModCfg_63.dims midModCfg_63.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_63.1) (truncVec21H l1_5 dT1_63.1)

private def uT7_63 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_63.mBlk) (Nat.sub (Nat.mul 7 MidBkt5_cfg.off) midModCfg_63.winBase)
  let l1_7 := Nat.min MidBkt5_cfg.lenB len7
  runCyc21H midModCfg_63.dims midModCfg_63.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_63.1) (truncVec21H l1_7 dT1_63.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_63 : verifyModStagedV4_1042 99999999999 MidBkt5_cfg MidBkt5_dlog MidBkt5_ewin.1 midModCfg_63 midModGroups_63 midModSlots_63 dT1_63.1 dT2_63.1 dT3_63.1 dT4_63.1 uT5_63 dT6_63.1 uT7_63 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_63 (a n : ℕ) (ha : a < 63) (hc : a.Coprime 63) (h1 : 99999999999 < n) (h2 : n < 447000000001) :
    |Bmor10797aCore.Grid.psi 63 a n - (n : ℝ) / ((Nat.totient 63) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_63) (T5 := uT5_63) (T7 := uT7_63) MidBkt5_meta MidBkt5_micro MidBkt5_tileUnit_eq MidBkt5_tiles MidBkt5_dlog_eq MidBkt5_ewin.2 MidBkt5_chunks_ok (Bmor10797aEngine.periodOK_of_checkSortedKFast [2, 5, 11, 13, 17, 19] 63 461890 138240 2425740 2287500 124637 296934120 [(7332, 26), (14664, 52), (29327, 41), (36658, 4), (58653, 19), (73316, 8), (80648, 34), (95311, 23), (117306, 38), (124637, 1), (139301, 53), (146632, 16), (161295, 5), (168627, 31), (183290, 20), (190622, 46), (212617, 61), (227280, 50), (234611, 13), (249274, 2), (271269, 17), (278601, 43), (293264, 32), (300596, 58), (315259, 47), (322590, 10), (337254, 62), (344585, 25), (366580, 40), (381243, 29), (388575, 55), (403238, 44), (425233, 59), (432564, 22), (447227, 11), (454559, 37)] baseOk_461890 (by decide +kernel)) dT1_63.2 dT2_63.2 dT3_63.2 dT4_63.2 rfl dT6_63.2 rfl midModOk_63 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
