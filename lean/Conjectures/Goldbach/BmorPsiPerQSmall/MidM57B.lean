import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA14
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_57 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_57.winBase (Nat.mul 5 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_57.mBlk)
  let l1_5 := Nat.min MidBkt5_cfg.lenB len5
  runCyc21H midModCfg_57.dims midModCfg_57.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_57.1) (truncVec21H l1_5 dT1_57.1)

private def uT7_57 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_57.mBlk) (Nat.sub (Nat.mul 7 MidBkt5_cfg.off) midModCfg_57.winBase)
  let l1_7 := Nat.min MidBkt5_cfg.lenB len7
  runCyc21H midModCfg_57.dims midModCfg_57.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_57.1) (truncVec21H l1_7 dT1_57.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_57 : verifyModStagedV4_1042 99999999999 MidBkt5_cfg MidBkt5_dlog MidBkt5_ewin.1 midModCfg_57 midModGroups_57 midModSlots_57 dT1_57.1 dT2_57.1 dT3_57.1 dT4_57.1 uT5_57 dT6_57.1 uT7_57 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_57 (a n : ℕ) (ha : a < 57) (hc : a.Coprime 57) (h1 : 99999999999 < n) (h2 : n < 464000000001) :
    |Bmor10797aCore.Grid.psi 57 a n - (n : ℝ) / ((Nat.totient 57) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_57) (T5 := uT5_57) (T7 := uT7_57) MidBkt5_meta MidBkt5_micro MidBkt5_tileUnit_eq MidBkt5_tiles MidBkt5_dlog_eq MidBkt5_ewin.2 MidBkt5_chunks_ok (Bmor10797aEngine.periodOK_of_checkSortedKFast [2, 5, 7, 11, 13, 17] 57 170170 46080 755880 709800 122403 83543760 [(2986, 32), (5971, 7), (11942, 14), (14928, 46), (20899, 53), (23884, 28), (29855, 35), (32840, 10), (38811, 17), (41797, 49), (47768, 56), (50753, 31), (59709, 13), (65680, 20), (68666, 52), (74636, 2), (77622, 34), (83593, 41), (86578, 16), (92549, 23), (95535, 55), (101505, 5), (104491, 37), (110462, 44), (119418, 26), (122403, 1), (128374, 8), (131360, 40), (137331, 47), (140316, 22), (146287, 29), (149272, 4), (155243, 11), (158229, 43), (164200, 50), (167185, 25)] BmorTaskGlue.baseOk_170170 (by decide +kernel)) dT1_57.2 dT2_57.2 dT3_57.2 dT4_57.2 rfl dT6_57.2 rfl midModOk_57 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
