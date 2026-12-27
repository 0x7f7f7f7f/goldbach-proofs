import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA06
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_61 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_61.winBase (Nat.mul 5 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_61.mBlk)
  let l1_5 := Nat.min MidBkt3_cfg.lenB len5
  runCyc21H midModCfg_61.dims midModCfg_61.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_61.1) (truncVec21H l1_5 dT1_61.1)

private def uT7_61 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_61.mBlk) (Nat.sub (Nat.mul 7 MidBkt3_cfg.off) midModCfg_61.winBase)
  let l1_7 := Nat.min MidBkt3_cfg.lenB len7
  runCyc21H midModCfg_61.dims midModCfg_61.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_61.1) (truncVec21H l1_7 dT1_61.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_61 : verifyModStagedV4_1042 99999999999 MidBkt3_cfg MidBkt3_dlog MidBkt3_ewin.1 midModCfg_61 midModGroups_61 midModSlots_61 dT1_61.1 dT2_61.1 dT3_61.1 dT4_61.1 uT5_61 dT6_61.1 uT7_61 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_61 (a n : ℕ) (ha : a < 61) (hc : a.Coprime 61) (h1 : 99999999999 < n) (h2 : n < 498000000001) :
    |Bmor10797aCore.Grid.psi 61 a n - (n : ℝ) / ((Nat.totient 61) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_61) (T5 := uT5_61) (T7 := uT7_61) MidBkt3_meta MidBkt3_micro MidBkt3_tileUnit_eq MidBkt3_tiles MidBkt3_dlog_eq MidBkt3_ewin.2 MidBkt3_chunks_ok (Bmor10797aEngine.periodOK_of_checkSortedKFast [2, 3, 5, 7, 11, 13, 17] 61 510510 92160 2776560 2684400 502141 333118560 [(8370, 60), (16739, 59), (25108, 58), (33477, 57), (41846, 56), (50215, 55), (58584, 54), (66953, 53), (75322, 52), (83691, 51), (92060, 50), (100429, 49), (108798, 48), (117167, 47), (125536, 46), (133905, 45), (142274, 44), (150643, 43), (159012, 42), (167381, 41), (175750, 40), (184119, 39), (192488, 38), (200857, 37), (209226, 36), (217595, 35), (225964, 34), (234333, 33), (242702, 32), (251071, 31), (259440, 30), (267809, 29), (276178, 28), (284547, 27), (292916, 26), (301285, 25), (309654, 24), (318023, 23), (326392, 22), (334761, 21), (343130, 20), (351499, 19), (359868, 18), (368237, 17), (376606, 16), (384975, 15), (393344, 14), (401713, 13), (410082, 12), (418451, 11), (426820, 10), (435189, 9), (443558, 8), (451927, 7), (460296, 6), (468665, 5), (477034, 4), (485403, 3), (493772, 2), (502141, 1)] BmorTaskGlue.baseOk_510510 (by decide +kernel)) dT1_61.2 dT2_61.2 dT3_61.2 dT4_61.2 rfl dT6_61.2 rfl midModOk_61 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
