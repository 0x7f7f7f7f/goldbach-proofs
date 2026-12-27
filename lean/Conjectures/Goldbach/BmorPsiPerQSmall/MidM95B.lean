import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA05
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_95 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_95.winBase (Nat.mul 5 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_95.mBlk)
  let l1_5 := Nat.min MidBkt2_cfg.lenB len5
  runCyc21H midModCfg_95.dims midModCfg_95.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_95.1) (truncVec21H l1_5 dT1_95.1)

private def uT7_95 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_95.mBlk) (Nat.sub (Nat.mul 7 MidBkt2_cfg.off) midModCfg_95.winBase)
  let l1_7 := Nat.min MidBkt2_cfg.lenB len7
  runCyc21H midModCfg_95.dims midModCfg_95.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_95.1) (truncVec21H l1_7 dT1_95.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_95 : verifyModStagedV4_1042 99999999999 MidBkt2_cfg MidBkt2_dlog MidBkt2_ewin.1 midModCfg_95 midModGroups_95 midModSlots_95 dT1_95.1 dT2_95.1 dT3_95.1 dT4_95.1 uT5_95 dT6_95.1 uT7_95 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_95 (a n : ℕ) (ha : a < 95) (hc : a.Coprime 95) (h1 : 99999999999 < n) (h2 : n < 475000000001) :
    |Bmor10797aCore.Grid.psi 95 a n - (n : ℝ) / ((Nat.totient 95) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_95) (T5 := uT5_95) (T7 := uT7_95) MidBkt2_meta MidBkt2_micro MidBkt2_tileUnit_eq MidBkt2_tiles MidBkt2_dlog_eq MidBkt2_ewin.2 MidBkt2_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 95 102102 23040 448782 425742 66635 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_102102) dT1_95.2 dT2_95.2 dT3_95.2 dT4_95.2 rfl dT6_95.2 rfl midModOk_95 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
