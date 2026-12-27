import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA07
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_81 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_81.winBase (Nat.mul 5 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_81.mBlk)
  let l1_5 := Nat.min MidBkt3_cfg.lenB len5
  runCyc21H midModCfg_81.dims midModCfg_81.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_81.1) (truncVec21H l1_5 dT1_81.1)

private def uT7_81 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_81.mBlk) (Nat.sub (Nat.mul 7 MidBkt3_cfg.off) midModCfg_81.winBase)
  let l1_7 := Nat.min MidBkt3_cfg.lenB len7
  runCyc21H midModCfg_81.dims midModCfg_81.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_81.1) (truncVec21H l1_7 dT1_81.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_81 : verifyModStagedV4_1042 99999999999 MidBkt3_cfg MidBkt3_dlog MidBkt3_ewin.1 midModCfg_81 midModGroups_81 midModSlots_81 dT1_81.1 dT2_81.1 dT3_81.1 dT4_81.1 uT5_81 dT6_81.1 uT7_81 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_81 (a n : ℕ) (ha : a < 81) (hc : a.Coprime 81) (h1 : 99999999999 < n) (h2 : n < 478000000001) :
    |Bmor10797aCore.Grid.psi 81 a n - (n : ℝ) / ((Nat.totient 81) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_81) (T5 := uT5_81) (T7 := uT7_81) MidBkt3_meta MidBkt3_micro MidBkt3_tileUnit_eq MidBkt3_tiles MidBkt3_dlog_eq MidBkt3_ewin.2 MidBkt3_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 81 190190 51840 830070 778230 93921 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_190190) dT1_81.2 dT2_81.2 dT3_81.2 dT4_81.2 rfl dT6_81.2 rfl midModOk_81 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
