import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA05
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_91 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_91.winBase (Nat.mul 5 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_91.mBlk)
  let l1_5 := Nat.min MidBkt2_cfg.lenB len5
  runCyc21H midModCfg_91.dims midModCfg_91.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_91.1) (truncVec21H l1_5 dT1_91.1)

private def uT7_91 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_91.mBlk) (Nat.sub (Nat.mul 7 MidBkt2_cfg.off) midModCfg_91.winBase)
  let l1_7 := Nat.min MidBkt2_cfg.lenB len7
  runCyc21H midModCfg_91.dims midModCfg_91.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_91.1) (truncVec21H l1_7 dT1_91.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_91 : verifyModStagedV4_1042 99999999999 MidBkt2_cfg MidBkt2_dlog MidBkt2_ewin.1 midModCfg_91 midModGroups_91 midModSlots_91 dT1_91.1 dT2_91.1 dT3_91.1 dT4_91.1 uT5_91 dT6_91.1 uT7_91 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_91 (a n : ℕ) (ha : a < 91) (hc : a.Coprime 91) (h1 : 99999999999 < n) (h2 : n < 471000000001) :
    |Bmor10797aCore.Grid.psi 91 a n - (n : ℝ) / ((Nat.totient 91) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_91) (T5 := uT5_91) (T7 := uT7_91) MidBkt2_meta MidBkt2_micro MidBkt2_tileUnit_eq MidBkt2_tiles MidBkt2_dlog_eq MidBkt2_ewin.2 MidBkt2_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 91 106590 23040 452610 429570 80821 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_106590) dT1_91.2 dT2_91.2 dT3_91.2 dT4_91.2 rfl dT6_91.2 rfl midModOk_91 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
