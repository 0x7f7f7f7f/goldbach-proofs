import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA04
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_83 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_83.winBase (Nat.mul 5 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_83.mBlk)
  let l1_5 := Nat.min MidBkt2_cfg.lenB len5
  runCyc21H midModCfg_83.dims midModCfg_83.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_83.1) (truncVec21H l1_5 dT1_83.1)

private def uT7_83 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_83.mBlk) (Nat.sub (Nat.mul 7 MidBkt2_cfg.off) midModCfg_83.winBase)
  let l1_7 := Nat.min MidBkt2_cfg.lenB len7
  runCyc21H midModCfg_83.dims midModCfg_83.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_83.1) (truncVec21H l1_7 dT1_83.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_83 : verifyModStagedV4_1042 99999999999 MidBkt2_cfg MidBkt2_dlog MidBkt2_ewin.1 midModCfg_83 midModGroups_83 midModSlots_83 dT1_83.1 dT2_83.1 dT3_83.1 dT4_83.1 uT5_83 dT6_83.1 uT7_83 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_83 (a n : ℕ) (ha : a < 83) (hc : a.Coprime 83) (h1 : 99999999999 < n) (h2 : n < 521000000001) :
    |Bmor10797aCore.Grid.psi 83 a n - (n : ℝ) / ((Nat.totient 83) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_83) (T5 := uT5_83) (T7 := uT7_83) MidBkt2_meta MidBkt2_micro MidBkt2_tileUnit_eq MidBkt2_tiles MidBkt2_dlog_eq MidBkt2_ewin.2 MidBkt2_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 83 510510 92160 2776560 2684400 399797 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_510510) dT1_83.2 dT2_83.2 dT3_83.2 dT4_83.2 rfl dT6_83.2 rfl midModOk_83 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
