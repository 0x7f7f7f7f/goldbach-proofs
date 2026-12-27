import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA16
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_29 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_29.winBase (Nat.mul 5 MidBkt6_cfg.off)) (Nat.mul 3 midModCfg_29.mBlk)
  let l1_5 := Nat.min MidBkt6_cfg.lenB len5
  runCyc21H midModCfg_29.dims midModCfg_29.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_29.1) (truncVec21H l1_5 dT1_29.1)

private def uT7_29 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_29.mBlk) (Nat.sub (Nat.mul 7 MidBkt6_cfg.off) midModCfg_29.winBase)
  let l1_7 := Nat.min MidBkt6_cfg.lenB len7
  runCyc21H midModCfg_29.dims midModCfg_29.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_29.1) (truncVec21H l1_7 dT1_29.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_29 : verifyModStagedV4_1042 99999999999 MidBkt6_cfg MidBkt6_dlog MidBkt6_ewin.1 midModCfg_29 midModGroups_29 midModSlots_29 dT1_29.1 dT2_29.1 dT3_29.1 dT4_29.1 uT5_29 dT6_29.1 uT7_29 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_29 (a n : ℕ) (ha : a < 29) (hc : a.Coprime 29) (h1 : 99999999999 < n) (h2 : n < 519000000001) :
    |Bmor10797aCore.Grid.psi 29 a n - (n : ℝ) / ((Nat.totient 29) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_29) (T5 := uT5_29) (T7 := uT7_29) MidBkt6_meta MidBkt6_micro MidBkt6_tileUnit_eq MidBkt6_tiles MidBkt6_dlog_eq MidBkt6_ewin.2 MidBkt6_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 29 510510 92160 2776560 2684400 88019 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_510510) dT1_29.2 dT2_29.2 dT3_29.2 dT4_29.2 rfl dT6_29.2 rfl midModOk_29 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
