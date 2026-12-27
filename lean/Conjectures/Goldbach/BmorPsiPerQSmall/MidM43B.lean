import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA13
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_43 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_43.winBase (Nat.mul 5 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_43.mBlk)
  let l1_5 := Nat.min MidBkt5_cfg.lenB len5
  runCyc21H midModCfg_43.dims midModCfg_43.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_43.1) (truncVec21H l1_5 dT1_43.1)

private def uT7_43 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_43.mBlk) (Nat.sub (Nat.mul 7 MidBkt5_cfg.off) midModCfg_43.winBase)
  let l1_7 := Nat.min MidBkt5_cfg.lenB len7
  runCyc21H midModCfg_43.dims midModCfg_43.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_43.1) (truncVec21H l1_7 dT1_43.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_43 : verifyModStagedV4_1042 99999999999 MidBkt5_cfg MidBkt5_dlog MidBkt5_ewin.1 midModCfg_43 midModGroups_43 midModSlots_43 dT1_43.1 dT2_43.1 dT3_43.1 dT4_43.1 uT5_43 dT6_43.1 uT7_43 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_43 (a n : ℕ) (ha : a < 43) (hc : a.Coprime 43) (h1 : 99999999999 < n) (h2 : n < 519000000001) :
    |Bmor10797aCore.Grid.psi 43 a n - (n : ℝ) / ((Nat.totient 43) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_43) (T5 := uT5_43) (T7 := uT7_43) MidBkt5_meta MidBkt5_micro MidBkt5_tileUnit_eq MidBkt5_tiles MidBkt5_dlog_eq MidBkt5_ewin.2 MidBkt5_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 43 510510 92160 2776560 2684400 35617 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_510510) dT1_43.2 dT2_43.2 dT3_43.2 dT4_43.2 rfl dT6_43.2 rfl midModOk_43 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
