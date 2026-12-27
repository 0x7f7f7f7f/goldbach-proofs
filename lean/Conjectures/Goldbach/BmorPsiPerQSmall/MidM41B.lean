import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA12
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_41 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_41.winBase (Nat.mul 5 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_41.mBlk)
  let l1_5 := Nat.min MidBkt5_cfg.lenB len5
  runCyc21H midModCfg_41.dims midModCfg_41.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_41.1) (truncVec21H l1_5 dT1_41.1)

private def uT7_41 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_41.mBlk) (Nat.sub (Nat.mul 7 MidBkt5_cfg.off) midModCfg_41.winBase)
  let l1_7 := Nat.min MidBkt5_cfg.lenB len7
  runCyc21H midModCfg_41.dims midModCfg_41.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_41.1) (truncVec21H l1_7 dT1_41.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_41 : verifyModStagedV4_1042 99999999999 MidBkt5_cfg MidBkt5_dlog MidBkt5_ewin.1 midModCfg_41 midModGroups_41 midModSlots_41 dT1_41.1 dT2_41.1 dT3_41.1 dT4_41.1 uT5_41 dT6_41.1 uT7_41 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_41 (a n : ℕ) (ha : a < 41) (hc : a.Coprime 41) (h1 : 99999999999 < n) (h2 : n < 519000000001) :
    |Bmor10797aCore.Grid.psi 41 a n - (n : ℝ) / ((Nat.totient 41) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_41) (T5 := uT5_41) (T7 := uT7_41) MidBkt5_meta MidBkt5_micro MidBkt5_tileUnit_eq MidBkt5_tiles MidBkt5_dlog_eq MidBkt5_ewin.2 MidBkt5_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 41 510510 92160 2776560 2684400 348641 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_510510) dT1_41.2 dT2_41.2 dT3_41.2 dT4_41.2 rfl dT6_41.2 rfl midModOk_41 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
