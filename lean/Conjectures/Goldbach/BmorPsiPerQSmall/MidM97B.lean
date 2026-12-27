import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA01
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_97 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_97.winBase (Nat.mul 5 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_97.mBlk)
  let l1_5 := Nat.min MidBkt1_cfg.lenB len5
  runCyc21H midModCfg_97.dims midModCfg_97.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_97.1) (truncVec21H l1_5 dT1_97.1)

private def uT7_97 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_97.mBlk) (Nat.sub (Nat.mul 7 MidBkt1_cfg.off) midModCfg_97.winBase)
  let l1_7 := Nat.min MidBkt1_cfg.lenB len7
  runCyc21H midModCfg_97.dims midModCfg_97.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_97.1) (truncVec21H l1_7 dT1_97.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_97 : verifyModStagedV4_1042 99999999999 MidBkt1_cfg MidBkt1_dlog MidBkt1_ewin.1 midModCfg_97 midModGroups_97 midModSlots_97 dT1_97.1 dT2_97.1 dT3_97.1 dT4_97.1 uT5_97 dT6_97.1 uT7_97 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_97 (a n : ℕ) (ha : a < 97) (hc : a.Coprime 97) (h1 : 99999999999 < n) (h2 : n < 536000000001) :
    |Bmor10797aCore.Grid.psi 97 a n - (n : ℝ) / ((Nat.totient 97) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_97) (T5 := uT5_97) (T7 := uT7_97) MidBkt1_meta MidBkt1_micro MidBkt1_tileUnit_eq MidBkt1_tiles MidBkt1_dlog_eq MidBkt1_ewin.2 MidBkt1_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 97 510510 92160 2776560 2684400 5263 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_510510) dT1_97.2 dT2_97.2 dT3_97.2 dT4_97.2 rfl dT6_97.2 rfl midModOk_97 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
