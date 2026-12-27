import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA02
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_103 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_103.winBase (Nat.mul 5 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_103.mBlk)
  let l1_5 := Nat.min MidBkt1_cfg.lenB len5
  runCyc21H midModCfg_103.dims midModCfg_103.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_103.1) (truncVec21H l1_5 dT1_103.1)

private def uT7_103 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_103.mBlk) (Nat.sub (Nat.mul 7 MidBkt1_cfg.off) midModCfg_103.winBase)
  let l1_7 := Nat.min MidBkt1_cfg.lenB len7
  runCyc21H midModCfg_103.dims midModCfg_103.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_103.1) (truncVec21H l1_7 dT1_103.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_103 : verifyModStagedV4_1042 99999999999 MidBkt1_cfg MidBkt1_dlog MidBkt1_ewin.1 midModCfg_103 midModGroups_103 midModSlots_103 dT1_103.1 dT2_103.1 dT3_103.1 dT4_103.1 uT5_103 dT6_103.1 uT7_103 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_103 (a n : ℕ) (ha : a < 103) (hc : a.Coprime 103) (h1 : 99999999999 < n) (h2 : n < 542000000001) :
    |Bmor10797aCore.Grid.psi 103 a n - (n : ℝ) / ((Nat.totient 103) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_103) (T5 := uT5_103) (T7 := uT7_103) MidBkt1_meta MidBkt1_micro MidBkt1_tileUnit_eq MidBkt1_tiles MidBkt1_dlog_eq MidBkt1_ewin.2 MidBkt1_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 103 510510 92160 2776560 2684400 376687 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_510510) dT1_103.2 dT2_103.2 dT3_103.2 dT4_103.2 rfl dT6_103.2 rfl midModOk_103 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
