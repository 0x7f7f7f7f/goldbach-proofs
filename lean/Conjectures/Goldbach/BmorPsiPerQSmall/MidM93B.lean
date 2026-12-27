import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA10
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_93 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_93.winBase (Nat.mul 5 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_93.mBlk)
  let l1_5 := Nat.min MidBkt4_cfg.lenB len5
  runCyc21H midModCfg_93.dims midModCfg_93.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_93.1) (truncVec21H l1_5 dT1_93.1)

private def uT7_93 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_93.mBlk) (Nat.sub (Nat.mul 7 MidBkt4_cfg.off) midModCfg_93.winBase)
  let l1_7 := Nat.min MidBkt4_cfg.lenB len7
  runCyc21H midModCfg_93.dims midModCfg_93.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_93.1) (truncVec21H l1_7 dT1_93.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_93 : verifyModStagedV4_1042 99999999999 MidBkt4_cfg MidBkt4_dlog MidBkt4_ewin.1 midModCfg_93 midModGroups_93 midModSlots_93 dT1_93.1 dT2_93.1 dT3_93.1 dT4_93.1 uT5_93 dT6_93.1 uT7_93 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_93 (a n : ℕ) (ha : a < 93) (hc : a.Coprime 93) (h1 : 99999999999 < n) (h2 : n < 480000000001) :
    |Bmor10797aCore.Grid.psi 93 a n - (n : ℝ) / ((Nat.totient 93) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_93) (T5 := uT5_93) (T7 := uT7_93) MidBkt4_meta MidBkt4_micro MidBkt4_tileUnit_eq MidBkt4_tiles MidBkt4_dlog_eq MidBkt4_ewin.2 MidBkt4_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 93 190190 51840 830070 778230 75667 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_190190) dT1_93.2 dT2_93.2 dT3_93.2 dT4_93.2 rfl dT6_93.2 rfl midModOk_93 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
