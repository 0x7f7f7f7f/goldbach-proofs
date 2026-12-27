import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA09
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_77 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_77.winBase (Nat.mul 5 MidBkt4_cfg.off)) (Nat.mul 3 midModCfg_77.mBlk)
  let l1_5 := Nat.min MidBkt4_cfg.lenB len5
  runCyc21H midModCfg_77.dims midModCfg_77.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_77.1) (truncVec21H l1_5 dT1_77.1)

private def uT7_77 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_77.mBlk) (Nat.sub (Nat.mul 7 MidBkt4_cfg.off) midModCfg_77.winBase)
  let l1_7 := Nat.min MidBkt4_cfg.lenB len7
  runCyc21H midModCfg_77.dims midModCfg_77.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_77.1) (truncVec21H l1_7 dT1_77.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_77 : verifyModStagedV4_1042 99999999999 MidBkt4_cfg MidBkt4_dlog MidBkt4_ewin.1 midModCfg_77 midModGroups_77 midModSlots_77 dT1_77.1 dT2_77.1 dT3_77.1 dT4_77.1 uT5_77 dT6_77.1 uT7_77 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_77 (a n : ℕ) (ha : a < 77) (hc : a.Coprime 77) (h1 : 99999999999 < n) (h2 : n < 457000000001) :
    |Bmor10797aCore.Grid.psi 77 a n - (n : ℝ) / ((Nat.totient 77) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_77) (T5 := uT5_77) (T7 := uT7_77) MidBkt4_meta MidBkt4_micro MidBkt4_tileUnit_eq MidBkt4_tiles MidBkt4_dlog_eq MidBkt4_ewin.2 MidBkt4_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 77 192270 43008 827778 784770 189773 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_192270) dT1_77.2 dT2_77.2 dT3_77.2 dT4_77.2 rfl dT6_77.2 rfl midModOk_77 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
