import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA06
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_105 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_105.winBase (Nat.mul 5 MidBkt3_cfg.off)) (Nat.mul 3 midModCfg_105.mBlk)
  let l1_5 := Nat.min MidBkt3_cfg.lenB len5
  runCyc21H midModCfg_105.dims midModCfg_105.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_105.1) (truncVec21H l1_5 dT1_105.1)

private def uT7_105 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_105.mBlk) (Nat.sub (Nat.mul 7 MidBkt3_cfg.off) midModCfg_105.winBase)
  let l1_7 := Nat.min MidBkt3_cfg.lenB len7
  runCyc21H midModCfg_105.dims midModCfg_105.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_105.1) (truncVec21H l1_7 dT1_105.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_105 : verifyModStagedV4_1042 99999999999 MidBkt3_cfg MidBkt3_dlog MidBkt3_ewin.1 midModCfg_105 midModGroups_105 midModSlots_105 dT1_105.1 dT2_105.1 dT3_105.1 dT4_105.1 uT5_105 dT6_105.1 uT7_105 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_105 (a n : ℕ) (ha : a < 105) (hc : a.Coprime 105) (h1 : 99999999999 < n) (h2 : n < 432000000001) :
    |Bmor10797aCore.Grid.psi 105 a n - (n : ℝ) / ((Nat.totient 105) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_105) (T5 := uT5_105) (T7 := uT7_105) MidBkt3_meta MidBkt3_micro MidBkt3_tileUnit_eq MidBkt3_tiles MidBkt3_dlog_eq MidBkt3_ewin.2 MidBkt3_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 105 111826 42240 429044 386804 110761 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_111826) dT1_105.2 dT2_105.2 dT3_105.2 dT4_105.2 rfl dT6_105.2 rfl midModOk_105 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
