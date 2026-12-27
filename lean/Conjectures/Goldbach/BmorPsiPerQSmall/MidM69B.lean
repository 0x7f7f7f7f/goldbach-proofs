import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA15
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_69 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_69.winBase (Nat.mul 5 MidBkt5_cfg.off)) (Nat.mul 3 midModCfg_69.mBlk)
  let l1_5 := Nat.min MidBkt5_cfg.lenB len5
  runCyc21H midModCfg_69.dims midModCfg_69.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_69.1) (truncVec21H l1_5 dT1_69.1)

private def uT7_69 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_69.mBlk) (Nat.sub (Nat.mul 7 MidBkt5_cfg.off) midModCfg_69.winBase)
  let l1_7 := Nat.min MidBkt5_cfg.lenB len7
  runCyc21H midModCfg_69.dims midModCfg_69.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_69.1) (truncVec21H l1_7 dT1_69.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_69 : verifyModStagedV4_1042 99999999999 MidBkt5_cfg MidBkt5_dlog MidBkt5_ewin.1 midModCfg_69 midModGroups_69 midModSlots_69 dT1_69.1 dT2_69.1 dT3_69.1 dT4_69.1 uT5_69 dT6_69.1 uT7_69 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_69 (a n : ℕ) (ha : a < 69) (hc : a.Coprime 69) (h1 : 99999999999 < n) (h2 : n < 466000000001) :
    |Bmor10797aCore.Grid.psi 69 a n - (n : ℝ) / ((Nat.totient 69) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_69) (T5 := uT5_69) (T7 := uT7_69) MidBkt5_meta MidBkt5_micro MidBkt5_tileUnit_eq MidBkt5_tiles MidBkt5_dlog_eq MidBkt5_ewin.2 MidBkt5_chunks_ok (Bmor10797aEngine.periodOK_of_inv_univ_of_bounds 69 170170 46080 755880 709800 138109 (by decide) (by decide) (by decide) BmorTaskGlue.baseOk_170170) dT1_69.2 dT2_69.2 dT3_69.2 dT4_69.2 rfl dT6_69.2 rfl midModOk_69 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
