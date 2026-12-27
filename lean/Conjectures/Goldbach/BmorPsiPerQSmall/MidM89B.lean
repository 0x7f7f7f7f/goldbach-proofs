import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA01
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_89 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_89.winBase (Nat.mul 5 MidBkt1_cfg.off)) (Nat.mul 3 midModCfg_89.mBlk)
  let l1_5 := Nat.min MidBkt1_cfg.lenB len5
  runCyc21H midModCfg_89.dims midModCfg_89.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_89.1) (truncVec21H l1_5 dT1_89.1)

private def uT7_89 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_89.mBlk) (Nat.sub (Nat.mul 7 MidBkt1_cfg.off) midModCfg_89.winBase)
  let l1_7 := Nat.min MidBkt1_cfg.lenB len7
  runCyc21H midModCfg_89.dims midModCfg_89.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_89.1) (truncVec21H l1_7 dT1_89.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_89 : verifyModStagedV4_1042 99999999999 MidBkt1_cfg MidBkt1_dlog MidBkt1_ewin.1 midModCfg_89 midModGroups_89 midModSlots_89 dT1_89.1 dT2_89.1 dT3_89.1 dT4_89.1 uT5_89 dT6_89.1 uT7_89 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_89 (a n : ℕ) (ha : a < 89) (hc : a.Coprime 89) (h1 : 99999999999 < n) (h2 : n < 528000000001) :
    |Bmor10797aCore.Grid.psi 89 a n - (n : ℝ) / ((Nat.totient 89) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_89) (T5 := uT5_89) (T7 := uT7_89) MidBkt1_meta MidBkt1_micro MidBkt1_tileUnit_eq MidBkt1_tiles MidBkt1_dlog_eq MidBkt1_ewin.2 MidBkt1_chunks_ok BmorTaskGlue.periodOk_89 dT1_89.2 dT2_89.2 dT3_89.2 dT4_89.2 rfl dT6_89.2 rfl midModOk_89 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
