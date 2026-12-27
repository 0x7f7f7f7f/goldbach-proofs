import Conjectures.Goldbach.BmorPsiPerQSmall.MidMA03
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

private def uT5_73 : List ℕ :=
  let len5 := Nat.add (Nat.sub midModCfg_73.winBase (Nat.mul 5 MidBkt2_cfg.off)) (Nat.mul 3 midModCfg_73.mBlk)
  let l1_5 := Nat.min MidBkt2_cfg.lenB len5
  runCyc21H midModCfg_73.dims midModCfg_73.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 dT4_73.1) (truncVec21H l1_5 dT1_73.1)

private def uT7_73 : List ℕ :=
  let len7 := Nat.sub (Nat.mul 3 midModCfg_73.mBlk) (Nat.sub (Nat.mul 7 MidBkt2_cfg.off) midModCfg_73.winBase)
  let l1_7 := Nat.min MidBkt2_cfg.lenB len7
  runCyc21H midModCfg_73.dims midModCfg_73.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 dT6_73.1) (truncVec21H l1_7 dT1_73.1)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem midModOk_73 : verifyModStagedV4_1042 99999999999 MidBkt2_cfg MidBkt2_dlog MidBkt2_ewin.1 midModCfg_73 midModGroups_73 midModSlots_73 dT1_73.1 dT2_73.1 dT3_73.1 dT4_73.1 uT5_73 dT6_73.1 uT7_73 = true := by decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem mid_bound_73 (a n : ℕ) (ha : a < 73) (hc : a.Coprime 73) (h1 : 99999999999 < n) (h2 : n < 511000000001) :
    |Bmor10797aCore.Grid.psi 73 a n - (n : ℝ) / ((Nat.totient 73) : ℝ)| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  verifyModStagedV4_1042_sound (m := midModCfg_73) (T5 := uT5_73) (T7 := uT7_73) MidBkt2_meta MidBkt2_micro MidBkt2_tileUnit_eq MidBkt2_tiles MidBkt2_dlog_eq MidBkt2_ewin.2 MidBkt2_chunks_ok BmorTaskGlue.periodOk_73 dT1_73.2 dT2_73.2 dT3_73.2 dT4_73.2 rfl dT6_73.2 rfl midModOk_73 a ha hc n h1 h2

end Conjectures.Goldbach.BmorPsiPerQSmall
end
