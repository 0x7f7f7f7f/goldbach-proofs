import Conjectures.Goldbach.BmorPsiPerQSmall.LowRYFastSound
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY01
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY02
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY03
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY04
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY05
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY06
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY07
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY08
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY09
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY10
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY11
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY12
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY13
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY14
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY15
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY16
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY17
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRY18

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

set_option maxRecDepth 65536 in
private def ryCfgOk_0Box : PLift (ryZoneCfgValid ryZoneCfg_0 = true) := ⟨by decide +kernel⟩
private theorem ryPre_sgs_0 : ryPreSub.1.sgs_0 = ryZoneCfg_0.sgsDesc.map mkSubGroupPre := by
  rw [ryPreSub.2]; rfl
set_option maxRecDepth 65536 in
private def ryCfgOk_1Box : PLift (ryZoneCfgValid ryZoneCfg_1 = true) := ⟨by decide +kernel⟩
private theorem ryPre_sgs_1 : ryPreSub.1.sgs_1 = ryZoneCfg_1.sgsDesc.map mkSubGroupPre := by
  rw [ryPreSub.2]; rfl
set_option maxRecDepth 65536 in
private def ryCfgOk_2Box : PLift (ryZoneCfgValid ryZoneCfg_2 = true) := ⟨by decide +kernel⟩
private theorem ryPre_sgs_2 : ryPreSub.1.sgs_2 = ryZoneCfg_2.sgsDesc.map mkSubGroupPre := by
  rw [ryPreSub.2]; rfl
set_option maxRecDepth 65536 in
private def ryCfgOk_3Box : PLift (ryZoneCfgValid ryZoneCfg_3 = true) := ⟨by decide +kernel⟩
private theorem ryPre_sgs_3 : ryPreSub.1.sgs_3 = ryZoneCfg_3.sgsDesc.map mkSubGroupPre := by
  rw [ryPreSub.2]; rfl
set_option maxRecDepth 65536 in
private def ryCfgOk_4Box : PLift (ryZoneCfgValid ryZoneCfg_4 = true) := ⟨by decide +kernel⟩
private theorem ryPre_sgs_4 : ryPreSub.1.sgs_4 = ryZoneCfg_4.sgsDesc.map mkSubGroupPre := by
  rw [ryPreSub.2]; rfl
set_option maxRecDepth 65536 in
private def ryCfgOk_5Box : PLift (ryZoneCfgValid ryZoneCfg_5 = true) := ⟨by decide +kernel⟩
private theorem ryPre_sgs_5 : ryPreSub.1.sgs_5 = ryZoneCfg_5.sgsDesc.map mkSubGroupPre := by
  rw [ryPreSub.2]; rfl
set_option maxRecDepth 65536 in
private def ryCfgOk_6Box : PLift (ryZoneCfgValid ryZoneCfg_6 = true) := ⟨by decide +kernel⟩
private theorem ryPre_sgs_6 : ryPreSub.1.sgs_6 = ryZoneCfg_6.sgsDesc.map mkSubGroupPre := by
  rw [ryPreSub.2]; rfl
set_option maxRecDepth 65536 in
private def ryCfgOk_7Box : PLift (ryZoneCfgValid ryZoneCfg_7 = true) := ⟨by decide +kernel⟩
private theorem ryPre_sgs_7 : ryPreSub.1.sgs_7 = ryZoneCfg_7.sgsDesc.map mkSubGroupPre := by
  rw [ryPreSub.2]; rfl
set_option maxRecDepth 65536 in
private def ryCfgOk_8Box : PLift (ryZoneCfgValid ryZoneCfg_8 = true) := ⟨by decide +kernel⟩
private theorem ryPre_sgs_8 : ryPreSub.1.sgs_8 = ryZoneCfg_8.sgsDesc.map mkSubGroupPre := by
  rw [ryPreSub.2]; rfl

private theorem stepPreN {n b : ℕ} {st dest : SuperState}
    (hLo : Nat.ble 1 b = true) (hHi : Nat.ble (b + 128 * n) lastBlock = true)
    (hInv : SuperSlotInv (b * 65536) st) (hok : checkPreSuperN ryPreSub.1 n b st dest = true) :
    SuperSlotInv ((b + 128 * n) * 65536) dest :=
  checkPreSuperN_sound verifiedLogTable ryPreSub.2 (Nat.le_of_ble_eq_true hLo) (Nat.le_of_ble_eq_true hHi) hInv hok

private theorem stepZ128 {cfg : RYZoneCfg} {sgs : List SubGroupPre} {b : ℕ} {st dest : SuperState}
    (hcfg : ryZoneCfgValid cfg = true) (hsgs : sgs = cfg.sgsDesc.map mkSubGroupPre)
    (hLo : Nat.ble 1 b = true) (hHi : Nat.ble (b + 128) lastBlock = true)
    (hInv : SuperSlotInv (b * 65536) st) (hok : checkSuperZone128 cfg ryPreSub.1 sgs b st dest = true) :
    SuperSlotInv ((b + 128) * 65536) dest ∧ ClosedRYValid cfg b (b + 128) :=
  checkSuperZone128_sound verifiedLogTable hcfg ryPreSub.2 hsgs (Nat.le_of_ble_eq_true hLo) (Nat.le_of_ble_eq_true hHi) hInv hok


set_option maxRecDepth 65536 in
private def ryFastCtxOkBox : PLift (ryFastCtxOk ryFastSub.1 ryPreSub.1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def ryZFastOk_0Box : PLift (zoneFastCfgOk ryZFast_0Sub.1 ryZoneCfg_0 ryPreSub.1 ryPreSub.1.sgs_0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def ryZFastOk_1Box : PLift (zoneFastCfgOk ryZFast_1Sub.1 ryZoneCfg_1 ryPreSub.1 ryPreSub.1.sgs_1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def ryZFastOk_2Box : PLift (zoneFastCfgOk ryZFast_2Sub.1 ryZoneCfg_2 ryPreSub.1 ryPreSub.1.sgs_2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def ryZFastOk_3Box : PLift (zoneFastCfgOk ryZFast_3Sub.1 ryZoneCfg_3 ryPreSub.1 ryPreSub.1.sgs_3 = true) := ⟨by decide +kernel⟩

private theorem stepZ128Fast {cfg : RYZoneCfg} {sgs : List SubGroupPre} {zc : RYZoneFastCfg}
    {b : ℕ} {st dest : SuperState}
    (hcfg : ryZoneCfgValid cfg = true) (hsgs : sgs = cfg.sgsDesc.map mkSubGroupPre)
    (hzc : zoneFastCfgOk zc cfg ryPreSub.1 sgs = true)
    (hLo : Nat.ble 1 b = true) (hHi : Nat.ble (b + 128 * 1) lastBlock = true)
    (hInv : SuperSlotInv (b * 65536) st)
    (hok : checkSuperZoneNFast zc ryFastSub.1 ryPreSub.1 1 b st dest = true) :
    SuperSlotInv ((b + 128) * 65536) dest ∧ ClosedRYValid cfg b (b + 128) := by
  have h := checkSuperZoneNFast_sound verifiedLogTable hcfg ryFastSub.2 ryPreSub.2 ryFastCtxOkBox.down hsgs hzc
    (Nat.le_of_ble_eq_true hLo) (Nat.le_of_ble_eq_true hHi) hInv hok
  simpa only [Nat.mul_one] using h

private theorem ry_inv_1 : SuperSlotInv (2048 * 65536) ryBCP1 := by
  have hs0 := checkChunk0_0to32_sound verifiedLogTable ryStep_1_0Box.down
  have hs1 := checkChunk0_128_sound verifiedLogTable (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hs0 ryStep_1_1Box.down
  have hs2 := checkChunk0_128_sound verifiedLogTable (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hs1 ryStep_1_2Box.down
  have hs3 := checkChunk0_128_sound verifiedLogTable (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hs2 ryStep_1_3Box.down
  have hs4 := checkChunk0_416to512_sound verifiedLogTable hs3 ryStep_1_4Box.down
  have hs5 := stepPreN rfl rfl hs4 ryStep_1_5Box.down
  have hs6 := stepPreN rfl rfl hs5 ryStep_1_6Box.down
  have hs7 := stepPreN rfl rfl hs6 ryStep_1_7Box.down
  have hs8 := stepPreN rfl rfl hs7 ryStep_1_8Box.down
  exact hs8

private theorem ry_inv_2 : SuperSlotInv (4992 * 65536) ryBCP2 := by
  have hs0 := stepPreN rfl rfl ry_inv_1 ryStep_2_0Box.down
  have hs1 := stepPreN rfl rfl hs0 ryStep_2_1Box.down
  have hs2 := stepPreN rfl rfl hs1 ryStep_2_2Box.down
  have hs3 := stepPreN rfl rfl hs2 ryStep_2_3Box.down
  have hs4 := stepPreN rfl rfl hs3 ryStep_2_4Box.down
  have hs5 := stepPreN rfl rfl hs4 ryStep_2_5Box.down
  have hs6 := stepPreN rfl rfl hs5 ryStep_2_6Box.down
  have hs7 := stepPreN rfl rfl hs6 ryStep_2_7Box.down
  exact hs7

private theorem ry_shard_3 : SuperSlotInv (6144 * 65536) ryBCP3 ∧ ClosedRYValid ryZoneCfg_0 4992 6144 := by
  have hs0 := stepZ128Fast ryCfgOk_0Box.down ryPre_sgs_0 ryZFastOk_0Box.down rfl rfl ry_inv_2 ryStep_3_0Box.down
  have hs1 := stepZ128Fast ryCfgOk_0Box.down ryPre_sgs_0 ryZFastOk_0Box.down rfl rfl hs0.1 ryStep_3_1Box.down
  have hs2 := stepZ128Fast ryCfgOk_0Box.down ryPre_sgs_0 ryZFastOk_0Box.down rfl rfl hs1.1 ryStep_3_2Box.down
  have hs3 := stepZ128Fast ryCfgOk_0Box.down ryPre_sgs_0 ryZFastOk_0Box.down rfl rfl hs2.1 ryStep_3_3Box.down
  have hs4 := stepZ128Fast ryCfgOk_0Box.down ryPre_sgs_0 ryZFastOk_0Box.down rfl rfl hs3.1 ryStep_3_4Box.down
  have hs5 := stepZ128Fast ryCfgOk_0Box.down ryPre_sgs_0 ryZFastOk_0Box.down rfl rfl hs4.1 ryStep_3_5Box.down
  have hs6 := stepZ128Fast ryCfgOk_0Box.down ryPre_sgs_0 ryZFastOk_0Box.down rfl rfl hs5.1 ryStep_3_6Box.down
  have hs7 := stepZ128Fast ryCfgOk_0Box.down ryPre_sgs_0 ryZFastOk_0Box.down rfl rfl hs6.1 ryStep_3_7Box.down
  have hs8 := stepZ128Fast ryCfgOk_0Box.down ryPre_sgs_0 ryZFastOk_0Box.down rfl rfl hs7.1 ryStep_3_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_4 : SuperSlotInv (7296 * 65536) ryBCP4 ∧ ClosedRYValid ryZoneCfg_1 6144 7296 := by
  have hs0 := stepZ128Fast ryCfgOk_1Box.down ryPre_sgs_1 ryZFastOk_1Box.down rfl rfl ry_shard_3.1 ryStep_4_0Box.down
  have hs1 := stepZ128Fast ryCfgOk_1Box.down ryPre_sgs_1 ryZFastOk_1Box.down rfl rfl hs0.1 ryStep_4_1Box.down
  have hs2 := stepZ128Fast ryCfgOk_1Box.down ryPre_sgs_1 ryZFastOk_1Box.down rfl rfl hs1.1 ryStep_4_2Box.down
  have hs3 := stepZ128Fast ryCfgOk_1Box.down ryPre_sgs_1 ryZFastOk_1Box.down rfl rfl hs2.1 ryStep_4_3Box.down
  have hs4 := stepZ128Fast ryCfgOk_1Box.down ryPre_sgs_1 ryZFastOk_1Box.down rfl rfl hs3.1 ryStep_4_4Box.down
  have hs5 := stepZ128Fast ryCfgOk_1Box.down ryPre_sgs_1 ryZFastOk_1Box.down rfl rfl hs4.1 ryStep_4_5Box.down
  have hs6 := stepZ128Fast ryCfgOk_1Box.down ryPre_sgs_1 ryZFastOk_1Box.down rfl rfl hs5.1 ryStep_4_6Box.down
  have hs7 := stepZ128Fast ryCfgOk_1Box.down ryPre_sgs_1 ryZFastOk_1Box.down rfl rfl hs6.1 ryStep_4_7Box.down
  have hs8 := stepZ128Fast ryCfgOk_1Box.down ryPre_sgs_1 ryZFastOk_1Box.down rfl rfl hs7.1 ryStep_4_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_5 : SuperSlotInv (8448 * 65536) ryBCP5 ∧ ClosedRYValid ryZoneCfg_2 7296 8448 := by
  have hs0 := stepZ128Fast ryCfgOk_2Box.down ryPre_sgs_2 ryZFastOk_2Box.down rfl rfl ry_shard_4.1 ryStep_5_0Box.down
  have hs1 := stepZ128Fast ryCfgOk_2Box.down ryPre_sgs_2 ryZFastOk_2Box.down rfl rfl hs0.1 ryStep_5_1Box.down
  have hs2 := stepZ128Fast ryCfgOk_2Box.down ryPre_sgs_2 ryZFastOk_2Box.down rfl rfl hs1.1 ryStep_5_2Box.down
  have hs3 := stepZ128Fast ryCfgOk_2Box.down ryPre_sgs_2 ryZFastOk_2Box.down rfl rfl hs2.1 ryStep_5_3Box.down
  have hs4 := stepZ128Fast ryCfgOk_2Box.down ryPre_sgs_2 ryZFastOk_2Box.down rfl rfl hs3.1 ryStep_5_4Box.down
  have hs5 := stepZ128Fast ryCfgOk_2Box.down ryPre_sgs_2 ryZFastOk_2Box.down rfl rfl hs4.1 ryStep_5_5Box.down
  have hs6 := stepZ128Fast ryCfgOk_2Box.down ryPre_sgs_2 ryZFastOk_2Box.down rfl rfl hs5.1 ryStep_5_6Box.down
  have hs7 := stepZ128Fast ryCfgOk_2Box.down ryPre_sgs_2 ryZFastOk_2Box.down rfl rfl hs6.1 ryStep_5_7Box.down
  have hs8 := stepZ128Fast ryCfgOk_2Box.down ryPre_sgs_2 ryZFastOk_2Box.down rfl rfl hs7.1 ryStep_5_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_6 : SuperSlotInv (9600 * 65536) ryBCP6 ∧ ClosedRYValid ryZoneCfg_3 8448 9600 := by
  have hs0 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl ry_shard_5.1 ryStep_6_0Box.down
  have hs1 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs0.1 ryStep_6_1Box.down
  have hs2 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs1.1 ryStep_6_2Box.down
  have hs3 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs2.1 ryStep_6_3Box.down
  have hs4 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs3.1 ryStep_6_4Box.down
  have hs5 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs4.1 ryStep_6_5Box.down
  have hs6 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs5.1 ryStep_6_6Box.down
  have hs7 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs6.1 ryStep_6_7Box.down
  have hs8 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs7.1 ryStep_6_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_7 : SuperSlotInv (10752 * 65536) ryBCP7 ∧ ClosedRYValid ryZoneCfg_3 9600 10752 := by
  have hs0 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl ry_shard_6.1 ryStep_7_0Box.down
  have hs1 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs0.1 ryStep_7_1Box.down
  have hs2 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs1.1 ryStep_7_2Box.down
  have hs3 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs2.1 ryStep_7_3Box.down
  have hs4 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs3.1 ryStep_7_4Box.down
  have hs5 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs4.1 ryStep_7_5Box.down
  have hs6 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs5.1 ryStep_7_6Box.down
  have hs7 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs6.1 ryStep_7_7Box.down
  have hs8 := stepZ128Fast ryCfgOk_3Box.down ryPre_sgs_3 ryZFastOk_3Box.down rfl rfl hs7.1 ryStep_7_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_8 : SuperSlotInv (11904 * 65536) ryBCP8 ∧ ClosedRYValid ryZoneCfg_4 10752 11904 := by
  have hs0 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl ry_shard_7.1 ryStep_8_0Box.down
  have hs1 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs0.1 ryStep_8_1Box.down
  have hs2 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs1.1 ryStep_8_2Box.down
  have hs3 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs2.1 ryStep_8_3Box.down
  have hs4 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs3.1 ryStep_8_4Box.down
  have hs5 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs4.1 ryStep_8_5Box.down
  have hs6 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs5.1 ryStep_8_6Box.down
  have hs7 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs6.1 ryStep_8_7Box.down
  have hs8 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs7.1 ryStep_8_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_9 : SuperSlotInv (13056 * 65536) ryBCP9 ∧ ClosedRYValid ryZoneCfg_4 11904 13056 := by
  have hs0 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl ry_shard_8.1 ryStep_9_0Box.down
  have hs1 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs0.1 ryStep_9_1Box.down
  have hs2 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs1.1 ryStep_9_2Box.down
  have hs3 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs2.1 ryStep_9_3Box.down
  have hs4 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs3.1 ryStep_9_4Box.down
  have hs5 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs4.1 ryStep_9_5Box.down
  have hs6 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs5.1 ryStep_9_6Box.down
  have hs7 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs6.1 ryStep_9_7Box.down
  have hs8 := stepZ128 ryCfgOk_4Box.down ryPre_sgs_4 rfl rfl hs7.1 ryStep_9_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_10 : SuperSlotInv (14208 * 65536) ryBCP10 ∧ ClosedRYValid ryZoneCfg_5 13056 14208 := by
  have hs0 := stepZ128 ryCfgOk_5Box.down ryPre_sgs_5 rfl rfl ry_shard_9.1 ryStep_10_0Box.down
  have hs1 := stepZ128 ryCfgOk_5Box.down ryPre_sgs_5 rfl rfl hs0.1 ryStep_10_1Box.down
  have hs2 := stepZ128 ryCfgOk_5Box.down ryPre_sgs_5 rfl rfl hs1.1 ryStep_10_2Box.down
  have hs3 := stepZ128 ryCfgOk_5Box.down ryPre_sgs_5 rfl rfl hs2.1 ryStep_10_3Box.down
  have hs4 := stepZ128 ryCfgOk_5Box.down ryPre_sgs_5 rfl rfl hs3.1 ryStep_10_4Box.down
  have hs5 := stepZ128 ryCfgOk_5Box.down ryPre_sgs_5 rfl rfl hs4.1 ryStep_10_5Box.down
  have hs6 := stepZ128 ryCfgOk_5Box.down ryPre_sgs_5 rfl rfl hs5.1 ryStep_10_6Box.down
  have hs7 := stepZ128 ryCfgOk_5Box.down ryPre_sgs_5 rfl rfl hs6.1 ryStep_10_7Box.down
  have hs8 := stepZ128 ryCfgOk_5Box.down ryPre_sgs_5 rfl rfl hs7.1 ryStep_10_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_11 : SuperSlotInv (15360 * 65536) ryBCP11 ∧ ClosedRYValid ryZoneCfg_6 14208 15360 := by
  have hs0 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl ry_shard_10.1 ryStep_11_0Box.down
  have hs1 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs0.1 ryStep_11_1Box.down
  have hs2 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs1.1 ryStep_11_2Box.down
  have hs3 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs2.1 ryStep_11_3Box.down
  have hs4 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs3.1 ryStep_11_4Box.down
  have hs5 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs4.1 ryStep_11_5Box.down
  have hs6 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs5.1 ryStep_11_6Box.down
  have hs7 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs6.1 ryStep_11_7Box.down
  have hs8 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs7.1 ryStep_11_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_12 : SuperSlotInv (16512 * 65536) ryBCP12 ∧ ClosedRYValid ryZoneCfg_6 15360 16512 := by
  have hs0 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl ry_shard_11.1 ryStep_12_0Box.down
  have hs1 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs0.1 ryStep_12_1Box.down
  have hs2 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs1.1 ryStep_12_2Box.down
  have hs3 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs2.1 ryStep_12_3Box.down
  have hs4 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs3.1 ryStep_12_4Box.down
  have hs5 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs4.1 ryStep_12_5Box.down
  have hs6 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs5.1 ryStep_12_6Box.down
  have hs7 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs6.1 ryStep_12_7Box.down
  have hs8 := stepZ128 ryCfgOk_6Box.down ryPre_sgs_6 rfl rfl hs7.1 ryStep_12_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_13 : SuperSlotInv (17664 * 65536) ryBCP13 ∧ ClosedRYValid ryZoneCfg_7 16512 17664 := by
  have hs0 := stepZ128 ryCfgOk_7Box.down ryPre_sgs_7 rfl rfl ry_shard_12.1 ryStep_13_0Box.down
  have hs1 := stepZ128 ryCfgOk_7Box.down ryPre_sgs_7 rfl rfl hs0.1 ryStep_13_1Box.down
  have hs2 := stepZ128 ryCfgOk_7Box.down ryPre_sgs_7 rfl rfl hs1.1 ryStep_13_2Box.down
  have hs3 := stepZ128 ryCfgOk_7Box.down ryPre_sgs_7 rfl rfl hs2.1 ryStep_13_3Box.down
  have hs4 := stepZ128 ryCfgOk_7Box.down ryPre_sgs_7 rfl rfl hs3.1 ryStep_13_4Box.down
  have hs5 := stepZ128 ryCfgOk_7Box.down ryPre_sgs_7 rfl rfl hs4.1 ryStep_13_5Box.down
  have hs6 := stepZ128 ryCfgOk_7Box.down ryPre_sgs_7 rfl rfl hs5.1 ryStep_13_6Box.down
  have hs7 := stepZ128 ryCfgOk_7Box.down ryPre_sgs_7 rfl rfl hs6.1 ryStep_13_7Box.down
  have hs8 := stepZ128 ryCfgOk_7Box.down ryPre_sgs_7 rfl rfl hs7.1 ryStep_13_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_14 : SuperSlotInv (18816 * 65536) ryBCP14 ∧ ClosedRYValid ryZoneCfg_8 17664 18816 := by
  have hs0 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl ry_shard_13.1 ryStep_14_0Box.down
  have hs1 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs0.1 ryStep_14_1Box.down
  have hs2 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs1.1 ryStep_14_2Box.down
  have hs3 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs2.1 ryStep_14_3Box.down
  have hs4 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs3.1 ryStep_14_4Box.down
  have hs5 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs4.1 ryStep_14_5Box.down
  have hs6 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs5.1 ryStep_14_6Box.down
  have hs7 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs6.1 ryStep_14_7Box.down
  have hs8 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs7.1 ryStep_14_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_15 : SuperSlotInv (19968 * 65536) ryBCP15 ∧ ClosedRYValid ryZoneCfg_8 18816 19968 := by
  have hs0 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl ry_shard_14.1 ryStep_15_0Box.down
  have hs1 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs0.1 ryStep_15_1Box.down
  have hs2 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs1.1 ryStep_15_2Box.down
  have hs3 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs2.1 ryStep_15_3Box.down
  have hs4 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs3.1 ryStep_15_4Box.down
  have hs5 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs4.1 ryStep_15_5Box.down
  have hs6 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs5.1 ryStep_15_6Box.down
  have hs7 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs6.1 ryStep_15_7Box.down
  have hs8 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs7.1 ryStep_15_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_16 : SuperSlotInv (21120 * 65536) ryBCP16 ∧ ClosedRYValid ryZoneCfg_8 19968 21120 := by
  have hs0 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl ry_shard_15.1 ryStep_16_0Box.down
  have hs1 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs0.1 ryStep_16_1Box.down
  have hs2 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs1.1 ryStep_16_2Box.down
  have hs3 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs2.1 ryStep_16_3Box.down
  have hs4 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs3.1 ryStep_16_4Box.down
  have hs5 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs4.1 ryStep_16_5Box.down
  have hs6 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs5.1 ryStep_16_6Box.down
  have hs7 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs6.1 ryStep_16_7Box.down
  have hs8 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs7.1 ryStep_16_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_17 : SuperSlotInv (22272 * 65536) ryBCP17 ∧ ClosedRYValid ryZoneCfg_8 21120 22272 := by
  have hs0 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl ry_shard_16.1 ryStep_17_0Box.down
  have hs1 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs0.1 ryStep_17_1Box.down
  have hs2 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs1.1 ryStep_17_2Box.down
  have hs3 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs2.1 ryStep_17_3Box.down
  have hs4 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs3.1 ryStep_17_4Box.down
  have hs5 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs4.1 ryStep_17_5Box.down
  have hs6 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs5.1 ryStep_17_6Box.down
  have hs7 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs6.1 ryStep_17_7Box.down
  have hs8 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs7.1 ryStep_17_8Box.down
  exact ⟨hs8.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2) hs8.2)⟩

private theorem ry_shard_18 : SuperSlotInv (23248 * 65536) ryBCP18 ∧ ClosedRYValid ryZoneCfg_8 22272 23248 := by
  have hs0 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl ry_shard_17.1 ryStep_18_0Box.down
  have hs1 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs0.1 ryStep_18_1Box.down
  have hs2 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs1.1 ryStep_18_2Box.down
  have hs3 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs2.1 ryStep_18_3Box.down
  have hs4 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs3.1 ryStep_18_4Box.down
  have hs5 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs4.1 ryStep_18_5Box.down
  have hs6 := stepZ128 ryCfgOk_8Box.down ryPre_sgs_8 rfl rfl hs5.1 ryStep_18_6Box.down
  have hs7 := checkSuperZoneTail80_sound verifiedLogTable ryCfgOk_8Box.down ryPreSub.2 ryPre_sgs_8 hs6.1 ryStep_18_7Box.down
  exact ⟨hs7.1, (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans hs0.2 hs1.2) hs2.2) hs3.2) hs4.2) hs5.2) hs6.2) hs7.2)⟩

private theorem ry_closed_0 : ClosedRYValid ryZoneCfg_0 4992 6144 := ry_shard_3.2
private theorem ry_closed_1 : ClosedRYValid ryZoneCfg_1 6144 7296 := ry_shard_4.2
private theorem ry_closed_2 : ClosedRYValid ryZoneCfg_2 7296 8448 := ry_shard_5.2
private theorem ry_closed_3 : ClosedRYValid ryZoneCfg_3 8448 10752 := closedRYValid_trans (ry_shard_6.2) ry_shard_7.2
private theorem ry_closed_4 : ClosedRYValid ryZoneCfg_4 10752 13056 := closedRYValid_trans (ry_shard_8.2) ry_shard_9.2
private theorem ry_closed_5 : ClosedRYValid ryZoneCfg_5 13056 14208 := ry_shard_10.2
private theorem ry_closed_6 : ClosedRYValid ryZoneCfg_6 14208 16512 := closedRYValid_trans (ry_shard_11.2) ry_shard_12.2
private theorem ry_closed_7 : ClosedRYValid ryZoneCfg_7 16512 17664 := ry_shard_13.2
private theorem ry_closed_8 : ClosedRYValid ryZoneCfg_8 17664 23248 := closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (closedRYValid_trans (ry_shard_14.2) ry_shard_15.2) ry_shard_16.2) ry_shard_17.2) ry_shard_18.2

set_option maxRecDepth 65536 in
private def supAgree_0Box : PLift (supShardAgreeOk ryZoneCfg_0 ryZoneCfg_0_tbl 0 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def supAgree_1Box : PLift (supShardAgreeOk ryZoneCfg_1 ryZoneCfg_0_tbl 1058 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def supAgree_2Box : PLift (supShardAgreeOk ryZoneCfg_2 ryZoneCfg_0_tbl 2210 1 = true) := ⟨by decide +kernel⟩
theorem ry_sup_0 : SupZoneRYValid ryZoneCfg_0_tbl 0 3362 1 := (supZoneRYValid_trans (supZoneRYValid_trans (supZoneRYValid_of_closed (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl supAgree_0Box.down) (supZoneRYValid_of_closed (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl supAgree_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl) (supZoneRYValid_of_closed (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl supAgree_2Box.down) (Nat.le_of_ble_eq_true rfl) rfl)

set_option maxRecDepth 65536 in
private def supAgree_3Box : PLift (supShardAgreeOk ryZoneCfg_3 ryZoneCfg_3_tbl 3362 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def supAgree_4Box : PLift (supShardAgreeOk ryZoneCfg_4 ryZoneCfg_3_tbl 5666 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def supAgree_5Box : PLift (supShardAgreeOk ryZoneCfg_5 ryZoneCfg_3_tbl 7970 1 = true) := ⟨by decide +kernel⟩
theorem ry_sup_1 : SupZoneRYValid ryZoneCfg_3_tbl 3362 9122 1 := (supZoneRYValid_trans (supZoneRYValid_trans (supZoneRYValid_of_closed (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl supAgree_3Box.down) (supZoneRYValid_of_closed (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl supAgree_4Box.down) (Nat.le_of_ble_eq_true rfl) rfl) (supZoneRYValid_of_closed (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl supAgree_5Box.down) (Nat.le_of_ble_eq_true rfl) rfl)

set_option maxRecDepth 65536 in
private def supAgree_6Box : PLift (supShardAgreeOk ryZoneCfg_6 ryZoneCfg_6_tbl 9122 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def supAgree_7Box : PLift (supShardAgreeOk ryZoneCfg_7 ryZoneCfg_6_tbl 11426 2 = true) := ⟨by decide +kernel⟩
theorem ry_sup_2 : SupZoneRYValid ryZoneCfg_6_tbl 9122 12578 2 := (supZoneRYValid_trans (supZoneRYValid_of_closed (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl supAgree_6Box.down) (supZoneRYValid_of_closed (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl supAgree_7Box.down) (Nat.le_of_ble_eq_true rfl) rfl)

set_option maxRecDepth 65536 in
private def supAgree_8Box : PLift (supShardAgreeOk ryZoneCfg_8 ryZoneCfg_8_tbl 12578 4 = true) := ⟨by decide +kernel⟩
theorem ry_sup_3 : SupZoneRYValid ryZoneCfg_8_tbl 12578 18162 4 := (supZoneRYValid_of_closed (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl supAgree_8Box.down)

set_option maxRecDepth 65536 in
private def rySmOk_0_0Box : PLift (modShardSmallOk ryZoneCfg_0 3 2 16 0 27638 24 35769 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_0_1Box : PLift (modShardSmallOk ryZoneCfg_1 3 2 16 0 27638 24 35769 5 = true) := ⟨by decide +kernel⟩
theorem ry_sm_0 : ModZoneRYValid 3 16 1 0 27638 24 35769 5 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_0_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_0_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_1_2Box : PLift (modShardSmallOk ryZoneCfg_2 3 2 8 2210 35741 24 44429 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_1_3Box : PLift (modShardSmallOk ryZoneCfg_3 3 2 8 2210 35741 24 44429 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_1 : ModZoneRYValid 3 8 1 2210 35741 24 44429 0 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_1_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_1_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_2_4Box : PLift (modShardSmallOk ryZoneCfg_4 3 2 4 5666 39530 16 47024 2 = true) := ⟨by decide +kernel⟩
theorem ry_sm_2 : ModZoneRYValid 3 4 1 5666 39530 16 47024 2 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_2_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_3_5Box : PLift (modShardSmallOk ryZoneCfg_5 3 2 8 7970 46055 20 51029 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_3_6Box : PLift (modShardSmallOk ryZoneCfg_6 3 2 8 7970 46055 20 51029 4 = true) := ⟨by decide +kernel⟩
theorem ry_sm_3 : ModZoneRYValid 3 8 1 7970 46055 20 51029 4 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_3_5Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_3_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_4_7Box : PLift (modShardSmallOk ryZoneCfg_7 3 2 4 11426 58671 4 61240 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_4_8Box : PLift (modShardSmallOk ryZoneCfg_8 3 2 4 11426 58671 4 61240 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_4 : ModZoneRYValid 3 4 1 11426 58671 4 61240 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_4_7Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_4_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_5_0Box : PLift (modShardSmallOk ryZoneCfg_0 4 2 16 0 27638 24 35769 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_5_1Box : PLift (modShardSmallOk ryZoneCfg_1 4 2 16 0 27638 24 35769 5 = true) := ⟨by decide +kernel⟩
theorem ry_sm_5 : ModZoneRYValid 4 16 1 0 27638 24 35769 5 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_5_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_5_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_6_2Box : PLift (modShardSmallOk ryZoneCfg_2 4 2 8 2210 35741 24 44429 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_6_3Box : PLift (modShardSmallOk ryZoneCfg_3 4 2 8 2210 35741 24 44429 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_6 : ModZoneRYValid 4 8 1 2210 35741 24 44429 0 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_6_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_6_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_7_4Box : PLift (modShardSmallOk ryZoneCfg_4 4 2 4 5666 39530 16 47024 2 = true) := ⟨by decide +kernel⟩
theorem ry_sm_7 : ModZoneRYValid 4 4 1 5666 39530 16 47024 2 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_7_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_8_5Box : PLift (modShardSmallOk ryZoneCfg_5 4 2 8 7970 46055 20 51029 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_8_6Box : PLift (modShardSmallOk ryZoneCfg_6 4 2 8 7970 46055 20 51029 4 = true) := ⟨by decide +kernel⟩
theorem ry_sm_8 : ModZoneRYValid 4 8 1 7970 46055 20 51029 4 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_8_5Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_8_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_9_7Box : PLift (modShardSmallOk ryZoneCfg_7 4 2 4 11426 58671 4 61240 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_9_8Box : PLift (modShardSmallOk ryZoneCfg_8 4 2 4 11426 58671 4 61240 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_9 : ModZoneRYValid 4 4 1 11426 58671 4 61240 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_9_7Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_9_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_10_0Box : PLift (modShardSmallOk ryZoneCfg_0 5 4 4 0 22082 32 28277 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_10_1Box : PLift (modShardSmallOk ryZoneCfg_1 5 4 4 0 22082 32 28277 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_10 : ModZoneRYValid 5 4 1 0 22082 32 28277 0 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_10_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_10_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_11_2Box : PLift (modShardSmallOk ryZoneCfg_2 5 4 4 2210 24596 20 32491 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_11_3Box : PLift (modShardSmallOk ryZoneCfg_3 5 4 4 2210 24596 20 32491 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_11 : ModZoneRYValid 5 4 1 2210 24596 20 32491 0 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_11_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_11_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_12_4Box : PLift (modShardSmallOk ryZoneCfg_4 5 4 2 5666 28167 32 30898 3 = true) := ⟨by decide +kernel⟩
theorem ry_sm_12 : ModZoneRYValid 5 2 1 5666 28167 32 30898 3 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_12_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_13_5Box : PLift (modShardSmallOk ryZoneCfg_5 5 4 2 7970 37700 4 39477 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_13_6Box : PLift (modShardSmallOk ryZoneCfg_6 5 4 2 7970 37700 4 39477 3 = true) := ⟨by decide +kernel⟩
theorem ry_sm_13 : ModZoneRYValid 5 2 1 7970 37700 4 39477 3 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_13_5Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_13_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_14_7Box : PLift (modShardSmallOk ryZoneCfg_7 5 4 1 11426 49269 3 53301 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_14_8Box : PLift (modShardSmallOk ryZoneCfg_8 5 4 1 11426 49269 3 53301 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_14 : ModZoneRYValid 5 1 1 11426 49269 3 53301 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_14_7Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_14_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_15_0Box : PLift (modShardSmallOk ryZoneCfg_0 7 6 4 0 15037 12 22394 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_15_1Box : PLift (modShardSmallOk ryZoneCfg_1 7 6 4 0 15037 12 22394 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_15 : ModZoneRYValid 7 4 1 0 15037 12 22394 0 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_15_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_15_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_16_2Box : PLift (modShardSmallOk ryZoneCfg_2 7 6 2 2210 20800 3 23818 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_16_3Box : PLift (modShardSmallOk ryZoneCfg_3 7 6 2 2210 20800 3 23818 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_16 : ModZoneRYValid 7 2 1 2210 20800 3 23818 0 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_16_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_16_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_17_4Box : PLift (modShardSmallOk ryZoneCfg_4 7 6 1 5666 18692 12 22170 4 = true) := ⟨by decide +kernel⟩
theorem ry_sm_17 : ModZoneRYValid 7 1 1 5666 18692 12 22170 4 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_17_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_18_5Box : PLift (modShardSmallOk ryZoneCfg_5 7 6 1 7970 22068 16 29009 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_18_6Box : PLift (modShardSmallOk ryZoneCfg_6 7 6 1 7970 22068 16 29009 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_18 : ModZoneRYValid 7 1 1 7970 22068 16 29009 0 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_18_5Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_18_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_19_7Box : PLift (modShardSmallOk ryZoneCfg_7 7 6 1 11426 24671 24 34195 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_19_8Box : PLift (modShardSmallOk ryZoneCfg_8 7 6 1 11426 24671 24 34195 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_19 : ModZoneRYValid 7 1 2 11426 24671 24 34195 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_19_7Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_19_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_20_0Box : PLift (modShardSmallOk ryZoneCfg_0 8 4 8 0 22082 32 28277 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_20 : ModZoneRYValid 8 8 1 0 22082 32 28277 0 0 1058 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_20_0Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_21_1Box : PLift (modShardSmallOk ryZoneCfg_1 8 4 4 0 22082 32 28277 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_21 : ModZoneRYValid 8 4 1 0 22082 32 28277 0 1058 2210 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_21_1Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_22_2Box : PLift (modShardSmallOk ryZoneCfg_2 8 4 4 2210 24596 20 32491 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_22_3Box : PLift (modShardSmallOk ryZoneCfg_3 8 4 4 2210 24596 20 32491 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_22 : ModZoneRYValid 8 4 1 2210 24596 20 32491 0 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_22_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_22_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_23_4Box : PLift (modShardSmallOk ryZoneCfg_4 8 4 2 5666 28167 32 30898 3 = true) := ⟨by decide +kernel⟩
theorem ry_sm_23 : ModZoneRYValid 8 2 1 5666 28167 32 30898 3 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_23_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_24_5Box : PLift (modShardSmallOk ryZoneCfg_5 8 4 2 7970 37700 4 39477 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_24_6Box : PLift (modShardSmallOk ryZoneCfg_6 8 4 2 7970 37700 4 39477 3 = true) := ⟨by decide +kernel⟩
theorem ry_sm_24 : ModZoneRYValid 8 2 1 7970 37700 4 39477 3 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_24_5Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_24_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_25_7Box : PLift (modShardSmallOk ryZoneCfg_7 8 4 1 11426 49269 3 53301 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_25_8Box : PLift (modShardSmallOk ryZoneCfg_8 8 4 1 11426 49269 3 53301 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_25 : ModZoneRYValid 8 1 1 11426 49269 3 53301 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_25_7Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_25_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_26_0Box : PLift (modShardSmallOk ryZoneCfg_0 9 6 4 0 15037 12 22394 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_26_1Box : PLift (modShardSmallOk ryZoneCfg_1 9 6 4 0 15037 12 22394 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_26 : ModZoneRYValid 9 4 1 0 15037 12 22394 0 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_26_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_26_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_27_2Box : PLift (modShardSmallOk ryZoneCfg_2 9 6 2 2210 20800 3 23818 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_27_3Box : PLift (modShardSmallOk ryZoneCfg_3 9 6 2 2210 20800 3 23818 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_27 : ModZoneRYValid 9 2 1 2210 20800 3 23818 0 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_27_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_27_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_28_4Box : PLift (modShardSmallOk ryZoneCfg_4 9 6 1 5666 18692 12 22170 4 = true) := ⟨by decide +kernel⟩
theorem ry_sm_28 : ModZoneRYValid 9 1 1 5666 18692 12 22170 4 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_28_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_29_5Box : PLift (modShardSmallOk ryZoneCfg_5 9 6 1 7970 22068 16 29009 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_29_6Box : PLift (modShardSmallOk ryZoneCfg_6 9 6 1 7970 22068 16 29009 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_29 : ModZoneRYValid 9 1 1 7970 22068 16 29009 0 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_29_5Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_29_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_30_7Box : PLift (modShardSmallOk ryZoneCfg_7 9 6 1 11426 24671 24 34195 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_30_8Box : PLift (modShardSmallOk ryZoneCfg_8 9 6 1 11426 24671 24 34195 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_30 : ModZoneRYValid 9 1 2 11426 24671 24 34195 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_30_7Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_30_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_35_0Box : PLift (modShardSmallOk ryZoneCfg_0 12 4 4 0 22082 32 28277 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_35_1Box : PLift (modShardSmallOk ryZoneCfg_1 12 4 4 0 22082 32 28277 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_35 : ModZoneRYValid 12 4 1 0 22082 32 28277 0 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_35_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_35_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_36_2Box : PLift (modShardSmallOk ryZoneCfg_2 12 4 4 2210 24596 20 32491 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_36_3Box : PLift (modShardSmallOk ryZoneCfg_3 12 4 4 2210 24596 20 32491 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_36 : ModZoneRYValid 12 4 1 2210 24596 20 32491 0 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_36_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_36_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_37_4Box : PLift (modShardSmallOk ryZoneCfg_4 12 4 2 5666 28167 32 30898 3 = true) := ⟨by decide +kernel⟩
theorem ry_sm_37 : ModZoneRYValid 12 2 1 5666 28167 32 30898 3 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_37_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_38_5Box : PLift (modShardSmallOk ryZoneCfg_5 12 4 2 7970 37700 4 39477 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_38_6Box : PLift (modShardSmallOk ryZoneCfg_6 12 4 2 7970 37700 4 39477 3 = true) := ⟨by decide +kernel⟩
theorem ry_sm_38 : ModZoneRYValid 12 2 1 7970 37700 4 39477 3 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_38_5Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_38_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_39_7Box : PLift (modShardSmallOk ryZoneCfg_7 12 4 1 11426 49269 3 53301 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_39_8Box : PLift (modShardSmallOk ryZoneCfg_8 12 4 1 11426 49269 3 53301 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_39 : ModZoneRYValid 12 1 1 11426 49269 3 53301 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_39_7Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_39_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_44_0Box : PLift (modShardSmallOk ryZoneCfg_0 15 8 2 0 18821 5 20398 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_44_1Box : PLift (modShardSmallOk ryZoneCfg_1 15 8 2 0 18821 5 20398 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_44 : ModZoneRYValid 15 2 1 0 18821 5 20398 1 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_44_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_44_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_45_2Box : PLift (modShardSmallOk ryZoneCfg_2 15 8 1 2210 19521 24 23621 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_45_3Box : PLift (modShardSmallOk ryZoneCfg_3 15 8 1 2210 19521 24 23621 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_45 : ModZoneRYValid 15 1 1 2210 19521 24 23621 1 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_45_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_45_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_46_4Box : PLift (modShardSmallOk ryZoneCfg_4 15 8 1 5666 25538 3 29852 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_46 : ModZoneRYValid 15 1 1 5666 25538 3 29852 0 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_46_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_47_5Box : PLift (modShardSmallOk ryZoneCfg_5 15 8 1 7970 28589 10 32689 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_47_6Box : PLift (modShardSmallOk ryZoneCfg_6 15 8 1 7970 28589 10 32689 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_47 : ModZoneRYValid 15 1 2 7970 28589 10 32689 1 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_47_5Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_47_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_48_7Box : PLift (modShardSmallOk ryZoneCfg_7 15 8 1 11426 34281 32 37343 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_48_8Box : PLift (modShardSmallOk ryZoneCfg_8 15 8 1 11426 34281 32 37343 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_48 : ModZoneRYValid 15 1 2 11426 34281 32 37343 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_48_7Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_48_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_49_0Box : PLift (modShardSmallOk ryZoneCfg_0 16 8 2 0 18821 5 20398 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_49_1Box : PLift (modShardSmallOk ryZoneCfg_1 16 8 2 0 18821 5 20398 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_49 : ModZoneRYValid 16 2 1 0 18821 5 20398 1 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_49_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_49_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_50_2Box : PLift (modShardSmallOk ryZoneCfg_2 16 8 1 2210 19521 24 23621 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_50_3Box : PLift (modShardSmallOk ryZoneCfg_3 16 8 1 2210 19521 24 23621 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_50 : ModZoneRYValid 16 1 1 2210 19521 24 23621 1 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_50_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_50_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_51_4Box : PLift (modShardSmallOk ryZoneCfg_4 16 8 1 5666 25538 3 29852 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_51 : ModZoneRYValid 16 1 1 5666 25538 3 29852 0 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_51_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_52_5Box : PLift (modShardSmallOk ryZoneCfg_5 16 8 1 7970 28589 10 32689 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_52_6Box : PLift (modShardSmallOk ryZoneCfg_6 16 8 1 7970 28589 10 32689 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_52 : ModZoneRYValid 16 1 2 7970 28589 10 32689 1 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_52_5Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_52_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_53_7Box : PLift (modShardSmallOk ryZoneCfg_7 16 8 1 11426 34281 32 37343 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_53_8Box : PLift (modShardSmallOk ryZoneCfg_8 16 8 1 11426 34281 32 37343 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_53 : ModZoneRYValid 16 1 2 11426 34281 32 37343 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_53_7Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_53_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_62_0Box : PLift (modShardSmallOk ryZoneCfg_0 20 8 2 0 18821 5 20398 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_62_1Box : PLift (modShardSmallOk ryZoneCfg_1 20 8 2 0 18821 5 20398 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_62 : ModZoneRYValid 20 2 1 0 18821 5 20398 1 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_62_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_62_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_63_2Box : PLift (modShardSmallOk ryZoneCfg_2 20 8 1 2210 19521 24 23621 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_63_3Box : PLift (modShardSmallOk ryZoneCfg_3 20 8 1 2210 19521 24 23621 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_63 : ModZoneRYValid 20 1 1 2210 19521 24 23621 1 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_63_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_63_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_64_4Box : PLift (modShardSmallOk ryZoneCfg_4 20 8 1 5666 25538 3 29852 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_64 : ModZoneRYValid 20 1 1 5666 25538 3 29852 0 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_64_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_65_5Box : PLift (modShardSmallOk ryZoneCfg_5 20 8 1 7970 28589 10 32689 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_65_6Box : PLift (modShardSmallOk ryZoneCfg_6 20 8 1 7970 28589 10 32689 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_65 : ModZoneRYValid 20 1 2 7970 28589 10 32689 1 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_65_5Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_65_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_66_7Box : PLift (modShardSmallOk ryZoneCfg_7 20 8 1 11426 34281 32 37343 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_66_8Box : PLift (modShardSmallOk ryZoneCfg_8 20 8 1 11426 34281 32 37343 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_66 : ModZoneRYValid 20 1 2 11426 34281 32 37343 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_66_7Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_66_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_75_0Box : PLift (modShardSmallOk ryZoneCfg_0 24 8 2 0 18821 5 20398 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_75_1Box : PLift (modShardSmallOk ryZoneCfg_1 24 8 2 0 18821 5 20398 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_75 : ModZoneRYValid 24 2 1 0 18821 5 20398 1 0 2210 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 0) (jB := 1058) ry_closed_0 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_75_0Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 1058) (jB := 2210) ry_closed_1 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_75_1Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_76_2Box : PLift (modShardSmallOk ryZoneCfg_2 24 8 1 2210 19521 24 23621 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_76_3Box : PLift (modShardSmallOk ryZoneCfg_3 24 8 1 2210 19521 24 23621 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_76 : ModZoneRYValid 24 1 1 2210 19521 24 23621 1 2210 5666 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 1) (jA := 2210) (jB := 3362) ry_closed_2 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_76_2Box.down) (modZoneRYValid_of_closed_small (kSup := 1) (jA := 3362) (jB := 5666) ry_closed_3 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_76_3Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_77_4Box : PLift (modShardSmallOk ryZoneCfg_4 24 8 1 5666 25538 3 29852 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_77 : ModZoneRYValid 24 1 1 5666 25538 3 29852 0 5666 7970 := (modZoneRYValid_of_closed_small (kSup := 1) (jA := 5666) (jB := 7970) ry_closed_4 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_77_4Box.down)
set_option maxRecDepth 65536 in
private def rySmOk_78_5Box : PLift (modShardSmallOk ryZoneCfg_5 24 8 1 7970 28589 10 32689 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_78_6Box : PLift (modShardSmallOk ryZoneCfg_6 24 8 1 7970 28589 10 32689 1 = true) := ⟨by decide +kernel⟩
theorem ry_sm_78 : ModZoneRYValid 24 1 2 7970 28589 10 32689 1 7970 11426 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 7970) (jB := 9122) ry_closed_5 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_78_5Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 9122) (jB := 11426) ry_closed_6 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_78_6Box.down) (Nat.le_of_ble_eq_true rfl) rfl)
set_option maxRecDepth 65536 in
private def rySmOk_79_7Box : PLift (modShardSmallOk ryZoneCfg_7 24 8 1 11426 34281 32 37343 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 65536 in
private def rySmOk_79_8Box : PLift (modShardSmallOk ryZoneCfg_8 24 8 1 11426 34281 32 37343 0 = true) := ⟨by decide +kernel⟩
theorem ry_sm_79 : ModZoneRYValid 24 1 2 11426 34281 32 37343 0 11426 18162 := (modZoneRYValid_trans (modZoneRYValid_of_closed_small (kSup := 2) (jA := 11426) (jB := 12578) ry_closed_7 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_79_7Box.down) (modZoneRYValid_of_closed_small (kSup := 2) (jA := 12578) (jB := 18162) ry_closed_8 (Nat.le_of_ble_eq_true rfl) rfl rySmOk_79_8Box.down) (Nat.le_of_ble_eq_true rfl) rfl)

end

end Conjectures.Goldbach.BmorPsiPerQSmall
