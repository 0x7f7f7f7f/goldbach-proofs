import Conjectures.Goldbach.BmorPsiPerQSmall.LowAllRY
import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine2S4
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYSieve
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSY03A
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSY03B
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSY04A
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSY04B
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSY05
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSY08
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSY12
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB01
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB02
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB03
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB04
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB05
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB06
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB07
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB08
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB09
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB10
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB11
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB12
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB13
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB14
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB15
import Conjectures.Goldbach.BmorPsiPerQSmall.LowSYB16

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section

private theorem kbGroupOk_0 : checkKBZoneGroupGo 1058 256 kbSpecs_0 (Nat.add (Nat.div (Nat.sub 1058 0) 256) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 0 0 (specs := kbSpecs_0) rfl (sp := ⟨4, 49152, 0, 0, 22082, 32, 28277, 0, 35546, 11, 40231, 0⟩) rfl).1
private theorem kbGroupOk_1 : checkKBZoneGroupGo 2210 8 kbSpecs_1 (Nat.add (Nat.div (Nat.sub 2210 0) 8) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 1 0 (specs := kbSpecs_1) rfl (sp := ⟨2, 24576, 0, 0, 27638, 24, 35769, 5, 32063, 16, 35619, 7⟩) rfl).1
private theorem kbGroupOk_2 : checkKBZoneGroupGo 2210 64 kbSpecs_2 (Nat.add (Nat.div (Nat.sub 2210 0) 64) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 2 0 (specs := kbSpecs_2) rfl (sp := ⟨4, 98304, 0, 0, 22082, 32, 28277, 0, 28798, 11, 34244, 6⟩) rfl).1
private theorem kbGroupOk_3 : checkKBZoneGroupGo 2210 256 kbSpecs_3 (Nat.add (Nat.div (Nat.sub 2210 0) 256) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 3 0 (specs := kbSpecs_3) rfl (sp := ⟨6, 98304, 0, 0, 15037, 12, 22394, 0, 32706, 20, 46078, 0⟩) rfl).1
private theorem kbGroupOk_4 : checkKBZoneGroupGo 3362 2 kbSpecs_4 (Nat.add (Nat.div (Nat.sub 3362 0) 2) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 4 0 (specs := kbSpecs_4) rfl (sp := ⟨24, 393216, 0, 0, 14744, 10, 16208, 2, 48987, 15, 53150, 9⟩) rfl).1
private theorem kbGroupOk_5 : checkKBZoneGroupGo 3362 8 kbSpecs_5 (Nat.add (Nat.div (Nat.sub 3362 0) 8) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 5 0 (specs := kbSpecs_5) rfl (sp := ⟨46, 393216, 0, 0, 18957, 8, 19968, 0, 54088, 9, 56835, 8⟩) rfl).1
private theorem kbGroupOk_6 : checkKBZoneGroupGo 3362 16 kbSpecs_6 (Nat.add (Nat.div (Nat.sub 3362 0) 16) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 6 0 (specs := kbSpecs_6) rfl (sp := ⟨12, 393216, 0, 0, 14523, 20, 21164, 0, 29151, 12, 34828, 5⟩) rfl).1
private theorem kbGroupOk_7 : checkKBZoneGroupGo 3362 32 kbSpecs_7 (Nat.add (Nat.div (Nat.sub 3362 0) 32) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 7 0 (specs := kbSpecs_7) rfl (sp := ⟨24, 393216, 0, 0, 14744, 10, 16208, 2, 48755, 13, 63126, 5⟩) rfl).1
private theorem kbGroupOk_8 : checkKBZoneGroupGo 3362 64 kbSpecs_8 (Nat.add (Nat.div (Nat.sub 3362 0) 64) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 8 0 (specs := kbSpecs_8) rfl (sp := ⟨22, 393216, 0, 0, 13835, 2, 14748, 1, 46314, 28, 49034, 12⟩) rfl).1
private theorem kbGroupOk_9 : checkKBZoneGroupGo 3362 128 kbSpecs_9 (Nat.add (Nat.div (Nat.sub 3362 0) 128) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 9 0 (specs := kbSpecs_9) rfl (sp := ⟨18, 393216, 0, 0, 15060, 8, 19498, 2, 35517, 28, 40997, 8⟩) rfl).1
private theorem kbGroupOk_10 : checkKBZoneGroupGo 3362 256 kbSpecs_10 (Nat.add (Nat.div (Nat.sub 3362 0) 256) 2) 0 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 10 0 (specs := kbSpecs_10) rfl (sp := ⟨10, 393216, 0, 0, 13888, 3, 14879, 1, 21591, 12, 28682, 4⟩) rfl).1
private theorem kbGroupOk_11 : checkKBZoneGroupGo 2210 256 kbSpecs_11 (Nat.add (Nat.div (Nat.sub 2210 1058) 256) 2) 1058 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 11 0 (specs := kbSpecs_11) rfl (sp := ⟨4, 98304, 0, 1058, 22082, 32, 28277, 0, 30861, 40, 36833, 8⟩) rfl).1
private theorem kbGroupOk_12 : checkKBZoneGroupGo 5666 64 kbSpecs_12 (Nat.add (Nat.div (Nat.sub 5666 2210) 64) 2) 2210 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 12 0 (specs := kbSpecs_12) rfl (sp := ⟨2, 49152, 2210, 2210, 35741, 24, 44429, 0, 44120, 20, 63180, 5⟩) rfl).1
private theorem kbGroupOk_13 : checkKBZoneGroupGo 5666 256 kbSpecs_13 (Nat.add (Nat.div (Nat.sub 5666 2210) 256) 2) 2210 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 13 0 (specs := kbSpecs_13) rfl (sp := ⟨2, 49152, 2210, 2210, 35741, 24, 44429, 0, 43902, 16, 81095, 0⟩) rfl).1
private theorem kbGroupOk_14 : checkKBZoneGroupGo 9122 256 kbSpecs_14 (Nat.add (Nat.div (Nat.sub 9122 3362) 256) 2) 3362 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 14 0 (specs := kbSpecs_14) rfl (sp := ⟨10, 393216, 3362, 3362, 18622, 32, 25537, 0, 40117, 15, 53507, 2⟩) rfl).1
private theorem kbGroupOk_15 : checkKBZoneGroupGo 7970 128 kbSpecs_15 (Nat.add (Nat.div (Nat.sub 7970 5666) 128) 2) 5666 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 15 0 (specs := kbSpecs_15) rfl (sp := ⟨2, 98304, 5666, 5666, 39530, 16, 47024, 2, 77178, 13, 93891, 0⟩) rfl).1
private theorem kbGroupOk_16 : checkKBZoneGroupGo 7970 256 kbSpecs_16 (Nat.add (Nat.div (Nat.sub 7970 5666) 256) 2) 5666 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 16 0 (specs := kbSpecs_16) rfl (sp := ⟨2, 98304, 5666, 5666, 39530, 16, 47024, 2, 73912, 6, 81792, 0⟩) rfl).1
private theorem kbGroupOk_17 : checkKBZoneGroupGo 11426 128 kbSpecs_17 (Nat.add (Nat.div (Nat.sub 11426 7970) 128) 2) 7970 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 17 0 (specs := kbSpecs_17) rfl (sp := ⟨2, 49152, 7970, 7970, 46055, 20, 51029, 4, 120741, 28, 136686, 9⟩) rfl).1
private theorem kbGroupOk_18 : checkKBZoneGroupGo 11426 256 kbSpecs_18 (Nat.add (Nat.div (Nat.sub 11426 7970) 256) 2) 7970 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 18 0 (specs := kbSpecs_18) rfl (sp := ⟨2, 49152, 7970, 7970, 46055, 20, 51029, 4, 111311, 28, 146243, 2⟩) rfl).1
private theorem kbGroupOk_19 : checkKBZoneGroupGo 12578 256 kbSpecs_19 (Nat.add (Nat.div (Nat.sub 12578 9122) 256) 2) 9122 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 19 0 (specs := kbSpecs_19) rfl (sp := ⟨10, 786432, 9122, 9122, 19210, 2, 22768, 0, 52167, 32, 61613, 4⟩) rfl).1
private theorem kbGroupOk_20 : checkKBZoneGroupGo 18162 8 kbSpecs_20 (Nat.add (Nat.div (Nat.sub 18162 11426) 8) 2) 11426 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 20 0 (specs := kbSpecs_20) rfl (sp := ⟨2, 98304, 11426, 11426, 58671, 4, 61240, 0, 150609, 18, 202630, 2⟩) rfl).1
private theorem kbGroupOk_21 : checkKBZoneGroupGo 18162 64 kbSpecs_21 (Nat.add (Nat.div (Nat.sub 18162 11426) 64) 2) 11426 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 21 0 (specs := kbSpecs_21) rfl (sp := ⟨6, 786432, 11426, 11426, 24671, 24, 34195, 0, 104028, 8, 112429, 5⟩) rfl).1
private theorem kbGroupOk_22 : checkKBZoneGroupGo 18162 128 kbSpecs_22 (Nat.add (Nat.div (Nat.sub 18162 11426) 128) 2) 11426 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 22 0 (specs := kbSpecs_22) rfl (sp := ⟨2, 98304, 11426, 11426, 58671, 4, 61240, 0, 155893, 15, 191714, 4⟩) rfl).1
private theorem kbGroupOk_23 : checkKBZoneGroupGo 18162 256 kbSpecs_23 (Nat.add (Nat.div (Nat.sub 18162 11426) 256) 2) 11426 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 23 0 (specs := kbSpecs_23) rfl (sp := ⟨4, 393216, 11426, 11426, 49269, 3, 53301, 0, 92875, 40, 104551, 3⟩) rfl).1
private theorem kbGroupOk_24 : checkKBZoneGroupGo 18162 256 kbSpecs_24 (Nat.add (Nat.div (Nat.sub 18162 12578) 256) 2) 12578 = true :=
  (checkKBZoneGroups_of_idx kbZonesOkBox.down 24 0 (specs := kbSpecs_24) rfl (sp := ⟨10, 1572864, 12578, 12578, 17903, 20, 25740, 0, 71887, 24, 89575, 1⟩) rfl).1

private theorem zone_bound_sub {q phi a sD jA jB kbSt : ℕ} {specs : List KBZoneSpec} {sp : KBZoneSpec}
    (hq : 0 < q) (hsD : 0 < sD) (hdiv : sD ∣ knotStep) (hkbSt : 0 < kbSt)
    (hphi_q : q.totient = phi) (hphi : sp.phi = phi) (hstep : sp.step = knotStep / sD)
    (hjB : jB ≤ knotCount)
    (hgo : checkKBZoneGroupGo jB kbSt specs (Nat.add (Nat.div (Nat.sub jB jA) kbSt) 2) jA = true)
    (hsp : sp ∈ specs) (ha : a < q) (hcop : a.Coprime q)
    (hR : ModZoneRYValid q sD 1 sp.jBaseR sp.bR0 sp.rS1 sp.bR1 sp.rS2 jA jB)
    (hS : ModZoneSYValid q sD 1 sp.jBaseS sp.bS0 sp.sS1 sp.bS1 sp.sS2 jA jB) :
    ∀ n : ℕ, 2000000000 ≤ n → knot jA ≤ n → n < knot jB →
      |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) :=
  knot_interp_1042_sub verifiedLogTable hq hsD hdiv hkbSt (hphi.trans hphi_q.symm) hstep hjB hgo hsp
    fun jj hlo hhi =>
      endpoint_from_parts_sub hdiv hsD (hhi.trans (Nat.mul_le_mul_left sD hjB))
        (hR a ha hcop jj hlo hhi (Nat.mod_one _))
        (hS a ha hcop jj hlo hhi (Nat.mod_one _))

private theorem zone_bound_sup {q phi a kSup jA jB kbSt : ℕ} {specs : List KBZoneSpec} {sp : KBZoneSpec}
    (hq : 0 < q) (hkSup : 0 < kSup) (hkbSt : 0 < kbSt)
    (hzDiv : (jB - jA) % kSup = 0) (hstDiv : kbSt % kSup = 0)
    (hphi_q : q.totient = phi) (hphi : sp.phi = phi) (hstep : sp.step = knotStep * kSup)
    (hjB : jB ≤ knotCount)
    (hgo : checkKBZoneGroupGo jB kbSt specs (Nat.add (Nat.div (Nat.sub jB jA) kbSt) 2) jA = true)
    (hsp : sp ∈ specs) (ha : a < q) (hcop : a.Coprime q)
    (hR : ModZoneRYValid q 1 kSup sp.jBaseR sp.bR0 sp.rS1 sp.bR1 sp.rS2 jA jB)
    (hS : ModZoneSYValid q 1 kSup sp.jBaseS sp.bS0 sp.sS1 sp.bS1 sp.sS2 jA jB) :
    ∀ n : ℕ, 2000000000 ≤ n → knot jA ≤ n → n < knot jB →
      |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hkm (j : ℕ) : knotSub 1 j = knot j := by
    simpa only [Nat.one_mul] using knotSub_mul (sD := 1) (j := j) (by decide) (by decide)
  exact knot_interp_1042_sup verifiedLogTable hq hkSup hkbSt hzDiv hstDiv (hphi.trans hphi_q.symm) hstep hjB hgo hsp
    fun j hlo hhi hmod => by
      have h1 := endpoint_from_parts_sub (sD := 1) (jj := j) (by decide) (by decide)
        (by simpa only [Nat.one_mul] using hhi.trans hjB)
        (hR a ha hcop j (by simpa only [Nat.one_mul] using hlo) (by simpa only [Nat.one_mul] using hhi)
          (by simpa only [Nat.one_mul] using hmod))
        (hS a ha hcop j (by simpa only [Nat.one_mul] using hlo) (by simpa only [Nat.one_mul] using hhi)
          (by simpa only [Nat.one_mul] using hmod))
      simpa only [hkm, Nat.div_one] using h1

private def mkSupKBSpec (tblRef phi step jBaseS bS0 sS1 bS1 sS2 : ℕ) : KBZoneSpec :=
  let p := budR64Params tblRef phi
  ⟨phi, step, p.2.2.2.2, jBaseS, p.1, p.2.1, p.2.2.1, p.2.2.2.1, bS0, sS1, bS1, sS2⟩

private theorem modZoneRY_of_sup {tblRef zA zB kSup q phi : ℕ}
    (hsup : SupZoneRYValid tblRef zA zB kSup)
    (hqm : q ∈ all78Mods) (hphi : q.totient = phi) (h10 : 10 ≤ phi) :
    let p := budR64Params tblRef phi
    ModZoneRYValid q 1 kSup p.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 zA zB := by
  dsimp only
  intro a ha hcop jj hjLo hjHi hjmod
  simp only [Nat.one_mul, Nat.div_one] at hjLo hjHi hjmod ⊢
  have h1 := hsup q a (indep_of_mem_all78 hqm) (by omega) ha hcop jj hjLo hjHi hjmod
  have hkm : knotSub 1 jj = knot jj := by
    simpa only [Nat.one_mul] using knotSub_mul (sD := 1) (j := jj) (by decide) (by decide)
  have hmm : mValSub 1 jj = mVal jj := by
    simpa only [Nat.one_mul] using mValSub_mul (sD := 1) (j := jj) (by decide)
  have hbud : budR64For tblRef q.totient jj =
      bud2P (budR64Params tblRef phi).1 (budR64Params tblRef phi).2.1
        (budR64Params tblRef phi).2.2.1 (budR64Params tblRef phi).2.2.2.1
        (jj - (budR64Params tblRef phi).2.2.2.2) := by
    rw [hphi]; unfold budR64For; dsimp only; rw [bud2PF_eq]; rfl
  rwa [hkm, hmm, ← hbud]

private abbrev NatBoundQ (q : ℕ) : Prop :=
  ∀ (a : ℕ), a < q → a.Coprime q → ∀ (n : ℕ), 2000000000 ≤ n → n ≤ 9140000000 →
    |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ))

private theorem submod2x_zone {q Q kSup zA zB b0 s1 b1 s2 db0 ds1 db1 ds2 : ℕ}
    (hq0 : Nat.blt 0 q = true) (hQ0 : Nat.blt 0 Q = true) (hQ105 : Nat.ble Q 105 = true)
    (hdvd : Nat.mod Q q = 0) (hphi : Q.totient = 2 * q.totient)
    (hcard2 : ∀ a < q, a.Coprime q → ((Finset.range Q).filter (fun b => b % q = a ∧ b.Coprime Q)).card = 2)
    (hQ : ModZoneSYValid Q 1 kSup zA b0 s1 b1 s2 zA zB)
    (e0 : Nat.beq (Nat.mul 2 b0) db0 = true) (e1 : Nat.beq (Nat.mul 2 s1) ds1 = true)
    (e2 : Nat.beq (Nat.mul 2 b1) db1 = true) (e3 : Nat.beq (Nat.mul 2 s2) ds2 = true) :
    ModZoneSYValid q 1 kSup zA db0 ds1 db1 ds2 zA zB := by
  have hmul2 (x : ℕ) : Nat.mul 2 x = 2 * x := rfl
  rw [← Nat.beq_eq.mp e0, ← Nat.beq_eq.mp e1, ← Nat.beq_eq.mp e2, ← Nat.beq_eq.mp e3, hmul2, hmul2, hmul2, hmul2]
  exact modZoneSYValid_submod_2x (Nat.blt_eq.mp hq0) (Nat.blt_eq.mp hQ0) (Nat.le_of_ble_eq_true hQ105)
    (Nat.dvd_of_mod_eq_zero hdvd) hphi hcard2 hQ

private theorem nat_bound_sz4 {q phi kbSt0 : ℕ} {b4 : SYBud4} {specs0 : List KBZoneSpec}
    (hqm : q ∈ all78Mods) (hphi_f : totientFast q = phi) (h10 : 10 ≤ phi) (hkbSt0 : 0 < kbSt0)
    (hgo0 : checkKBZoneGroupGo 3362 kbSt0 specs0 (Nat.add (Nat.div (Nat.sub 3362 0) kbSt0) 2) 0 = true)
    (hsp0 : mkSupKBSpec ryZoneCfg_0_tbl phi 393216 0 b4.b00 b4.s01 b4.b01 b4.s02 ∈ specs0)
    (hsp1 : mkSupKBSpec ryZoneCfg_3_tbl phi 393216 3362 b4.b10 b4.s11 b4.b11 b4.s12 ∈ kbSpecs_14)
    (hsp2 : mkSupKBSpec ryZoneCfg_6_tbl phi 786432 9122 b4.b20 b4.s21 b4.b21 b4.s22 ∈ kbSpecs_19)
    (hsp3 : mkSupKBSpec ryZoneCfg_8_tbl phi 1572864 12578 b4.b30 b4.s31 b4.b31 b4.s32 ∈ kbSpecs_24)
    (hsy :
      ModZoneSYValid q 1 1 0 b4.b00 b4.s01 b4.b01 b4.s02 0 3362 ∧
      ModZoneSYValid q 1 1 3362 b4.b10 b4.s11 b4.b11 b4.s12 3362 9122 ∧
      ModZoneSYValid q 1 2 9122 b4.b20 b4.s21 b4.b21 b4.s22 9122 12578 ∧
      ModZoneSYValid q 1 4 12578 b4.b30 b4.s31 b4.b31 b4.s32 12578 18162)
    (a : ℕ) (ha : a < q) (hcop : a.Coprime q)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hq0 : 0 < q := by have := indep_of_mem_all78 hqm; exact Nat.lt_of_lt_of_le (by decide : 0 < 3) this.1
  have hphi : q.totient = phi := by rw [← totientFast_eq]; exact hphi_f
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 3362
  · exact zone_bound_sup hq0 (by decide) hkbSt0 rfl (Nat.mod_one _) hphi rfl rfl (Nat.le_of_ble_eq_true rfl)
      hgo0 hsp0 ha hcop (modZoneRY_of_sup ry_sup_0 hqm hphi h10) hsy.1 n hn1 hn0 hz0
  by_cases hz1 : n < knot 9122
  · exact zone_bound_sup hq0 (by decide) (by decide) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl)
      kbGroupOk_14 hsp1 ha hcop (modZoneRY_of_sup ry_sup_1 hqm hphi h10) hsy.2.1 n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 12578
  · exact zone_bound_sup hq0 (by decide) (by decide) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl)
      kbGroupOk_19 hsp2 ha hcop (modZoneRY_of_sup ry_sup_2 hqm hphi h10) hsy.2.2.1 n hn1 (Nat.not_lt.mp hz1) hz2
  exact zone_bound_sup hq0 (by decide) (by decide) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl)
    kbGroupOk_24 hsp3 ha hcop (modZoneRY_of_sup ry_sup_3 hqm hphi h10) hsy.2.2.2 n hn1 (Nat.not_lt.mp hz2) hnEnd

private theorem sy_z_0 : ModZoneSYValid 3 16 1 0 32063 16 35619 7 0 2210 :=
  checkSYMultiF_trunc160k_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_3ABox.down rfl rfl syOk_3ABox.down (w := ⟨16, 1, 0, 35360, 397186, 15, 0, 32063, 16, 35619, 7⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_z_1 : ModZoneSYValid 3 8 1 2210 44120 20 63180 5 2210 5666 :=
  checkSYMultiF_trunc160k_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_3ABox.down rfl rfl syOk_3ABox.down (w := ⟨8, 1, 17680, 45328, 420834, 15, 2210, 44120, 20, 63180, 5⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_z_2 : ModZoneSYValid 3 4 1 5666 73912 6 81792 0 5666 7970 :=
  checkSYMultiF_trunc160k_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_3ABox.down rfl rfl syOk_3ABox.down (w := ⟨4, 1, 22664, 31880, 446247, 14, 5666, 73912, 6, 81792, 0⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_z_3 : ModZoneSYValid 3 8 1 7970 111311 28 146243 2 7970 11426 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_3BBox.down syOk_3BBox.down (w := ⟨8, 1, 63760, 91408, 229484, 13, 7970, 111311, 28, 146243, 2⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_z_4 : ModZoneSYValid 3 4 1 11426 150609 18 202630 2 11426 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_3BBox.down syOk_3BBox.down (w := ⟨4, 1, 45704, 72648, 237179, 14, 11426, 150609, 18, 202630, 2⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_z_5 : ModZoneSYValid 4 16 1 0 35180 8 46927 0 0 2210 :=
  checkSYMultiF_trunc160k_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_4ABox.down rfl rfl syOk_4ABox.down (w := ⟨16, 1, 0, 35360, 397186, 15, 0, 35180, 8, 46927, 0⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_z_6 : ModZoneSYValid 4 8 1 2210 43902 16 81095 0 2210 5666 :=
  checkSYMultiF_trunc160k_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_4ABox.down rfl rfl syOk_4ABox.down (w := ⟨8, 1, 17680, 45328, 420834, 15, 2210, 43902, 16, 81095, 0⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_z_7 : ModZoneSYValid 4 4 1 5666 77178 13 93891 0 5666 7970 :=
  checkSYMultiF_trunc160k_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_4ABox.down rfl rfl syOk_4ABox.down (w := ⟨4, 1, 22664, 31880, 446247, 14, 5666, 77178, 13, 93891, 0⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_z_8 : ModZoneSYValid 4 8 1 7970 120741 28 136686 9 7970 11426 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_4BBox.down syOk_4BBox.down (w := ⟨8, 1, 63760, 91408, 229484, 13, 7970, 120741, 28, 136686, 9⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_z_9 : ModZoneSYValid 4 4 1 11426 155893 15 191714 4 11426 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_4BBox.down syOk_4BBox.down (w := ⟨4, 1, 45704, 72648, 237179, 14, 11426, 155893, 15, 191714, 4⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

private theorem sy_win_5_0 : ModZoneSYValid 5 4 1 0 28798 11 34244 6 0 5666 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_5Box.down syOk_5Box.down (w := ⟨4, 1, 0, 22664, 198592, 15, 0, 28798, 11, 34244, 6⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_5_1 : ModZoneSYValid 5 2 1 5666 57392 12 59832 7 5666 11426 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_5Box.down syOk_5Box.down (w := ⟨2, 1, 11332, 22852, 223122, 14, 5666, 57392, 12, 59832, 7⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_5_2 : ModZoneSYValid 5 1 1 11426 92875 40 104551 3 11426 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_5Box.down syOk_5Box.down (w := ⟨1, 1, 11426, 18162, 237179, 14, 11426, 92875, 40, 104551, 3⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_7_0 : ModZoneSYValid 7 4 1 0 32706 20 46078 0 0 2210 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_7Box.down syOk_7Box.down (w := ⟨4, 1, 0, 8840, 99295, 13, 0, 32706, 20, 46078, 0⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_7_1 : ModZoneSYValid 7 2 1 2210 43068 10 47863 6 2210 5666 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_7Box.down syOk_7Box.down (w := ⟨2, 1, 4420, 11332, 105207, 13, 2210, 43068, 10, 47863, 6⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_7_2 : ModZoneSYValid 7 1 1 5666 63669 16 79819 4 5666 11426 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_7Box.down syOk_7Box.down (w := ⟨1, 1, 5666, 11426, 111560, 13, 5666, 63669, 16, 79819, 4⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_7_3 : ModZoneSYValid 7 1 2 11426 102215 9 114045 4 11426 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_7Box.down syOk_7Box.down (w := ⟨1, 2, 11426, 18162, 118588, 13, 11426, 102215, 9, 114045, 4⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_8_0 : ModZoneSYValid 8 8 1 0 35546 11 40231 0 0 1058 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_8Box.down syOk_8Box.down (w := ⟨8, 1, 0, 8464, 198592, 13, 0, 35546, 11, 40231, 0⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_8_1 : ModZoneSYValid 8 4 1 1058 30861 40 36833 8 1058 5666 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_8Box.down syOk_8Box.down (w := ⟨4, 1, 4232, 22664, 204785, 15, 1058, 30861, 40, 36833, 8⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_8_2 : ModZoneSYValid 8 2 1 5666 68487 8 78588 1 5666 11426 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_8Box.down syOk_8Box.down (w := ⟨2, 1, 11332, 22852, 223122, 14, 5666, 68487, 8, 78588, 1⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_8_3 : ModZoneSYValid 8 1 1 11426 81144 14 123907 0 11426 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_8Box.down syOk_8Box.down (w := ⟨1, 1, 11426, 18162, 237179, 14, 11426, 81144, 14, 123907, 0⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_9_0 : ModZoneSYValid 9 4 1 0 33750 24 45053 0 0 2210 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_9Box.down syOk_9Box.down (w := ⟨4, 1, 0, 8840, 99295, 13, 0, 33750, 24, 45053, 0⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_9_1 : ModZoneSYValid 9 2 1 2210 44646 20 54144 4 2210 5666 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_9Box.down syOk_9Box.down (w := ⟨2, 1, 4420, 11332, 105207, 13, 2210, 44646, 20, 54144, 4⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_9_2 : ModZoneSYValid 9 1 1 5666 64004 10 78157 5 5666 11426 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_9Box.down syOk_9Box.down (w := ⟨1, 1, 5666, 11426, 111560, 13, 5666, 64004, 10, 78157, 5⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_9_3 : ModZoneSYValid 9 1 2 11426 104028 8 112429 5 11426 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_9Box.down syOk_9Box.down (w := ⟨1, 2, 11426, 18162, 118588, 13, 11426, 104028, 8, 112429, 5⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_12_0 : ModZoneSYValid 12 4 1 0 27502 20 31345 10 0 5666 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_12Box.down syOk_12Box.down (w := ⟨4, 1, 0, 22664, 198592, 15, 0, 27502, 20, 31345, 10⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_12_1 : ModZoneSYValid 12 2 1 5666 57433 14 73368 3 5666 11426 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_12Box.down syOk_12Box.down (w := ⟨2, 1, 11332, 22852, 223122, 14, 5666, 57433, 14, 73368, 3⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_12_2 : ModZoneSYValid 12 1 1 11426 78668 14 126973 0 11426 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_12Box.down syOk_12Box.down (w := ⟨1, 1, 11426, 18162, 237179, 14, 11426, 78668, 14, 126973, 0⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_15_0 : ModZoneSYValid 15 2 1 0 26200 11 28811 3 0 2210 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_15Box.down syOk_15Box.down (w := ⟨2, 1, 0, 4420, 99295, 13, 0, 26200, 11, 28811, 3⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_15_1 : ModZoneSYValid 15 1 1 2210 33839 10 62383 0 2210 7970 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_15Box.down syOk_15Box.down (w := ⟨1, 1, 2210, 7970, 105207, 14, 2210, 33839, 10, 62383, 0⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_15_2 : ModZoneSYValid 15 1 2 7970 60217 20 87030 3 7970 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_15Box.down syOk_15Box.down (w := ⟨1, 2, 7970, 18162, 114688, 14, 7970, 60217, 20, 87030, 3⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_16_0 : ModZoneSYValid 16 2 1 0 27282 8 28090 6 0 2210 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_16Box.down syOk_16Box.down (w := ⟨2, 1, 0, 4420, 99295, 13, 0, 27282, 8, 28090, 6⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_16_1 : ModZoneSYValid 16 1 1 2210 35212 11 47465 5 2210 7970 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_16Box.down syOk_16Box.down (w := ⟨1, 1, 2210, 7970, 105207, 14, 2210, 35212, 11, 47465, 5⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_16_2 : ModZoneSYValid 16 1 2 7970 69337 20 84842 3 7970 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_16Box.down syOk_16Box.down (w := ⟨1, 2, 7970, 18162, 114688, 14, 7970, 69337, 20, 84842, 3⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_20_0 : ModZoneSYValid 20 2 1 0 28863 13 40065 2 0 2210 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_20Box.down syOk_20Box.down (w := ⟨2, 1, 0, 4420, 99295, 13, 0, 28863, 13, 40065, 2⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_20_1 : ModZoneSYValid 20 1 1 2210 39669 11 64985 2 2210 7970 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_20Box.down syOk_20Box.down (w := ⟨1, 1, 2210, 7970, 105207, 14, 2210, 39669, 11, 64985, 2⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_20_2 : ModZoneSYValid 20 1 2 7970 60665 9 68450 5 7970 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_20Box.down syOk_20Box.down (w := ⟨1, 2, 7970, 18162, 114688, 14, 7970, 60665, 9, 68450, 5⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_24_0 : ModZoneSYValid 24 2 1 0 28718 18 36736 0 0 2210 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_24Box.down syOk_24Box.down (w := ⟨2, 1, 0, 4420, 99295, 13, 0, 28718, 18, 36736, 0⟩) (List.Mem.head _) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_24_1 : ModZoneSYValid 24 1 1 2210 34084 16 56584 2 2210 7970 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_24Box.down syOk_24Box.down (w := ⟨1, 1, 2210, 7970, 105207, 14, 2210, 34084, 16, 56584, 2⟩) (List.Mem.tail _ (List.Mem.head _)) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
private theorem sy_win_24_2 : ModZoneSYValid 24 1 2 7970 68401 7 73825 6 7970 18162 :=
  checkSYMultiF_sound verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_24Box.down syOk_24Box.down (w := ⟨1, 2, 7970, 18162, 114688, 14, 7970, 68401, 7, 73825, 6⟩) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

private def syBud4Red_23 : SYBud4 := ⟨46314,28,49034,12,85548,8,120698,0,112782,20,136474,0,133584,18,160264,2⟩
private theorem sy_card2_23_92 : ∀ a < 23, a.Coprime 23 →
    ((Finset.range 92).filter (fun b => b % 23 = a ∧ b.Coprime 92)).card = 2 := by decide +kernel
private theorem sy_zones_23 :
    ModZoneSYValid 23 1 1 0 syBud4Red_23.b00 syBud4Red_23.s01 syBud4Red_23.b01 syBud4Red_23.s02 0 3362 ∧
    ModZoneSYValid 23 1 1 3362 syBud4Red_23.b10 syBud4Red_23.s11 syBud4Red_23.b11 syBud4Red_23.s12 3362 9122 ∧
    ModZoneSYValid 23 1 2 9122 syBud4Red_23.b20 syBud4Red_23.s21 syBud4Red_23.b21 syBud4Red_23.s22 9122 12578 ∧
    ModZoneSYValid 23 1 4 12578 syBud4Red_23.b30 syBud4Red_23.s31 syBud4Red_23.b31 syBud4Red_23.s32 12578 18162 := by
  have hp := checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_92Box.down syOk_92Box.down
  have hphi_q : (23 : ℕ).totient = 22 := by rw [← totientFast_eq]; decide
  have hphi_Q : (92 : ℕ).totient = 44 := by rw [← totientFast_eq]; decide
  have h2 : (92 : ℕ).totient = 2 * (23 : ℕ).totient := by omega
  exact ⟨submod2x_zone rfl rfl rfl rfl h2 sy_card2_23_92 hp.1 rfl rfl rfl rfl,
         submod2x_zone rfl rfl rfl rfl h2 sy_card2_23_92 hp.2.1 rfl rfl rfl rfl,
         submod2x_zone rfl rfl rfl rfl h2 sy_card2_23_92 hp.2.2.1 rfl rfl rfl rfl,
         submod2x_zone rfl rfl rfl rfl h2 sy_card2_23_92 hp.2.2.2 rfl rfl rfl rfl⟩

private def syBud4Red_25 : SYBud4 := ⟨45284,12,49696,6,69408,14,70842,10,108442,24,124520,12,151492,10,185226,0⟩
private theorem sy_card2_25_75 : ∀ a < 25, a.Coprime 25 →
    ((Finset.range 75).filter (fun b => b % 25 = a ∧ b.Coprime 75)).card = 2 := by decide +kernel
private theorem sy_zones_25 :
    ModZoneSYValid 25 1 1 0 syBud4Red_25.b00 syBud4Red_25.s01 syBud4Red_25.b01 syBud4Red_25.s02 0 3362 ∧
    ModZoneSYValid 25 1 1 3362 syBud4Red_25.b10 syBud4Red_25.s11 syBud4Red_25.b11 syBud4Red_25.s12 3362 9122 ∧
    ModZoneSYValid 25 1 2 9122 syBud4Red_25.b20 syBud4Red_25.s21 syBud4Red_25.b21 syBud4Red_25.s22 9122 12578 ∧
    ModZoneSYValid 25 1 4 12578 syBud4Red_25.b30 syBud4Red_25.s31 syBud4Red_25.b31 syBud4Red_25.s32 12578 18162 := by
  have hp := checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_75Box.down syOk_75Box.down
  have hphi_q : (25 : ℕ).totient = 20 := by rw [← totientFast_eq]; decide
  have hphi_Q : (75 : ℕ).totient = 40 := by rw [← totientFast_eq]; decide
  have h2 : (75 : ℕ).totient = 2 * (25 : ℕ).totient := by omega
  exact ⟨submod2x_zone rfl rfl rfl rfl h2 sy_card2_25_75 hp.1 rfl rfl rfl rfl,
         submod2x_zone rfl rfl rfl rfl h2 sy_card2_25_75 hp.2.1 rfl rfl rfl rfl,
         submod2x_zone rfl rfl rfl rfl h2 sy_card2_25_75 hp.2.2.1 rfl rfl rfl rfl,
         submod2x_zone rfl rfl rfl rfl h2 sy_card2_25_75 hp.2.2.2 rfl rfl rfl rfl⟩

private theorem nat_bound_3 (a : ℕ) (ha : a < 3) (hcop : a.Coprime 3)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 3 a - (n : ℝ) / ((3 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (3 : ℕ).totient = 2 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨2, 24576, 0, 0, 27638, 24, 35769, 5, 32063, 16, 35619, 7⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_1 (kbZoneSpecAt_mem kbSpecs_1 0 _ rfl) ha hcop ry_sm_0 sy_z_0 n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sub (sp := ⟨2, 49152, 2210, 2210, 35741, 24, 44429, 0, 44120, 20, 63180, 5⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_12 (kbZoneSpecAt_mem kbSpecs_12 0 _ rfl) ha hcop ry_sm_1 sy_z_1 n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sub (sp := ⟨2, 98304, 5666, 5666, 39530, 16, 47024, 2, 73912, 6, 81792, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 0 _ rfl) ha hcop ry_sm_2 sy_z_2 n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sub (sp := ⟨2, 49152, 7970, 7970, 46055, 20, 51029, 4, 111311, 28, 146243, 2⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 0 _ rfl) ha hcop ry_sm_3 sy_z_3 n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sub (sp := ⟨2, 98304, 11426, 11426, 58671, 4, 61240, 0, 150609, 18, 202630, 2⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_20 (kbZoneSpecAt_mem kbSpecs_20 0 _ rfl) ha hcop ry_sm_4 sy_z_4 n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_4 (a : ℕ) (ha : a < 4) (hcop : a.Coprime 4)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 4 a - (n : ℝ) / ((4 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (4 : ℕ).totient = 2 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨2, 24576, 0, 0, 27638, 24, 35769, 5, 35180, 8, 46927, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_1 (kbZoneSpecAt_mem kbSpecs_1 1 _ rfl) ha hcop ry_sm_5 sy_z_5 n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sub (sp := ⟨2, 49152, 2210, 2210, 35741, 24, 44429, 0, 43902, 16, 81095, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 0 _ rfl) ha hcop ry_sm_6 sy_z_6 n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sub (sp := ⟨2, 98304, 5666, 5666, 39530, 16, 47024, 2, 77178, 13, 93891, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_15 (kbZoneSpecAt_mem kbSpecs_15 0 _ rfl) ha hcop ry_sm_7 sy_z_7 n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sub (sp := ⟨2, 49152, 7970, 7970, 46055, 20, 51029, 4, 120741, 28, 136686, 9⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_17 (kbZoneSpecAt_mem kbSpecs_17 0 _ rfl) ha hcop ry_sm_8 sy_z_8 n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sub (sp := ⟨2, 98304, 11426, 11426, 58671, 4, 61240, 0, 155893, 15, 191714, 4⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_22 (kbZoneSpecAt_mem kbSpecs_22 0 _ rfl) ha hcop ry_sm_9 sy_z_9 n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_5 (a : ℕ) (ha : a < 5) (hcop : a.Coprime 5)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 5 a - (n : ℝ) / ((5 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (5 : ℕ).totient = 4 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨4, 98304, 0, 0, 22082, 32, 28277, 0, 28798, 11, 34244, 6⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_2 (kbZoneSpecAt_mem kbSpecs_2 0 _ rfl) ha hcop ry_sm_10 (modZoneSYValid_sub sy_win_5_0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sub (sp := ⟨4, 98304, 2210, 0, 24596, 20, 32491, 0, 28798, 11, 34244, 6⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 1 _ rfl) ha hcop ry_sm_11 (modZoneSYValid_sub sy_win_5_0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sub (sp := ⟨4, 196608, 5666, 5666, 28167, 32, 30898, 3, 57392, 12, 59832, 7⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 1 _ rfl) ha hcop ry_sm_12 (modZoneSYValid_sub sy_win_5_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sub (sp := ⟨4, 196608, 7970, 5666, 37700, 4, 39477, 3, 57392, 12, 59832, 7⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 1 _ rfl) ha hcop ry_sm_13 (modZoneSYValid_sub sy_win_5_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sup (sp := ⟨4, 393216, 11426, 11426, 49269, 3, 53301, 0, 92875, 40, 104551, 3⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_23 (kbZoneSpecAt_mem kbSpecs_23 0 _ rfl) ha hcop ry_sm_14 sy_win_5_2 n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_7 (a : ℕ) (ha : a < 7) (hcop : a.Coprime 7)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 7 a - (n : ℝ) / ((7 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (7 : ℕ).totient = 6 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨6, 98304, 0, 0, 15037, 12, 22394, 0, 32706, 20, 46078, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_3 (kbZoneSpecAt_mem kbSpecs_3 0 _ rfl) ha hcop ry_sm_15 sy_win_7_0 n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sub (sp := ⟨6, 196608, 2210, 2210, 20800, 3, 23818, 0, 43068, 10, 47863, 6⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 2 _ rfl) ha hcop ry_sm_16 sy_win_7_1 n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sup (sp := ⟨6, 393216, 5666, 5666, 18692, 12, 22170, 4, 63669, 16, 79819, 4⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 2 _ rfl) ha hcop ry_sm_17 (modZoneSYValid_sub sy_win_7_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sup (sp := ⟨6, 393216, 7970, 5666, 22068, 16, 29009, 0, 63669, 16, 79819, 4⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 2 _ rfl) ha hcop ry_sm_18 (modZoneSYValid_sub sy_win_7_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sup (sp := ⟨6, 786432, 11426, 11426, 24671, 24, 34195, 0, 102215, 9, 114045, 4⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_22 (kbZoneSpecAt_mem kbSpecs_22 1 _ rfl) ha hcop ry_sm_19 sy_win_7_3 n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_8 (a : ℕ) (ha : a < 8) (hcop : a.Coprime 8)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 8 a - (n : ℝ) / ((8 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (8 : ℕ).totient = 4 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 1058
  · exact zone_bound_sub (sp := ⟨4, 49152, 0, 0, 22082, 32, 28277, 0, 35546, 11, 40231, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_0 (kbZoneSpecAt_mem kbSpecs_0 0 _ rfl) ha hcop ry_sm_20 sy_win_8_0 n hn1 hn0 hz0
  by_cases hz1 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨4, 98304, 0, 1058, 22082, 32, 28277, 0, 30861, 40, 36833, 8⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_11 (kbZoneSpecAt_mem kbSpecs_11 0 _ rfl) ha hcop ry_sm_21 (modZoneSYValid_sub sy_win_8_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 5666
  · exact zone_bound_sub (sp := ⟨4, 98304, 2210, 1058, 24596, 20, 32491, 0, 30861, 40, 36833, 8⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 3 _ rfl) ha hcop ry_sm_22 (modZoneSYValid_sub sy_win_8_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 7970
  · exact zone_bound_sub (sp := ⟨4, 196608, 5666, 5666, 28167, 32, 30898, 3, 68487, 8, 78588, 1⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 3 _ rfl) ha hcop ry_sm_23 (modZoneSYValid_sub sy_win_8_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz2) hz3
  by_cases hz4 : n < knot 11426
  · exact zone_bound_sub (sp := ⟨4, 196608, 7970, 5666, 37700, 4, 39477, 3, 68487, 8, 78588, 1⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 3 _ rfl) ha hcop ry_sm_24 (modZoneSYValid_sub sy_win_8_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz3) hz4
  exact zone_bound_sup (sp := ⟨4, 393216, 11426, 11426, 49269, 3, 53301, 0, 81144, 14, 123907, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_23 (kbZoneSpecAt_mem kbSpecs_23 1 _ rfl) ha hcop ry_sm_25 sy_win_8_3 n hn1 (Nat.not_lt.mp hz4) hnEnd

private theorem nat_bound_9 (a : ℕ) (ha : a < 9) (hcop : a.Coprime 9)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 9 a - (n : ℝ) / ((9 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (9 : ℕ).totient = 6 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨6, 98304, 0, 0, 15037, 12, 22394, 0, 33750, 24, 45053, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_3 (kbZoneSpecAt_mem kbSpecs_3 1 _ rfl) ha hcop ry_sm_26 sy_win_9_0 n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sub (sp := ⟨6, 196608, 2210, 2210, 20800, 3, 23818, 0, 44646, 20, 54144, 4⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 4 _ rfl) ha hcop ry_sm_27 sy_win_9_1 n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sup (sp := ⟨6, 393216, 5666, 5666, 18692, 12, 22170, 4, 64004, 10, 78157, 5⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 4 _ rfl) ha hcop ry_sm_28 (modZoneSYValid_sub sy_win_9_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sup (sp := ⟨6, 393216, 7970, 5666, 22068, 16, 29009, 0, 64004, 10, 78157, 5⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 4 _ rfl) ha hcop ry_sm_29 (modZoneSYValid_sub sy_win_9_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sup (sp := ⟨6, 786432, 11426, 11426, 24671, 24, 34195, 0, 104028, 8, 112429, 5⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_21 (kbZoneSpecAt_mem kbSpecs_21 0 _ rfl) ha hcop ry_sm_30 sy_win_9_3 n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_11 : NatBoundQ 11 :=
  nat_bound_sz4 (q := 11) (phi := 10) (kbSt0 := 256) (b4 := syBud4_11)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 0 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 0 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 0 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 0 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_11Box.down syOk_11Box.down)

private theorem nat_bound_12 (a : ℕ) (ha : a < 12) (hcop : a.Coprime 12)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 12 a - (n : ℝ) / ((12 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (12 : ℕ).totient = 4 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨4, 98304, 0, 0, 22082, 32, 28277, 0, 27502, 20, 31345, 10⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_1 (kbZoneSpecAt_mem kbSpecs_1 2 _ rfl) ha hcop ry_sm_35 (modZoneSYValid_sub sy_win_12_0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sub (sp := ⟨4, 98304, 2210, 0, 24596, 20, 32491, 0, 27502, 20, 31345, 10⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 5 _ rfl) ha hcop ry_sm_36 (modZoneSYValid_sub sy_win_12_0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sub (sp := ⟨4, 196608, 5666, 5666, 28167, 32, 30898, 3, 57433, 14, 73368, 3⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 5 _ rfl) ha hcop ry_sm_37 (modZoneSYValid_sub sy_win_12_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sub (sp := ⟨4, 196608, 7970, 5666, 37700, 4, 39477, 3, 57433, 14, 73368, 3⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 5 _ rfl) ha hcop ry_sm_38 (modZoneSYValid_sub sy_win_12_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sup (sp := ⟨4, 393216, 11426, 11426, 49269, 3, 53301, 0, 78668, 14, 126973, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_23 (kbZoneSpecAt_mem kbSpecs_23 2 _ rfl) ha hcop ry_sm_39 sy_win_12_2 n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_13 : NatBoundQ 13 :=
  nat_bound_sz4 (q := 13) (phi := 12) (kbSt0 := 256) (b4 := syBud4_13)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 1 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 1 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 1 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 1 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_13Box.down syOk_13Box.down)

private theorem nat_bound_15 (a : ℕ) (ha : a < 15) (hcop : a.Coprime 15)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 15 a - (n : ℝ) / ((15 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (15 : ℕ).totient = 8 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨8, 196608, 0, 0, 18821, 5, 20398, 1, 26200, 11, 28811, 3⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_3 (kbZoneSpecAt_mem kbSpecs_3 2 _ rfl) ha hcop ry_sm_44 sy_win_15_0 n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sup (sp := ⟨8, 393216, 2210, 2210, 19521, 24, 23621, 1, 33839, 10, 62383, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 6 _ rfl) ha hcop ry_sm_45 (modZoneSYValid_sub sy_win_15_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sup (sp := ⟨8, 393216, 5666, 2210, 25538, 3, 29852, 0, 33839, 10, 62383, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 6 _ rfl) ha hcop ry_sm_46 (modZoneSYValid_sub sy_win_15_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sup (sp := ⟨8, 786432, 7970, 7970, 28589, 10, 32689, 1, 60217, 20, 87030, 3⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 6 _ rfl) ha hcop ry_sm_47 (modZoneSYValid_sub sy_win_15_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sup (sp := ⟨8, 786432, 11426, 7970, 34281, 32, 37343, 0, 60217, 20, 87030, 3⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_23 (kbZoneSpecAt_mem kbSpecs_23 3 _ rfl) ha hcop ry_sm_48 (modZoneSYValid_sub sy_win_15_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_16 (a : ℕ) (ha : a < 16) (hcop : a.Coprime 16)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 16 a - (n : ℝ) / ((16 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (16 : ℕ).totient = 8 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨8, 196608, 0, 0, 18821, 5, 20398, 1, 27282, 8, 28090, 6⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_3 (kbZoneSpecAt_mem kbSpecs_3 3 _ rfl) ha hcop ry_sm_49 sy_win_16_0 n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sup (sp := ⟨8, 393216, 2210, 2210, 19521, 24, 23621, 1, 35212, 11, 47465, 5⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 7 _ rfl) ha hcop ry_sm_50 (modZoneSYValid_sub sy_win_16_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sup (sp := ⟨8, 393216, 5666, 2210, 25538, 3, 29852, 0, 35212, 11, 47465, 5⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 7 _ rfl) ha hcop ry_sm_51 (modZoneSYValid_sub sy_win_16_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sup (sp := ⟨8, 786432, 7970, 7970, 28589, 10, 32689, 1, 69337, 20, 84842, 3⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 7 _ rfl) ha hcop ry_sm_52 (modZoneSYValid_sub sy_win_16_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sup (sp := ⟨8, 786432, 11426, 7970, 34281, 32, 37343, 0, 69337, 20, 84842, 3⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_23 (kbZoneSpecAt_mem kbSpecs_23 4 _ rfl) ha hcop ry_sm_53 (modZoneSYValid_sub sy_win_16_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_17 : NatBoundQ 17 :=
  nat_bound_sz4 (q := 17) (phi := 16) (kbSt0 := 256) (b4 := syBud4_17)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 2 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 2 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 2 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 2 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_17Box.down syOk_17Box.down)

private theorem nat_bound_19 : NatBoundQ 19 :=
  nat_bound_sz4 (q := 19) (phi := 18) (kbSt0 := 128) (b4 := syBud4_19)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_9 (kbZoneSpecAt_mem kbSpecs_9 0 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 3 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 3 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 3 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_19Box.down syOk_19Box.down)

private theorem nat_bound_20 (a : ℕ) (ha : a < 20) (hcop : a.Coprime 20)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 20 a - (n : ℝ) / ((20 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (20 : ℕ).totient = 8 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨8, 196608, 0, 0, 18821, 5, 20398, 1, 28863, 13, 40065, 2⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_3 (kbZoneSpecAt_mem kbSpecs_3 4 _ rfl) ha hcop ry_sm_62 sy_win_20_0 n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sup (sp := ⟨8, 393216, 2210, 2210, 19521, 24, 23621, 1, 39669, 11, 64985, 2⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 8 _ rfl) ha hcop ry_sm_63 (modZoneSYValid_sub sy_win_20_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sup (sp := ⟨8, 393216, 5666, 2210, 25538, 3, 29852, 0, 39669, 11, 64985, 2⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 8 _ rfl) ha hcop ry_sm_64 (modZoneSYValid_sub sy_win_20_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sup (sp := ⟨8, 786432, 7970, 7970, 28589, 10, 32689, 1, 60665, 9, 68450, 5⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 8 _ rfl) ha hcop ry_sm_65 (modZoneSYValid_sub sy_win_20_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sup (sp := ⟨8, 786432, 11426, 7970, 34281, 32, 37343, 0, 60665, 9, 68450, 5⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_23 (kbZoneSpecAt_mem kbSpecs_23 5 _ rfl) ha hcop ry_sm_66 (modZoneSYValid_sub sy_win_20_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_21 : NatBoundQ 21 :=
  nat_bound_sz4 (q := 21) (phi := 12) (kbSt0 := 256) (b4 := syBud4_21)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 3 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 4 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 4 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 4 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_21Box.down syOk_21Box.down)

private theorem nat_bound_23 : NatBoundQ 23 :=
  nat_bound_sz4 (q := 23) (phi := 22) (kbSt0 := 64) (b4 := syBud4Red_23)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_8 (kbZoneSpecAt_mem kbSpecs_8 0 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 5 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 5 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 5 _ rfl)
    sy_zones_23

private theorem nat_bound_24 (a : ℕ) (ha : a < 24) (hcop : a.Coprime 24)
    (n : ℕ) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n 24 a - (n : ℝ) / ((24 : ℕ).totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hphi : (24 : ℕ).totient = 8 := by rw [← totientFast_eq]; decide
  have hn0 : knot 0 ≤ n := (Nat.le_of_ble_eq_true rfl : knot 0 ≤ 2000000000).trans hn1
  have hnEnd : n < knot 18162 := Nat.lt_of_le_of_lt hn2 (Nat.blt_eq.mp rfl)
  by_cases hz0 : n < knot 2210
  · exact zone_bound_sub (sp := ⟨8, 196608, 0, 0, 18821, 5, 20398, 1, 28718, 18, 36736, 0⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.dvd_of_mod_eq_zero rfl) (Nat.blt_eq.mp rfl) hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_3 (kbZoneSpecAt_mem kbSpecs_3 5 _ rfl) ha hcop ry_sm_75 sy_win_24_0 n hn1 hn0 hz0
  by_cases hz1 : n < knot 5666
  · exact zone_bound_sup (sp := ⟨8, 393216, 2210, 2210, 19521, 24, 23621, 1, 34084, 16, 56584, 2⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_13 (kbZoneSpecAt_mem kbSpecs_13 9 _ rfl) ha hcop ry_sm_76 (modZoneSYValid_sub sy_win_24_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz0) hz1
  by_cases hz2 : n < knot 7970
  · exact zone_bound_sup (sp := ⟨8, 393216, 5666, 2210, 25538, 3, 29852, 0, 34084, 16, 56584, 2⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_16 (kbZoneSpecAt_mem kbSpecs_16 9 _ rfl) ha hcop ry_sm_77 (modZoneSYValid_sub sy_win_24_1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz1) hz2
  by_cases hz3 : n < knot 11426
  · exact zone_bound_sup (sp := ⟨8, 786432, 7970, 7970, 28589, 10, 32689, 1, 68401, 7, 73825, 6⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_18 (kbZoneSpecAt_mem kbSpecs_18 9 _ rfl) ha hcop ry_sm_78 (modZoneSYValid_sub sy_win_24_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz2) hz3
  exact zone_bound_sup (sp := ⟨8, 786432, 11426, 7970, 34281, 32, 37343, 0, 68401, 7, 73825, 6⟩) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) (Nat.blt_eq.mp rfl) rfl rfl hphi rfl rfl (Nat.le_of_ble_eq_true rfl) kbGroupOk_23 (kbZoneSpecAt_mem kbSpecs_23 6 _ rfl) ha hcop ry_sm_79 (modZoneSYValid_sub sy_win_24_2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl) n hn1 (Nat.not_lt.mp hz3) hnEnd

private theorem nat_bound_25 : NatBoundQ 25 :=
  nat_bound_sz4 (q := 25) (phi := 20) (kbSt0 := 128) (b4 := syBud4Red_25)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_9 (kbZoneSpecAt_mem kbSpecs_9 1 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 6 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 6 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 6 _ rfl)
    sy_zones_25

private theorem nat_bound_27 : NatBoundQ 27 :=
  nat_bound_sz4 (q := 27) (phi := 18) (kbSt0 := 256) (b4 := syBud4_27)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 4 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 7 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 7 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 7 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_27Box.down syOk_27Box.down)

private theorem nat_bound_28 : NatBoundQ 28 :=
  nat_bound_sz4 (q := 28) (phi := 12) (kbSt0 := 16) (b4 := syBud4_28)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_6 (kbZoneSpecAt_mem kbSpecs_6 0 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 8 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 8 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 8 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_28Box.down syOk_28Box.down)

private theorem nat_bound_29 : NatBoundQ 29 :=
  nat_bound_sz4 (q := 29) (phi := 28) (kbSt0 := 256) (b4 := syBud4_29)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 5 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 9 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 9 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 9 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_29Box.down syOk_29Box.down)

private theorem nat_bound_31 : NatBoundQ 31 :=
  nat_bound_sz4 (q := 31) (phi := 30) (kbSt0 := 256) (b4 := syBud4_31)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 6 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 10 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 10 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 10 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_31Box.down syOk_31Box.down)

private theorem nat_bound_32 : NatBoundQ 32 :=
  nat_bound_sz4 (q := 32) (phi := 16) (kbSt0 := 256) (b4 := syBud4_32)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 7 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 11 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 11 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 11 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_32Box.down syOk_32Box.down)

private theorem nat_bound_33 : NatBoundQ 33 :=
  nat_bound_sz4 (q := 33) (phi := 20) (kbSt0 := 256) (b4 := syBud4_33)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 8 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 12 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 12 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 12 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_33Box.down syOk_33Box.down)

private theorem nat_bound_35 : NatBoundQ 35 :=
  nat_bound_sz4 (q := 35) (phi := 24) (kbSt0 := 128) (b4 := syBud4_35)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_9 (kbZoneSpecAt_mem kbSpecs_9 2 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 13 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 13 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 13 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_35Box.down syOk_35Box.down)

private theorem nat_bound_36 : NatBoundQ 36 :=
  nat_bound_sz4 (q := 36) (phi := 12) (kbSt0 := 256) (b4 := syBud4_36)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 9 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 14 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 14 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 14 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_36Box.down syOk_36Box.down)

private theorem nat_bound_37 : NatBoundQ 37 :=
  nat_bound_sz4 (q := 37) (phi := 36) (kbSt0 := 256) (b4 := syBud4_37)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 10 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 15 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 15 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 15 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_37Box.down syOk_37Box.down)

private theorem nat_bound_39 : NatBoundQ 39 :=
  nat_bound_sz4 (q := 39) (phi := 24) (kbSt0 := 256) (b4 := syBud4_39)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 11 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 16 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 16 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 16 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_39Box.down syOk_39Box.down)

private theorem nat_bound_40 : NatBoundQ 40 :=
  nat_bound_sz4 (q := 40) (phi := 16) (kbSt0 := 256) (b4 := syBud4_40)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 12 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 17 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 17 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 17 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_40Box.down syOk_40Box.down)

private theorem nat_bound_41 : NatBoundQ 41 :=
  nat_bound_sz4 (q := 41) (phi := 40) (kbSt0 := 256) (b4 := syBud4_41)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 13 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 18 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 18 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 18 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_41Box.down syOk_41Box.down)

private theorem nat_bound_43 : NatBoundQ 43 :=
  nat_bound_sz4 (q := 43) (phi := 42) (kbSt0 := 128) (b4 := syBud4_43)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_9 (kbZoneSpecAt_mem kbSpecs_9 3 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 19 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 19 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 19 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_43Box.down syOk_43Box.down)

private theorem nat_bound_44 : NatBoundQ 44 :=
  nat_bound_sz4 (q := 44) (phi := 20) (kbSt0 := 256) (b4 := syBud4_44)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 14 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 20 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 20 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 20 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_44Box.down syOk_44Box.down)

private theorem nat_bound_45 : NatBoundQ 45 :=
  nat_bound_sz4 (q := 45) (phi := 24) (kbSt0 := 2) (b4 := syBud4_45)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_4 (kbZoneSpecAt_mem kbSpecs_4 0 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 21 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 21 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 21 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_45Box.down syOk_45Box.down)

private theorem nat_bound_47 : NatBoundQ 47 :=
  nat_bound_sz4 (q := 47) (phi := 46) (kbSt0 := 8) (b4 := syBud4_47)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_5 (kbZoneSpecAt_mem kbSpecs_5 0 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 22 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 22 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 22 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_47Box.down syOk_47Box.down)

private theorem nat_bound_48 : NatBoundQ 48 :=
  nat_bound_sz4 (q := 48) (phi := 16) (kbSt0 := 256) (b4 := syBud4_48)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 15 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 23 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 23 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 23 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_48Box.down syOk_48Box.down)

private theorem nat_bound_49 : NatBoundQ 49 :=
  nat_bound_sz4 (q := 49) (phi := 42) (kbSt0 := 256) (b4 := syBud4_49)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 16 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 24 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 24 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 24 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_49Box.down syOk_49Box.down)

private theorem nat_bound_51 : NatBoundQ 51 :=
  nat_bound_sz4 (q := 51) (phi := 32) (kbSt0 := 256) (b4 := syBud4_51)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 17 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 25 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 25 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 25 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_51Box.down syOk_51Box.down)

private theorem nat_bound_52 : NatBoundQ 52 :=
  nat_bound_sz4 (q := 52) (phi := 24) (kbSt0 := 256) (b4 := syBud4_52)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 18 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 26 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 26 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 26 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_52Box.down syOk_52Box.down)

private theorem nat_bound_53 : NatBoundQ 53 :=
  nat_bound_sz4 (q := 53) (phi := 52) (kbSt0 := 256) (b4 := syBud4_53)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 19 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 27 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 27 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 27 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_53Box.down syOk_53Box.down)

private theorem nat_bound_55 : NatBoundQ 55 :=
  nat_bound_sz4 (q := 55) (phi := 40) (kbSt0 := 128) (b4 := syBud4_55)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_9 (kbZoneSpecAt_mem kbSpecs_9 4 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 28 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 28 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 28 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_55Box.down syOk_55Box.down)

private theorem nat_bound_56 : NatBoundQ 56 :=
  nat_bound_sz4 (q := 56) (phi := 24) (kbSt0 := 32) (b4 := syBud4_56)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_7 (kbZoneSpecAt_mem kbSpecs_7 0 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 29 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 29 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 29 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_56Box.down syOk_56Box.down)

private theorem nat_bound_57 : NatBoundQ 57 :=
  nat_bound_sz4 (q := 57) (phi := 36) (kbSt0 := 256) (b4 := syBud4_57)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 20 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 30 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 30 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 30 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_57Box.down syOk_57Box.down)

private theorem nat_bound_59 : NatBoundQ 59 :=
  nat_bound_sz4 (q := 59) (phi := 58) (kbSt0 := 256) (b4 := syBud4_59)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 21 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 31 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 31 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 31 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_59Box.down syOk_59Box.down)

private theorem nat_bound_60 : NatBoundQ 60 :=
  nat_bound_sz4 (q := 60) (phi := 16) (kbSt0 := 256) (b4 := syBud4_60)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 22 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 32 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 32 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 32 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_60Box.down syOk_60Box.down)

private theorem nat_bound_61 : NatBoundQ 61 :=
  nat_bound_sz4 (q := 61) (phi := 60) (kbSt0 := 256) (b4 := syBud4_61)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 23 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 33 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 33 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 33 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_61Box.down syOk_61Box.down)

private theorem nat_bound_63 : NatBoundQ 63 :=
  nat_bound_sz4 (q := 63) (phi := 36) (kbSt0 := 256) (b4 := syBud4_63)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 24 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 34 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 34 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 34 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_63Box.down syOk_63Box.down)

private theorem nat_bound_64 : NatBoundQ 64 :=
  nat_bound_sz4 (q := 64) (phi := 32) (kbSt0 := 256) (b4 := syBud4_64)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 25 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 35 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 35 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 35 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_64Box.down syOk_64Box.down)

private theorem nat_bound_65 : NatBoundQ 65 :=
  nat_bound_sz4 (q := 65) (phi := 48) (kbSt0 := 128) (b4 := syBud4_65)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_9 (kbZoneSpecAt_mem kbSpecs_9 5 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 36 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 36 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 36 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_65Box.down syOk_65Box.down)

private theorem nat_bound_67 : NatBoundQ 67 :=
  nat_bound_sz4 (q := 67) (phi := 66) (kbSt0 := 256) (b4 := syBud4_67)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 26 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 37 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 37 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 37 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_67Box.down syOk_67Box.down)

private theorem nat_bound_68 : NatBoundQ 68 :=
  nat_bound_sz4 (q := 68) (phi := 32) (kbSt0 := 256) (b4 := syBud4_68)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 27 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 38 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 38 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 38 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_68Box.down syOk_68Box.down)

private theorem nat_bound_69 : NatBoundQ 69 :=
  nat_bound_sz4 (q := 69) (phi := 44) (kbSt0 := 256) (b4 := syBud4_69)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 28 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 39 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 39 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 39 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_69Box.down syOk_69Box.down)

private theorem nat_bound_71 : NatBoundQ 71 :=
  nat_bound_sz4 (q := 71) (phi := 70) (kbSt0 := 8) (b4 := syBud4_71)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_5 (kbZoneSpecAt_mem kbSpecs_5 1 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 40 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 40 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 40 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_71Box.down syOk_71Box.down)

private theorem nat_bound_72 : NatBoundQ 72 :=
  nat_bound_sz4 (q := 72) (phi := 24) (kbSt0 := 64) (b4 := syBud4_72)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_8 (kbZoneSpecAt_mem kbSpecs_8 1 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 41 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 41 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 41 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_72Box.down syOk_72Box.down)

private theorem nat_bound_73 : NatBoundQ 73 :=
  nat_bound_sz4 (q := 73) (phi := 72) (kbSt0 := 128) (b4 := syBud4_73)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_9 (kbZoneSpecAt_mem kbSpecs_9 6 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 42 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 42 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 42 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_73Box.down syOk_73Box.down)

private theorem nat_bound_75 : NatBoundQ 75 :=
  nat_bound_sz4 (q := 75) (phi := 40) (kbSt0 := 256) (b4 := syBud4_75)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 29 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 43 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 43 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 43 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_75Box.down syOk_75Box.down)

private theorem nat_bound_76 : NatBoundQ 76 :=
  nat_bound_sz4 (q := 76) (phi := 36) (kbSt0 := 256) (b4 := syBud4_76)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 30 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 44 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 44 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 44 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_76Box.down syOk_76Box.down)

private theorem nat_bound_77 : NatBoundQ 77 :=
  nat_bound_sz4 (q := 77) (phi := 60) (kbSt0 := 256) (b4 := syBud4_77)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 31 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 45 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 45 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 45 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_77Box.down syOk_77Box.down)

private theorem nat_bound_79 : NatBoundQ 79 :=
  nat_bound_sz4 (q := 79) (phi := 78) (kbSt0 := 256) (b4 := syBud4_79)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 32 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 46 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 46 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 46 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_79Box.down syOk_79Box.down)

private theorem nat_bound_80 : NatBoundQ 80 :=
  nat_bound_sz4 (q := 80) (phi := 32) (kbSt0 := 256) (b4 := syBud4_80)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 33 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 47 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 47 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 47 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_80Box.down syOk_80Box.down)

private theorem nat_bound_81 : NatBoundQ 81 :=
  nat_bound_sz4 (q := 81) (phi := 54) (kbSt0 := 256) (b4 := syBud4_81)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 34 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 48 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 48 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 48 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_81Box.down syOk_81Box.down)

private theorem nat_bound_83 : NatBoundQ 83 :=
  nat_bound_sz4 (q := 83) (phi := 82) (kbSt0 := 256) (b4 := syBud4_83)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 35 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 49 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 49 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 49 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_83Box.down syOk_83Box.down)

private theorem nat_bound_84 : NatBoundQ 84 :=
  nat_bound_sz4 (q := 84) (phi := 24) (kbSt0 := 64) (b4 := syBud4_84)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_8 (kbZoneSpecAt_mem kbSpecs_8 2 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 50 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 50 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 50 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_84Box.down syOk_84Box.down)

private theorem nat_bound_85 : NatBoundQ 85 :=
  nat_bound_sz4 (q := 85) (phi := 64) (kbSt0 := 256) (b4 := syBud4_85)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 36 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 51 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 51 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 51 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_85Box.down syOk_85Box.down)

private theorem nat_bound_87 : NatBoundQ 87 :=
  nat_bound_sz4 (q := 87) (phi := 56) (kbSt0 := 256) (b4 := syBud4_87)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 37 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 52 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 52 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 52 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_87Box.down syOk_87Box.down)

private theorem nat_bound_88 : NatBoundQ 88 :=
  nat_bound_sz4 (q := 88) (phi := 40) (kbSt0 := 32) (b4 := syBud4_88)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_7 (kbZoneSpecAt_mem kbSpecs_7 1 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 53 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 53 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 53 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_88Box.down syOk_88Box.down)

private theorem nat_bound_89 : NatBoundQ 89 :=
  nat_bound_sz4 (q := 89) (phi := 88) (kbSt0 := 256) (b4 := syBud4_89)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 38 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 54 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 54 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 54 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_89Box.down syOk_89Box.down)

private theorem nat_bound_91 : NatBoundQ 91 :=
  nat_bound_sz4 (q := 91) (phi := 72) (kbSt0 := 64) (b4 := syBud4_91)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_8 (kbZoneSpecAt_mem kbSpecs_8 3 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 55 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 55 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 55 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_91Box.down syOk_91Box.down)

private theorem nat_bound_92 : NatBoundQ 92 :=
  nat_bound_sz4 (q := 92) (phi := 44) (kbSt0 := 256) (b4 := syBud4_92)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 39 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 56 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 56 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 56 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_92Box.down syOk_92Box.down)

private theorem nat_bound_93 : NatBoundQ 93 :=
  nat_bound_sz4 (q := 93) (phi := 60) (kbSt0 := 256) (b4 := syBud4_93)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 40 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 57 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 57 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 57 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_93Box.down syOk_93Box.down)

private theorem nat_bound_95 : NatBoundQ 95 :=
  nat_bound_sz4 (q := 95) (phi := 72) (kbSt0 := 256) (b4 := syBud4_95)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 41 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 58 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 58 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 58 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_95Box.down syOk_95Box.down)

private theorem nat_bound_96 : NatBoundQ 96 :=
  nat_bound_sz4 (q := 96) (phi := 32) (kbSt0 := 256) (b4 := syBud4_96)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 42 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 59 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 59 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 59 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_96Box.down syOk_96Box.down)

private theorem nat_bound_97 : NatBoundQ 97 :=
  nat_bound_sz4 (q := 97) (phi := 96) (kbSt0 := 256) (b4 := syBud4_97)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 43 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 60 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 60 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 60 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_97Box.down syOk_97Box.down)

private theorem nat_bound_99 : NatBoundQ 99 :=
  nat_bound_sz4 (q := 99) (phi := 60) (kbSt0 := 256) (b4 := syBud4_99)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 44 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 61 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 61 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 61 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_99Box.down syOk_99Box.down)

private theorem nat_bound_100 : NatBoundQ 100 :=
  nat_bound_sz4 (q := 100) (phi := 40) (kbSt0 := 64) (b4 := syBud4_100)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_8 (kbZoneSpecAt_mem kbSpecs_8 4 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 62 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 62 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 62 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_100Box.down syOk_100Box.down)

private theorem nat_bound_101 : NatBoundQ 101 :=
  nat_bound_sz4 (q := 101) (phi := 100) (kbSt0 := 256) (b4 := syBud4_101)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 45 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 63 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 63 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 63 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_101Box.down syOk_101Box.down)

private theorem nat_bound_103 : NatBoundQ 103 :=
  nat_bound_sz4 (q := 103) (phi := 102) (kbSt0 := 256) (b4 := syBud4_103)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 46 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 64 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 64 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 64 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_103Box.down syOk_103Box.down)

private theorem nat_bound_104 : NatBoundQ 104 :=
  nat_bound_sz4 (q := 104) (phi := 48) (kbSt0 := 256) (b4 := syBud4_104)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 47 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 65 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 65 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 65 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_104Box.down syOk_104Box.down)

private theorem nat_bound_105 : NatBoundQ 105 :=
  nat_bound_sz4 (q := 105) (phi := 48) (kbSt0 := 256) (b4 := syBud4_105)
    (by decide) rfl (Nat.le_of_ble_eq_true rfl) (Nat.blt_eq.mp rfl)
    kbGroupOk_10 (kbZoneSpecAt_mem kbSpecs_10 48 _ rfl)
    (kbZoneSpecAt_mem kbSpecs_14 66 _ rfl) (kbZoneSpecAt_mem kbSpecs_19 66 _ rfl) (kbZoneSpecAt_mem kbSpecs_24 66 _ rfl)
    (checkSYBud4F_zones verifiedLogTable primeBox_card_le sySieveOkBox.down sySpecOk_105Box.down syOk_105Box.down)

private theorem bmor_w2_indep_nat (q a n : ℕ) (hq : IsIndepMod q) (ha : a < q) (hcop : a.Coprime q)
    (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hq_cases : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 23 ∨ q = 24 ∨ q = 25 ∨ q = 27 ∨ q = 28 ∨ q = 29 ∨ q = 31 ∨ q = 32 ∨ q = 33 ∨ q = 35 ∨ q = 36 ∨ q = 37 ∨ q = 39 ∨ q = 40 ∨ q = 41 ∨ q = 43 ∨ q = 44 ∨ q = 45 ∨ q = 47 ∨ q = 48 ∨ q = 49 ∨ q = 51 ∨ q = 52 ∨ q = 53 ∨ q = 55 ∨ q = 56 ∨ q = 57 ∨ q = 59 ∨ q = 60 ∨ q = 61 ∨ q = 63 ∨ q = 64 ∨ q = 65 ∨ q = 67 ∨ q = 68 ∨ q = 69 ∨ q = 71 ∨ q = 72 ∨ q = 73 ∨ q = 75 ∨ q = 76 ∨ q = 77 ∨ q = 79 ∨ q = 80 ∨ q = 81 ∨ q = 83 ∨ q = 84 ∨ q = 85 ∨ q = 87 ∨ q = 88 ∨ q = 89 ∨ q = 91 ∨ q = 92 ∨ q = 93 ∨ q = 95 ∨ q = 96 ∨ q = 97 ∨ q = 99 ∨ q = 100 ∨ q = 101 ∨ q = 103 ∨ q = 104 ∨ q = 105 := by unfold IsIndepMod at hq; omega
  rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nat_bound_3 a ha hcop n hn1 hn2
  · exact nat_bound_4 a ha hcop n hn1 hn2
  · exact nat_bound_5 a ha hcop n hn1 hn2
  · exact nat_bound_7 a ha hcop n hn1 hn2
  · exact nat_bound_8 a ha hcop n hn1 hn2
  · exact nat_bound_9 a ha hcop n hn1 hn2
  · exact nat_bound_11 a ha hcop n hn1 hn2
  · exact nat_bound_12 a ha hcop n hn1 hn2
  · exact nat_bound_13 a ha hcop n hn1 hn2
  · exact nat_bound_15 a ha hcop n hn1 hn2
  · exact nat_bound_16 a ha hcop n hn1 hn2
  · exact nat_bound_17 a ha hcop n hn1 hn2
  · exact nat_bound_19 a ha hcop n hn1 hn2
  · exact nat_bound_20 a ha hcop n hn1 hn2
  · exact nat_bound_21 a ha hcop n hn1 hn2
  · exact nat_bound_23 a ha hcop n hn1 hn2
  · exact nat_bound_24 a ha hcop n hn1 hn2
  · exact nat_bound_25 a ha hcop n hn1 hn2
  · exact nat_bound_27 a ha hcop n hn1 hn2
  · exact nat_bound_28 a ha hcop n hn1 hn2
  · exact nat_bound_29 a ha hcop n hn1 hn2
  · exact nat_bound_31 a ha hcop n hn1 hn2
  · exact nat_bound_32 a ha hcop n hn1 hn2
  · exact nat_bound_33 a ha hcop n hn1 hn2
  · exact nat_bound_35 a ha hcop n hn1 hn2
  · exact nat_bound_36 a ha hcop n hn1 hn2
  · exact nat_bound_37 a ha hcop n hn1 hn2
  · exact nat_bound_39 a ha hcop n hn1 hn2
  · exact nat_bound_40 a ha hcop n hn1 hn2
  · exact nat_bound_41 a ha hcop n hn1 hn2
  · exact nat_bound_43 a ha hcop n hn1 hn2
  · exact nat_bound_44 a ha hcop n hn1 hn2
  · exact nat_bound_45 a ha hcop n hn1 hn2
  · exact nat_bound_47 a ha hcop n hn1 hn2
  · exact nat_bound_48 a ha hcop n hn1 hn2
  · exact nat_bound_49 a ha hcop n hn1 hn2
  · exact nat_bound_51 a ha hcop n hn1 hn2
  · exact nat_bound_52 a ha hcop n hn1 hn2
  · exact nat_bound_53 a ha hcop n hn1 hn2
  · exact nat_bound_55 a ha hcop n hn1 hn2
  · exact nat_bound_56 a ha hcop n hn1 hn2
  · exact nat_bound_57 a ha hcop n hn1 hn2
  · exact nat_bound_59 a ha hcop n hn1 hn2
  · exact nat_bound_60 a ha hcop n hn1 hn2
  · exact nat_bound_61 a ha hcop n hn1 hn2
  · exact nat_bound_63 a ha hcop n hn1 hn2
  · exact nat_bound_64 a ha hcop n hn1 hn2
  · exact nat_bound_65 a ha hcop n hn1 hn2
  · exact nat_bound_67 a ha hcop n hn1 hn2
  · exact nat_bound_68 a ha hcop n hn1 hn2
  · exact nat_bound_69 a ha hcop n hn1 hn2
  · exact nat_bound_71 a ha hcop n hn1 hn2
  · exact nat_bound_72 a ha hcop n hn1 hn2
  · exact nat_bound_73 a ha hcop n hn1 hn2
  · exact nat_bound_75 a ha hcop n hn1 hn2
  · exact nat_bound_76 a ha hcop n hn1 hn2
  · exact nat_bound_77 a ha hcop n hn1 hn2
  · exact nat_bound_79 a ha hcop n hn1 hn2
  · exact nat_bound_80 a ha hcop n hn1 hn2
  · exact nat_bound_81 a ha hcop n hn1 hn2
  · exact nat_bound_83 a ha hcop n hn1 hn2
  · exact nat_bound_84 a ha hcop n hn1 hn2
  · exact nat_bound_85 a ha hcop n hn1 hn2
  · exact nat_bound_87 a ha hcop n hn1 hn2
  · exact nat_bound_88 a ha hcop n hn1 hn2
  · exact nat_bound_89 a ha hcop n hn1 hn2
  · exact nat_bound_91 a ha hcop n hn1 hn2
  · exact nat_bound_92 a ha hcop n hn1 hn2
  · exact nat_bound_93 a ha hcop n hn1 hn2
  · exact nat_bound_95 a ha hcop n hn1 hn2
  · exact nat_bound_96 a ha hcop n hn1 hn2
  · exact nat_bound_97 a ha hcop n hn1 hn2
  · exact nat_bound_99 a ha hcop n hn1 hn2
  · exact nat_bound_100 a ha hcop n hn1 hn2
  · exact nat_bound_101 a ha hcop n hn1 hn2
  · exact nat_bound_103 a ha hcop n hn1 hn2
  · exact nat_bound_104 a ha hcop n hn1 hn2
  · exact nat_bound_105 a ha hcop n hn1 hn2

private theorem bmor_w2_all_nat (q a n : ℕ) (hq3 : 3 ≤ q) (hq105 : q ≤ 105)
    (ha : a < q) (hcop : a.Coprime q) (hn1 : 2000000000 ≤ n) (hn2 : n ≤ 9140000000) :
    |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  by_cases hind : q % 2 = 1 ∨ q % 4 = 0
  · have h := bmor_w2_indep_nat q a n ⟨hq3, hq105, hind⟩ ha hcop hn1 hn2
    linarith
  · set m := q / 2
    have hq2m : q = 2 * m := by omega
    have hm3 : 3 ≤ m := by omega
    have hm_odd : Odd m := ⟨m / 2, by omega⟩
    have hm_ind : IsIndepMod m := ⟨hm3, by omega, Or.inl (by omega)⟩
    have hcop_2m : a.Coprime (2 * m) := hq2m ▸ hcop
    have hcop_m : a.Coprime m := hcop_2m.coprime_dvd_right (dvd_mul_left m 2)
    have hcop_am : (a % m).Coprime m := by
      unfold Nat.Coprime at hcop_m ⊢; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop_m
    have hodd_bd := bmor_w2_indep_nat m (a % m) n hm_ind (Nat.mod_lt a (by omega)) hcop_am hn1 hn2
    have hres := double_modulus_1042 hm3 hm_odd (hq2m ▸ ha) hcop_2m (by omega) (hn2.trans (Nat.le_of_ble_eq_true rfl)) hodd_bd
    rwa [← hq2m] at hres

theorem bmor_w2_low_real (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx1 : (2 * 10 ^ 9 : ℝ) ≤ x) (hx2 : x ≤ (9140000000 : ℝ)) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
        if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) - x / (q.totient : ℝ)| ≤
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x :=
  real_of_nat_1042_low hq3 ha hx1 hx2 (fun a' ha' hcop' n hn1 hn2 =>
    bmor_w2_all_nat q a' n hq3 hq105 ha' hcop' hn1 hn2)

end

end Conjectures.Goldbach.BmorPsiPerQSmall
