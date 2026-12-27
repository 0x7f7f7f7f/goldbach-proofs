import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08MenuCost
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Port
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Scripts
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Scale
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I04OpFsAndFee
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ClosureShaInitialV2.W3_W1Leaves
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2
open W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
open W3.XTR (Packet Tape Lane Menu Preserves Pure hpermApply Temp htail accuracy certRadius lanes)
namespace Conjectures.Bsd.ErXtrClean.XTR.Player
open HXSysFixed.Obj ScaleExt
variable {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
variable {O W : C.Obj} {V : E.Obj} {I J A : Obj.{0}} {r : Hy ℤ}

open W1.ScaleSeq (Q QN Qbits)
open W3.ScaleSeq (SlackN Slack Cloud)

/- Launch/Project and NativeWeather. -/
abbrev height := QN 509400000
abbrev courses := height - 1
abbrev breadth := QN 509600000
abbrev skips := QN 509050000
abbrev Throw := HFin breadth
abbrev Level := HFin (courses + 1)
abbrev Jog := HFin skips
abbrev Rain := ProdObj Throw (ProdObj Level Jog)
abbrev Samples (T : Obj.{0}) := ProdObj T Rain

def rainBits := Qbits 509600000 + (Qbits 509400000 + Qbits 509050000)

def tiltCols : Hy ℕ :=
  let b := QN 509800000
  (1+1)*(b + b*b)

abbrev TiltCol := HFin tiltCols
abbrev RollSpace (R : Obj.{0}) :=
  Arr TiltCol (Arr TiltCol (Samples (Tape Dot R)))

theorem qn_repr_at (i : ℕ) :
    QN i = germ Stage.first (fun s => 2 ^ (2 ^ (s.idx ^ (i+1)))) := by
  simp only [QN,ShaAvImpossibleV1.scriptQN,ShaAvImpossibleV1.scriptQbits,
    ShaAvImpossibleV1.scriptIdx,hyMap_germ]

theorem qn_pos (i : ℕ) : 0 < QN i := by
  rw [qn_repr_at,show (0 : Hy ℕ) = germ Stage.first (fun _ => 0) from (germ_const _ _).symm]
  exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun _ => Nat.two_pow_pos _)

theorem count : courses + 1 = height := by
  have h := qn_pos 509400000
  obtain ⟨j,x,hx⟩ := hy_single_germ height
  have z : (0 : Hy ℕ) = germ j (fun _ => 0) := (germ_const _ _).symm
  have o : (1 : Hy ℕ) = germ j (fun _ => 1) := (germ_const _ _).symm
  change (0 : Hy ℕ) < height at h
  rw [← hx,z] at h
  unfold courses
  rw [← hx,o]
  change hyMap₂ (· + ·) (hyMap₂ (· - ·) _ _) _ = _
  rw [hyMap₂_germ,hyMap₂_germ]
  exact (germ_eq ..).mpr (((hyPred₂_iff (· < ·)).mp h).mono fun k hk =>
    Nat.sub_add_cancel hk)

theorem powTwo_sum (a b : Hy ℕ) :
    SAM.powTwo (a+b) = SAM.powTwo a * SAM.powTwo b := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
  unfold SAM.powTwo
  change hyMap _ (hyMap₂ (· + ·) _ _) = hyMap₂ (· * ·) _ _
  rw [hyMap₂_germ,hyMap_germ,hyMap_germ,hyMap_germ,hyMap₂_germ]
  simp only [pow_add]

theorem rain_card : hcard Rain = SAM.powTwo rainBits := by
  rw [Rain,Throw,Level,Jog,card_prod,card_prod,card_fin,card_fin,card_fin,count,
    rainBits,powTwo_sum,powTwo_sum]
  rfl

theorem tilt_mod : locTier.Mod (hnatToReal tiltCols) := by
  have m : locTier.Mod (Q 509800000) := q_mod (by decide)
  simp only [tiltCols,real_mul_nat,real_add_nat,real_one_nat]
  exact mod_mul (mod_add (mod_one _) (mod_one _)) (mod_add m (mod_mul m m))

theorem qbits_le (i : ℕ) : Qbits i ≤ QN i := by
  change Qbits i ≤ SAM.powTwo (Qbits i)
  obtain ⟨j,x,h⟩ := hy_single_germ (Qbits i)
  rw [← h,SAM.powTwo,hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.lt_two_pow_self.le)

theorem rain_mod : locTier.Mod (hnatToReal rainBits) := by
  have f (i : ℕ) (h : i < 509999900) : locTier.Mod (hnatToReal (Qbits i)) :=
    nat_moderate (qbits_le i) (q_mod h)
  rw [rainBits,real_add_nat,real_add_nat]
  exact mod_add (f _ (by decide)) (mod_add (f _ (by decide)) (f _ (by decide)))

private def slots (i m : ℕ) : ℕ := 2 ^ (2 ^ (m ^ 510000001) / m ^ i)

theorem slack_repr_at (i : ℕ) :
    SlackN i = germ Stage.first (fun s => slots i s.idx) := by
  have pw : W1.idx ^ i = germ Stage.first (fun s => s.idx ^ i) := by
    change hyMap (fun n : ℕ => n ^ i) (germ Stage.first Sample.idx) = _
    rw [hyMap_germ]
  unfold SlackN W3.ScaleSeq.Slackbits W1.std
  rw [pw,← germ_const Stage.first (2 : ℕ)]
  simp only [Qbits,ShaAvImpossibleV1.scriptQbits,ShaAvImpossibleV1.scriptIdx,
    hyMap_germ,hyMap₂_germ,slots]

private theorem lower_slots {i j m : ℕ} (hi : i < 510000000)
    (hm : 2 ≤ m) (hj : j ≤ m) :
    2 ^ (2 ^ (m ^ (i+1))) ≤ slots j m := by
  have hm' : 0 < m := by omega
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < m^j)).mpr
  have b : m^j ≤ 2^(m*j) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le j
  refine (Nat.mul_le_mul_left _ b).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have e : m*j ≤ m^510000000 := by
    refine (Nat.mul_le_mul_left m hj).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right hm' (show 2 ≤ 510000000 by decide)
  calc
    _ ≤ m^510000000 + m^510000000 :=
      Nat.add_le_add (Nat.pow_le_pow_right hm' (by omega)) e
    _ = m^510000000 * 2 := (Nat.mul_two _).symm
    _ ≤ m^510000000 * m := Nat.mul_le_mul_left _ hm
    _ = _ := (pow_succ m 510000000).symm

theorem moderate_slack (j : ℕ) {x : Hy ℝ} (h : locTier.Mod x) :
    x ≤ Slack j := by
  refine (le_abs_self _).trans ((q_bound (j := 509999901) (by decide) h).trans ?_)
  apply real_le_iff.mpr
  rw [qn_repr_at,slack_repr_at]
  apply (hyPred₂_iff (· ≤ ·)).mpr
  have he : ∀ᶠ s in base Stage.first, j+2 ≤ s.idx :=
    (ShelfModel.idx_ge (fun _ => j+2)).mono fun _ h => h
  exact he.mono fun s h => lower_slots (by decide) (by omega) (by omega)

private theorem slots_square {m i j : ℕ} (hi : j < i) (hm : 2 ≤ m) :
    slots i m * slots i m ≤ slots j m := by
  unfold slots
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < m^j)).mpr
  rw [← Nat.mul_two, mul_assoc]
  refine (Nat.mul_le_mul_left _ ?_).trans (Nat.div_mul_le_self _ (m^i))
  rw [mul_comm 2]
  exact (Nat.mul_le_mul_left _ hm).trans ((pow_succ m j).symm.le.trans
    (Nat.pow_le_pow_right (by omega) hi))

theorem slack_square {i j : ℕ} (h : j < i) : Slack i * Slack i ≤ Slack j := by
  unfold Slack
  rw [← real_mul_nat,real_le_iff,slack_repr_at,slack_repr_at]
  change hyMap₂ (· * ·) _ _ ≤ _
  rw [hyMap₂_germ]
  apply (hyPred₂_iff (· ≤ ·)).mpr
  have he : ∀ᶠ s in base Stage.first, 2 ≤ s.idx :=
    (ShelfModel.idx_ge (fun _ => 2)).mono fun _ h => h
  exact he.mono fun s hs => slots_square h hs

theorem scale_row {x y : Hy ℝ} (mx : locTier.Mod x) (my : locTier.Mod y)
    {a : Hy ℝ} (ha : 0 ≤ a) (row : a ≤ rowCap) (nx : 0 ≤ x) :
    x * a + y ≤ hnatToReal lanes := by
  have e := moderate_slack 695000000 (mod_add mx my)
  have k := slack_square (i := 695000000) (j := 690000000) (by decide)
  have b : 1 ≤ rowCap := moderate_slack 695000000 (mod_one _)
  by_cases n : 0 ≤ y
  · calc
      x * a + y ≤ x * rowCap + y * rowCap := add_le_add
        (mul_le_mul_of_nonneg_left row nx) (le_mul_of_one_le_right n b)
      _ = (x+y) * rowCap := (add_mul ..).symm
      _ ≤ rowCap * rowCap := mul_le_mul_of_nonneg_right e (ha.trans row)
      _ ≤ _ := k
  · exact (add_le_of_nonpos_right (le_of_not_ge n)).trans
      ((mul_le_mul (moderate_slack _ mx) row ha (ha.trans row)).trans k)

theorem sample_budget {R : Obj.{0}} (row : hnatToReal (hcard R) ≤ rowCap) :
    tiltCols * (tiltCols * (hcard R * copies)) ≤ lanes ∧
    (hcard Dot * hcard R + rainBits) * tiltCols * tiltCols ≤ lanes := by
  have d := tilt_mod
  have c : locTier.Mod (hnatToReal copies) := q_mod (i := 505000000) (by decide)
  have e := mod_mul d d
  have d0 := real_nat_nn tiltCols
  constructor
  · apply real_le_iff.mp
    simp only [real_mul_nat]
    have z := scale_row (mod_mul e c) (mod_zero _) (real_nat_nn _) row
      (mul_nonneg (mul_nonneg d0 d0) (real_nat_nn _))
    rw [add_zero] at z
    exact le_trans (le_of_eq (by ring)) z
  · apply real_le_iff.mp
    simp only [real_mul_nat,real_add_nat]
    have z := scale_row (mod_mul e dot_mod) (mod_mul e rain_mod) (real_nat_nn _) row
      (mul_nonneg (mul_nonneg d0 d0) (real_nat_nn _))
    exact le_trans (le_of_eq (by ring)) z

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
