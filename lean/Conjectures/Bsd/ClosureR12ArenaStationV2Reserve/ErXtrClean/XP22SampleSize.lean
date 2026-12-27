import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut2Saturation
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Port
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Scripts
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP21SampleBudget
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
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

open W3.ScaleSeq (SlackN Slack Cloud)

/- The sampling budget in Launch/Project, evaluated against the fixed horizon. -/
private theorem exp_bound (n : ℕ) : ((2 ^ n : ℕ) : ℝ) ≤ Real.exp n := by
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])

private theorem cloud_count {m i : ℕ} (hm : 2000 ≤ m) (hi : 0 < i) :
    2 ^ (2 ^ (2 ^ (m ^ 510000001) / m ^ i)) ≤ horizonCount m := by
  let k := 2 ^ (m ^ 510000001)
  let q := k / m^i
  have d : 2000 ≤ m^i := hm.trans (Nat.le_self_pow hi.ne' _)
  have h : q * 2000 ≤ k := (Nat.mul_le_mul_left q d).trans (Nat.div_mul_le_self _ _)
  have h' : (q : ℝ) * 2000 ≤ (k : ℝ) := by exact_mod_cast h
  have e : ((2 ^ q : ℕ) : ℝ) ≤ Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ)) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [Real.log_two_gt_d9])
  apply Nat.cast_le (α := ℝ) |>.mp
  have z := Nat.le_ceil (Real.exp (Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ))))
  exact (exp_bound (2^q)).trans ((Real.exp_le_exp.mpr e).trans z)

theorem test_of_bits [f : HFinite A] {b : Hy ℕ} (size : hcard A = SAM.powTwo b)
    (bound : b ≤ lanes) : Testable A := by
  refine ⟨f.out,1,?_⟩
  rw [underN,pow_one,size]
  have l : SAM.powTwo b ≤ SAM.powTwo lanes := by
    generalize lanes = n at bound ⊢
    obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ b n
    rw [SAM.powTwo,SAM.powTwo,hyMap_germ,hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp bound).mono fun _ h =>
      Nat.pow_le_pow_right (by decide) h)
  refine l.trans ?_
  rw [lanes,slack_repr_at,SAM.powTwo,hyMap_germ]
  change _ ≤ germ Stage.first (fun s => max s.idx (horizonCount s.idx))
  apply (hyPred₂_iff (· ≤ ·)).mpr
  have he : ∀ᶠ s in base Stage.first, 2000 ≤ s.idx :=
    (ShelfModel.idx_ge (fun _ => 2000)).mono fun _ h => h
  exact he.mono fun s hs => (cloud_count (i := 690000000) hs (by decide)).trans
    (le_max_right _ _)

theorem cloud_of_bits {b : Hy ℕ} (size : hcard A = SAM.powTwo b)
    (bound : b ≤ SlackN 685000000) :
    hnatToReal (hcard A) ≤ Cloud 685000000 := by
  rw [size,Cloud,Slack]
  change hnatToReal (SAM.powTwo b) ≤ hexp (hnatToReal _)
  generalize SlackN 685000000 = n at bound ⊢
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ b n
  simp only [SAM.powTwo,hnatToReal,hexp,hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp bound).mono fun k h =>
    (exp_bound _).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr h)))

theorem finite_prod [fi : HFinite I] [fj : HFinite J] : HFinite (ProdObj I J) := by
  obtain ⟨j,X,Y,hx,hy⟩ := obj_pair_tok I J
  refine ⟨(finiteAt (prodTok hx hy)).mpr ?_⟩
  filter_upwards [(finiteAt hx).mp fi.out,(finiteAt hy).mp fj.out] with k hk hk'
  infer_instance

theorem finite_arr [fi : HFinite I] [fj : HFinite J] : HFinite (Arr I J) := by
  obtain ⟨j,X,Y,hx,hy⟩ := obj_pair_tok I J
  refine ⟨(finiteAt (arrTok hx hy)).mpr ?_⟩
  filter_upwards [(finiteAt hx).mp fi.out,(finiteAt hy).mp fj.out] with k hk hk'
  infer_instance

theorem finite_fin (n : Hy ℕ) : HFinite (HFin n) := by
  obtain ⟨j,x,h⟩ := hy_single_germ n
  exact ⟨(finiteAt (fin_token h.symm)).mpr (Eventually.of_forall fun _ => inferInstance)⟩

theorem bits_arr [fi : HFinite I] [fj : HFinite J] {b : Hy ℕ}
    (h : hcard J = SAM.powTwo b) : hcard (Arr I J) = SAM.powTwo (b * hcard I) := by
  obtain ⟨j,X,Y,hx,hy⟩ := obj_pair_tok I J
  obtain ⟨s,bs,e⟩ := exists_pay ((tok_payload (I := fixed ℕ) b).trans (fixedTok ℕ j))
  have hb := fixedPay (x := (show fixed ℕ from b)) e.symm
  have u := atStage hx s
  have v := atStage hy s
  rw [cardAt v,hb,SAM.powTwo,hyMap_germ] at h
  rw [cardAt (arrTok u v),cardAt u,hb,SAM.powTwo]
  change _ = hyMap _ (hyMap₂ (· * ·) _ _)
  rw [hyMap₂_germ,hyMap_germ]
  apply (germ_eq ..).mpr
  filter_upwards [(finiteAt u).mp fi.out,(finiteAt v).mp fj.out,(germ_eq ..).mp h]
    with k a c d
  rw [Nat.card_fun,d,pow_mul]

theorem bits_prod {a b : Hy ℕ} (ha : hcard I = SAM.powTwo a)
    (hb : hcard J = SAM.powTwo b) :
    hcard (ProdObj I J) = SAM.powTwo (a+b) := by
  rw [card_prod,ha,hb,powTwo_sum]

theorem bits_bit : hcard (fixed Bool) = SAM.powTwo 1 := by
  rw [cardAt (fixedTok Bool Stage.first)]
  change _ = hyMap _ (std (1 : ℕ))
  rw [hyMap_std,germ_const]
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool,pow_one]

theorem tape_bits [fi : HFinite I] [fj : HFinite J] :
    hcard (Tape I J) = SAM.powTwo (hcard I * hcard J) := by
  let _ : HFinite (fixed Bool) := ⟨(smallFixed Bool).finite⟩
  let _ : HFinite (Packet I) := finite_arr
  have h := bits_arr (I := I) bits_bit
  rw [one_mul] at h
  exact bits_arr h

theorem tape_finite [HFinite I] [HFinite J] : HFinite (Tape I J) := by
  let _ : HFinite (fixed Bool) := ⟨(smallFixed Bool).finite⟩
  let _ : HFinite (Packet I) := finite_arr
  exact finite_arr

theorem rain_finite : HFinite Rain := by
  let _ : HFinite Throw := finite_fin _
  let _ : HFinite Level := finite_fin _
  let _ : HFinite Jog := finite_fin _
  let _ : HFinite (ProdObj Level Jog) := finite_prod
  exact finite_prod

theorem roll_bits {R : Obj.{0}} [HFinite R] :
    HFinite (RollSpace R) ∧
    hcard (RollSpace R) = SAM.powTwo ((hcard Dot * hcard R + rainBits) * tiltCols * tiltCols) := by
  let _ := dot_finite
  let _ := rain_finite
  let _ : HFinite (Tape Dot R) := tape_finite
  let _ : HFinite (Samples (Tape Dot R)) := finite_prod
  let _ : HFinite TiltCol := finite_fin _
  let _ : HFinite (Arr TiltCol (Samples (Tape Dot R))) := finite_arr
  have h := bits_prod (tape_bits (I := Dot) (J := R)) rain_card
  have k := bits_arr (I := TiltCol) (bits_arr (I := TiltCol) h)
  rw [TiltCol,card_fin] at k
  exact ⟨finite_arr,k⟩

theorem weather {R : Obj.{0}} [HFinite R] (row : hnatToReal (hcard R) ≤ rowCap) :
    HFinite (RollSpace R) ∧ Testable (RollSpace R) ∧
      hnatToReal (hcard (RollSpace R)) ≤ Cloud 685000000 := by
  obtain ⟨f,h⟩ := roll_bits (R := R)
  have b := (sample_budget row).2
  have u : lanes ≤ SlackN 685000000 := by
    apply real_le_iff.mp
    have l : 1 ≤ hnatToReal lanes := moderate_slack 690000000 (mod_one _)
    exact (le_mul_of_one_le_right (real_nat_nn _) l).trans
      (slack_square (i := 690000000) (by decide))
  exact ⟨f,test_of_bits h b,cloud_of_bits h (b.trans u)⟩

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
