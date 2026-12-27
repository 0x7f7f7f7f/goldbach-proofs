import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR00ArchInterface
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Scale
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ShaAvJetsComplete.M09aGrowth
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
open W1.ScaleSeq (Q QN)
open ScaleExt

abbrev tracks := QN 504000000
abbrev copies := QN 505000000
abbrev bankSize := QN 506000000
abbrev repeats := QN 509700000
abbrev Bank := HFin bankSize
abbrev Pairing := ProdObj (fixed Bool) Bank
abbrev Dot := ProdObj (HFin repeats) Pairing

theorem real_le_iff {a b : Hy ℕ} : hnatToReal a ≤ hnatToReal b ↔ a ≤ b := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
  rw [hnatToReal,hnatToReal,hyMap_germ,hyMap_germ]
  constructor
  · intro h
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hk => Nat.cast_le.mp hk)
  · intro h
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hk => Nat.cast_le.mpr hk)

theorem real_add_nat (a b : Hy ℕ) : hnatToReal (a+b) = hnatToReal a + hnatToReal b := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
  unfold hnatToReal
  change hyMap (fun n : ℕ => (n : ℝ)) (hyMap₂ (· + ·) _ _) = hyMap₂ (· + ·) (hyMap (fun n : ℕ => (n : ℝ)) _) (hyMap (fun n : ℕ => (n : ℝ)) _)
  rw [hyMap₂_germ,hyMap_germ,hyMap_germ,hyMap_germ,hyMap₂_germ]
  simp only [Nat.cast_add]

theorem real_mul_nat (a b : Hy ℕ) : hnatToReal (a*b) = hnatToReal a * hnatToReal b := by
  obtain ⟨j,x,y,rfl,rfl⟩ := hy_pair_germ a b
  unfold hnatToReal
  change hyMap (fun n : ℕ => (n : ℝ)) (hyMap₂ (· * ·) _ _) = hyMap₂ (· * ·) (hyMap (fun n : ℕ => (n : ℝ)) _) (hyMap (fun n : ℕ => (n : ℝ)) _)
  rw [hyMap₂_germ,hyMap_germ,hyMap_germ,hyMap_germ,hyMap₂_germ]
  simp only [Nat.cast_mul]

theorem real_one_nat : hnatToReal 1 = 1 := by
  change hyMap (fun n : ℕ => (n : ℝ)) (std 1) = std 1
  rw [hyMap_std,Nat.cast_one]

theorem real_nat_nn (a : Hy ℕ) : 0 ≤ hnatToReal a := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ a
  rw [hnatToReal,hyMap_germ]
  change std 0 ≤ _
  rw [← germ_const j 0]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)

theorem fin_token {j : Stage} {n : Hy ℕ} {x : Sample → ℕ} (h : n = germ j x) :
    (HFin n).token = g j (fun i => Fin (x i)) := by
  rw [HFin,Obj.token_ofToken,h,show germEquiv ℕ (germ j x) = g j x from (germEquiv ℕ).apply_symm_apply _]
  rfl

theorem card_fin (n : Hy ℕ) : hcard (HFin n) = n := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ n
  rw [cardAt (fin_token (j := j) (x := x) rfl)]
  simp only [Nat.card_fin]

theorem card_prod (A B : Obj.{0}) : hcard (ProdObj A B) = hcard A * hcard B := by
  obtain ⟨j,α,β,ha,hb⟩ := obj_pair_tok A B
  rw [cardAt (prodTok ha hb),cardAt ha,cardAt hb]
  change _ = hyMap₂ (· * ·) _ _
  rw [hyMap₂_germ]
  simp only [Nat.card_prod]

theorem dot_finite : HFinite Dot := by
  obtain ⟨j,x,y,hx,hy⟩ := hy_pair_germ repeats bankSize
  have h := prodTok (fin_token hx.symm) (prodTok (fixedTok Bool j) (fin_token hy.symm))
  exact ⟨(finiteAt h).mpr (Eventually.of_forall fun _ => by infer_instance)⟩

theorem dot_card : hnatToReal (hcard Dot) = Q 509700000 * (2 * Q 506000000) := by
  have cb : hnatToReal (hcard (fixed Bool)) = 2 := by
    rw [cardAt (fixedTok Bool Stage.first),hnatToReal,hyMap_germ]
    simp only [Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat,germ_const]
    rw [show (2 : ℝ) = 1 + 1 by norm_num,show (2 : Hy ℝ) = 1 + 1 by norm_num]
    exact (hyMap₂_std (· + ·) (1 : ℝ) 1).symm
  rw [Dot,Pairing,Bank,card_prod,card_prod,card_fin,card_fin,real_mul_nat,real_mul_nat,cb]

theorem dot_mod : locTier.Mod (hnatToReal (hcard Dot)) := by
  rw [dot_card]
  exact mod_mul (q_mod (by decide)) (mod_mul (mod_two _) (q_mod (by decide)))

theorem promote {i j : ℕ} {hi : i ≤ 510000000} {hj : j ≤ 510000000} {x : Hy ℝ}
    (l : i < j) (h : (W3.XTR.qScale i hi).Mod x) : (W3.XTR.qScale j hj).Mod x := by
  apply (scaleOf_mod (W3.XTR.qBelow j hj)).mpr
  refine ⟨1,?_⟩
  rw [pow_one,abs_one,mul_one]
  exact (q_bound l h).trans ((le_abs_self _).trans (le_max_right _ _))

theorem log_two : 1 ≤ 2 * hlog 2 ∧ hlog 2 ≤ 1 := by
  have two : (2 : Hy ℝ) = germ Stage.first (fun _ => 2) := by
    rw [germ_const,show (2 : ℝ) = 1+1 by norm_num,show (2 : Hy ℝ) = 1+1 by norm_num]
    exact hyMap₂_std (· + ·) (1 : ℝ) 1
  have one : (1 : Hy ℝ) = germ Stage.first (fun _ => 1) := (germ_const _ _).symm
  rw [one,two,hlog,hyMap_germ]
  constructor
  · change _ ≤ hyMap₂ (· * ·) _ _
    rw [hyMap₂_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by linarith [Real.log_two_gt_d9])
  · exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => by linarith [Real.log_two_lt_d9])

theorem address {a : Hy ℕ} {z : Hy ℝ} (small : accuracy.Mod (hnatToReal a))
    (fee : accuracy.Mod z) : z + hnatToReal a * hlog 2 ≤ hnatToReal tracks * hlog 2 := by
  have k := q_bound (j := 504000000) (by decide) (mod_mul (mod_two accuracy) (mod_add fee small))
  have b := mul_le_mul_of_nonneg_left log_two.2 (real_nat_nn a)
  have c := mul_le_mul_of_nonneg_left log_two.1 (real_nat_nn tracks)
  have p : 2 * (z + hnatToReal a) ≤ hnatToReal tracks := (le_abs_self _).trans k
  linarith only [b,c,p]

theorem dot_room {a : Hy ℕ} (small : accuracy.Mod (hnatToReal a)) :
    tracks * (tracks + 1) + a ≤ hcard Dot := by
  have t : (W3.XTR.qScale 505000000).Mod (hnatToReal tracks) :=
    q_mod (i := 504000000) (by decide)
  have s : (W3.XTR.qScale 505000000).Mod (hnatToReal a) := promote (by decide) small
  have k := q_bound (j := 509700000) (by decide)
    (mod_add (mod_mul t (mod_add t (mod_one _))) s)
  rw [← real_le_iff,real_add_nat,real_mul_nat,real_add_nat,real_one_nat,dot_card]
  exact ((le_abs_self _).trans k).trans (le_mul_of_one_le_right
    ((by norm_num : (0 : Hy ℝ) ≤ 2).trans (q_ge_two _)) (by linarith [q_ge_two 506000000]))

theorem bank_room {a : Hy ℕ} (small : accuracy.Mod (hnatToReal a)) :
    copies * a ≤ bankSize := by
  have t : (W3.XTR.qScale 505100000).Mod (hnatToReal copies) :=
    q_mod (i := 505000000) (by decide)
  have s : (W3.XTR.qScale 505100000).Mod (hnatToReal a) := promote (by decide) small
  rw [← real_le_iff,real_mul_nat]
  exact (le_abs_self _).trans (q_bound (j := 506000000) (by decide) (mod_mul t s))

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
