import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut2Saturation
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X05Stack
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08MenuCost
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Port
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Scripts
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X10Write
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Scale
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP21SampleBudget
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP22SampleSize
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

open W1.ScaleSeq (QN)
open W3.XTR (Bit)
open W3.ScaleSeq (SlackN Slack Cloud)

/- Play/Page, Play/Dials and Play/Tower. -/
abbrev Reads := HFinset Pairing
abbrev cap := QN 503600000
abbrev Cell := HFin (cap+cap+1+1)
abbrev Page := Arr Bank Cell
abbrev EndPos := HFin (bankSize+1)
abbrev Row := ProdObj Bit (ProdObj Page EndPos)
abbrev Name := ProdObj Bit (ProdObj Reads Row)
abbrev Tok := ProdObj Name Bit
abbrev Questions := ProdObj Bit (ProdObj Tok Tok)
abbrev maxRad := hnatToInt (QN 507400000)
abbrev pathRad := hnatToInt (QN 507300000)

/-- A binary encoding length at the location tier. -/
def HasCode (A : Obj.{0}) : Prop :=
  HFinite A ∧ ∃ b : Hy ℕ, locTier.Mod (hnatToReal b) ∧ hcard A ≤ SAM.powTwo b

theorem HasCode.of_card [f : HFinite A] (h : locTier.Mod (hnatToReal (hcard A))) :
    HasCode A := by
  refine ⟨f,hcard A,h,?_⟩
  generalize hcard A = a
  obtain ⟨j,x,rfl⟩ := hy_single_germ a
  rw [SAM.powTwo,hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.lt_two_pow_self.le)

theorem nat_product_le {a b c d : Hy ℕ} (h : a ≤ b) (k : c ≤ d) : a*c ≤ b*d := by
  rw [← real_le_iff,real_mul_nat,real_mul_nat]
  exact mul_le_mul (real_le_iff.mpr h) (real_le_iff.mpr k) (real_nat_nn _) (real_nat_nn _)

theorem HasCode.prod (a : HasCode I) (b : HasCode J) : HasCode (ProdObj I J) := by
  obtain ⟨f,x,m,h⟩ := a
  obtain ⟨g,y,n,k⟩ := b
  exact ⟨finite_prod,x+y,by rw [real_add_nat]; exact mod_add m n,
    by rw [card_prod,powTwo_sum]; exact nat_product_le h k⟩

theorem HasCode.arr [fi : HFinite I] (m : locTier.Mod (hnatToReal (hcard I)))
    (h : HasCode J) : HasCode (Arr I J) := by
  obtain ⟨fj,b,n,k⟩ := h
  refine ⟨finite_arr,b * hcard I,by rw [real_mul_nat]; exact mod_mul n m,?_⟩
  obtain ⟨j,X,Y,hx,hy⟩ := obj_pair_tok I J
  obtain ⟨s,bs,e⟩ := exists_pay ((tok_payload (I := fixed ℕ) b).trans (fixedTok ℕ j))
  have hb := fixedPay (x := (show fixed ℕ from b)) e.symm
  have u := atStage hx s
  have v := atStage hy s
  rw [cardAt v,hb,SAM.powTwo,hyMap_germ] at k
  rw [cardAt (arrTok u v),cardAt u,hb,SAM.powTwo]
  change _ ≤ hyMap _ (hyMap₂ (· * ·) _ _)
  rw [hyMap₂_germ,hyMap_germ]
  apply (hyPred₂_iff (· ≤ ·)).mpr
  filter_upwards [(finiteAt u).mp fi.out,(finiteAt v).mp fj.out,
    (hyPred₂_iff (· ≤ ·)).mp k] with i f g h
  rw [Nat.card_fun,pow_mul]
  exact Nat.pow_le_pow_left h _

theorem HasCode.subsets [fi : HFinite I] (m : locTier.Mod (hnatToReal (hcard I))) :
    HasCode (HFinset I) := by
  classical
  obtain ⟨j,X,hx⟩ := obj_single_tok I
  refine ⟨⟨(finiteAt (finsetTok hx)).mpr ?_⟩,hcard I,m,?_⟩
  · filter_upwards [(finiteAt hx).mp fi.out] with i f
    let _ := Fintype.ofFinite (X i)
    infer_instance
  · rw [cardAt (finsetTok hx),cardAt hx,SAM.powTwo,hyMap_germ]
    apply (hyPred₂_iff (· ≤ ·)).mpr
    filter_upwards [(finiteAt hx).mp fi.out] with i f
    let _ := Fintype.ofFinite (X i)
    simp only [Nat.card_eq_fintype_card,Fintype.card_finset,le_refl]

theorem bit_mod : locTier.Mod (hnatToReal (hcard Bit)) := by
  rw [bits_bit]
  exact nat_moderate (show SAM.powTwo 1 ≤ 1+1 by
    change hyMap (fun n : ℕ => 2^n) (std 1) ≤ hyMap₂ (· + ·) (std 1) (std 1)
    rw [hyMap_std,hyMap₂_std]
    exact le_rfl) (by rw [real_add_nat,real_one_nat]; exact mod_add (mod_one _) (mod_one _))

theorem code_bit : HasCode Bit :=
  ⟨⟨(smallFixed Bool).finite⟩,1,by rw [real_one_nat]; exact mod_one _,bits_bit.le⟩

theorem code_fin {n : Hy ℕ} (h : locTier.Mod (hnatToReal n)) : HasCode (HFin n) := by
  let _ := finite_fin n
  exact HasCode.of_card (by rw [card_fin]; exact h)

theorem code_reads : HasCode Reads := by
  let _ : HFinite Bit := code_bit.1
  let _ : HFinite Bank := finite_fin _
  let _ : HFinite Pairing := finite_prod
  apply HasCode.subsets
  rw [Pairing,Bank,card_prod,card_fin,real_mul_nat]
  exact mod_mul bit_mod (q_mod (i := 506000000) (by decide))

theorem code_page : HasCode Page := by
  let _ : HFinite Bank := finite_fin _
  apply HasCode.arr
  · rw [Bank,card_fin]
    exact q_mod (i := 506000000) (by decide)
  · apply code_fin
    have h : locTier.Mod (hnatToReal cap) := q_mod (i := 503600000) (by decide)
    simp only [real_add_nat,real_one_nat]
    exact mod_add (mod_add (mod_add h h) (mod_one _)) (mod_one _)

theorem code_tok : HasCode Tok := by
  have k : HasCode EndPos := by
    apply code_fin
    rw [real_add_nat,real_one_nat]
    exact mod_add (q_mod (i := 506000000) (by decide)) (mod_one _)
  exact (code_bit.prod (code_reads.prod (code_bit.prod (code_page.prod k)))).prod code_bit

theorem code_questions : HasCode Questions := code_bit.prod (code_tok.prod code_tok)

theorem HasCode.test (a : HasCode A) : Testable A := by
  obtain ⟨f,b,m,u⟩ := a
  let _ := finite_fin (SAM.powTwo b)
  have t := test_of_bits (card_fin (SAM.powTwo b)) (real_le_iff.mp (moderate_slack 690000000 m))
  obtain ⟨n,h⟩ := t.card
  rw [underN,card_fin] at h
  exact ⟨f.out,n,u.trans h⟩

theorem sample_cloud {R : Obj.{0}} [HFinite R] (row : hnatToReal (hcard R) ≤ rowCap)
    (a : HasCode A) :
    hnatToReal (hcard (ProdObj A (RollSpace R))) ≤ Cloud 685000000 := by
  obtain ⟨f,b,m,u⟩ := a
  obtain ⟨_,e⟩ := roll_bits (R := R)
  let q := (hcard Dot * hcard R + rainBits) * tiltCols * tiltCols
  have h : b + q ≤ SlackN 685000000 := by
    have b1 : hnatToReal b ≤ hnatToReal lanes := moderate_slack 690000000 m
    have b2 : hnatToReal q ≤ hnatToReal lanes := real_le_iff.mpr (sample_budget row).2
    have l : 2 ≤ hnatToReal lanes := moderate_slack 690000000 (mod_two _)
    rw [← real_le_iff,real_add_nat]
    exact (add_le_add b1 b2).trans (by
      rw [← two_mul]
      exact (mul_le_mul_of_nonneg_right l (real_nat_nn _)).trans
        (slack_square (i := 690000000) (by decide)))
  have c := cloud_of_bits (card_fin _) h
  rw [card_fin,powTwo_sum] at c
  rw [card_prod,e]
  exact (real_le_iff.mpr (nat_product_le u le_rfl)).trans c

theorem nat_z_real (n : Hy ℕ) : hintToReal (hnatToInt n) = hnatToReal n := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ n
  simp only [hintToReal,hnatToInt,hnatToReal,hyMap_germ,Int.cast_natCast]

theorem nat_z_nn (n : Hy ℕ) : 0 ≤ hnatToInt n := by
  obtain ⟨j,x,rfl⟩ := hy_single_germ n
  rw [hnatToInt,hyMap_germ,show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Int.ofNat_nonneg _)

theorem maxRad_fits : ledgerD.Mod (hintToReal maxRad) := by
  rw [maxRad,nat_z_real]
  exact q_mod (i := 507400000) (by decide)

theorem pathRad_fits : ledgerD.Mod (hintToReal pathRad) := by
  rw [pathRad,nat_z_real]
  exact q_mod (i := 507300000) (by decide)

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
