import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.MaskRegularFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM07
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM06
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM03

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Coarse bin OM08: concatenation of OpsProbeGeometry, OpsProbeCal, OpsFeeEnds, OpsRechargeAndMain. -/

/-! ### Begin original module OpsProbeGeometry -/
section

noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Conjectures.Bsd.ShowCurtain
open Filter Topology
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb Unram)
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Stage Stage.Obj Tower WC

namespace FeeCal


open Conjectures.Bsd.ShaOpsSweetspotV2
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

theorem bite_of_geometry (hf : ∀ t : S.menu, PlateFullFixed D (S.slot t))
    (s : S.menu) (p : FeeProbe D)
    (hs : (S.slot s).Split (S.probe s p))
    (hc : (S.slot s).Cal (S.probe s p))
    (hg : ∀ {X}, S.Fine X → S.tape.Sp X → gap (S.probe s p) (S.view s X) =
      (s.val.width * (1 - len X)) * probeKeepExact p S.menu s.val) :
    ProbeBiteBound S s p := by
  intro B m h _ _ hx hk
  have reg := Conjectures.Bsd.ShaOpsExactSupportsFull.OpsCross.maskRegular_of_full S hf s
  have hp := S.mask_probe s p
  have k := FeeWidth.bite_le_of_cal (feeCurrent S B h) s (m := m) hx.good hs hc
    (fun u => reg.cal (hp.inf (S.mask_guard s (m := m) hx u)))
  refine k.trans_eq ?_
  rw [hg hx hk, Stamp.rate]
  have hw : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  field_simp
  <;> ring

end FeeCal
end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsProbeGeometry -/

/-! ### Begin original module OpsProbeCal -/
section

/- Calibration of orthogonal web pieces by restriction kernels.
Uses the identities of openai/math ShaFiniteness/Fee/Proportion,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux.FeeCal
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.FsRebuildFixed.OpExtras
open Conjectures.Bsd.FsRebuildFixed.OpExt
open Stage Stage.Obj WC

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}

variable [TapeTheoryFull] (S : FoldedSqFull D)
    (hf : ∀ t : S.menu, PlateFullFixed D (S.slot t))

include hf

lemma regular_suffix_view (s : S.menu) (t : Option Stamp) {Y : S.tape.Cut}
    (hy : S.Fine Y) :
    Regular (S.slot s).toBoard (S.suffix s t ⊓ S.view s Y) := by
  have r : Regular (S.slot s).toBoard (S.view s Y) :=
    ⟨feeGoodView S hf s hy, cal_view S s hy.good⟩
  unfold CabinetFull.suffix
  cases he : Fee.request S.menu s.val t with
  | none =>
    change Regular (S.slot s).toBoard (⊤ ⊓ S.view s Y)
    rw [top_inf_eq]; exact r
  | some v =>
    have ht : v.val.Thin s.val := by
      cases t with
      | none => cases he
      | some u =>
        dsimp only [Fee.request] at he
        split at he
        · rename_i hv; cases he; exact hv.2
        · cases he
    change Regular (S.slot s).toBoard ((S.res s v).ker ⊓ S.view s Y)
    rw [inf_comm]
    have inter : Inter (S.slot s).toBoard (S.slot v).toBoard (S.res s v) :=
      fun q d => S.res_act ht (sc_rat_lift D (sc_rat_pow D q d))
    exact r.kernel (S.res s v) inter (res_rational S.toCabinetFull ht)
      (fun u => ⟨S.rhot s v u, S.rsync ht 0 0 u, S.rhot_base ht u⟩)
      (by rw [feeResView S hy ht]; exact cal_view S v hy.good) (same_rate ht)

lemma regular_piece (s : S.menu) (p : FeeProbe D) (i : Fin p.N)
    {X : S.tape.Cut} (hx : S.Fine X) (k : S.tape.Sp X) :
    Regular (S.slot s).toBoard ((feeBlock S s p i).map (S.suffix s (p.thinner i) ⊓ S.view s X)) := by
  let Z : D.R := opBlockExact p.block i
  have hg : Op.Good D.n Z := good_opBlockExact p.block i
  have hy : (feeBlock S s p i).Stable (S.view s X) :=
    feeStableView S s hx.good k hg (pure_opBlockExact p.block i)
  have hs : (feeBlock S s p i).Stable (S.suffix s (p.thinner i)) :=
    feeSuffixStable S s _ (sc_rat_lift D (op_good_rat hg))
  have hi := (feeBlockOrtho S s p).1.sq i
  have he : S.view s ((S.tape.act Z).map X) = (feeBlock S s p i).map (S.view s X) := by
    simpa [view_bot S s] using (S.tie.show_grade s hx.good S.tie.bot hg).2
  have hY : S.Fine ((S.tape.act Z).map X) :=
    ⟨by simpa using (S.tie.grade hx.good S.tie.bot hg).2, S.tape_valid.small_map hg hx.small⟩
  have hr := regular_suffix_view S hf s (p.thinner i) hY
  rw [he, Hom.map_eq_inf hi hy] at hr
  rw [Hom.map_eq_inf hi (hs.inf hy), inf_assoc]
  exact hr

lemma regular_web (s : S.menu) (p : FeeProbe D) {X : S.tape.Cut}
    (hx : S.Fine X) (k : S.tape.Sp X) :
    Regular (S.slot s).toBoard (S.web s p.block p.thinner ⊓ S.view s X) := by
  have hy (i : Fin p.N) : (feeBlock S s p i).Stable (S.view s X) :=
    feeStableView S s hx.good k (good_opBlockExact p.block i) (pure_opBlockExact p.block i)
  have hs (i : Fin p.N) : (feeBlock S s p i).Stable (S.web s p.block p.thinner ⊓ S.view s X) := by
    rw [Hom.Stable, feeBlockWebInf S s p i (hy i)]
    apply le_inf
    · exact ((feeBlock S s p i).map_mono inf_le_left).trans
        ((le_iSup (fun j => (feeBlock S s p j).map (S.suffix s (p.thinner j))) i).trans_eq
          (feeWebEq S s p).symm)
    · exact ((feeBlock S s p i).map_mono inf_le_right).trans (hy i)
  obtain ⟨ho,he⟩ := feeBlockOrtho S s p
  refine regular_by_blocks (S.slot s).toBoard ho he _ hs (fun i => ?_)
  rw [feeBlockWebInf S s p i (hy i)]
  exact regular_piece S hf s p i hx k

lemma cal_probe_inf (s : S.menu) (p : FeeProbe D) {X : S.tape.Cut}
    (hx : S.Fine X) (k : S.tape.Sp X) :
    (S.slot s).Cal (S.probe s p ⊓ S.view s X) := by
  rw [feeProbeInf S s p hx.good k]
  exact cal_act _ (regular_web S hf s p hx k).cal p

lemma cal_probe (s : S.menu) (p : FeeProbe D) :
    (S.slot s).Cal (S.probe s p) := by
  have ht : S.Fine ⊤ := ⟨S.tie.top, tape_small_top S.tape S.tape_valid⟩
  have h := cal_probe_inf S hf s p ht (by intro T hg hp; exact le_top)
  rw [view_top, inf_top_eq] at h
  exact h

end Conjectures.Bsd.ShaOpsV2MainAux.FeeCal

end

end
/-! ### End original module OpsProbeCal -/

/-! ### Begin original module OpsFeeEnds -/
section

/- Copyright (c) 2025 OpenAI. SPDX-License-Identifier: Apache-2.0
Adapted from openai/math, ShaFiniteness, Fee/Monotone, Rebuild/CreditNonneg,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd
namespace ShaOpsV2MainAux
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Stage Stage.Obj WC Filter

variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)



theorem feeGoodProbeInf (hf : ∀ t : S.menu, PlateFullFixed D (S.slot t))
    (s : S.menu) (p : FeeProbe D) {X : S.tape.Cut}
    (hx : S.Fine X) (k : S.tape.Sp X) :
    ((S.slot s).can 0).Good (S.probe s p ⊓ S.view s X) := by
  erw [feeProbeInf S s p hx.good k]
  obtain ⟨_,hr⟩ := feeActRat S hf s p.okA
  have hg := (FeeCal.regular_web S hf s p hx k).good
  have hb := (FeeCal.regular_bot (S.slot s).toBoard).good
  have ha := (FeeCal.good_grade (P := (S.slot s).toBoard) (Q := (S.slot s).toBoard)
    (f := (S.slot s).act p.A) hr hg hb).2
  erw [sup_bot_eq] at ha
  exact ha

theorem phiFixed_mono (hf : ∀ t : S.menu, PlateFullFixed D (S.slot t))
    {B : S.tape.Hist} (h : FoldedValidFull S B) (k : B.On S.tape.Sp)
    {a b : ℝ} {X Y : S.tape.Cut} (hx : S.Fine X) (kx : S.tape.Sp X) (ox : S.tape.Opt B a X)
    (hy : S.Fine Y) (ky : S.tape.Sp Y) (oy : S.tape.Opt B b Y) (le : X ≤ Y) (ab : a ≤ b)
    (f : Fee D) : phiFull S B f X ≤ phiFull S B f Y := by
  rcases f with ⟨s, _ | p⟩
  · exact phiFixed_mono_ordinary S hf h hx ox hy oy le ab s
  · unfold phiFull
    split
    · rename_i hm
      let t : S.menu := ⟨s, hm.mem⟩
      exact feePotMono S hf h k t p (fun hz kz =>
        ⟨feeGoodProbeInf S hf t p hz kz, FeeCal.cal_probe_inf S hf t p hz kz⟩)
        hx kx ox hy ky oy le ab
    · exact le_rfl

end ShaOpsV2MainAux

namespace ShaOpsSweetspotV2
open ShaOpsV2MainAux ShaAvArenaV2 ShaInitialV2.Fixed ShowCurtain
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR ShaOpsExactSupportsFull

theorem BinFull.credit_nonneg {D : Script} [TapeTheoryFull] {S : FoldedSqFull D}
    (b : BinFull S) (hf : ∀ t : S.menu, PlateFullFixed D (S.slot t)) (f : Fee D) :
    0 ≤ b.credit f :=
  sub_nonneg.mpr (phiFixed_mono S hf b.valid b.sp b.fine_lo b.sp_lo b.opt_lo
    b.fine_hi b.sp_hi b.opt_hi b.le (le_add_of_nonneg_right b.δ_nonneg) f)

end ShaOpsSweetspotV2
end Conjectures.Bsd

end

end
/-! ### End original module OpsFeeEnds -/

/-! ### Begin original module OpsRechargeAndMain -/
section

/- Adapted from openai/math, ShaFiniteness/Ops, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux
open Filter Topology MeasureTheory
open Set hiding pair_comm
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsExactSupportsFull

lemma undo_cadd_E {X : Type*} [Flags X] {x y z : X} (h : cadd y z = 0)
    (k : pair x y + pair x z = 0) :
    cadd (cadd x y) z = x := by
  have n := dist_cadd_le (cadd x y) z y z
  rw [h, dist_cadd_right, dist_self, add_zero, dist_origin] at n
  have g := pair_cadd (cadd x y) z x
  rw [pair_cadd_left, pair_comm z x] at g
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_sq_eq]
  linarith [pow_le_pow_left₀ (size_nonneg _) n 2]

section Recharge
variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}]
    (S : ModelFull D) (e : ℕ ↪ ℕ) (p : Nat.Primes)

/-- A fresh simple charge admitting an opposite on the survivors. -/
structure FreshE where
  Q : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull
  opp : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull
  g : Levels
  supports : ∀ v, SupportsExact g (Q v)
  level : ∀ v t, MeterLevel S.meter (Set.range e) (cut (Q v) t)
  opp_level : ∀ v, SimpleOnE {u | MeterLevel S.meter (Set.range e) u} (opp v)
  cancel : ∀ v, cadd (Q v) (opp v) = 0

lemma exists_freshE (c : VPlace D.K p → Chamber) (g : Levels) :
    ∃ F : FreshE S e p,
      F.Q = (fun v => LevelsC.round g (S.meter.eval ((c v).rename e))) := by
  have h (v) := meter_ch_eval S.meter ((c v).rename_range e)
  choose opp hop cancel using fun v => meterCh_opp_round (h v) g
  exact ⟨⟨_,opp,g,fun _ => supportsExact_iff_strong.mpr (LevelsC.strongSupports_round g _),
    fun v => (meterCh_level_round (h v) g).mem, hop, cancel⟩,rfl⟩

variable {S e p}

namespace FreshE
variable (F : FreshE S e p)

abbrev hist := charges S.toFoldedSqFull F.g F.Q

lemma simple (v) : SimpleE (F.Q v) := ⟨F.g, F.supports v⟩

lemma cheap (v) : SimpleOnE (FoldedSqFull.cheapSet S.toFoldedSqFull) (F.Q v) :=
  ⟨F.simple _, fun t => sq_cheap_level S (F.level v t)⟩

lemma opp_cheap (v) : SimpleOnE (FoldedSqFull.cheapSet S.toFoldedSqFull) (F.opp v) :=
  (F.opp_level v).mono fun _ hu => sq_cheap_level S hu

lemma len_opp (v) : len (F.Q v) + len (F.opp v) = 0 := by
  rw [← len_cadd, F.cancel, len_zero]

lemma pay_opp {a} (ha : SilentE S e a) : -sqPay S.toFoldedSqFull F.opp (indic a) = sqPay S.toFoldedSqFull F.Q (indic a) := by
  unfold sqPay
  symm; rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [pair_silentE_ind S e ha (F.level v), pair_silentE_ind S e ha (F.opp_level v).mem,
    ← mul_add, ← add_mul, F.len_opp, zero_mul, mul_zero]

lemma undo {x} (hx : ∀ t, SilentE S e (cut x t)) (v) :
    cadd (cadd x (F.Q v)) (F.opp v) = x := by
  apply undo_cadd_E (F.cancel v)
  rw [pair_silentE S e hx (F.level v), pair_silentE S e hx (F.opp_level v).mem,
    ← mul_add, F.len_opp, mul_zero]

end FreshE

namespace TurnE
variable [PriceTheoryExact]

variable {q : Nat.Primes} (T : TurnE S e p q) (F : FreshE S e p)

lemma saturated {a} (ha : SilentE S e a) :
    sqGain S.toFoldedSqFull F.Q T.hist a.val ≤ sqPay S.toFoldedSqFull F.Q (indic a) := by
  rw [← F.pay_opp ha]
  by_cases h : p = q
  · subst q
    exact sq_gain_le_rev S.toFoldedSqFull T.supports (T.cheap rfl) F.cheap F.opp_cheap
      (fun v => F.undo (T.silent v).mem v) a
  · rw [sqGain_far S.toFoldedSqFull h]
    exact sq_gain_nil_le_rev S.toFoldedSqFull F.cheap F.opp_cheap F.cancel a

/-- Moves for the fresh charge on the associated graded. -/
def after (i : T.P.Index) : S.tape.Hist :=
  (levelsRounds F.g (fun v k => cut (F.Q v) (F.g.val k.succ))).instCut (fun W => (T.gr i W).val)

lemma persistent (W : FoldedSqFull.states S.toFoldedSqFull) :
    sqBid S.toFoldedSqFull F.Q W.val + sqPay S.toFoldedSqFull T.Q (indic W) ≤
      sqBid S.toFoldedSqFull T.Q W.val + sqGain S.toFoldedSqFull F.Q T.hist W.val := by
  by_cases h : p = q
  · subst q
    rw [← sq_bid_cadd S.toFoldedSqFull T.supports (T.cheap rfl) F.cheap,
      funext (fun v => cadd_comm (T.Q v) (F.Q v))]
    exact sq_le_bid_cadd S.toFoldedSqFull F.cheap (T.cheap rfl) W
  · rw [sqGain_far S.toFoldedSqFull h, sqBid, sqBid, add_right_comm]
    exact add_le_add (add_le_add le_rfl (le_sqGain S.toFoldedSqFull T.simple [] W)) le_rfl


lemma score_after_ge (i W) :
    T.score i F.hist (T.gr i W) ≤ T.score i (T.after F i) (T.gr i W) := by
  exact add_le_add (rel_clamp S.toFoldedSqFull F.supports (T.saturated F (T.silent_hi i))
    (T.P.lo_le_gr i W) (T.P.gr_le_hi i W)) le_rfl

variable {W : FoldedSqFull.states S.toFoldedSqFull}

lemma second_base (hW : S.Nice W.val) :
    sqBid S.toFoldedSqFull T.Q W.val + sqGain S.toFoldedSqFull F.Q T.hist W.val - pair T.P.upper (indic W) - LevelsC.hi F.g * len W ≤
      ∑ i, T.score i (T.after F i) (T.gr i W) := by
  refine le_trans ?_ ((T.le_sum_score F.hist hW).trans
    (Finset.sum_le_sum fun i _ => T.score_after_ge F i W))
  rw [sqBid_eq S.toFoldedSqFull T.supports (S.tie.adm (sq_good_of_mem S.toFoldedSqFull W)), add_right_comm, sqGain_eq S.toFoldedSqFull F.supports _ (S.tie.adm (sq_good_of_mem S.toFoldedSqFull W))]
  rw [show len W = len W.val from rfl]
  exact le_of_eq (by unfold hist FreshE.hist LevelsC.hi Levels.hi; ring)

lemma second_lower (hW : S.Nice W.val) :
    sqBid S.toFoldedSqFull F.Q W.val + sqPay S.toFoldedSqFull T.Q (indic W) - pair T.P.upper (indic W) - LevelsC.hi F.g * len W ≤
      ∑ i, T.score i (T.after F i) (T.gr i W) :=
  (sub_le_sub (sub_le_sub (T.persistent F W) le_rfl) le_rfl).trans (T.second_base F hW)

lemma second_joint (T : TurnE S e p p) (F : FreshE S e p) (hW : S.Nice W.val) :
    sqBid S.toFoldedSqFull (fun v => cadd (T.Q v) (F.Q v)) W.val - pair T.P.upper (indic W) - LevelsC.hi F.g * len W ≤
      ∑ i, T.score i (T.after F i) (T.gr i W) := by
  rw [sq_bid_cadd S.toFoldedSqFull T.supports (T.cheap rfl) F.cheap]
  exact T.second_base F hW

end TurnE
end Recharge


open Ops
section Comparison
variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}]
    {S : ModelFull D} {e : ℕ ↪ ℕ} {p q : Nat.Primes}

def input (S : ModelFull D) (e : ℕ ↪ ℕ) {p : Nat.Primes}
    (c : VPlace D.K p → Chamber) : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull :=
  S.meter.eval ∘ readdr e c

lemma ch_input (S : ModelFull D) (e : ℕ ↪ ℕ) {p : Nat.Primes}
    (c : VPlace D.K p → Chamber) (v) :
    S.meter.Ch (Set.range e) (input S e c v) :=
  meter_ch_eval S.meter ((c v).rename_range e)

namespace GradingE

variable {S : ModelFull D} {e : ℕ ↪ ℕ} (f : GradingE S e)
variable {p : Nat.Primes}


variable [PriceTheoryExact] (hp : Unram D.K p)

def localY (R : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) (i : Bool) :=
  sqExactPrice (f.out i) hp (f.G i ∘ R)


def rhs (R : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) (x) :=
  ∑ i, f.wt i * pair (f.localY hp R i) (f.G i x)

structure Stable (M : Menu) (l : FoldedSqFull.State S.toFoldedSqFull) (H : FoldedSqFull.states S.toFoldedSqFull) : Prop where
  menu (i) : M ≤ (f.out i).menu
  fees (b : Fee D) (hv : b.Valid M) :
    ∑ i, f.wt i * (f.out i).fee b ≤ S.fee b
  split (a) : len (H ⊓ a) = len H * len (f.g true a)
  mask (i t) : ∃ b, IsCompl (f.g i (cut l t)) b ∧ (f.out i).tape.Cheap b.val ∧
    ∀ ⦃u⦄, MeterLevel S.meter (Set.range e) u →
      len (f.g i u ⊓ b) = len (f.g i u) * len b

lemma len_Y (R : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) :
    ∑ i, f.wt i * len (f.localY hp R i) = len (sqExactPrice S.toFoldedSqFull hp R) := by
  rw [sq_len_price S.toFoldedSqFull hp]
  calc
    _ = ∑ i, ∑ v, VPlaceWeight v * (f.wt i * len (f.G i (R v))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [localY, sq_len_price (f.out i) hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, f.len_G]

lemma atom (M) (i) (c : VPlace D.K p → Chamber) :
    (ModelFullExact.exactSite (f.model i) hp M).atom c = f.localY hp (input S e c) i := by
  change sqExactPrice (f.out i) hp _ = sqExactPrice (f.out i) hp _
  exact congrArg _ (funext fun v => f.eval_model i (c v))

lemma len_localY_input (i) (c : VPlace D.K p → Chamber) :
    len (f.localY hp (input S e c) i) = 0 := by
  rw [localY, sq_len_price (f.out i) hp]
  refine Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ ?_
  exact (congrArg len (f.eval_model i (c v))).symm.trans (meter_len_eval (f.model i).meter _)

namespace Stable
variable {f} {M : Menu} {l : FoldedSqFull.State S.toFoldedSqFull} {H : FoldedSqFull.states S.toFoldedSqFull} (h : f.Stable M l H)
include h

lemma pair_nonpos (c : VPlace D.K p → Chamber) :
    f.rhs hp (input S e c) l ≤ 0 := by
  unfold rhs
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (f.pos i).le ?_
  have hy := f.len_localY_input hp i c
  refine (LayeredE.pair_right _).le LayeredE.zero
    (by simp only [ind_top_aux, pair_anchor, hy, mul_zero]) _ (fun t => ?_)
  rw [f.cut_G]
  obtain ⟨b,k,kb,mix⟩ := h.mask i t
  have r := pair_add_ind_le_E k (f.localY hp (input S e c) i)
  rw [hy, pair_comm, pair_comm (ind b : FoldedSqFull.State (f.out i))] at r
  refine (le_add_of_nonneg_right ?_).trans r
  rw [localY]
  refine le_trans ?_ (sq_support_cheap (f.out i) hp _ kb)
  apply le_of_eq
  calc
    0 = len (sqExactPrice (f.out i) hp (f.G i ∘ input S e c)) * len (indic b) := by
      unfold localY at hy
      rw [hy, zero_mul]
    _ = _ := by
      rw [sq_len_price (f.out i) hp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_assoc]
      refine congrArg _ (pair_eq_prod_E (sq_rate_state (f.out i)) _ _ (fun s => ?_)).symm
      rw [Function.comp_apply, f.cut_G, indic, CutTheory.pair_ind, CutTheory.len_ind]
      exact mix (meterCh_level (ch_input S e c v) s)


omit h in
private lemma weightedCS (w x y : Bool → ℝ) (L : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∑ i, w i * x i ^ 2 = L ^ 2) (hl : 0 ≤ L) :
    ∑ i, w i * (x i * y i) ≤ L * √(∑ i, w i * y i ^ 2) := by
  have hn : 0 ≤ ∑ i, w i * y i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg hl (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hn, ← hx]
  simp only [Fintype.sum_bool]
  linear_combination mul_nonneg (mul_nonneg (hw true) (hw false))
    (sq_nonneg (x true * y false - x false * y true))

lemma upper (x) (c : VPlace D.K p → Chamber) :
    pair l x ≤ size l * √(∑ i, f.wt i * dist (f.G i x) (f.localY hp (input S e c) i) ^ 2) := by
  refine (f.le_pair l x).trans ?_
  refine le_trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (h.pair_nonpos hp c))) ?_
  unfold rhs
  rw [← Finset.sum_sub_distrib]
  refine le_trans ?_ (weightedCS f.wt (fun i => size (f.G i l))
    (fun i => dist (f.G i x) (f.localY hp (input S e c) i)) (size l)
    (fun i => (f.pos i).le) (f.size_G l) (size_nonneg _))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, pair_comm _ (f.G i l)]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_pair_sub_right ..)) (f.pos i).le

lemma budget (b : Fee D) :
    ∑ i, f.wt i * (f.model i).budget M b ≤ S.budget M b := by
  by_cases hv : b.Valid M
  · simp only [ModelFull.budget, if_pos hv]; exact h.fees b hv
  · simp [ModelFull.budget, hv]

lemma conditional (x) :
    pair (indic H) x = len H * len (f.G true x) := by
  have eqn (a : FoldedSqFull.states S.toFoldedSqFull) : pair (indic H) (indic a) = len H * len (f.G true (indic a)) := by
    rw [G_indic, indic, indic, indic, CutTheory.pair_ind, CutTheory.len_ind]
    exact h.split _
  exact (LayeredE.pair_right (indic H)).eq
    ((LayeredE.len.comp_push (f.g_push true)).const_mul _) (eqn _) x (fun _ => eqn _)

def comp :
    Comparison (ModelFullExact.exactSite S hp M) (fun i => ModelFullExact.exactSite (f.model i) hp M) l H where
  wt := f.wt
  pos := f.pos
  sum_one := f.sum_one
  budget := h.budget
  g := f.G
  mono i := f.G_mono i
  zero i := f.G_zero i
  g_shift i := f.G_shift i
  g_dil i x a := f.G_dil i x a
  g_len := f.len_G
  g_size := f.size_G
  conditional := h.conditional
  upper x c := by
    simp_rw [f.atom]
    exact h.upper hp x c


end Stable
end GradingE

namespace SpinE
variable [PriceTheoryExact]
    {Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull} {H : FoldedSqFull.states S.toFoldedSqFull}
    (s : SpinE S e p Q H)

def Mask (Y : s.Family) : Prop :=
  ∀ n j, Y n j = (s.t n).lo j ∨ Y n j = (s.t n).hi j

lemma Mask.lower {s : SpinE S e p Q H} {Y} (h : s.Mask Y) : s.Lower Y 0 where
  lo n j := (h n j).elim (fun e => e.ge) (fun e => e.symm ▸ (s.t n).P.lo_le_hi j)
  hi n j := (h n j).elim (fun e => e.symm ▸ (s.t n).P.lo_le_hi j) (fun e => e.le)
  nice n j := by
    rcases h n j with l|r
    · exact l ▸ ((s.t n).silent_lo j).nice
    · exact r ▸ ((s.t n).silent_hi j).nice
  bound := by
    have t := s.mesh.neg.mul_const (len (⊤ : FoldedSqFull.states S.toFoldedSqFull))
    rw [neg_zero, zero_mul] at t
    refine ⟨_, t, fun n => ?_⟩
    rw [← (s.t n).P.sum_mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (s.t n).mask_le_score _ _ (h n j)

lemma masks (r : ℝ) :
    ∃ (x : ℕ → FoldedSqFull.states S.toFoldedSqFull) (Y : s.Family), Tendsto x atTop (𝓝 (cut (sqExactPrice S.toFoldedSqFull s.active Q) r)) ∧
      s.Mask Y ∧ s.seq x ⊓ Y = (fun n => (s.t n).lo) ∧
      s.seq x ⊔ Y = (fun n => (s.t n).hi) := by
  obtain ⟨b,t⟩ := PavingE.exists_boundary (fun n => (s.t n).P) s.upper r
  refine ⟨_, fun n j =>
    if j ∈ (s.t n).P.tail (b n) then (s.t n).lo j else (s.t n).hi j, t, ?_, ?_, ?_⟩
  · intro n j
    dsimp only
    split
    · exact .inl rfl
    · exact .inr rfl
  · funext n j
    rw [Pi.inf_apply, Pi.inf_apply, seq, TurnE.gr, (s.t n).P.gr_chain]
    split
    · exact inf_eq_right.mpr ((s.t n).P.lo_le_hi j)
    · exact inf_eq_left.mpr ((s.t n).P.lo_le_hi j)
  · funext n j
    rw [Pi.sup_apply, Pi.sup_apply, seq, TurnE.gr, (s.t n).P.gr_chain]
    split
    · exact sup_eq_left.mpr ((s.t n).P.lo_le_hi j)
    · exact sup_eq_right.mpr ((s.t n).P.lo_le_hi j)

namespace Duo
variable {s} {M : Menu} (d : s.Duo M) (i : Bool)

lemma mix {Y} (h : s.Mask Y) {a} (ha : MeterLevel S.meter (Set.range e) a) :
    len ((d.g i a).val ⊓ d.lift i Y) = len (d.g i a) * len (d.lift i Y) := by
  have hy := h.lower.toInside
  have hx : s.Inside (s.flat a) := s.inside _
  rw [d.len_level i ha, mul_comm]
  change len (d.lift i (s.flat a) ⊓ _) = _
  apply mul_left_cancel₀ (s.pos i).ne'
  rw [← d.lift_inf i hx hy, ← mul_assoc]
  refine tendsto_nhds_unique (d.len_lift i (hx.inf hy))
    (((d.len_lift i hy).mul_const (len a)).congr (fun n => ?_))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Pi.inf_apply, Pi.inf_apply]
  rcases h n j with l|r
  · rw [l, inf_eq_right.mpr (hx.lo n j), sub_self, zero_mul]
  · rw [r, inf_eq_left.mpr (hx.hi n j)]
    have k := (s.t n).mass_level j ha
    rw [PavingE.mass, PavingE.mass, PavingE.gr_top] at k
    exact k.symm


lemma stable (fees : ∀ (b : Fee D), b.Valid M → ∑ j, s.wt j * (d.out j).fee b ≤ S.fee b) :
    d.grading.Stable M (sqExactPrice S.toFoldedSqFull s.active Q) H where
  menu j := (d.menu j).ge
  fees := fees
  split := d.split
  mask j r := by
    obtain ⟨x,Y,t,h,inf,sup⟩ := s.masks r
    refine ⟨⟨_,sq_nice_mem_states _ (d.nice_lift j h.lower)⟩, ?_, d.cheap_lift j h.lower,
      fun _ ha => d.mix j h ha⟩
    refine ⟨disjoint_iff.mpr (Subtype.ext ?_), codisjoint_iff.mpr (Subtype.ext ?_)⟩
    · change (d.g j _).val ⊓ d.lift j Y = ⊥
      rw [← d.lift_seq j t, ← d.lift_inf j (s.inside x) h.lower.toInside, inf, d.lift_lo]
    · change (d.g j _).val ⊔ d.lift j Y = ⊤
      rw [← d.lift_seq j t, ← d.lift_sup j (s.inside x) h.lower.toInside, sup, d.lift_hi]

end Duo
end SpinE

namespace GradingE
variable (f : GradingE S e) [PriceTheoryExact]
def MixedTest (hp : Unram D.K p) (hq : Unram D.K q)
    (Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull) : Prop :=
  ∀ (F : FreshE S e p) (t : ℝ),
    let a := ind (cut (sqExactPrice S.toFoldedSqFull hp F.Q) t)
    pair (sqExactPrice S.toFoldedSqFull hp F.Q) a + sqPay S.toFoldedSqFull Q a ≤
      f.rhs hp F.Q a + pair (sqExactPrice S.toFoldedSqFull hq Q) a

def joint (hp : Unram D.K p)
    (Q R : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) :=
  sqExactPrice S.toFoldedSqFull hp (fun v => cadd (Q v) (R v))

def JointTest (hp : Unram D.K p)
    (Q : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) : Prop :=
  ∀ (F : FreshE S e p) (t : ℝ),
    let a := ind (cut (joint (S := S) hp Q F.Q) t)
    pair (joint (S := S) hp Q F.Q) a ≤
      f.rhs hp F.Q a + pair (sqExactPrice S.toFoldedSqFull hp Q) a
end GradingE

namespace SpinE
variable [PriceTheoryExact]
    {Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull} {H : FoldedSqFull.states S.toFoldedSqFull}
    (s : SpinE S e p Q H)

section
variable (F : FreshE S e p) (i : Bool)

def second (x : ℕ → FoldedSqFull.states S.toFoldedSqFull) (n) (j) :=
  (s.t n).score j ((s.t n).after F j) (s.seq x n j)

/-- Pack history for second charge. -/
def charge : (s.pack i).Hist :=
  levelsRounds F.g fun v k => s.restrict i (s.flat (cut (F.Q v) (F.g.val k.succ)))

lemma valid (hp : Unram D.K p) : (s.pack i).Valid (s.charge F i) :=
  pack_valid_rounds hp _ (fun v _ => (s.lower_level (F.level v _)).bounded i)

lemma run (k : (s.pack i).I) :
    (s.pack i).run (s.charge F i) k = ((s.t k.1).after F k.2.val : S.tape.Hist) := by
  unfold PackFull.run charge TurnE.after History.instCut levelsRounds levelsBurst
  simp only [List.map_flatten, List.map_map, Function.comp_def]
  congr 1

lemma score (x n) : (s.pack i).score (s.charge F i) (s.restrict i (s.seq x)) n =
    ∑ j ∈ s.sel i n, s.second F x n j := by
  unfold PackFull.score
  rw [← s.sum_pack i n (s.second F x n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [run]; rfl

end

namespace Duo
variable {s} {M : Menu} (d : s.Duo M) (hp : Unram D.K p) (F : FreshE S e p)

lemma lift_charge (i) :
    (s.charge F i).instCut (d.r i).lift =
      charges (d.out i) F.g (d.grading.G i ∘ F.Q) := by
  refine pack_lift_rounds (d.r i) _ _ (fun v k => ?_)
  exact congrArg Subtype.val (d.grading.cut_G i (F.Q v) (F.g.val k.succ)).symm

include hp

lemma local_bound (i) {x a b} (tx : Tendsto x atTop (𝓝 a)) (h : s.Lower (s.seq x) b) :
    ∃ c, Tendsto (fun n => ∑ j ∈ s.sel i n, s.second F x n j) PackFull.ultra (𝓝 (s.m i * c)) ∧
      c ≤ pair (d.grading.localY hp F.Q i) (d.grading.G i (indic a)) -
        LevelsC.hi F.g * len (d.g i a) := by
  obtain ⟨v,t,le⟩ := (d.r i).deg (h.bounded i) (s.valid F i hp)
  refine ⟨(s.m i)⁻¹ * v, ?_, ?_⟩
  · rw [mul_inv_cancel_left₀ (s.pos i).ne']
    exact t.congr (s.score F i x)
  have e : (d.r i).lift (s.restrict i (s.seq x)) = (d.g i a).val := d.lift_seq i tx
  rw [d.lift_charge, e] at le
  refine ((inv_mul_le_iff₀ (s.pos i)).mpr le).trans ?_
  have su v : SupportsExact F.g ((d.grading.G i ∘ F.Q) v) :=
    supportsExact_push (Y := FoldedSqFull.State (d.out i)) (F.supports v) (d.grading.g_push i)
  rw [d.grading.G_indic]
  apply le_sub_iff_add_le.mpr
  exact (sqBid_eq (d.out i) su ((d.out i).tie.adm (sq_good_of_mem _ (d.g i a)))).symm.trans_le
    (sqBid_le (d.out i) hp (fun v => ⟨F.g, su v⟩) (by rw [← e]; exact d.nice_lift i h))

lemma transfer {x a} (tx : Tendsto x atTop (𝓝 a))
    (nice : ∀ n, S.Nice ((x n : FoldedSqFull.states S.toFoldedSqFull).val))
    {A b} (t : Tendsto A atTop (𝓝 b))
    (test : ∀ n, A n ≤ ∑ j, s.second F x n j) :
    b ≤ d.grading.rhs hp F.Q (indic a) - LevelsC.hi F.g * len a := by
  have h : s.Lower (s.seq x) b :=
    ⟨s.inside _, fun n j => (s.t n).nice_gr (nice n) j, A, t, fun n =>
      (test n).trans (Finset.sum_le_sum fun j _ =>
        (s.t n).score_le j _ ((s.inside x).lo n j))⟩
  choose c tc le using fun i => d.local_bound hp F i tx h
  refine (le_of_tendsto_of_tendsto' (t.mono_left ultra_le) (s.combine tc) test).trans ?_
  rw [GradingE.rhs, ← d.grading.len_eq a, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (LevelsC.hi F.g), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (le i) (s.wt_pos i).le
lemma mixed : d.grading.MixedTest hp s.active Q := by
  intro f r
  let a : FoldedSqFull.states S.toFoldedSqFull := cut (sqExactPrice S.toFoldedSqFull hp f.Q) r
  have nice : S.Nice a.val := sq_nice_cut_price_simple S.toFoldedSqFull hp f.simple r
  dsimp only
  rw [← sqBid_cut_price S.toFoldedSqFull hp f.simple]
  apply sub_le_iff_le_add.mp
  apply sub_le_sub_iff_right (LevelsC.hi f.g * len a) |>.mp
  exact d.transfer hp f tendsto_const_nhds (fun _ => nice)
    (((tendsto_const_nhds.add (s.tends_pay _)).sub (s.upper.pair tendsto_const_nhds)).sub
      tendsto_const_nhds) (fun n => (s.t n).second_lower f nice)

lemma jointTest {Q : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull} {s : SpinE S e p Q H} (d : s.Duo M) :
    d.grading.JointTest hp Q := by
  intro f r
  have cp := sq_continuous_price S.toFoldedSqFull hp
  have c : Continuous (fun R => GradingE.joint (S := S) hp R f.Q) := by
    exact cp.comp (continuous_pi fun v => AR.continuous_cadd_comp (continuous_apply v) continuous_const)
  have t := (c.tendsto _).comp s.approx
  obtain ⟨v,tv⟩ := exists_tendsto_cut_E t r
  have simple n w : SimpleE (cadd ((s.t n).Q w) (f.Q w)) :=
    (SimpleOnE.cadd (D := Set.univ) ⟨(s.t n).simple w, fun _ => trivial⟩
      ⟨f.simple w, fun _ => trivial⟩ ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩).simple
  have nice n := sq_nice_cut_price_simple S.toFoldedSqFull hp (simple n) (v n)
  have u := (continuous_ind.tendsto _).comp tv
  apply sub_le_iff_le_add.mp
  exact (sub_le_sub_iff_right _).mp (d.transfer hp f tv nice
    (((t.pair u).sub (s.upper.pair u)).sub ((AR.tendsto_len tv).const_mul _)) (fun n => by
      have h := (s.t n).second_joint f (nice n)
      rw [sqBid_cut_price S.toFoldedSqFull hp (simple n)] at h
      exact h))

end Duo
end SpinE


namespace GradingE

private lemma of_fresh (c : VPlace D.K p → Chamber)
    {motive : (VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) → Prop}
    (hc : IsClosed {x | motive x}) (h : ∀ F : FreshE S e p, motive F.Q) :
    motive (input S e c) := by
  let r (n : ℕ) (v) := LevelsC.round (LevelsC.approx n) (input S e c v)
  have lim : Tendsto r atTop (𝓝 (input S e c)) :=
    tendsto_pi_nhds.mpr fun _ => LevelsC.tendsto_round_approx _
  refine hc.mem_of_tendsto lim (.of_forall fun n => ?_)
  obtain ⟨F,hF⟩ := exists_freshE S e p c (LevelsC.approx n)
  exact (show F.Q = r n from hF) ▸ h F

variable (f : GradingE S e) [PriceTheoryExact] (hp : Unram D.K p)

lemma rhs_top (R : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) :
    f.rhs hp R (ind ⊤) = len (sqExactPrice S.toFoldedSqFull hp R) := by
  change f.rhs hp R (indic ⊤) = _
  unfold rhs
  simp_rw [G_indic, f.top]
  unfold indic
  have ht {X : Type 1} [Flags X] (u : X) : pair u (ind (⊤ : Obj X)) = len u := by
    rw [ind_top_aux, pair_anchor, one_mul]
  rw [← f.len_Y hp R]
  exact Finset.sum_congr rfl fun i _ => congrArg (f.wt i * ·) (ht (f.localY hp R i))

lemma rhs_layered (R : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) :
    LayeredE (f.rhs hp R) :=
  LayeredE.sum fun i _ => ((LayeredE.pair_right _).comp_push (f.g_push i)).const_mul _

lemma rhs_cont {g : (VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) →
    FoldedSqFull.State S.toFoldedSqFull} (hg : Continuous g) :
    Continuous (fun R => f.rhs hp R (g R)) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (AR.continuous_pair_comp
    ((sq_continuous_price (f.out i) hp).comp
      (continuous_pi fun v => (f.continuous_G i).comp (continuous_apply v)))
    ((f.continuous_G i).comp hg))

variable {f} {hp}

lemma MixedTest.lower {hq : Unram D.K q} {Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull}
    (h : f.MixedTest hp hq Q) (c : VPlace D.K p → Chamber) :
    let R := input S e c
    let z := sqExactPrice S.toFoldedSqFull hp R
    size z ^ 2 + sqPay S.toFoldedSqFull Q z ≤
      f.rhs hp R z + pair (sqExactPrice S.toFoldedSqFull hq Q) z := by
  dsimp only
  have cp := sq_continuous_price S.toFoldedSqFull hp
  refine of_fresh (S := S) (e := e) c (isClosed_le
    (((AR.continuous_size.comp cp).pow 2).add
      ((continuous_sqPay S.toFoldedSqFull).comp (continuous_const.prodMk cp)))
    ((f.rhs_cont hp cp).add (AR.continuous_pair_comp continuous_const cp))) (fun F => ?_)
  simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply]
  rw [← pair_self]
  have lp : LayeredE (sqPay S.toFoldedSqFull Q) :=
    LayeredE.sum fun _ _ => (LayeredE.pair_right _).const_mul _
  refine ((LayeredE.pair_right _).add lp).le ((f.rhs_layered hp F.Q).add (LayeredE.pair_right _))
    ?_ (sqExactPrice S.toFoldedSqFull hp F.Q) (h F)
  rw [f.rhs_top]
  simp only [sqPay, ind_top_aux, pair_anchor, one_mul, sq_len_price S.toFoldedSqFull hq]

lemma JointTest.lower {Q : VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull}
    (h : f.JointTest hp Q) (c : VPlace D.K p → Chamber) :
    let R := input S e c
    let z := joint (S := S) hp Q R
    size z ^ 2 ≤ f.rhs hp R z + pair (sqExactPrice S.toFoldedSqFull hp Q) z := by
  dsimp only
  have cj : Continuous (joint (S := S) hp Q) :=
    (sq_continuous_price S.toFoldedSqFull hp).comp
      (continuous_pi fun v => AR.continuous_cadd_comp continuous_const (continuous_apply v))
  refine of_fresh (S := S) (e := e) c (isClosed_le
    ((AR.continuous_size.comp cj).pow 2)
    ((f.rhs_cont hp cj).add (AR.continuous_pair_comp continuous_const cj))) (fun F => ?_)
  simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply]
  rw [← pair_self]
  refine (LayeredE.pair_right _).le ((f.rhs_layered hp F.Q).add (LayeredE.pair_right _))
    ?_ (joint (S := S) hp Q F.Q) (h F)
  rw [f.rhs_top]
  simp only [ind_top_aux, pair_anchor, one_mul, joint, sq_len_price S.toFoldedSqFull hp,
    len_cadd, mul_add, Finset.sum_add_distrib]
  exact add_comm ..

end GradingE

namespace GradingE.Stable
variable [PriceTheoryExact] {M : Menu} {f : GradingE S e}
    {H : FoldedSqFull.states S.toFoldedSqFull} {hp : Unram D.K p}
    {hq : Unram D.K q} {Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull}
    (k : f.Stable M (sqExactPrice S.toFoldedSqFull hq Q) H)

lemma testPair_eq (c : VPlace D.K p → Chamber) (z : FoldedSqFull.State S.toFoldedSqFull) :
    (k.comp hp).testPair c z = f.rhs hp (input S e c) z := by
  unfold Comparison.testPair rhs
  simp_rw [f.atom]
  rfl

lemma mixedTest (h : f.MixedTest hp hq Q) :
    (k.comp hp).mixedTest e (sqPay S.toFoldedSqFull Q) := by
  intro c
  dsimp only
  erw [k.testPair_eq (hp := hp) c]
  exact h.lower c

lemma jointTest {d : VPlace D.K p → Chamber}
    (k : f.Stable M (sqExactPrice S.toFoldedSqFull hp (S.meter.eval ∘ d)) H)
    (h : f.JointTest hp (S.meter.eval ∘ d)) :
    (k.comp hp).jointTest e d := by
  intro c
  dsimp only
  erw [k.testPair_eq (hp := hp) c]
  have v := h.lower c
  dsimp only [joint, Function.comp_apply] at v
  rw [funext fun u => cadd_comm (S.meter.eval (d u)) (input S e c u)] at v
  exact v

lemma auxTest {x : FoldedSqFull.State S.toFoldedSqFull}
    (k : f.Stable M (sqExactPrice S.toFoldedSqFull hq (fun _ => x)) H)
    (h : f.MixedTest hp hq (fun _ => x)) :
    (k.comp hp).mixedTest e (pair x) := by
  have he : sqPay S.toFoldedSqFull (p := q) (fun _ => x) = pair x := by
    funext z
    rw [sqPay, ← Finset.sum_mul, sum_VPlaceWeight, one_mul]
  exact he ▸ k.mixedTest h

end GradingE.Stable
end Comparison

def BlockOpsMainAuxV2FullExact : Prop :=
  [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → [RebuildTheoryFull] →
  ∀ {D : Script} {p : Nat.Primes} (hp : Unram D.K p) {M : Menu} (_hc : Countable M),
    let s := fun w : RequestedFullFixed D M => ModelFullExact.exactSite w.val hp M
    (∀ (m : RequestedFullFixed D M) (e : ℕ ↪ ℕ) (d : VPlace D.K p → Chamber)
      (_hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ),
      let l := (s m).atom d
      ∃ m' : Bool → RequestedFullFixed D M,
        ∃ f : Ops.Comparison (s m) (s ∘ m') l (cut l r),
          (∀ c : VPlace D.K p → Chamber,
            -pair l ((s m).atom (Ops.readdr e c)) ≤
              (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (Ops.readdr e c)))) -
                size ((s m).atom (Ops.readdr e c)) ^ 2) ∧
          (∀ c : VPlace D.K p → Chamber,
            size ((s m).price (fun v =>
              cadd ((s m).meter.eval (Ops.readdr e c v)) ((s m).meter.eval (d v)))) ^ 2 ≤
              (∑ i, f.wt i * size ((s (m' i)).atom c) ^ 2) + size l ^ 2)) ∧
    (∀ (m : RequestedFullFixed D M) (e : ℕ ↪ ℕ) (x : (s m).X)
      (_hx : (s m).Term (Set.range e)ᶜ x) (r : ℝ),
      let l := (s m).aux x
      ∃ m' : Bool → RequestedFullFixed D M,
        ∃ f : Ops.Comparison (s m) (s ∘ m') l (cut l r),
          ∀ c : VPlace D.K p → Chamber,
            pair x ((s m).atom (Ops.readdr e c)) - pair l ((s m).atom (Ops.readdr e c)) ≤
              (∑ i, f.wt i * pair ((s (m' i)).atom c) (f.g i ((s m).atom (Ops.readdr e c)))) -
                size ((s m).atom (Ops.readdr e c)) ^ 2)


open Conjectures.Bsd.ShowCurtain (PlateFullFixed)
open Conjectures.Bsd.ShaV2Ops (ComparisonTests payment payment_nonneg)

section Assembly
variable [TapeTheoryFull] [FlagTheory.{1}] [PriceTheoryExact] [RebuildTheoryFull]
  {D : Script} {e : ℕ ↪ ℕ} {p q : Nat.Primes} {M : Menu}

/-- The clipped probe estimate, specialized to the histories used by the comparison. -/
def TurnProbeBound : Prop :=
  ∀ {E : Script} {S : ModelFull E} {a b : Nat.Primes} {j : ℕ ↪ ℕ}
    (T : TurnE S j a b), (∀ t : S.menu, PlateFullFixed E (S.slot t)) →
    ∀ (t : S.menu) (pr : FeeProbe E), (Fee.mk t.val (some pr)).Valid S.menu →
      (S.shrunk t pr t.val.width).price (S.probe t pr) +
        probeKeepExact pr S.menu t.val * t.val.nu * S.tape.deg T.hist ⊤ ≤
        (clippedFull S.toFoldedSqFull T.hist t pr t.val.width).price (S.probe t pr)

lemma turnProbeBound_of_bite
    (h : ∀ {E : Script} (S : FoldedSqFull E), (∀ t : S.menu, PlateFullFixed E (S.slot t)) →
      ∀ (t : S.menu) (pr : FeeProbe E), (Fee.mk t.val (some pr)).Valid S.menu →
        ProbeBiteBound S t pr) : TurnProbeBound := by
  intro E S a b j T hf t pr hv
  have hs := T.hist_silent _ (fun _ h => h.nice.inv)
  have h₁ := feeLoss_price S.toFoldedSqFull T.valid t pr t.val.width
  have h₂ := feeLoss_bound S.toFoldedSqFull T.valid hs t pr (h _ hf t pr hv)
  linarith only [h₁, h₂]

lemma TurnE.fee_top_of_probe (hb : TurnProbeBound) {S : ModelFull D}
    (T : TurnE S e p q) (hfull : ∀ t : S.menu, PlateFullFixed D (S.slot t)) (f : Fee D) :
    phiFull S.toFoldedSqFull T.hist f ⊤ ≤ S.fee f := by
  rcases f with ⟨t, _ | pr⟩
  · exact (phiFixed_top_ordinary _ _ T.valid t).le
  · unfold phiFull CabinetFull.fee
    split
    · rename_i h
      exact (potFixed_top_probe_iff _ _ T.valid ⟨t, h.mem⟩ pr).mpr
        (hb T hfull ⟨t, h.mem⟩ pr h)
    · exact le_rfl

lemma SpinE.full_pair (hb : TurnProbeBound) {S : ModelFull D}
    {Q : VPlace D.K q → FoldedSqFull.State S.toFoldedSqFull}
    {H : FoldedSqFull.states S.toFoldedSqFull} (s : SpinE S e p Q H)
    (hc : Countable M) (hm : M ≤ S.menu) (hfull : ∀ t : S.menu, PlateFullFixed D (S.slot t)) :
    ∃ d : s.Duo M, (∀ i (t : (d.out i).menu), PlateFullFixed D ((d.out i).slot t)) ∧
      d.grading.Stable M (sqExactPrice S.toFoldedSqFull s.active Q) H := by
  obtain ⟨d⟩ := s.duo hm hfull
  have full (i : Bool) (t : (d.out i).menu) : PlateFullFixed D ((d.out i).slot t) :=
    (d.out i).full t
  exact ⟨d, full, d.stable fun f h => d.fees_of_top f h
    (fun n => (s.t n).fee_top_of_probe hb hfull f)⟩

lemma comparisonTests_of_probe (hb : TurnProbeBound)
    (hp : Unram D.K p) (hc : Countable M) :
    ComparisonTests (fun w : RequestedFullFixed D M => ModelFullExact.exactSite w.val hp M) where
  main m j d hd r := by
    obtain ⟨s⟩ := spinE_main m.val j p hp d hd r
    obtain ⟨v, full, k⟩ := s.full_pair hb hc m.property.1 m.property.2
    let t : Bool → RequestedFullFixed D M := fun i =>
      ⟨v.grading.model i, (v.menu i).ge, full i⟩
    exact ⟨t, k.comp hp, k.mixedTest (v.mixed hp), k.jointTest (v.jointTest hp)⟩
  auxiliary m j x hx r := by
    obtain ⟨s⟩ := spinE_auxiliary m.val j p hp (M := M) hx r
    obtain ⟨v, full, k⟩ := s.full_pair hb hc m.property.1 m.property.2
    let t : Bool → RequestedFullFixed D M := fun i =>
      ⟨v.grading.model i, (v.menu i).ge, full i⟩
    exact ⟨t, k.comp hp, k.auxTest (v.mixed hp)⟩
end Assembly

theorem blockOpsMainAuxV2FullExact_of_probe
    (hb : [TapeTheoryFull] → [FlagTheory.{1}] → [PriceTheoryExact] → [RebuildTheoryFull] →
      TurnProbeBound) : BlockOpsMainAuxV2FullExact := by
  intro hTape hFlag hPrice hReb D p hp M hc
  let s := fun w : RequestedFullFixed D M => ModelFullExact.exactSite w.val hp M
  have ht := comparisonTests_of_probe hb hp hc
  constructor
  · intro m e d hd r
    obtain ⟨t, f, mixed, joint⟩ := ht.main m e d hd r
    have result := f.main_of_tests mixed (payment_nonneg (s m) e d hd) joint
    exact ⟨t, f, result.lower, result.energy⟩
  · intro m e x hx r
    obtain ⟨t, f, mixed⟩ := ht.auxiliary m e x hx r
    exact ⟨t, f, (f.auxiliary_of_test mixed).lower⟩

section
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (hf : ∀ t : S.menu, PlateFullFixed D (S.slot t))

include hf

theorem feeProbeBite (s : S.menu) (p : FeeProbe D) : ProbeBiteBound S s p :=
  FeeCal.bite_of_geometry S hf s p (feeProbeSplit S s p)
    (FeeCal.cal_probe S hf s p)
    (fun hx k => feeProbeGap S s p hx k)

theorem phiFixed_top {B : S.tape.Hist} (h : FoldedValidFull S B) (k : B.On S.tape.Sp)
    (f : Fee D) : phiFull S B f ⊤ ≤ S.fee f :=
  phiFixed_top_of_bite S h k f (fun s p _ _ => feeProbeBite S hf s p)

end

/-- The model supplies every branch certificate required by the probe estimate. -/
theorem feeProbeBiteFull {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    (s : S.menu) (p : FeeProbe D) : ProbeBiteBound S s p :=
  feeProbeBite S (fun t => S.full t) s p

theorem blockOpsMainAuxV2FullExact : BlockOpsMainAuxV2FullExact := by
  apply blockOpsMainAuxV2FullExact_of_probe
  intro hT hF hP hR
  exact turnProbeBound_of_bite (fun S _ s p _ => feeProbeBiteFull S s p)

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsRechargeAndMain -/
