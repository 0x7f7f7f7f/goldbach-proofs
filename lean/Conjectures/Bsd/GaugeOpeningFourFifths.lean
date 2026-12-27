import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Opening
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC03CabinetLemmas


/- SPDX-License-Identifier: Apache-2.0
   Port of openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, ShaFiniteness/
   Send, Res and Fee/Suffix. The first bound keeps the full width difference. -/

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaOpsAccessProof

namespace Sprint1227.Gauge

variable {D : Script}

theorem ev_width_surjective (S : SquareFull D) (s : S.menu) :
    Function.Surjective (S.ev s s.val.width) := by
  apply Obj.Hom.range_eq_top.mp
  apply eq_of_len_eq le_top
  have h := Obj.Hom.len_map_of_injective (S.inj s (w := s.val.width) le_rfl) ⊤
  rw [Obj.Hom.map_top, Obj.len_top, S.V_vol, max_eq_left (stamp_width_pos s.val).le] at h
  exact h.trans (S.slot_vol s).symm

theorem cabinet_suffix_lb (C : CabinetFull D) {s t : C.menu} (h : t.val.Thin s.val)
    (w : ℝ) (hw : Function.Surjective (C.ev s w)) :
    -((C.slot t).can w).mass ≤ ((C.slot s).can w).price (C.suffix s (some t.val)) := by
  have hr : Function.Surjective (C.res s t) := by
    obtain ⟨v, hv⟩ := C.surj t
    rw [← C.res_ev h] at hv
    exact Function.Surjective.of_comp hv
  have hg := (plate_good_can (C.slot s) w).mpr (cabinet_good_suffix C s (some t.val))
  have b := (cabinet_res_fee C h w hw).map ⊤
  erw [top_inf_eq, Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr hr,
    WC.Bundle.deg_top, WC.Bundle.deg_top, ← cabinet_suffix_some C s h, hg.price] at b
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at b
  linarith

theorem price_suffix_sharp (S : SquareFull D) {s t : S.menu} (h : t.val.Thin s.val) :
    -(S.ordinary t + (s.val.width - t.val.width) * t.val.nu) ≤
      ((S.slot s).can s.val.width).price (S.suffix s (some t.val)) := by
  have b := cabinet_suffix_lb S.toCabinetFull h s.val.width (ev_width_surjective S s)
  rw [plate_mass_width (S.slot t) t.val.width s.val.width, plate_capacity_eq,
    S.slot_vol, stamp_rate_mul] at b
  exact b

theorem price_suffix (S : SquareFull D) {s t : S.menu} (h : t.val.Thin s.val) :
    -(S.ordinary t + s.val.width * t.val.nu) ≤
      ((S.slot s).can s.val.width).price (S.suffix s (some t.val)) := by
  refine le_trans (neg_le_neg ?_) (price_suffix_sharp S h)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_self _ (stamp_width_pos t.val).le) (stamp_nu_pos t.val).le)

end Sprint1227.Gauge


/- SPDX-License-Identifier: Apache-2.0
   Strengthened constants for the fixed ShaWearFixed comparison, not a proof of BSD.
   Adapted from Goldbach ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed:
   Ramp (223-260) and Opening (87-198), based on openai/math at
   25d68c071b4859f800ddbe07a3d51f37830104d2, ShaFiniteness/Gauge/Widen.
   The slot, core and price estimates below track the discarded factors. -/

noncomputable section

open Conjectures.Bsd
open Conjectures.Bsd.ShaWearFixed
open Conjectures.Bsd.ShaWearFixed.SquareFixed
open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed (scriptRdLogFixed)

namespace Sprint1227.OpeningBound

variable {D : Script} {S : SquareFull D}

theorem price_strict {s t : S.menu} (h : t.val.Thin s.val) :
    -(S.ordinary t + s.val.width * t.val.nu) <
      ((S.slot s).can s.val.width).price (S.suffix s (some t.val)) := by
  refine lt_of_lt_of_le ?_ (Sprint1227.Gauge.price_suffix_sharp S h)
  linarith only [mul_pos (StampFacts.width_pos t.val) (StampFacts.nu_pos t.val)]

theorem std_double_le_of_padding {D : Script} {g : ShaAvArenaV2.Gauge D} (r : GaugeRamp D g)
    (h : 2 * Ramp.order r ≤ g.J) :
    std (2 * r.slot.t) * hnatToReal D.n ≤ hnatToReal g.J := by
  obtain ⟨j, x, y, hx, hy⟩ := hy_pair_germ D.n g.J
  have h' : hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) (std (2 : ℕ))
      (hyMap (fun n : ℕ => r.slot.m n) D.n)) g.J := h
  rw [← hx, ← hy, ← germ_const j (2 : ℕ), hyMap_germ, hyMap₂_germ] at h'
  have h'' := (hyPred₂_iff (· ≤ ·)).mp h'
  rw [← hx, ← hy]
  change hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) (std (2 * r.slot.t))
      (hyMap (fun k : ℕ => (k : ℝ)) (germ j x))) (hyMap (fun k : ℕ => (k : ℝ)) (germ j y))
  rw [← germ_const j (2 * r.slot.t), hyMap_germ, hyMap_germ, hyMap₂_germ]
  refine (hyPred₂_iff (· ≤ ·)).mpr (h''.mono fun i hi => ?_)
  have h1 : ((x i : ℕ) : ℝ) * r.slot.t ≤ (r.slot.m (x i) : ℝ) := Nat.le_ceil _
  have h3 : 2 * (r.slot.m (x i) : ℝ) ≤ (y i : ℝ) := by exact_mod_cast hi
  linarith only [h1, h3]

/-- Keep the factor two in the padding hypothesis through the standard part. -/
theorem twice_fits_slot {D : Script} {g : ShaAvArenaV2.Gauge D} (r : GaugeRamp D g)
    (h : Ramp.Eligible r) : 2 * r.slot.t ≤ sts (hnatToReal g.J / hnatToReal D.n) := by
  have hn : (0 : Hy ℝ) < hnatToReal D.n := lt_trans zero_lt_one (one_lt_n D)
  have hl : std (2 * r.slot.t) ≤ hnatToReal g.J / hnatToReal D.n := by
    rw [le_div_iff₀ hn]
    exact std_double_le_of_padding r h.padding
  obtain ⟨k, hk⟩ := g.fits
  have e1 : max 2 |(2 : Hy ℝ)| = 2 := by
    rw [abs_of_pos two_pos, max_self]
  rw [e1, abs_of_nonneg (hnatToReal_nonneg _), abs_of_nonneg (hnatToReal_nonneg _)] at hk
  have hJ : hnatToReal g.J / hnatToReal D.n ≤ std ((2 : ℝ) ^ k) := by
    rw [div_le_iff₀ hn, std_two_pow]
    exact hk
  have hbdd : BddAbove {a : ℝ | EmbedStd.up a ≤ hnatToReal g.J / hnatToReal D.n} := by
    refine ⟨(2 : ℝ) ^ k, fun a ha => ?_⟩
    have ha' : std a ≤ std ((2 : ℝ) ^ k) := le_trans ha hJ
    exact std_strictMono.le_iff_le.mp ha'
  unfold sts
  exact le_csSup hbdd hl

/-- The core aspect ratio fixes the capacity, and two tangent bounds suffice. -/
theorem core_nu_bound {s : Stamp} (h : CoreStamp s) : s.nu ≤ 39 / 400 := by
  have hlog : Real.log (s.b / s.a) = 1 / 10 := h.2
  have hr : Real.exp (-(1 / 10)) = s.a / s.b := by
    rw [← hlog, Real.exp_neg, Real.exp_log (div_pos s.toBand.pos' s.toBand.pos), inv_div]
  have he : s.nu = 1 - s.a / s.b := by
    unfold Stamp.nu
    rw [← h.1, mul_sub, mul_inv_cancel₀ s.toBand.pos.ne', div_eq_mul_inv]
  have ht : 19 / 20 ≤ Real.exp (-(1 / 20)) := by
    linarith only [Real.add_one_le_exp (-(1 / 20))]
  have hsq : (19 / 20 : ℝ) ^ 2 ≤ Real.exp (-(1 / 10)) := by
    rw [show -(1 / 10 : ℝ) = -(1 / 20) + -(1 / 20) by norm_num, Real.exp_add, pow_two]
    exact mul_self_le_mul_self (by norm_num) ht
  rw [he, ← hr]
  linarith only [hsq]

/-- Completing the square in the two widths saves a factor of four. -/
theorem width_loss {s t : Stamp} (hs : CoreStamp s) (h : t.Thin s) :
    (s.width - t.width) * t.nu ≤ s.t / 400 := by
  have hq : 4 * ((s.width - t.width) * t.nu) ≤ s.width * s.nu := by
    rw [← StampFacts.rate_mul t, StampFacts.thin_rate h, ← StampFacts.rate_mul s]
    linarith only [mul_nonneg (StampFacts.rate_pos s).le (sq_nonneg (s.width - 2 * t.width))]
  have hw : s.width = s.t * (1 / 10) := by
    unfold Stamp.width
    rw [show s.toBand.ell = 1 / 10 from hs.2]
  have hn : s.nu ≤ 1 / 10 := by linarith only [core_nu_bound hs]
  linarith only [hq, hw, mul_le_mul_of_nonneg_left hn (StampFacts.width_pos s).le]

/-- Upgrade the old entry loss from one slot unit to 1/400. -/
theorem tight_entry (F : GaugeOpeningFacts S) (hm : S.menu = ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hb : ThinBound S C) {g : ShaAvArenaV2.Gauge D} (r : GaugeRamp D g) (hr : Ramp.Eligible r)
    (hs : r.slot ∈ S.menu) :
    -((C + 1 / 400) * r.slot.t) ≤
      ((S.slot ⟨_, hs⟩).can r.slot.width).price (S.web ⟨_, hs⟩ (Ramp.bands r) r.thinner) := by
  apply F.price_web_lb ⟨_, hs⟩ r hr
  intro i
  cases he : r.thinner i with
  | none =>
    exact le_trans (neg_nonpos.mpr (mul_nonneg (by linarith) r.slot.t_pos.le))
      (PriceFixed.ordinary_nonneg S ⟨_, hs⟩)
  | some v =>
    let t : S.menu := ⟨v, hm.symm ▸ Ramp.mem_top v⟩
    have h : t.val.Thin r.slot := r.thin i v he
    refine le_trans ?_ (Sprint1227.Gauge.price_suffix_sharp S (s := ⟨_, hs⟩) (t := t) h)
    have ho : S.ordinary t ≤ C * r.slot.t := hb hr.core t h
    change -((C + 1 / 400) * r.slot.t) ≤
      -(S.ordinary t + (r.slot.width - t.val.width) * t.val.nu)
    linarith only [ho, width_loss hr.core h]

/-- Keep the exact core log-width 1/10 in the drift calculation. -/
theorem tight_drift (F : GaugeOpeningFacts S) (hm : S.menu = ⊤) {g : ShaAvArenaV2.Gauge D}
    (r : GaugeRamp D g) (hr : Ramp.Eligible r) (hs : r.slot ∈ S.menu) :
    PlateFacts.gain (S.slot ⟨_, hs⟩) (S.slot ⟨_, hs⟩).base
        (S.web ⟨_, hs⟩ (Ramp.bands r) (Ramp.wider r)) -
      PlateFacts.gain (S.slot ⟨_, hs⟩) (S.slot ⟨_, hs⟩).base
        (S.web ⟨_, hs⟩ (Ramp.bands r) r.thinner) ≤ (6 / 5) * r.slot.t := by
  obtain ⟨hle, d⟩ := F.web_shorten hm ⟨_, hs⟩ (Ramp.bands r) (Ramp.delta_pos r).le r.thin
  refine (F.gain_sub_le ⟨_, hs⟩ hle).trans ?_
  have hz := rdLogFixed_nonneg D.K
  have b : 6 * r.slot.t * scriptRdLogFixed D.K / r.slot.a = 6 * scriptRdLogFixed D.K := by
    rw [hr.core.1, div_eq_iff r.slot.t_pos.ne']
    ring
  change _ * (6 * r.slot.t * scriptRdLogFixed D.K / r.slot.a) ≤ (6 / 5) * r.slot.t
  rw [b]
  have hq1 : scriptRdLogFixed D.K * slack D ≤ 1 := by
    unfold slack
    rw [← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  have d' : _ ≤ Ramp.delta r * r.slot.toBand.ell := d
  have e1 : Ramp.delta r * r.slot.toBand.ell = 2 * slack D * r.slot.t * (1 / 10) := by
    rw [show r.slot.toBand.ell = 1 / 10 from hr.core.2]
    rfl
  rw [e1] at d'
  have ht := r.slot.t_pos
  have key := mul_le_mul_of_nonneg_left hq1 ht.le
  have hd6 := mul_le_mul_of_nonneg_right d' (show 0 ≤ 6 * scriptRdLogFixed D.K by positivity)
  linarith only [hd6, key]

/-- Same comparison hypotheses as SquareFixed.opening, with a smaller fee bound. -/
theorem opening_improved (F : GaugeOpeningFacts S) (hm : S.menu = ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hb : ThinBound S C)
    (hf : ∀ (g : ShaAvArenaV2.Gauge D) {B : D.Bop} (h : ShaInitialV2.W5.GaugeExt.OK g B)
      (r : GaugeRamp D g) (hs : r.slot ∈ S.menu), Ramp.Eligible r → Forward S r h hs) :
    GaugeOpening (C + 4 / 5) D S.fee := by
  have ok (s : Stamp) : s ∈ S.menu := hm.symm ▸ Ramp.mem_top s
  constructor
  · intro t ht
    exact (CabinetFactsFull.fee_ordinary S.toCabinetFull ⟨t, ok t⟩).le.trans
      ((hb ht ⟨t, ok t⟩ (StampFacts.thin_refl t)).trans
        (mul_le_mul_of_nonneg_right (by linarith) t.t_pos.le))
  intro g B h r hr
  have hv : (Ramp.fee r h).Valid S.menu := hm.symm ▸ Ramp.valid_top r h
  have hfe : S.fee (Ramp.fee r h) = S.extra ⟨r.slot, ok r.slot⟩ (Ramp.probe r h) :=
    CabinetFactsFull.fee_extra S.toCabinetFull (s := ⟨r.slot, ok r.slot⟩) (p := Ramp.probe r h) hv
  rw [hfe, CabinetFull.extra]
  have hj : 2 * r.slot.t ≤ sts (hnatToReal g.J / hnatToReal D.n) := twice_fits_slot r hr
  have hz : 0 ≤ 2 * sts (hnatToReal g.J / hnatToReal D.n) := by linarith [r.slot.t_pos]
  have low := F.probe_sep_lb ⟨r.slot, ok r.slot⟩ (Ramp.probe r h) r.slot.width hz h.cost
  rw [cabinet_price_gain S.toCabinetFull ⟨r.slot, ok r.slot⟩ (Ramp.probe r h)
      (F.good_probe ⟨r.slot, ok r.slot⟩ (Ramp.probe r h)) r.slot.width,
    PlateFacts.price_gain_can _ (F.good_web ⟨r.slot, ok r.slot⟩ (Ramp.probe r h).block
      (Ramp.probe r h).thinner) r.slot.width] at low
  have hcap : PlateFacts.capacity (S.slot ⟨r.slot, ok r.slot⟩) = r.slot.nu := by
    unfold PlateFacts.capacity
    rw [S.slot_vol]
    exact StampFacts.rate_mul r.slot
  rw [hcap] at low
  have bound : 2 * sts (hnatToReal g.J / hnatToReal D.n) * r.slot.nu ≤
      (39 / 200) * sts (hnatToReal g.J / hnatToReal D.n) := by
    linarith only [mul_le_mul_of_nonneg_left (core_nu_bound hr.core) hz]
  have e := tight_entry F hm hC hb r hr (ok r.slot)
  have d := tight_drift F hm r hr (ok r.slot)
  have fw : PlateFacts.gain (S.slot ⟨r.slot, ok r.slot⟩)
      (S.shrink ⟨r.slot, ok r.slot⟩ (Ramp.probe r h)) (S.probe ⟨r.slot, ok r.slot⟩ (Ramp.probe r h)) ≤
      PlateFacts.gain (S.slot ⟨r.slot, ok r.slot⟩) (S.slot ⟨r.slot, ok r.slot⟩).base
        (S.web ⟨r.slot, ok r.slot⟩ (Ramp.bands r) (Ramp.wider r)) := hf g h r (ok r.slot) hr
  have o : S.ordinary ⟨r.slot, ok r.slot⟩ ≤ C * r.slot.t :=
    hb hr.core ⟨r.slot, ok r.slot⟩ (StampFacts.thin_refl r.slot)
  have low' : ((S.slot ⟨r.slot, ok r.slot⟩).can r.slot.width).price
        (S.web ⟨r.slot, ok r.slot⟩ (Ramp.bands r) r.thinner) +
      PlateFacts.gain (S.slot ⟨r.slot, ok r.slot⟩) (S.slot ⟨r.slot, ok r.slot⟩).base
        (S.web ⟨r.slot, ok r.slot⟩ (Ramp.bands r) r.thinner) ≤
      (S.shrunk ⟨r.slot, ok r.slot⟩ (Ramp.probe r h) r.slot.width).price
          (S.probe ⟨r.slot, ok r.slot⟩ (Ramp.probe r h)) +
        PlateFacts.gain (S.slot ⟨r.slot, ok r.slot⟩) (S.shrink ⟨r.slot, ok r.slot⟩ (Ramp.probe r h))
          (S.probe ⟨r.slot, ok r.slot⟩ (Ramp.probe r h)) +
        2 * sts (hnatToReal g.J / hnatToReal D.n) * r.slot.nu := low
  have hCj := mul_le_mul_of_nonneg_left hj hC
  change S.ordinary ⟨r.slot, ok r.slot⟩ -
      (S.shrunk ⟨r.slot, ok r.slot⟩ (Ramp.probe r h) r.slot.width).price
        (S.probe ⟨r.slot, ok r.slot⟩ (Ramp.probe r h)) ≤
      (C + 4 / 5) * sts (hnatToReal g.J / hnatToReal D.n)
  linarith only [low', bound, e, d, fw, o, hj, hz, hCj]

theorem coefficient_lt {C : ℝ} (hC : 0 ≤ C) : C + 4 / 5 < 2 * C + 32 := by
  linarith

end Sprint1227.OpeningBound


theorem Conjectures.Bsd.GaugeOpeningFourFifths :
(by
  exact ∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script}
    (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D),
    Conjectures.Bsd.ShaWearFixed.SquareFixed.GaugeOpeningFacts S →
    S.menu = ⊤ → ∀ C : ℝ, 0 ≤ C →
    Conjectures.Bsd.ShaWearFixed.SquareFixed.ThinBound S C →
    (∀ (g : Conjectures.Bsd.ShaAvArenaV2.Gauge D) {B : D.Bop}
      (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B)
      (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hs : r.slot ∈ S.menu),
      Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r →
      Conjectures.Bsd.ShaWearFixed.SquareFixed.Forward S r h hs) →
    Conjectures.Bsd.ShaWearFixed.GaugeOpening (C + 4 / 5) D S.fee) := by
  intro D S F hm C hC hb hf
  exact Sprint1227.OpeningBound.opening_improved F hm hC hb hf
