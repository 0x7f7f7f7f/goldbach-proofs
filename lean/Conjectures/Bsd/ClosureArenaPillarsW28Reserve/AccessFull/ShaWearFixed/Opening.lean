import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Gain
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF01PushHelpers
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.CabinetFull

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Ported for Goldbach-Proofs by BSD-upstreamport.
Source: openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
  `OAI/NumberTheory/ShaFiniteness/Gauge/Widen.lean` (`ThinBound`, `Forward`, `entry`,
  `drift`, `opening`), `Fee/{Good,WebPrice,Suffix}.lean`, `Gauge/{Short,Gain}.lean`.

# Opening comparison over faithful gauge ramps

`GaugeOpeningFacts S` collects the upstream square lemmas whose ports need the full
upstream plate machinery (`good_web`, `good_probe`, `probe_sep_lb`, `price_web_lb` with
`even_bands`, `price_suffix`, `web_shorten`, `gain_sub_le`).  Every field is the statement
of an upstream theorem about the given square, specialised to the faithful objects of
`ShaWearFixed.Ramp`/`ShaWearFixed.Gain`; no field quantifies over free data, and in
particular `fits_slot` is no longer a field (it is proved in `ShaWearFixed.Ramp`).

`opening` is the verbatim upstream `SquareFull.opening` proof: it yields the faithful
`GaugeOpening (2*C + 32) D S.fee` from the facts, `ThinBound`, and `Forward`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaWearFixed

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed (scriptRdLogFixed)

namespace SquareFixed

variable {D : Script} (S : SquareFull D)

/-- Verbatim `SquareFull.ThinBound`: uniform ordinary bounds including all thinner orders. -/
def ThinBound (C : ℝ) : Prop :=
  ∀ {s : Stamp}, CoreStamp s → ∀ t : S.menu, t.val.Thin s → S.ordinary t ≤ C * s.t

/-- Verbatim `SquareFull.Forward`. -/
def Forward {g : ShaAvArenaV2.Gauge D} (r : GaugeRamp D g) {B : D.Bop}
    (h : ShaInitialV2.W5.GaugeExt.OK g B) (hs : r.slot ∈ S.menu) : Prop :=
  PlateFacts.gain (S.slot ⟨_, hs⟩) (S.shrink ⟨_, hs⟩ (Ramp.probe r h))
      (S.probe ⟨_, hs⟩ (Ramp.probe r h)) ≤
    PlateFacts.gain (S.slot ⟨_, hs⟩) (S.slot ⟨_, hs⟩).base
      (S.web ⟨_, hs⟩ (Ramp.bands r) (Ramp.wider r))

/-- Residual upstream square lemmas (each field is an upstream theorem statement). -/
structure GaugeOpeningFacts : Prop where
  /-- Upstream `CabinetFull.good_web` (`Fee/WebPrice.lean`). -/
  good_web (s : S.menu) {N : ℕ} (b : Arr D.S (HFin (std N))) (t : Fin N → Option Stamp) :
    PlateFacts.Good (S.slot s) (S.web s b t)
  /-- Upstream `CabinetFull.good_probe` (`Fee/Good.lean`). -/
  good_probe (s : S.menu) (p : FeeProbe D) : PlateFacts.Good (S.slot s) (S.probe s p)
  /-- Upstream `CabinetFull.probe_sep_lb` (`Fee/Good.lean`). -/
  probe_sep_lb (s : S.menu) (p : FeeProbe D) (w : ℝ) {x : ℝ} (hx : 0 ≤ x)
    (h : ShaInitialV2.W5.ScriptExt.Bop.Costs p.A x) :
    ((S.slot s).sep w).price (S.web s p.block p.thinner) ≤
      ((S.slot s).sep w).price (S.probe s p) + x * PlateFacts.capacity (S.slot s)
  /-- Upstream `CabinetFull.price_web_lb` applied with `Ramp.even_bands` (`Fee/WebPrice.lean`). -/
  price_web_lb (s : S.menu) {g : ShaAvArenaV2.Gauge D} (r : GaugeRamp D g)
    (hr : Ramp.Eligible r) (w : ℝ) {x : ℝ}
    (hx : ∀ i, x ≤ ((S.slot s).can w).price (S.suffix s (r.thinner i))) :
    x ≤ ((S.slot s).can w).price (S.web s (Ramp.bands r) r.thinner)
  /-- Upstream `SquareFull.price_suffix` (`Fee/Suffix.lean`). -/
  price_suffix {s t : S.menu} (h : t.val.Thin s.val) :
    -(S.ordinary t + s.val.width * t.val.nu) ≤
      ((S.slot s).can s.val.width).price (S.suffix s (some t.val))
  /-- Upstream `SquareFull.web_shorten` (`Gauge/Short.lean`). -/
  web_shorten (hm : S.menu = ⊤) (s : S.menu) {N : ℕ} (b : Arr D.S (HFin (std N))) {δ : ℝ}
    (hd : 0 ≤ δ) {t : Fin N → Option Stamp} (h : ∀ i v, t i = some v → v.Thin s.val) :
    S.web s b t ≤ S.web s b (shorten δ ∘ t) ∧
      len (S.web s b (shorten δ ∘ t)) - len (S.web s b t) ≤ δ * s.val.toBand.ell
  /-- Upstream `Plate.gain_sub_le` (`Gauge/Gain.lean`). -/
  gain_sub_le (s : S.menu) {X Y : (S.slot s).obj.Cut} (h : X ≤ Y) :
    PlateFacts.gain (S.slot s) (S.slot s).base Y - PlateFacts.gain (S.slot s) (S.slot s).base X ≤
      (len Y - len X) * (6 * s.val.t * scriptRdLogFixed D.K / s.val.a)

variable {S}

/-- Verbatim `SquareFull.entry`. -/
theorem entry (F : GaugeOpeningFacts S) (hm : S.menu = ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hb : ThinBound S C) {g : ShaAvArenaV2.Gauge D} (r : GaugeRamp D g) (hr : Ramp.Eligible r)
    (hs : r.slot ∈ S.menu) :
    -((C + 1) * r.slot.t) ≤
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
    refine le_trans ?_ (F.price_suffix (s := ⟨_, hs⟩) (t := t) h)
    have nu : t.val.nu ≤ 1 := by
      rw [← StampFacts.rate_mul t.val, StampFacts.thin_rate h]
      exact (mul_le_mul_of_nonneg_left (StampFacts.thin_width_le h)
        (StampFacts.rate_pos _).le).trans
        ((StampFacts.rate_mul r.slot).le.trans (StampFacts.core_nu hr.core))
    have hw : r.slot.width * t.val.nu ≤ 1 * r.slot.t :=
      (mul_comm _ _).le.trans (mul_le_mul nu (StampFacts.core_width hr.core)
        (StampFacts.width_pos _).le zero_le_one)
    have ho : S.ordinary t ≤ C * r.slot.t := hb hr.core t h
    change -((C + 1) * r.slot.t) ≤ -(S.ordinary t + r.slot.width * t.val.nu)
    linarith

/-- Verbatim `SquareFull.drift`. -/
theorem drift (F : GaugeOpeningFacts S) (hm : S.menu = ⊤) {g : ShaAvArenaV2.Gauge D}
    (r : GaugeRamp D g) (hr : Ramp.Eligible r) (hs : r.slot ∈ S.menu) :
    PlateFacts.gain (S.slot ⟨_, hs⟩) (S.slot ⟨_, hs⟩).base
        (S.web ⟨_, hs⟩ (Ramp.bands r) (Ramp.wider r)) -
      PlateFacts.gain (S.slot ⟨_, hs⟩) (S.slot ⟨_, hs⟩).base
        (S.web ⟨_, hs⟩ (Ramp.bands r) r.thinner) ≤ 12 * r.slot.t := by
  obtain ⟨hle, d⟩ := F.web_shorten hm ⟨_, hs⟩ (Ramp.bands r) (Ramp.delta_pos r).le r.thin
  refine (F.gain_sub_le ⟨_, hs⟩ hle).trans ?_
  have hz := rdLogFixed_nonneg D.K
  have b : 6 * r.slot.t * scriptRdLogFixed D.K / r.slot.a = 6 * scriptRdLogFixed D.K := by
    rw [hr.core.1, div_eq_iff r.slot.t_pos.ne']
    ring
  change _ * (6 * r.slot.t * scriptRdLogFixed D.K / r.slot.a) ≤ 12 * r.slot.t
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
  have hsl := slack_pos D
  have key := mul_le_mul_of_nonneg_left hq1 ht.le
  have hd6 := mul_le_mul_of_nonneg_right d' (show 0 ≤ 6 * scriptRdLogFixed D.K by positivity)
  nlinarith [hd6, key, ht, hsl, hz]

/-- Verbatim `SquareFull.opening`. -/
theorem opening (F : GaugeOpeningFacts S) (hm : S.menu = ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hb : ThinBound S C)
    (hf : ∀ (g : ShaAvArenaV2.Gauge D) {B : D.Bop} (h : ShaInitialV2.W5.GaugeExt.OK g B)
      (r : GaugeRamp D g) (hs : r.slot ∈ S.menu), Ramp.Eligible r → Forward S r h hs) :
    GaugeOpening (2 * C + 32) D S.fee := by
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
  have hj : r.slot.t ≤ sts (hnatToReal g.J / hnatToReal D.n) := Ramp.fits_slot r hr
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
      2 * sts (hnatToReal g.J / hnatToReal D.n) :=
    mul_le_of_le_one_right hz (StampFacts.core_nu hr.core)
  have e := entry F hm hC hb r hr (ok r.slot)
  have d := drift F hm r hr (ok r.slot)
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
      (2 * C + 32) * sts (hnatToReal g.J / hnatToReal D.n)
  linarith only [low', bound, e, d, fw, o, hj, hz, hCj]

end SquareFixed

end Conjectures.Bsd.ShaWearFixed
