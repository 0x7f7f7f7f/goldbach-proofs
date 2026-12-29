import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts

theorem Conjectures.Bsd.ShaAvArenaPriceRampFeeStsAssembly : (∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (hm : S.menu = ⊤) {C : ℝ} (hC : 0 ≤ C) (hb : Conjectures.Bsd.ShaWearFixed.SquareFixed.ThinBound S C) {g : Conjectures.Bsd.ShaAvArenaV2.Gauge D} {B : D.Bop} (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B) (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hr : Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r) (hs : r.slot ∈ S.menu) (hprice : ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).can r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) ≤ (S.shrunk ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r))), S.fee (Conjectures.Bsd.ShaWearFixed.Ramp.fee r h) ≤ (2 * C + 15) * Conjectures.Bsd.ShaAvArenaV2.NSA.sts (Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal g.J / Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal D.n)) := by
  intro D S hm C hC hb g B h r hr hs hprice
  have F := Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S
  have he := Conjectures.Bsd.ShaWearFixed.SquareFixed.entry F hm hC hb r hr hs
  have hd := Conjectures.Bsd.ShaWearFixed.SquareFixed.drift F hm r hr hs
  have hj := Conjectures.Bsd.ShaWearFixed.Ramp.fits_slot r hr
  have hz := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_trans r.slot.t_pos.le hj)
  have hp2 := F.probe_sep_lb ⟨r.slot, hs⟩
    (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width hz h.cost
  have hcap : Conjectures.Bsd.ShaWearFixed.PlateFacts.capacity
      (S.slot ⟨r.slot, hs⟩) = r.slot.nu := by
    unfold Conjectures.Bsd.ShaWearFixed.PlateFacts.capacity
    rw [S.slot_vol]
    exact Conjectures.Bsd.ShaWearFixed.StampFacts.rate_mul r.slot
  rw [hcap] at hp2
  have hblock : (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h).block =
      Conjectures.Bsd.ShaWearFixed.Ramp.bands r := rfl
  have hthin : (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h).thinner =
      r.thinner := rfl
  rw [hblock, hthin] at hp2
  have hbound := mul_le_of_le_one_right hz
    (Conjectures.Bsd.ShaWearFixed.StampFacts.core_nu hr.core)
  have hg := Conjectures.Bsd.ShaWearFixed.PlateFacts.price_gain_can
    (S.slot ⟨r.slot, hs⟩) (F.good_web ⟨r.slot, hs⟩
      (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner) r.slot.width
  have hw := Conjectures.Bsd.ShaWearFixed.PlateFacts.price_gain_can
    (S.slot ⟨r.slot, hs⟩) (F.good_web ⟨r.slot, hs⟩
      (Conjectures.Bsd.ShaWearFixed.Ramp.bands r)
      (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) r.slot.width
  have ho : S.ordinary ⟨r.slot, hs⟩ ≤ C * r.slot.t :=
    hb hr.core ⟨r.slot, hs⟩
      (Conjectures.Bsd.ShaWearFixed.StampFacts.thin_refl r.slot)
  have hv : (Conjectures.Bsd.ShaWearFixed.Ramp.fee r h).Valid S.menu :=
    hm.symm ▸ Conjectures.Bsd.ShaWearFixed.Ramp.valid_top r h
  have hfe : S.fee (Conjectures.Bsd.ShaWearFixed.Ramp.fee r h) =
      S.extra ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) :=
    Conjectures.Bsd.ShaWearFixed.CabinetFactsFull.fee_extra S.toCabinetFull
      (s := ⟨r.slot, hs⟩)
      (p := Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) hv
  have hCj := mul_le_mul_of_nonneg_left hj (show (0 : ℝ) ≤ 2 * C + 13 by linarith)
  have hwid : ((⟨r.slot, hs⟩ :
      {s : Conjectures.Bsd.ShaAvImpossibleV1.Stamp // s ∈ S.menu}) :
      Conjectures.Bsd.ShaAvImpossibleV1.Stamp).width = r.slot.width := rfl
  rw [hfe, Conjectures.Bsd.ShaAvImpossibleV1.CabinetFull.extra, hwid]
  have ha : -((C + 1) * r.slot.t) + Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.slot ⟨r.slot, hs⟩).base (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner) ≤ ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner) := by
    rw [hg]
    linarith only [he]
  have hb2 : -((C + 1) * r.slot.t) + Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.slot ⟨r.slot, hs⟩).base (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner) - 2 * Conjectures.Bsd.ShaAvArenaV2.NSA.sts (Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal g.J / Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal D.n) * r.slot.nu ≤ ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) := by
    linarith only [ha.trans hp2]
  have hc : ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) - Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.slot ⟨r.slot, hs⟩).base (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) ≤ (S.shrunk ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) := by
    linarith only [hprice, hw]
  have hd2 : -((C + 13) * r.slot.t) - 2 * Conjectures.Bsd.ShaAvArenaV2.NSA.sts (Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal g.J / Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal D.n) * r.slot.nu ≤ ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) - Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.slot ⟨r.slot, hs⟩).base (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) := by
    linarith only [hb2, hd]
  have hsep : -((C + 13) * r.slot.t) - 2 * Conjectures.Bsd.ShaAvArenaV2.NSA.sts (Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal g.J / Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal D.n) * r.slot.nu ≤ (S.shrunk ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) :=
    hd2.trans hc
  linarith only [hsep, ho, hbound, hCj]
