import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts
import Conjectures.Bsd.ShaAvArenaGaugePriceWebLb
import Conjectures.Bsd.ShaAvArenaGaugeProbeSepLb

private theorem gain_drift_add {a b c u v w z t d : ℝ}
    (threshold : a + b + c ≤ u) (suffix : u ≤ v) (probe : w ≤ b + c)
    (identity : w = v + z) (drift : t - z ≤ 12 * d) :
    a + t ≤ 12 * d := by
  linarith only [threshold, suffix, probe, identity, drift]

theorem Conjectures.Bsd.ShaAvArenaSuffixProbeGainDriftAssembly : ((∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D) (hm : S.menu = ⊤) {g : Conjectures.Bsd.ShaAvArenaV2.Gauge D} {B : D.Bop} (h : Conjectures.Bsd.ShaInitialV2.W5.GaugeExt.OK g B) (r : Conjectures.Bsd.ShaAvImpossibleV1.GaugeRamp D g) (hr : Conjectures.Bsd.ShaWearFixed.Ramp.Eligible r) (hs : r.slot ∈ S.menu) (hblock : (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h).block = Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (hthin : (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h).thinner = r.thinner) {x y : ℝ} (hx : 0 ≤ x) (hcost : Conjectures.Bsd.ShaInitialV2.W5.ScriptExt.Bop.Costs (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h).A x) (hsuf : ∀ i, y ≤ ((S.slot ⟨r.slot, hs⟩).can r.slot.width).price (S.suffix ⟨r.slot, hs⟩ (r.thinner i))) (hthr : Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.shrink ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + ((S.slot ⟨r.slot, hs⟩).sep r.slot.width).price (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + x * Conjectures.Bsd.ShaWearFixed.PlateFacts.capacity (S.slot ⟨r.slot, hs⟩) ≤ y), Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.shrink ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) (S.probe ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h)) + Conjectures.Bsd.ShaWearFixed.PlateFacts.gain (S.slot ⟨r.slot, hs⟩) (S.slot ⟨r.slot, hs⟩).base (S.web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) (Conjectures.Bsd.ShaWearFixed.Ramp.wider r)) ≤ 12 * r.slot.t)) := by
  intro D S hm g B h r hr hs hblock hthin x y hx hcost hsuf hthr
  have F := Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts S
  have hweb := Conjectures.Bsd.ShaAvArenaGaugePriceWebLb S ⟨r.slot, hs⟩ r hr r.slot.width hsuf
  have hsep := Conjectures.Bsd.ShaAvArenaGaugeProbeSepLb S ⟨r.slot, hs⟩
    (Conjectures.Bsd.ShaWearFixed.Ramp.probe r h) r.slot.width hx hcost
  rw [hblock, hthin] at hsep
  have hprice := Conjectures.Bsd.ShaWearFixed.PlateFacts.price_gain_can _
    (F.good_web ⟨r.slot, hs⟩ (Conjectures.Bsd.ShaWearFixed.Ramp.bands r) r.thinner)
    r.slot.width
  exact gain_drift_add hthr hweb hsep hprice
    (Conjectures.Bsd.ShaWearFixed.SquareFixed.drift F hm r hr hs)
