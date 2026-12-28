import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaGaugeGoodFields
import Conjectures.Bsd.ShaAvArenaGaugeProbeSepLb
import Conjectures.Bsd.ShaAvArenaGaugePriceWebLb
import Conjectures.Bsd.ShaAvArenaGaugePriceSuffix
import Conjectures.Bsd.ShaAvArenaGaugeWebShorten
import Conjectures.Bsd.ShaAvArenaGaugeGainSubLe

theorem Conjectures.Bsd.ShaAvArenaGaugeOpeningFacts : (∀ {D : Conjectures.Bsd.ShaAvArenaV2.Script} (S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D), Conjectures.Bsd.ShaWearFixed.SquareFixed.GaugeOpeningFacts S) := by
  intro D S
  exact ⟨(Conjectures.Bsd.ShaAvArenaGaugeGoodFields S).1,
    (Conjectures.Bsd.ShaAvArenaGaugeGoodFields S).2,
    Conjectures.Bsd.ShaAvArenaGaugeProbeSepLb S,
    Conjectures.Bsd.ShaAvArenaGaugePriceWebLb S,
    Conjectures.Bsd.ShaAvArenaGaugePriceSuffix S,
    Conjectures.Bsd.ShaAvArenaGaugeWebShorten S,
    Conjectures.Bsd.ShaAvArenaGaugeGainSubLe S⟩
