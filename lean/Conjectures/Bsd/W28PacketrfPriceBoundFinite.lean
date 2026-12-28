import Mathlib
import Conjectures.Bsd.W28Coords07JetOf04
import Conjectures.Bsd.W28PacketrfPriceValidTarget
import Conjectures.Bsd.W28PacketrfGridPriceEq
import Conjectures.Bsd.W28PacketrfDbPriceEq

set_option maxHeartbeats 400000 in
theorem Conjectures.Bsd.W28PacketrfPriceBoundFinite : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [inst04 : Conjectures.Bsd.RadcomMegaC04C06.Coords W], ∃ inst07 : Conjectures.Bsd.RadcomMegaC07C08.Coords W, inst07.toZonal.toHere = inst04.toZonal.toHere ∧ ∀ {P : Conjectures.Bsd.SeedC04.GoodSet} [hreg07 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst07.toZonal.toHere P] [hreg04 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst04.toZonal.toHere P] {E : Conjectures.Bsd.SeedEcTower.Curve} (q07 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst07.toZonal.toHere P hreg07 E) (q04 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst04.toZonal.toHere P hreg04 E), q07 ≍ q04 → ∀ (s : Finset ℕ) (c K : ℝ), @Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound W P E inst04 hreg04 q04 s c K → (∀ g : Conjectures.Bsd.RadcomMegaC07C08.GridTest E, Conjectures.Bsd.SpineP677.PRValidFixed (.grid g) s → g.cells.Finite → @Conjectures.Bsd.SpineP677.priceFixed W inst07 P hreg07 E q07 s (.grid g) ≤ c * Conjectures.Bsd.SpineP677.priceTargetFixed (.grid g) s K) ∧ ∀ d : Conjectures.Bsd.RadcomMegaC07C08.DBTest E, Conjectures.Bsd.SpineP677.PRValidFixed (.db d) s → @Conjectures.Bsd.SpineP677.priceFixed W inst07 P hreg07 E q07 s (.db d) ≤ c * Conjectures.Bsd.SpineP677.priceTargetFixed (.db d) s K) := by
  intro W i
  obtain ⟨j,he,hu,hj,hq⟩ := @Conjectures.Bsd.W28Coords07JetOf04 W i
  refine ⟨j,he,?_⟩
  intro P a b E q r eq s c K h
  obtain ⟨hr,hc⟩ := @hq P a b E q r eq
  obtain ⟨hg,hd⟩ := @Conjectures.Bsd.W28PacketrfPriceValidTarget E s K
  constructor
  · intro g hv hf
    obtain ⟨hv',ht⟩ := hg g hv
    rw [ht]
    have aux : ∀ (u v : W.Here) (d : @Conjectures.Bsd.RadcomC06Faithful.RRegular W u P)
        (e : @Conjectures.Bsd.RadcomC06Faithful.RRegular W v P)
        (x : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W u P d E)
        (y : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W v P e E), u = v → HEq x y →
        ∀ z, @Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice W P E u d x s z =
          @Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice W P E v e y s z := by
      intro u v d e x y H
      subst v
      have H' : d = e := Subsingleton.elim _ _
      subst e
      intro H
      cases H
      intro z
      rfl
    have hp := (@Conjectures.Bsd.W28PacketrfGridPriceEq W j P a E q s g).2 hf
    rw [aux _ _ a b q r he eq] at hp
    exact le_trans hp.ge (h hv')
  · intro d hv
    obtain ⟨tests,h1,h2,hv',ht⟩ := hd d hv
    rw [ht]
    have hp := @Conjectures.Bsd.W28PacketrfDbPriceEq W j i P a b E q r d tests h1 h2 hu (hj E) hr hc
    exact le_trans hp.ge (h hv')
