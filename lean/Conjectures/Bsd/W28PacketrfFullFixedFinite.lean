import Mathlib
import Conjectures.Bsd.W28PacketrfBasicFixed
import Conjectures.Bsd.W28PacketrfPriceBoundFinite

theorem Conjectures.Bsd.W28PacketrfFullFixedFinite : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [inst04 : Conjectures.Bsd.RadcomMegaC04C06.Coords W], ∃ inst07 : Conjectures.Bsd.RadcomMegaC07C08.Coords W, inst07.toZonal.toHere = inst04.toZonal.toHere ∧ ∀ {P : Conjectures.Bsd.SeedC04.GoodSet} [instR : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst04.toZonal.toHere P] {E : Conjectures.Bsd.SeedEcTower.Curve} (q : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst04.toZonal.toHere P instR E) (s : Finset ℕ) (c K : ℝ), @Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull W P E inst04 instR q s c K → (∀ (hreg07 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst07.toZonal.toHere P) (q07 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst07.toZonal.toHere P hreg07 E), q07 ≍ q → ∀ g : Conjectures.Bsd.RadcomMegaC07C08.GridTest E, Conjectures.Bsd.SpineP677.PRValidFixed (Conjectures.Bsd.RadcomMegaC07C08.PRTest.grid g) s → ¬ g.cells.Finite → @Conjectures.Bsd.SpineP677.priceFixed W inst07 P hreg07 E q07 s (Conjectures.Bsd.RadcomMegaC07C08.PRTest.grid g) ≤ c * Conjectures.Bsd.SpineP677.priceTargetFixed (Conjectures.Bsd.RadcomMegaC07C08.PRTest.grid g) s K) → ∃ (hreg07 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst07.toZonal.toHere P) (q07 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst07.toZonal.toHere P hreg07 E), q07 ≍ q ∧ @Conjectures.Bsd.SpineP677.PacketRFFullFixed W inst07 P hreg07 E q07 s c K) := by
  intro W inst04
  obtain ⟨inst07, hhere, hprice⟩ :=
    @Conjectures.Bsd.W28PacketrfPriceBoundFinite W inst04
  refine ⟨inst07, hhere, ?_⟩
  intro P instR E q s c K hfull hinf
  letI : Conjectures.Bsd.RadcomMegaC07C08.Coords W := inst07
  letI : @Conjectures.Bsd.RadcomC06Faithful.RRegular W
      inst07.toZonal.toHere P :=
    cast (show @Conjectures.Bsd.RadcomC06Faithful.RRegular W
        inst04.toZonal.toHere P =
      @Conjectures.Bsd.RadcomC06Faithful.RRegular W
        inst07.toZonal.toHere P from by rw [hhere]) instR
  have hbasic := @Conjectures.Bsd.W28PacketrfBasicFixed W inst04 P instR E q s c
    inst07.toZonal hhere hfull.toPacketRFBasic
  obtain ⟨hgrid, hdb⟩ := hprice _ q (cast_heq _ q) s c K hfull.priceBound
  refine ⟨_, _, cast_heq _ q, hbasic, hfull.K_nonneg, ?_⟩
  intro r hr
  cases r with
  | grid g =>
      by_cases hfin : g.cells.Finite
      · exact hgrid g hr hfin
      · exact hinf _ _ (cast_heq _ q) g hr hfin
  | db d =>
      exact hdb d hr
