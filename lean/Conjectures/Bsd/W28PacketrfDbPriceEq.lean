import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det


open Conjectures.Bsd

theorem Conjectures.Bsd.W28PacketrfDbPriceEq : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [inst07 : Conjectures.Bsd.RadcomMegaC07C08.Coords W] [inst04 : Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [hreg07 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst07.toZonal.toHere P] [hreg04 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst04.toZonal.toHere P] {E : Conjectures.Bsd.SeedEcTower.Curve} (q07 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst07.toZonal.toHere P hreg07 E) (q04 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst04.toZonal.toHere P hreg04 E) (d : Conjectures.Bsd.RadcomMegaC07C08.DBTest E) (tests : Finset (Conjectures.Bsd.RadcomMegaC04C06.DiagTest (Conjectures.Bsd.RadcomC06Faithful.curveDyadic E))), (∀ x ∈ tests, ∃ y ∈ d.tests, x = ⟨y.h, y.g, y.y, y.z⟩) → (∀ y ∈ d.tests, (⟨y.h, y.g, y.y, y.z⟩ : Conjectures.Bsd.RadcomMegaC04C06.DiagTest (Conjectures.Bsd.RadcomC06Faithful.curveDyadic E)) ∈ tests) → (∀ t w : ℝ, @Conjectures.Bsd.RadcomMegaC07C08.CohExt.unary W inst07 t w = @Conjectures.Bsd.RadcomMegaC04C06.cohUnary W inst04 t w) → (∀ (t w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint E) (z : ℝ), @Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet W inst07 E t w g z = @Conjectures.Bsd.RadcomMegaC04C06.cohJet W inst04 E t w g z) → (∀ A : Conjectures.Bsd.SeedC03.HMat ℕ, @Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.rf W inst07.toZonal.toHere P hreg07 E q07 A = @Conjectures.Bsd.RadcomMegaC04C06.pktRf W P E inst04.toZonal.toHere hreg04 q04 A) → @Conjectures.Bsd.RadcomC06Faithful.PacketRF.cut W inst07.toZonal.toHere P hreg07 E q07 = @Conjectures.Bsd.RadcomC06Faithful.PacketRF.cut W inst04.toZonal.toHere P hreg04 E q04 → @Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice W P E inst04 hreg04 q04 ⟨d.A, d.B, d.w, d.v, d.c, d.u, d.t, d.anchors, d.d, tests⟩ = @Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.dbPrice W inst07 P hreg07 E q07 d) := by
  classical
  intro W inst07 inst04 P hreg07 hreg04 E q07 q04 d tests h1 h2 hu hj hr hc
  let f : RadcomMegaC07C08.DiagBound.Test (RadcomC06Faithful.curveDyadic E) →
      RadcomMegaC04C06.DiagTest (RadcomC06Faithful.curveDyadic E) :=
    fun y => ⟨y.h,y.g,y.y,y.z⟩
  have he : tests = d.tests.image f := by
    ext x
    rw [Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨y,hy,e⟩ := h1 x hx
      exact ⟨y,hy,e.symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact h2 y hy
  subst tests
  unfold RadcomMegaC04C06.pktDbPrice RadcomMegaC07C08.PacketRFExt.dbPrice
    RadcomMegaC04C06.obCodim RadcomMegaC04C06.pktDbCut RadcomMegaC07C08.PacketRFExt.dbCut
    RadcomMegaC04C06.fmeet RadcomMegaC07C08.fmeet
  simp only [RadcomMegaC04C06.dbAmbient, RadcomMegaC07C08.dbAmbientH,
    RadcomMegaC04C06.dbPref, RadcomMegaC07C08.dbPrefH, RadcomMegaC04C06.dbRect,
    RadcomMegaC07C08.dbRectH, RadcomMegaC04C06.pktPacket, RadcomMegaC07C08.PacketRFExt.packet,
    hu, hj, hr, hc, Finset.fold_image_idem, Function.comp_def, f] <;> rfl
