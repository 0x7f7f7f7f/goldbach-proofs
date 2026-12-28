import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.ShaAvArenaDialReceivesAssembly

theorem Conjectures.Bsd.ShaAvArenaReceivesDialAssembly : ((∀ [Conjectures.Bsd.ShaAvImpossibleV1.TapeTheoryFull] [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}] {D : Conjectures.Bsd.ShaAvArenaV2.Script} {S : Conjectures.Bsd.ShaAvImpossibleV1.SquareFull D} (h : Conjectures.Bsd.ShaInitialV2.W6.ShowUpstreamFull S), Conjectures.Bsd.R12SamOracleShard.Listen.Receives h ↔ Conjectures.Bsd.R12SamOracleShard.HasDial (Conjectures.Bsd.R12SamOracleShard.fold h) ∧ (∃ (G : Conjectures.Bsd.ShaInitialV2.W1.Scale) (κ : Conjectures.Bsd.ShaInitialV2.W2.HX.Sig G) (C : Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal G κ) (V : C.Obj) (d : Conjectures.Bsd.ShaInitialV2.W3.Pod) (_ : Conjectures.Bsd.ShaInitialV2.W2.Testable d.Index) (F : Conjectures.Bsd.R12SamOracleShard.Listen.FieldAt d V), Conjectures.Bsd.R12EngineLift.Flag.LegalField F ∧ V.dim = 1 ∧ ∃ x : d.Input → S.tape.Cut, (∀ a, S.tape.Cheap (x a)) ∧ (∀ a s, Conjectures.Bsd.ShaAvImpossibleV1.AR.len (S.scene (S.tape.sat (x a)) s) ≤ s.val.width * Conjectures.Bsd.ShaAvImpossibleV1.AR.len (x a)) ∧ (∀ a, S.tape.Sp (x a)) ∧ (∀ a b, Conjectures.Bsd.ShaAvImpossibleV1.AR.len (x a ⊓ x b) = Conjectures.Bsd.R12SamOracleShard.Listen.overlap d F a b) ∧ ∀ (g : Conjectures.Bsd.ShaAvArenaV2.Gate) a b, Conjectures.Bsd.R12SamOracleShard.Listen.Move d g a b → (S.tape.act (Conjectures.Bsd.ShaAvArenaV2.Op.gate g)).map (x a) ≤ x b))) := by
  intro _ _ _ _ h
  constructor
  · intro ch
    refine ⟨Conjectures.Bsd.R12SamOracleShard.Listen.has_dial ch, ?_⟩
    obtain ⟨G, κ, C, V, d, inst, F, legal, dim, _, data⟩ := ch
    exact ⟨G, κ, C, V, d, inst, F, legal, dim, data⟩
  · exact fun hdata => Conjectures.Bsd.ShaAvArenaDialReceivesAssembly h hdata.1 hdata.2
