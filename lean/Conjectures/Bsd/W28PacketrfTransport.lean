import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.W28RackMapTransport

theorem Conjectures.Bsd.W28PacketrfTransport : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {E : Conjectures.Bsd.SeedEcTower.Curve} (f : W.Strong V) [f.toMap.Here] (q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E), ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), ∃ q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF V P E, (∀ X, Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ (∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) ∧ (∀ A, q'.X A = Φ.ob (q.X A)) ∧ (∀ p A, q'.d p A = Φ.arr (q.d p A)) ∧ (∀ A B w v g b, q'.cut A B w v g b = f.g.cut (q.cut A B w v g b)) ∧ (∀ A B w, Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gS q' A B w = f.g.ob (Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gS q A B w))) := by
  intro W V _ _ P _ _ E f _ q
  obtain ⟨Φ, hrf, hvert⟩ := Conjectures.Bsd.W28RackMapTransport (P := P) f
  refine ⟨Φ, { X := fun A => Φ.ob (q.X A), d := fun p A => Φ.arr (q.d p A), cut := fun A B w v g b => f.g.cut (q.cut A B w v g b) }, hrf, hvert, fun A => rfl, fun p A => rfl, fun A B w v g b => rfl, ?_⟩
  intro A B w
  show V.η.ob ((Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob (q.X A))).S B w) = f.g.ob (W.η.ob ((Conjectures.Bsd.RadcomC06Faithful.rf W (q.X A)).S B w))
  rw [hrf]
  exact f.toMap.eta_ob _
