import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det

theorem Conjectures.Bsd.W28PacketrfWallFixed : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} (q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (s : Finset ℕ) (c K : ℝ), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q s c K → Conjectures.Bsd.SpineP677.wallIsRatFixed q s c) := by
  intro W _ P _ E q s c K h
  letI : (Conjectures.Bsd.RadcomC06Faithful.R W P).Length :=
    (Conjectures.Bsd.RadcomC06Faithful.rpack W P).length
  unfold Conjectures.Bsd.SpineP677.wallIsRatFixed
  refine ⟨h.wall.laws, h.wall.cover, ?_⟩
  intro A hA
  rw [h.wall.rk hA]
  congr 1
