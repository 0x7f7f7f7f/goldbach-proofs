import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerWaveDV1
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.ZeroLaw
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.FiniteBook

theorem Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd : ¬ (Conjectures.Bsd.LowerWaveDV1.EncReadingTheory) := by
  intro h
  obtain ⟨W, _, _, _, q⟩ := Conjectures.Bsd.BookModel.finite_book
  exact ReadingBoundary.reading_iff_no_book.mp h W q
