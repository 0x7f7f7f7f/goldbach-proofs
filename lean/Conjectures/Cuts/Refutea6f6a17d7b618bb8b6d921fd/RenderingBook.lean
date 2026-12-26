import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.StudioRank
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.StudioModel
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.WhiskerTensor
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.EmptyStage
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Recognition

/- Compose the generic sheet with the identity map. The degree vanishes on
every subobject. Powers are represented by the monoidal section of the display. -/

noncomputable section

namespace Conjectures.Bsd.BookModel

open SeedC03 SeedC03.HeckeWeil AR G Sheet
open C03.Casting Book2Keep

def HasBook : Prop :=
  ∃ (W : Coh) (_ : W.Metric) (_ : W.Strict) (_ : W.TensorCompat), Bookable2 W

theorem book_from_loom [RecognitionAPI.{1}] [CutAPI.{1}] [C02.Cell.ExactTheory]
    [Stage.GridTheory] (c : Loom) (b : c.S.Pages) : HasBook := by
  letI : Builder.Whiskering.Available := Builder.whiskering_available
  obtain ⟨G, ga, gt, gb, gr, tag, gz, gl, gc, gp, ⟨R⟩⟩ :=
    Carpet.Render.exists_render_of_simulation (Carpet.simulate c.isPure)
  obtain ⟨s⟩ := c.pattern.series b.bit
  obtain ⟨f⟩ := R.filmExists s
  refine ⟨trivialCoh G, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let idTotal : G.idMap.Total := inferInstance
  letI idSym : G.idMap.Sym := inferInstance
  let idMul : G.idMap.StrictMul := inferInstance
  exact Carpet.Render.bookOfFilm (W := trivialCoh G) (ρ := R) b f G.idMap
    (it := idTotal) (isym := idSym) (imul := idMul)
    (fun _ => rfl) (fun _ => rfl) (neutral_all G) (bookClear_all G)

theorem book_from_material {P : Type} {ν : P → ℝ} {S : Stage ν}
    (m : Material S) (b : S.Pages) : HasBook := by
  letI : RecognitionAPI.{1} := recognitionAPI
  letI : CutAPI.{1} := cutAPI
  letI : C02.Cell.ExactTheory := C02.Cell.exactTheory
  letI : Stage.GridTheory := Stage.gridTheory
  let c : Loom :=
    { P := P
      ν := ν
      S := S
      g := m.grading
      pol := ⟨fun _ _ => ⟨m.gen ..⟩⟩
      loc v := ⟨fun _ _ => ⟨m.loc v _ _⟩⟩
      robust := m.robust
      trimmed := m.trimmed }
  exact book_from_loom c b

end Conjectures.Bsd.BookModel
