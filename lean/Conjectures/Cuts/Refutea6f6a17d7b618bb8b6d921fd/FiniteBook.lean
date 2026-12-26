import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.RenderingBook
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.GlobalGaussian
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.GaussianPages
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.RateSky
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Realization

/- Only the generic fibre is needed. The rate limit leaves the copy slots
fixed while the letter rows have logarithmic size proportional to n squared. -/

noncomputable section

namespace Conjectures.Bsd.BookModel

open Filter Stamp SeedC03.HeckeWeil AR G Ent
open Print.RateRows

theorem book_of_site {F : Frame} [Copies F] (W : Web F)
    [Lat W] [Conic W] [Blocks W] [AllTight W] [TrivialCenter W] (hw : W.Windows)
    {E : Geo .single} [Conical E] (r : Recode (Ent.frame .single) F)
    (i : Site E W r) (h : ∀ {A : Reg .single} (x : E A), Center (i x)) : HasBook := by
  obtain ⟨F', _, V, _, _, _, _, _, r', j, win, corner, law⟩ :=
    Global.exists_global_gaussian W hw r i h
  obtain ⟨material⟩ := Vacant.emptyMaterial V win corner
  exact book_from_material material (PositiveGeo.pages (Vacant.emptyStage V)
    r' j (fun {A} x => Vacant.emptyHeight V A x) law)

theorem book_of_rays {F : Frame} [Copies F] {W : Web F}
    [Lat W] [Blocks W] [AllTight W] [TrivialCenter W] (hw : W.Windows)
    {r : Recode (Ent.frame .single) F} (R : Rays W r) : HasBook := by
  letI : Horizon.CopyZero R.horizon := ⟨R.copy_zero⟩
  have hv : R.horizon.web.Windows := R.horizon.windows (C02.Sync.sky_windows hw)
  exact book_of_site R.horizon.web hv r R.site R.site_center

theorem book_of_printer {I : Type 1} [Nonempty I] {n : I → ℕ}
    {S : Stamp.Setup ℚ I} {D : Stamp.Decor Empty} {s : Spec S} {r : Ribbon s D}
    (F : Print.Printer S D) [F.Ink] [F.Core] (works : F.Works) (test : F.Tested r)
    (hd : D.dir = Print.Trapezoid.e₁) (hn : Tendsto n S.u atTop) : HasBook := by
  exact book_of_rays (W := printerWeb F hn) (r := code hn)
    (printer_windows works hn) (printerRays F test hd hn)

theorem finite_book : HasBook := by
  let u := (hyperfilter ℕ).map (ULift.up : ℕ → ULift.{1} ℕ)
  have h : Tendsto (ULift.down : ULift.{1} ℕ → ℕ) (u : Filter _) atTop := by
    change Filter.map (ULift.down : ULift.{1} ℕ → ℕ) (Filter.map ULift.up (hyperfilter ℕ)) ≤ atTop
    rw [Filter.map_map]
    exact (show Filter.map id (hyperfilter ℕ) ≤ atTop by
      rw [Filter.map_id]
      exact Nat.hyperfilter_le_atTop)
  obtain ⟨F, works, test⟩ := Cold.exists_printer u bareSites
  exact book_of_printer F works test rfl h

end Conjectures.Bsd.BookModel
