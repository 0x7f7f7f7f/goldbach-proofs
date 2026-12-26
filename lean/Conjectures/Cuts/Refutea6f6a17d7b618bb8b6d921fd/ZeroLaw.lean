import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.CastingBoundary
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.OppositeKit

/- In the frozen interface, host constraints do not constrain the displacement.
   With the zero measure every self-displacement has total mass zero. -/

namespace ReadingBoundary

open MeasureTheory ProbabilityTheory
open Conjectures.Bsd.LowerWaveDV1
open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.Book2Keep
open Conjectures.Bsd.MegaC14C15.Sheet (Back BackAPI)

noncomputable def zeroDisplacement (C : Sheet) [C.Tensor] [C.Length] [C.Complete] :
    DualFlagOps C where
  act f _ := anchorFlag f.tgt 0
  add x _ := x
  mul x _ := x
  rr x Y := anchorFlag (x.host * Y) 0
  ll x Y := anchorFlag (Y * x.host) 0
  displ _ _ := 0
  d2 _ _ := 0
  host_act _ _ := rfl
  host_rr _ _ := rfl
  host_ll _ _ := rfl

theorem displacement_ne_zero (v : NNReal) : (0 : Measure ℝ) ≠ gaussianReal 0 v := by
  intro h
  have h' := congrArg (fun μ : Measure ℝ => μ Set.univ) h
  simp at h'

theorem no_book (h : EncReadingTheory) {W : Coh} [W.Metric] [W.Strict]
    [W.TensorCompat] [BackAPI] (B : Book2 W) : False := by
  obtain ⟨read, _, _, _, _, _, _, _, _, _, _, law, _⟩ :=
    @EncReadingTheory.exists_read h W _ _ _ _ (zeroDisplacement (Back W.G)) B
  let e := Enc.decode B (Equiv.refl (Wire 0))
  have h₀ := CastingBoundary.constant_uniform (Wire 0)
  exact displacement_ne_zero _ (law e h₀ h₀)

theorem reading_iff : EncReadingTheory ↔
    ∀ {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] [BackAPI], ¬ Bookable2 W := by
  constructor
  · rintro h W hM hS hT hB ⟨B⟩
    exact no_book h B
  · intro empty
    constructor
    intro W hM hS hT hB ops B
    exact (empty (W := W) ⟨B⟩).elim

end ReadingBoundary

namespace ReadingBoundary

open Conjectures.Bsd
open SeedC03 LowerWaveDV1 Book2Keep
open MegaC14C15.Sheet (BackAPI)

theorem reading_iff_no_book : EncReadingTheory ↔
    ∀ (W : Coh) [W.Metric] [W.Strict] [W.TensorCompat], ¬ Bookable2 W := by
  rw [reading_iff]
  constructor
  · intro h W metric strict tensor
    exact @h W metric strict tensor back_available
  · intro h W metric strict tensor back
    exact h W

theorem reading_rules_out_core_books (h : EncReadingTheory) (W : Coh) [W.Core] :
    ¬ Bookable2 W :=
  reading_iff_no_book.mp h W

end ReadingBoundary
