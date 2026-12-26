import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.WindowSeed
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Panels

/- The page model and its tensor realization. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedC03

/- Extra.EmptyStage -/
noncomputable section FromExtraEmptyStage

noncomputable section

namespace Conjectures.Bsd.BookModel.Vacant

open Conjectures.Bsd.SeedC03.HeckeWeil AR G

variable {F : Frame} [Copies F] (W : Web F) [Lat W] [Conic W] [Blocks W]
  [AllTight W] [TrivialCenter W]

abbrev emptyStage : Stage (fun _ : Empty => 0) where
  toBare := {
    F := F
    pos v := nomatch v
    X := W
    Y _ := W
    R _ x := x
    solar v := nomatch v
    R_act _ _ _ := rfl
    R_ten _ _ _ := rfl
    R_stack _ _ _ := rfl
    R_mix _ _ _ _ := rfl
  }
  h := fun {_} _ => 0
  isHeight := {
    arith := {
      weights v := nomatch v
      solar v := nomatch v
      nonneg _ := le_rfl
      anchor _ := rfl
      homog := by
        intro t ht x
        exact (mul_zero _).symm
      lsc := continuous_const.lowerSemicontinuous
      aug_convex := by
        intro s z x y t
        simp [aug_zero_ref]
      mono v := nomatch v
      aug_submod := by
        intro s z x y
        simp [aug_zero_ref]
    }
    h_act _ _ := rfl
    h_ten _ _ := (zero_add _).symm
    h_stack _ _ := by simp
    h_mix _ _ _ := rfl
  }

theorem emptyHeight (A : F) (x : W A) : (emptyStage W).h x = 0 := rfl

theorem emptyRefined (hw : W.Windows) (hc : W.Corner) :
    (emptyStage W).Refined where
  windows := {
    gen := hw
    loc v := nomatch v
  }
  corner := hc
  corner_loc v := nomatch v
  robust := by
    intro A x a ha
    change (a : WithTop ℝ) < 0 at ha
    rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at ha
    refine ⟨0, fun n y => ?_⟩
    rw [zero_mul, zero_mul, sub_zero]
    change ((n * a : ℝ) : WithTop ℝ) ≤ 0
    rw [← WithTop.coe_zero, WithTop.coe_le_coe]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ha.le
  trimmed := by
    intro A x
    apply subset_closure
    change (0 : WithTop ℝ) ≠ ⊤
    simp

theorem emptyMaterial (hw : W.Windows) (hc : W.Corner) :
    Nonempty (C03.Casting.Material (emptyStage W)) := by
  letI : C02.Cell.ExactTheory := C02.Cell.exactTheory
  exact C03.Casting.materialExists (emptyStage W) (emptyRefined W hw hc)

end Conjectures.Bsd.BookModel.Vacant

end
end FromExtraEmptyStage
