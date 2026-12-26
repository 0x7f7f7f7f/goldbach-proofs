import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Powers
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.StageFee

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C02.StageCuts -/
noncomputable section FromC02StageCuts

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open AR Web

variable [RecognitionAPI.{1}] [CutAPI.{1}]

variable {F : Frame} {A B : F} {W : Web F} [Lat W] [AllTight W] [Conic W]

/- HW.G.Cylinder -/
open Filter

lemma ind_cut_ten_zero (x : W A) (a : ℝ) :
    ind (cut (W.ten x (W.o B)) a) = W.ten (ind (cut x a)) (W.o B) := by
  apply tendsto_nhds_unique (tendsto_clip_cut _ _)
  convert (tendsto_clip_cut x a).gten (tendsto_const_nhds (x := W.o B)) using 1
  funext
  simp [o, clip, anchor, ← ten_dil, Lat.shift_ten, Lat.inf_ten, Lat.sup_ten]

lemma ind_cut_zero_ten (y : W B) (a : ℝ) :
    ind (cut (W.ten (W.o A) y) a) = W.ten (W.o A) (ind (cut y a)) := by
  apply tendsto_nhds_unique (tendsto_clip_cut _ _)
  convert (tendsto_const_nhds (x := W.o A)).gten (tendsto_clip_cut y a) using 1
  funext
  simp [o, clip, anchor, ← ten_dil, ten_shift, ten_inf, ten_sup]

lemma ind_cut_act (g : (Frame.Gate _ A B)) (x : W A) (t : ℝ) :
    ind (cut ((Web.act _ g x)) t) = (Web.act _ g (ind (cut x t))) := by
  refine tendsto_nhds_unique (tendsto_clip_cut _ _) ?_
  simpa [Function.comp_def, clip, act_dil, Lat.act_shift, Lat.act_inf, Lat.act_sup] using
    ((W.act_isometry g).continuous.tendsto _).comp (tendsto_clip_cut x t)

variable [Copies F] [Blocks W]

lemma ind_cut_mix (I : Slots) (g : I.GLQ) (x : W ((Frame.box _ (F.copy I) A))) (t : ℝ) :
    ind (cut (mix I g x) t) = mix I g (ind (cut x t)) := by
  refine tendsto_nhds_unique (tendsto_clip_cut _ _) ?_
  simpa [Function.comp_def, clip, mix_dil, Blocks.mix_shift, Blocks.mix_inf, mix_sup] using
    ((isometry_mix I g).continuous.tendsto _).comp (tendsto_clip_cut x t)

lemma ind_cut_stack_const (I : Slots) (x : W A) (t : ℝ) :
    ind (cut (stack I fun _ => x) t) = stack I (fun _ => ind (cut x t)) := by
  rw [Blocks.stack_const, Blocks.stack_const, ind_cut_zero_ten]

lemma Stage.h_ind_cut_zero {P : Type} {ν : P → ℝ} (S : Stage ν)
    {A : S.F} {x : S.X A} (hx : S.h x = 0) (t : ℝ) :
    S.h (ind (cut x t)) = 0 := by
  have h : BTCost (S.h (A := A)) := {
    toConeCost := S.arith.coneCost
    submod := S.h_submod
    shift := ⟨0, by simp [S.h_shift]⟩ }
  have e (y : S.X A) : BTCost.Calibrated S.h y ↔ S.h y = 0 := by
    simp [BTCost.Calibrated, S.arith.hn_zero]
  exact (e _).mp (h.isClosed_calibrated.mem_of_tendsto (tendsto_clip_cut x t)
    (.of_forall fun _ => h.calibrated_clip
      (h.calibrated_shift (h.calibrated_dil ((e _).mpr hx) _) _) _ _))

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromC02StageCuts
