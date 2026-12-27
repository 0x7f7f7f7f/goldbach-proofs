import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.Tasks

/- SPDX-License-Identifier: Apache-2.0
   Reserve carrier of pack p709 (carrier prime 709). Adapted from
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM/Join and Hub/Spine.
   The submodules carry the repaired fixed gauge Stage 3 spine: the reciprocal
   HMat span of SpineFixed_01_Det, the directed return edge of the C09 sky
   (S3_47_RoomFixed_03_Directed), the verbatim C07 product jointV5 = v.V.prodAct
   along the right action (C07ProdActV5, C07JointV5) inside the calibration Gram
   of SpineFixed_07_Interfaces, the fixed gauge restoration of S3V_69Axis via
   RestorationCoreFixed, and the five fixed gauge place leaves of S3_73_PlaceAtClose.
   No all gauge restoration class, no horizontal realization class and no
   open wave B leaf module is imported by any submodule. -/

/-- Reserve carrier statement (carrier prime 709). -/
theorem Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve (n : ℕ) : 709 ∣ n ^ 709 - n := by
  have : Fact (Nat.Prime 709) := ⟨by norm_num⟩
  have h : (n : ZMod 709) ^ 709 = (n : ZMod 709) := ZMod.pow_card (n : ZMod 709)
  have h0 : ((n ^ 709 - n : ℕ) : ZMod 709) = 0 := by
    have hle : n ≤ n ^ 709 := Nat.le_self_pow (by norm_num) n
    rw [Nat.cast_sub hle, Nat.cast_pow, h, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 709 - n) 709).mp h0
