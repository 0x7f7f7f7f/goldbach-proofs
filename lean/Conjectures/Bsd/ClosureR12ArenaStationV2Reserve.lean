import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.Tasks

/- SPDX-License-Identifier: Apache-2.0
   Reserve carrier of pack p751 (carrier prime 751). Adapted from
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, EllipticRank/XTR and
   ShaFiniteness/Initial/Premiere. The submodules carry the constant level slice
   of the compiled Stage 1 R12 reduction on the global carrier HXSysGlobal
   (engine lift, oracle shard) and the four public task definitions in
   Conjectures.Bsd.R12ArenaStation. -/

/-- Reserve carrier statement (carrier prime 751). -/
theorem Conjectures.Bsd.ClosureR12ArenaStationV2Reserve (n : ℕ) : 751 ∣ n ^ 751 - n := by
  have : Fact (Nat.Prime 751) := ⟨by norm_num⟩
  have h : (n : ZMod 751) ^ 751 = (n : ZMod 751) := ZMod.pow_card (n : ZMod 751)
  have h0 : ((n ^ 751 - n : ℕ) : ZMod 751) = 0 := by
    have hle : n ≤ n ^ 751 := Nat.le_self_pow (by norm_num) n
    rw [Nat.cast_sub hle, Nat.cast_pow, h, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 751 - n) 751).mp h0
