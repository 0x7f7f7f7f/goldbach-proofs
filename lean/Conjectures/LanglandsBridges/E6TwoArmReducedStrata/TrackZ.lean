import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.TrackInner

noncomputable section
open scoped Classical
open Polynomial
namespace ETS.Chain

variable {k : Type} [Field k] [CharP k 2] (x w z : Vec k)

-- Coordinate 000001 after 3 root actions.
omit [CharP k 2] in
theorem trace000001t3 : (run x w z 3).1 (zR 0) =
    0 := by
  exact (idle x w z (zR 0) 0 3 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z (zR 0) (by decide +kernel))

-- Coordinate 000001 after 5 root actions.
omit [CharP k 2] in
theorem trace000001t5 : (run x w z 5).1 (zR 0) =
    0 := by
  exact (idle x w z (zR 0) 3 5 (by decide) (by decide +kernel) (by decide)).trans (trace000001t3 x w z)

-- Coordinate 000001 after 6 root actions.
omit [CharP k 2] in
theorem trace000001t6 : (run x w z 6).1 (zR 0) =
    0 := by
  exact (idle x w z (zR 0) 5 6 (by decide) (by decide +kernel) (by decide)).trans (trace000001t5 x w z)

-- Coordinate 000001 after 7 root actions.
omit [CharP k 2] in
theorem trace000001t7 : (run x w z 7).1 (zR 0) =
    0 := by
  exact (idle x w z (zR 0) 6 7 (by decide) (by decide +kernel) (by decide)).trans (trace000001t6 x w z)

-- Coordinate 000001 after 24 root actions.
theorem trace000001t24 : (run x w z 24).1 (zR 0) =
    z 0 * z 0 + z 1 := by
  rw [idle x w z (zR 0) 18 24 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 0) 17 (by decide +kernel),
    show (zR 0) = root 16 from rfl,
    self_step x w z 16 (by decide),
    show root 16 = (zR 0) from rfl,
    diag_val x w z 16 (by decide),
    idle x w z (zR 0) 7 16 (by decide) (by decide +kernel) (by decide),
    trace000001t7 x w z]
  simp +decide [val]
  ring

-- Coordinate 000011 after 2 root actions.
omit [CharP k 2] in
theorem trace000011t2 : (run x w z 2).1 (zR 1) =
    0 := by
  exact (idle x w z (zR 1) 0 2 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z (zR 1) (by decide +kernel))

-- Coordinate 000011 after 4 root actions.
omit [CharP k 2] in
theorem trace000011t4 : (run x w z 4).1 (zR 1) =
    0 := by
  exact (idle x w z (zR 1) 2 4 (by decide) (by decide +kernel) (by decide)).trans (trace000011t2 x w z)

-- Coordinate 000011 after 6 root actions.
omit [CharP k 2] in
theorem trace000011t6 : (run x w z 6).1 (zR 1) =
    0 := by
  exact (idle x w z (zR 1) 4 6 (by decide) (by decide +kernel) (by decide)).trans (trace000011t4 x w z)

-- Coordinate 000011 after 7 root actions.
omit [CharP k 2] in
theorem trace000011t7 : (run x w z 7).1 (zR 1) =
    0 := by
  exact (idle x w z (zR 1) 6 7 (by decide) (by decide +kernel) (by decide)).trans (trace000011t6 x w z)

-- Coordinate 000011 after 24 root actions.
theorem trace000011t24 : (run x w z 24).1 (zR 1) =
    z 0 * z 1 + z 2 := by
  rw [idle x w z (zR 1) 19 24 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 1) 18 (by decide +kernel),
    show (zR 1) = root 17 from rfl,
    self_step x w z 17 (by decide),
    show root 17 = (zR 1) from rfl,
    diag_val x w z 17 (by decide),
    hit x w z (zR 1) ![0,0,0,0,1,0] 16 (by decide +kernel),
    trace000010t16 x w z,
    idle x w z (zR 1) 7 16 (by decide) (by decide +kernel) (by decide),
    trace000011t7 x w z]
  simp +decide [val]
  ring

-- Coordinate 100011 after 1 root actions.
omit [CharP k 2] in
theorem trace100011t1 : (run x w z 1).1 (zR 2) =
    0 := by
  exact (idle x w z (zR 2) 0 1 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z (zR 2) (by decide +kernel))

-- Coordinate 100011 after 4 root actions.
omit [CharP k 2] in
theorem trace100011t4 : (run x w z 4).1 (zR 2) =
    0 := by
  exact (idle x w z (zR 2) 1 4 (by decide) (by decide +kernel) (by decide)).trans (trace100011t1 x w z)

-- Coordinate 100011 after 5 root actions.
omit [CharP k 2] in
theorem trace100011t5 : (run x w z 5).1 (zR 2) =
    0 := by
  exact (idle x w z (zR 2) 4 5 (by decide) (by decide +kernel) (by decide)).trans (trace100011t4 x w z)

-- Coordinate 100011 after 7 root actions.
omit [CharP k 2] in
theorem trace100011t7 : (run x w z 7).1 (zR 2) =
    0 := by
  exact (idle x w z (zR 2) 5 7 (by decide) (by decide +kernel) (by decide)).trans (trace100011t5 x w z)

-- Coordinate 100011 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace100011t24 : (run x w z 24).1 (zR 2) =
    z 0 * z 2 + z 3 + z 4 := by
  rw [idle x w z (zR 2) 21 24 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 2) 20 (by decide +kernel),
    from_simple x w z (zR 2) 19 (by decide +kernel),
    show (zR 2) = root 18 from rfl,
    self_step x w z 18 (by decide),
    show root 18 = (zR 2) from rfl,
    diag_val x w z 18 (by decide),
    hit x w z (zR 2) ![1,0,0,0,0,0] 17 (by decide +kernel),
    trace100000t17 x w z,
    hit x w z (zR 2) ![1,0,0,0,1,0] 16 (by decide +kernel),
    trace100010t16 x w z,
    idle x w z (zR 2) 7 16 (by decide) (by decide +kernel) (by decide),
    trace100011t7 x w z]
  simp +decide [val]
  ring

-- Coordinate 101011 after 0 root actions.
omit [CharP k 2] in
theorem trace101011t0 : (run x w z 0).1 (zR 3) =
    0 := by
  exact begin_row x w z (zR 3) (by decide +kernel)

-- Coordinate 101011 after 4 root actions.
omit [CharP k 2] in
theorem trace101011t4 : (run x w z 4).1 (zR 3) =
    0 := by
  exact (idle x w z (zR 3) 0 4 (by decide) (by decide +kernel) (by decide)).trans (trace101011t0 x w z)

-- Coordinate 101011 after 5 root actions.
omit [CharP k 2] in
theorem trace101011t5 : (run x w z 5).1 (zR 3) =
    0 := by
  exact (idle x w z (zR 3) 4 5 (by decide) (by decide +kernel) (by decide)).trans (trace101011t4 x w z)

-- Coordinate 101011 after 6 root actions.
omit [CharP k 2] in
theorem trace101011t6 : (run x w z 6).1 (zR 3) =
    0 := by
  exact (idle x w z (zR 3) 5 6 (by decide) (by decide +kernel) (by decide)).trans (trace101011t5 x w z)

-- Coordinate 101011 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace101011t24 : (run x w z 24).1 (zR 3) =
    w 0 + x 0 * z 3 + x 1 * z 2 + x 2 * z 1 + x 3 * z 0 + z 0 * z 3 + z 5 := by
  rw [idle x w z (zR 3) 22 24 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 3) 21 (by decide +kernel),
    idle x w z (zR 3) 20 21 (by decide) (by decide +kernel) (by decide),
    show (zR 3) = root 19 from rfl,
    self_step x w z 19 (by decide),
    show root 19 = (zR 3) from rfl,
    diag_val x w z 19 (by decide),
    hit x w z (zR 3) ![0,0,1,0,0,0] 18 (by decide +kernel),
    trace001000t18 x w z,
    hit x w z (zR 3) ![1,0,1,0,0,0] 17 (by decide +kernel),
    trace101000t17 x w z,
    hit x w z (zR 3) ![1,0,1,0,1,0] 16 (by decide +kernel),
    trace101010t16 x w z,
    idle x w z (zR 3) 9 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 3) 8 (by decide +kernel),
    idle x w z (zR 3) 6 8 (by decide) (by decide +kernel) (by decide),
    trace101011t6 x w z]
  simp +decide [val]
  ring

-- Coordinate 110011 after 1 root actions.
omit [CharP k 2] in
theorem trace110011t1 : (run x w z 1).1 (zR 4) =
    0 := by
  exact (idle x w z (zR 4) 0 1 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z (zR 4) (by decide +kernel))

-- Coordinate 110011 after 2 root actions.
omit [CharP k 2] in
theorem trace110011t2 : (run x w z 2).1 (zR 4) =
    0 := by
  exact (idle x w z (zR 4) 1 2 (by decide) (by decide +kernel) (by decide)).trans (trace110011t1 x w z)

-- Coordinate 110011 after 3 root actions.
omit [CharP k 2] in
theorem trace110011t3 : (run x w z 3).1 (zR 4) =
    0 := by
  exact (idle x w z (zR 4) 2 3 (by decide) (by decide +kernel) (by decide)).trans (trace110011t2 x w z)

-- Coordinate 110011 after 7 root actions.
omit [CharP k 2] in
theorem trace110011t7 : (run x w z 7).1 (zR 4) =
    0 := by
  exact (idle x w z (zR 4) 3 7 (by decide) (by decide +kernel) (by decide)).trans (trace110011t3 x w z)

-- Coordinate 110011 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace110011t24 : (run x w z 24).1 (zR 4) =
    z 0 * z 4 + z 5 := by
  rw [idle x w z (zR 4) 22 24 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 4) 21 (by decide +kernel),
    show (zR 4) = root 20 from rfl,
    self_step x w z 20 (by decide),
    show root 20 = (zR 4) from rfl,
    diag_val x w z 20 (by decide),
    idle x w z (zR 4) 19 20 (by decide) (by decide +kernel) (by decide),
    hit x w z (zR 4) ![0,1,0,0,0,0] 18 (by decide +kernel),
    trace010000t18 x w z,
    hit x w z (zR 4) ![1,1,0,0,0,0] 17 (by decide +kernel),
    trace110000t17 x w z,
    hit x w z (zR 4) ![1,1,0,0,1,0] 16 (by decide +kernel),
    trace110010t16 x w z,
    idle x w z (zR 4) 7 16 (by decide) (by decide +kernel) (by decide),
    trace110011t7 x w z]
  simp +decide [val]
  ring

-- Coordinate 111011 after 0 root actions.
omit [CharP k 2] in
theorem trace111011t0 : (run x w z 0).1 (zR 5) =
    0 := by
  exact begin_row x w z (zR 5) (by decide +kernel)

-- Coordinate 111011 after 2 root actions.
omit [CharP k 2] in
theorem trace111011t2 : (run x w z 2).1 (zR 5) =
    0 := by
  exact (idle x w z (zR 5) 0 2 (by decide) (by decide +kernel) (by decide)).trans (trace111011t0 x w z)

-- Coordinate 111011 after 3 root actions.
omit [CharP k 2] in
theorem trace111011t3 : (run x w z 3).1 (zR 5) =
    0 := by
  exact (idle x w z (zR 5) 2 3 (by decide) (by decide +kernel) (by decide)).trans (trace111011t2 x w z)

-- Coordinate 111011 after 6 root actions.
omit [CharP k 2] in
theorem trace111011t6 : (run x w z 6).1 (zR 5) =
    0 := by
  exact (idle x w z (zR 5) 3 6 (by decide) (by decide +kernel) (by decide)).trans (trace111011t3 x w z)

-- Coordinate 111011 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace111011t24 : (run x w z 24).1 (zR 5) =
    w 1 + x 0 * z 5 + x 1 * z 4 + x 4 * z 1 + x 5 * z 0 + z 0 * z 5 + z 6 := by
  rw [idle x w z (zR 5) 23 24 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 5) 22 (by decide +kernel),
    show (zR 5) = root 21 from rfl,
    self_step x w z 21 (by decide),
    show root 21 = (zR 5) from rfl,
    diag_val x w z 21 (by decide),
    hit x w z (zR 5) ![0,0,1,0,0,0] 20 (by decide +kernel),
    trace001000t20 x w z,
    hit x w z (zR 5) ![0,1,0,0,0,0] 19 (by decide +kernel),
    trace010000t19 x w z,
    idle x w z (zR 5) 18 19 (by decide) (by decide +kernel) (by decide),
    hit x w z (zR 5) ![1,1,1,0,0,0] 17 (by decide +kernel),
    trace111000t17 x w z,
    hit x w z (zR 5) ![1,1,1,0,1,0] 16 (by decide +kernel),
    trace111010t16 x w z,
    idle x w z (zR 5) 10 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 5) 9 (by decide +kernel),
    idle x w z (zR 5) 6 9 (by decide) (by decide +kernel) (by decide),
    trace111011t6 x w z]
  simp +decide [val]
  ring

-- Coordinate 211011 after 0 root actions.
omit [CharP k 2] in
theorem trace211011t0 : (run x w z 0).1 (zR 6) =
    0 := by
  exact begin_row x w z (zR 6) (by decide +kernel)

-- Coordinate 211011 after 1 root actions.
omit [CharP k 2] in
theorem trace211011t1 : (run x w z 1).1 (zR 6) =
    0 := by
  exact (idle x w z (zR 6) 0 1 (by decide) (by decide +kernel) (by decide)).trans (trace211011t0 x w z)

-- Coordinate 211011 after 3 root actions.
omit [CharP k 2] in
theorem trace211011t3 : (run x w z 3).1 (zR 6) =
    0 := by
  exact (idle x w z (zR 6) 1 3 (by decide) (by decide +kernel) (by decide)).trans (trace211011t1 x w z)

-- Coordinate 211011 after 5 root actions.
omit [CharP k 2] in
theorem trace211011t5 : (run x w z 5).1 (zR 6) =
    0 := by
  exact (idle x w z (zR 6) 3 5 (by decide) (by decide +kernel) (by decide)).trans (trace211011t3 x w z)

-- Coordinate 211011 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace211011t24 : (run x w z 24).1 (zR 6) =
    X * z 0 + w 2 + x 0 * z 6 + x 2 * z 4 + x 4 * z 2 + x 6 * z 0 + z 0 * z 6 + z 7 := by
  rw [from_simple x w z (zR 6) 23 (by decide +kernel),
    show (zR 6) = root 22 from rfl,
    self_step x w z 22 (by decide),
    show root 22 = (zR 6) from rfl,
    diag_val x w z 22 (by decide),
    hit x w z (zR 6) ![1,0,0,0,0,0] 21 (by decide +kernel),
    trace100000t21 x w z,
    hit x w z (zR 6) ![1,0,1,0,0,0] 20 (by decide +kernel),
    trace101000t20 x w z,
    hit x w z (zR 6) ![1,1,0,0,0,0] 19 (by decide +kernel),
    trace110000t19 x w z,
    hit x w z (zR 6) ![1,1,1,0,0,0] 18 (by decide +kernel),
    trace111000t18 x w z,
    idle x w z (zR 6) 17 18 (by decide) (by decide +kernel) (by decide),
    hit x w z (zR 6) ![2,1,1,0,1,0] 16 (by decide +kernel),
    trace211010t16 x w z,
    idle x w z (zR 6) 11 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 6) 10 (by decide +kernel),
    idle x w z (zR 6) 5 10 (by decide) (by decide +kernel) (by decide),
    trace211011t5 x w z]
  simp +decide [val]
  ring

-- Coordinate 211021 after 0 root actions.
omit [CharP k 2] in
theorem trace211021t0 : (run x w z 0).1 (zR 7) =
    0 := by
  exact begin_row x w z (zR 7) (by decide +kernel)

-- Coordinate 211021 after 1 root actions.
omit [CharP k 2] in
theorem trace211021t1 : (run x w z 1).1 (zR 7) =
    0 := by
  exact (idle x w z (zR 7) 0 1 (by decide) (by decide +kernel) (by decide)).trans (trace211021t0 x w z)

-- Coordinate 211021 after 2 root actions.
omit [CharP k 2] in
theorem trace211021t2 : (run x w z 2).1 (zR 7) =
    0 := by
  exact (idle x w z (zR 7) 1 2 (by decide) (by decide +kernel) (by decide)).trans (trace211021t1 x w z)

-- Coordinate 211021 after 4 root actions.
omit [CharP k 2] in
theorem trace211021t4 : (run x w z 4).1 (zR 7) =
    0 := by
  exact (idle x w z (zR 7) 2 4 (by decide) (by decide +kernel) (by decide)).trans (trace211021t2 x w z)

-- Coordinate 211021 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace211021t24 : (run x w z 24).1 (zR 7) =
    X * z 1 + w 3 + x 0 * z 7 + x 3 * z 4 + x 5 * z 2 + x 6 * z 1 + z 1 * z 6 + z 2 * z 5 + z 3 * z 4 := by
  rw [show (zR 7) = root 23 from rfl,
    self_step x w z 23 (by decide),
    show root 23 = (zR 7) from rfl,
    diag_val x w z 23 (by decide),
    hit x w z (zR 7) ![0,0,0,0,1,0] 22 (by decide +kernel),
    trace000010t22 x w z,
    hit x w z (zR 7) ![1,0,0,0,1,0] 21 (by decide +kernel),
    trace100010t21 x w z,
    hit x w z (zR 7) ![1,0,1,0,1,0] 20 (by decide +kernel),
    trace101010t20 x w z,
    hit x w z (zR 7) ![1,1,0,0,1,0] 19 (by decide +kernel),
    trace110010t19 x w z,
    hit x w z (zR 7) ![1,1,1,0,1,0] 18 (by decide +kernel),
    trace111010t18 x w z,
    hit x w z (zR 7) ![2,1,1,0,1,0] 17 (by decide +kernel),
    trace211010t17 x w z,
    idle x w z (zR 7) 12 17 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (zR 7) 11 (by decide +kernel),
    idle x w z (zR 7) 4 11 (by decide) (by decide +kernel) (by decide),
    trace211021t4 x w z]
  simp +decide [val]
  ring


end ETS.Chain
