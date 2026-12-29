import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.TrackInner

noncomputable section
open scoped Classical
open Polynomial
namespace ETS.Chain

variable {k : Type} [Field k] [CharP k 2] (x w z : Vec k)

-- Coordinate 000100 after 19 root actions.
theorem trace000100t19 : (run x w z 19).1 (xR 0) =
    x 0 * x 0 + x 1 := by
  rw [idle x w z (xR 0) 2 19 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 0) 1 (by decide +kernel),
    show (xR 0) = root 0 from rfl,
    self_step x w z 0 (by decide),
    show root 0 = (xR 0) from rfl,
    diag_val x w z 0 (by decide),
    begin_row x w z (xR 0) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 000100 after 21 root actions.
theorem trace000100t21 : (run x w z 21).1 (xR 0) =
    x 0 * x 0 + x 1 := by
  exact (idle x w z (xR 0) 19 21 (by decide) (by decide +kernel) (by decide)).trans (trace000100t19 x w z)

-- Coordinate 000100 after 22 root actions.
theorem trace000100t22 : (run x w z 22).1 (xR 0) =
    x 0 * x 0 + x 1 := by
  exact (idle x w z (xR 0) 21 22 (by decide) (by decide +kernel) (by decide)).trans (trace000100t21 x w z)

-- Coordinate 000100 after 23 root actions.
theorem trace000100t23 : (run x w z 23).1 (xR 0) =
    x 0 * x 0 + x 1 := by
  exact (idle x w z (xR 0) 22 23 (by decide) (by decide +kernel) (by decide)).trans (trace000100t22 x w z)

-- Coordinate 000100 after 24 root actions.
theorem trace000100t24 : (run x w z 24).1 (xR 0) =
    x 0 * x 0 + x 1 := by
  exact (idle x w z (xR 0) 23 24 (by decide) (by decide +kernel) (by decide)).trans (trace000100t23 x w z)

-- Coordinate 001100 after 18 root actions.
theorem trace001100t18 : (run x w z 18).1 (xR 1) =
    x 0 * x 1 + x 2 := by
  rw [idle x w z (xR 1) 3 18 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 1) 2 (by decide +kernel),
    show (xR 1) = root 1 from rfl,
    self_step x w z 1 (by decide),
    show root 1 = (xR 1) from rfl,
    diag_val x w z 1 (by decide),
    hit x w z (xR 1) ![0,0,1,0,0,0] 0 (by decide +kernel),
    trace001000t0 x w z,
    begin_row x w z (xR 1) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 001100 after 20 root actions.
theorem trace001100t20 : (run x w z 20).1 (xR 1) =
    x 0 * x 1 + x 2 := by
  exact (idle x w z (xR 1) 18 20 (by decide) (by decide +kernel) (by decide)).trans (trace001100t18 x w z)

-- Coordinate 001100 after 22 root actions.
theorem trace001100t22 : (run x w z 22).1 (xR 1) =
    x 0 * x 1 + x 2 := by
  exact (idle x w z (xR 1) 20 22 (by decide) (by decide +kernel) (by decide)).trans (trace001100t20 x w z)

-- Coordinate 001100 after 23 root actions.
theorem trace001100t23 : (run x w z 23).1 (xR 1) =
    x 0 * x 1 + x 2 := by
  exact (idle x w z (xR 1) 22 23 (by decide) (by decide +kernel) (by decide)).trans (trace001100t22 x w z)

-- Coordinate 001100 after 24 root actions.
theorem trace001100t24 : (run x w z 24).1 (xR 1) =
    x 0 * x 1 + x 2 := by
  exact (idle x w z (xR 1) 23 24 (by decide) (by decide +kernel) (by decide)).trans (trace001100t23 x w z)

-- Coordinate 101100 after 17 root actions.
set_option maxHeartbeats 2500000 in
theorem trace101100t17 : (run x w z 17).1 (xR 2) =
    x 0 * x 2 + x 3 + x 4 := by
  rw [idle x w z (xR 2) 5 17 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 2) 4 (by decide +kernel),
    from_simple x w z (xR 2) 3 (by decide +kernel),
    show (xR 2) = root 2 from rfl,
    self_step x w z 2 (by decide),
    show root 2 = (xR 2) from rfl,
    diag_val x w z 2 (by decide),
    hit x w z (xR 2) ![1,0,0,0,0,0] 1 (by decide +kernel),
    trace100000t1 x w z,
    hit x w z (xR 2) ![1,0,1,0,0,0] 0 (by decide +kernel),
    trace101000t0 x w z,
    begin_row x w z (xR 2) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 101100 after 20 root actions.
theorem trace101100t20 : (run x w z 20).1 (xR 2) =
    x 0 * x 2 + x 3 + x 4 := by
  exact (idle x w z (xR 2) 17 20 (by decide) (by decide +kernel) (by decide)).trans (trace101100t17 x w z)

-- Coordinate 101100 after 21 root actions.
theorem trace101100t21 : (run x w z 21).1 (xR 2) =
    x 0 * x 2 + x 3 + x 4 := by
  exact (idle x w z (xR 2) 20 21 (by decide) (by decide +kernel) (by decide)).trans (trace101100t20 x w z)

-- Coordinate 101100 after 23 root actions.
theorem trace101100t23 : (run x w z 23).1 (xR 2) =
    x 0 * x 2 + x 3 + x 4 := by
  exact (idle x w z (xR 2) 21 23 (by decide) (by decide +kernel) (by decide)).trans (trace101100t21 x w z)

-- Coordinate 101100 after 24 root actions.
theorem trace101100t24 : (run x w z 24).1 (xR 2) =
    x 0 * x 2 + x 3 + x 4 := by
  exact (idle x w z (xR 2) 23 24 (by decide) (by decide +kernel) (by decide)).trans (trace101100t23 x w z)

-- Coordinate 101110 after 16 root actions.
set_option maxHeartbeats 2500000 in
theorem trace101110t16 : (run x w z 16).1 (xR 3) =
    w 0 + x 0 * x 3 + x 5 := by
  rw [idle x w z (xR 3) 9 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 3) 8 (by decide +kernel),
    idle x w z (xR 3) 6 8 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 3) 5 (by decide +kernel),
    idle x w z (xR 3) 4 5 (by decide) (by decide +kernel) (by decide),
    show (xR 3) = root 3 from rfl,
    self_step x w z 3 (by decide),
    show root 3 = (xR 3) from rfl,
    diag_val x w z 3 (by decide),
    hit x w z (xR 3) ![0,0,0,0,1,0] 2 (by decide +kernel),
    trace000010t2 x w z,
    hit x w z (xR 3) ![1,0,0,0,1,0] 1 (by decide +kernel),
    trace100010t1 x w z,
    hit x w z (xR 3) ![1,0,1,0,1,0] 0 (by decide +kernel),
    trace101010t0 x w z,
    begin_row x w z (xR 3) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 101110 after 20 root actions.
theorem trace101110t20 : (run x w z 20).1 (xR 3) =
    w 0 + x 0 * x 3 + x 5 := by
  exact (idle x w z (xR 3) 16 20 (by decide) (by decide +kernel) (by decide)).trans (trace101110t16 x w z)

-- Coordinate 101110 after 21 root actions.
theorem trace101110t21 : (run x w z 21).1 (xR 3) =
    w 0 + x 0 * x 3 + x 5 := by
  exact (idle x w z (xR 3) 20 21 (by decide) (by decide +kernel) (by decide)).trans (trace101110t20 x w z)

-- Coordinate 101110 after 22 root actions.
theorem trace101110t22 : (run x w z 22).1 (xR 3) =
    w 0 + x 0 * x 3 + x 5 := by
  exact (idle x w z (xR 3) 21 22 (by decide) (by decide +kernel) (by decide)).trans (trace101110t21 x w z)

-- Coordinate 101110 after 24 root actions.
theorem trace101110t24 : (run x w z 24).1 (xR 3) =
    w 0 + x 0 * x 3 + x 5 := by
  exact (idle x w z (xR 3) 22 24 (by decide) (by decide +kernel) (by decide)).trans (trace101110t22 x w z)

-- Coordinate 111100 after 17 root actions.
set_option maxHeartbeats 2500000 in
theorem trace111100t17 : (run x w z 17).1 (xR 4) =
    x 0 * x 4 + x 5 := by
  rw [idle x w z (xR 4) 6 17 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 4) 5 (by decide +kernel),
    show (xR 4) = root 4 from rfl,
    self_step x w z 4 (by decide),
    show root 4 = (xR 4) from rfl,
    diag_val x w z 4 (by decide),
    idle x w z (xR 4) 3 4 (by decide) (by decide +kernel) (by decide),
    hit x w z (xR 4) ![0,1,0,0,0,0] 2 (by decide +kernel),
    trace010000t2 x w z,
    hit x w z (xR 4) ![1,1,0,0,0,0] 1 (by decide +kernel),
    trace110000t1 x w z,
    hit x w z (xR 4) ![1,1,1,0,0,0] 0 (by decide +kernel),
    trace111000t0 x w z,
    begin_row x w z (xR 4) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 111100 after 18 root actions.
theorem trace111100t18 : (run x w z 18).1 (xR 4) =
    x 0 * x 4 + x 5 := by
  exact (idle x w z (xR 4) 17 18 (by decide) (by decide +kernel) (by decide)).trans (trace111100t17 x w z)

-- Coordinate 111100 after 19 root actions.
theorem trace111100t19 : (run x w z 19).1 (xR 4) =
    x 0 * x 4 + x 5 := by
  exact (idle x w z (xR 4) 18 19 (by decide) (by decide +kernel) (by decide)).trans (trace111100t18 x w z)

-- Coordinate 111100 after 23 root actions.
theorem trace111100t23 : (run x w z 23).1 (xR 4) =
    x 0 * x 4 + x 5 := by
  exact (idle x w z (xR 4) 19 23 (by decide) (by decide +kernel) (by decide)).trans (trace111100t19 x w z)

-- Coordinate 111100 after 24 root actions.
theorem trace111100t24 : (run x w z 24).1 (xR 4) =
    x 0 * x 4 + x 5 := by
  exact (idle x w z (xR 4) 23 24 (by decide) (by decide +kernel) (by decide)).trans (trace111100t23 x w z)

-- Coordinate 111110 after 16 root actions.
set_option maxHeartbeats 2500000 in
theorem trace111110t16 : (run x w z 16).1 (xR 5) =
    w 1 + x 0 * x 5 + x 6 := by
  rw [idle x w z (xR 5) 10 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 5) 9 (by decide +kernel),
    idle x w z (xR 5) 7 9 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 5) 6 (by decide +kernel),
    show (xR 5) = root 5 from rfl,
    self_step x w z 5 (by decide),
    show root 5 = (xR 5) from rfl,
    diag_val x w z 5 (by decide),
    hit x w z (xR 5) ![0,0,0,0,1,0] 4 (by decide +kernel),
    trace000010t4 x w z,
    hit x w z (xR 5) ![0,1,0,0,0,0] 3 (by decide +kernel),
    trace010000t3 x w z,
    idle x w z (xR 5) 2 3 (by decide) (by decide +kernel) (by decide),
    hit x w z (xR 5) ![1,1,0,0,1,0] 1 (by decide +kernel),
    trace110010t1 x w z,
    hit x w z (xR 5) ![1,1,1,0,1,0] 0 (by decide +kernel),
    trace111010t0 x w z,
    begin_row x w z (xR 5) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 111110 after 18 root actions.
theorem trace111110t18 : (run x w z 18).1 (xR 5) =
    w 1 + x 0 * x 5 + x 6 := by
  exact (idle x w z (xR 5) 16 18 (by decide) (by decide +kernel) (by decide)).trans (trace111110t16 x w z)

-- Coordinate 111110 after 19 root actions.
theorem trace111110t19 : (run x w z 19).1 (xR 5) =
    w 1 + x 0 * x 5 + x 6 := by
  exact (idle x w z (xR 5) 18 19 (by decide) (by decide +kernel) (by decide)).trans (trace111110t18 x w z)

-- Coordinate 111110 after 22 root actions.
theorem trace111110t22 : (run x w z 22).1 (xR 5) =
    w 1 + x 0 * x 5 + x 6 := by
  exact (idle x w z (xR 5) 19 22 (by decide) (by decide +kernel) (by decide)).trans (trace111110t19 x w z)

-- Coordinate 111110 after 24 root actions.
theorem trace111110t24 : (run x w z 24).1 (xR 5) =
    w 1 + x 0 * x 5 + x 6 := by
  exact (idle x w z (xR 5) 22 24 (by decide) (by decide +kernel) (by decide)).trans (trace111110t22 x w z)

-- Coordinate 211110 after 16 root actions.
set_option maxHeartbeats 2500000 in
theorem trace211110t16 : (run x w z 16).1 (xR 6) =
    X * x 0 + w 2 + x 0 * x 6 + x 7 := by
  rw [idle x w z (xR 6) 11 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 6) 10 (by decide +kernel),
    idle x w z (xR 6) 8 10 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 6) 7 (by decide +kernel),
    show (xR 6) = root 6 from rfl,
    self_step x w z 6 (by decide),
    show root 6 = (xR 6) from rfl,
    diag_val x w z 6 (by decide),
    hit x w z (xR 6) ![1,0,0,0,0,0] 5 (by decide +kernel),
    trace100000t5 x w z,
    hit x w z (xR 6) ![1,0,0,0,1,0] 4 (by decide +kernel),
    trace100010t4 x w z,
    hit x w z (xR 6) ![1,1,0,0,0,0] 3 (by decide +kernel),
    trace110000t3 x w z,
    hit x w z (xR 6) ![1,1,0,0,1,0] 2 (by decide +kernel),
    trace110010t2 x w z,
    idle x w z (xR 6) 1 2 (by decide) (by decide +kernel) (by decide),
    hit x w z (xR 6) ![2,1,1,0,1,0] 0 (by decide +kernel),
    trace211010t0 x w z,
    begin_row x w z (xR 6) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 211110 after 17 root actions.
theorem trace211110t17 : (run x w z 17).1 (xR 6) =
    X * x 0 + w 2 + x 0 * x 6 + x 7 := by
  exact (idle x w z (xR 6) 16 17 (by decide) (by decide +kernel) (by decide)).trans (trace211110t16 x w z)

-- Coordinate 211110 after 19 root actions.
theorem trace211110t19 : (run x w z 19).1 (xR 6) =
    X * x 0 + w 2 + x 0 * x 6 + x 7 := by
  exact (idle x w z (xR 6) 17 19 (by decide) (by decide +kernel) (by decide)).trans (trace211110t17 x w z)

-- Coordinate 211110 after 21 root actions.
theorem trace211110t21 : (run x w z 21).1 (xR 6) =
    X * x 0 + w 2 + x 0 * x 6 + x 7 := by
  exact (idle x w z (xR 6) 19 21 (by decide) (by decide +kernel) (by decide)).trans (trace211110t19 x w z)

-- Coordinate 211110 after 24 root actions.
theorem trace211110t24 : (run x w z 24).1 (xR 6) =
    X * x 0 + w 2 + x 0 * x 6 + x 7 := by
  exact (idle x w z (xR 6) 21 24 (by decide) (by decide +kernel) (by decide)).trans (trace211110t21 x w z)

-- Coordinate 212110 after 16 root actions.
set_option maxHeartbeats 2500000 in
theorem trace212110t16 : (run x w z 16).1 (xR 7) =
    X * x 1 + w 4 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4 := by
  rw [idle x w z (xR 7) 13 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (xR 7) 12 (by decide +kernel),
    idle x w z (xR 7) 8 12 (by decide) (by decide +kernel) (by decide),
    show (xR 7) = root 7 from rfl,
    self_step x w z 7 (by decide),
    show root 7 = (xR 7) from rfl,
    diag_val x w z 7 (by decide),
    hit x w z (xR 7) ![0,0,1,0,0,0] 6 (by decide +kernel),
    trace001000t6 x w z,
    hit x w z (xR 7) ![1,0,1,0,0,0] 5 (by decide +kernel),
    trace101000t5 x w z,
    hit x w z (xR 7) ![1,0,1,0,1,0] 4 (by decide +kernel),
    trace101010t4 x w z,
    hit x w z (xR 7) ![1,1,1,0,0,0] 3 (by decide +kernel),
    trace111000t3 x w z,
    hit x w z (xR 7) ![1,1,1,0,1,0] 2 (by decide +kernel),
    trace111010t2 x w z,
    hit x w z (xR 7) ![2,1,1,0,1,0] 1 (by decide +kernel),
    trace211010t1 x w z,
    idle x w z (xR 7) 0 1 (by decide) (by decide +kernel) (by decide),
    begin_row x w z (xR 7) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 212110 after 17 root actions.
theorem trace212110t17 : (run x w z 17).1 (xR 7) =
    X * x 1 + w 4 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4 := by
  exact (idle x w z (xR 7) 16 17 (by decide) (by decide +kernel) (by decide)).trans (trace212110t16 x w z)

-- Coordinate 212110 after 18 root actions.
theorem trace212110t18 : (run x w z 18).1 (xR 7) =
    X * x 1 + w 4 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4 := by
  exact (idle x w z (xR 7) 17 18 (by decide) (by decide +kernel) (by decide)).trans (trace212110t17 x w z)

-- Coordinate 212110 after 20 root actions.
theorem trace212110t20 : (run x w z 20).1 (xR 7) =
    X * x 1 + w 4 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4 := by
  exact (idle x w z (xR 7) 18 20 (by decide) (by decide +kernel) (by decide)).trans (trace212110t18 x w z)

-- Coordinate 212110 after 24 root actions.
theorem trace212110t24 : (run x w z 24).1 (xR 7) =
    X * x 1 + w 4 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4 := by
  exact (idle x w z (xR 7) 20 24 (by decide) (by decide +kernel) (by decide)).trans (trace212110t20 x w z)


end ETS.Chain
