import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.TrackX
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.TrackZ

noncomputable section
open scoped Classical
open Polynomial
namespace ETS.Chain

variable {k : Type} [Field k] [CharP k 2] (x w z : Vec k)

-- Coordinate 101111 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace101111t24 : (run x w z 24).1 (wR 0) =
    w 0 * x 0 + w 0 * z 0 + w 1 + x 0 * x 0 * z 3 + x 0 * x 1 * z 2 + x 0 * x 2 * z 1 + x 0 * x 3 * z 0 + x 1 * z 3 + x 2 * z 2 + x 3 * z 1 + x 4 * z 1 + x 5 * z 0 := by
  rw [idle x w z (wR 0) 20 24 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 0) (xR 0) 19 (by decide +kernel),
    trace000100t19 x w z,
    hit x w z (wR 0) (xR 1) 18 (by decide +kernel),
    trace001100t18 x w z,
    hit x w z (wR 0) (xR 2) 17 (by decide +kernel),
    trace101100t17 x w z,
    hit x w z (wR 0) (xR 3) 16 (by decide +kernel),
    trace101110t16 x w z,
    idle x w z (wR 0) 10 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (wR 0) 9 (by decide +kernel),
    show (wR 0) = root 8 from rfl,
    self_step x w z 8 (by decide),
    show root 8 = (wR 0) from rfl,
    diag_val x w z 8 (by decide),
    idle x w z (wR 0) 4 8 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 0) (zR 0) 3 (by decide +kernel),
    trace000001t3 x w z,
    hit x w z (wR 0) (zR 1) 2 (by decide +kernel),
    trace000011t2 x w z,
    hit x w z (wR 0) (zR 2) 1 (by decide +kernel),
    trace100011t1 x w z,
    hit x w z (wR 0) (zR 3) 0 (by decide +kernel),
    trace101011t0 x w z,
    begin_row x w z (wR 0) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 111111 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace111111t24 : (run x w z 24).1 (wR 1) =
    w 1 * x 0 + w 1 * z 0 + w 2 + x 0 * x 0 * z 5 + x 0 * x 1 * z 4 + x 0 * x 4 * z 1 + x 0 * x 5 * z 0 + x 1 * z 5 + x 2 * z 4 + x 5 * z 1 + x 6 * z 0 := by
  rw [idle x w z (wR 1) 22 24 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 1) (xR 0) 21 (by decide +kernel),
    trace000100t21 x w z,
    hit x w z (wR 1) (xR 1) 20 (by decide +kernel),
    trace001100t20 x w z,
    idle x w z (wR 1) 18 20 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 1) (xR 4) 17 (by decide +kernel),
    trace111100t17 x w z,
    hit x w z (wR 1) (xR 5) 16 (by decide +kernel),
    trace111110t16 x w z,
    idle x w z (wR 1) 11 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (wR 1) 10 (by decide +kernel),
    show (wR 1) = root 9 from rfl,
    self_step x w z 9 (by decide),
    show root 9 = (wR 1) from rfl,
    diag_val x w z 9 (by decide),
    hit x w z (wR 1) ![0,1,0,0,0,0] 8 (by decide +kernel),
    trace010000t8 x w z,
    idle x w z (wR 1) 6 8 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 1) (zR 0) 5 (by decide +kernel),
    trace000001t5 x w z,
    hit x w z (wR 1) (zR 1) 4 (by decide +kernel),
    trace000011t4 x w z,
    idle x w z (wR 1) 2 4 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 1) (zR 4) 1 (by decide +kernel),
    trace110011t1 x w z,
    hit x w z (wR 1) (zR 5) 0 (by decide +kernel),
    trace111011t0 x w z,
    begin_row x w z (wR 1) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 211111 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace211111t24 : (run x w z 24).1 (wR 2) =
    X * x 0 * z 0 + w 2 * x 0 + w 2 * z 0 + w 3 + w 4 + x 0 * x 0 * z 6 + x 0 * x 2 * z 4 + x 0 * x 4 * z 2 + x 0 * x 6 * z 0 + x 1 * z 6 + x 3 * z 4 + x 4 * z 4 + x 5 * z 2 + x 7 * z 0 := by
  rw [idle x w z (wR 2) 23 24 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 2) (xR 0) 22 (by decide +kernel),
    trace000100t22 x w z,
    idle x w z (wR 2) 21 22 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 2) (xR 2) 20 (by decide +kernel),
    trace101100t20 x w z,
    idle x w z (wR 2) 19 20 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 2) (xR 4) 18 (by decide +kernel),
    trace111100t18 x w z,
    idle x w z (wR 2) 17 18 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 2) (xR 6) 16 (by decide +kernel),
    trace211110t16 x w z,
    idle x w z (wR 2) 13 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (wR 2) 12 (by decide +kernel),
    from_simple x w z (wR 2) 11 (by decide +kernel),
    show (wR 2) = root 10 from rfl,
    self_step x w z 10 (by decide),
    show root 10 = (wR 2) from rfl,
    diag_val x w z 10 (by decide),
    hit x w z (wR 2) ![1,0,0,0,0,0] 9 (by decide +kernel),
    trace100000t9 x w z,
    hit x w z (wR 2) ![1,1,0,0,0,0] 8 (by decide +kernel),
    trace110000t8 x w z,
    idle x w z (wR 2) 7 8 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 2) (zR 0) 6 (by decide +kernel),
    trace000001t6 x w z,
    idle x w z (wR 2) 5 6 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 2) (zR 2) 4 (by decide +kernel),
    trace100011t4 x w z,
    idle x w z (wR 2) 3 4 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 2) (zR 4) 2 (by decide +kernel),
    trace110011t2 x w z,
    idle x w z (wR 2) 1 2 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 2) (zR 6) 0 (by decide +kernel),
    trace211011t0 x w z,
    begin_row x w z (wR 2) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 211121 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace211121t24 : (run x w z 24).1 (wR 3) =
    X * x 0 * z 1 + w 0 * z 4 + w 1 * z 2 + w 2 * z 1 + w 3 * x 0 + w 5 + x 0 * x 0 * z 7 + x 0 * x 3 * z 4 + x 0 * x 5 * z 2 + x 0 * x 6 * z 1 + x 1 * z 7 + x 5 * z 4 + x 6 * z 2 + x 7 * z 1 := by
  rw [hit x w z (wR 3) (xR 0) 23 (by decide +kernel),
    trace000100t23 x w z,
    idle x w z (wR 3) 21 23 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 3) (xR 3) 20 (by decide +kernel),
    trace101110t20 x w z,
    idle x w z (wR 3) 19 20 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 3) (xR 5) 18 (by decide +kernel),
    trace111110t18 x w z,
    hit x w z (wR 3) (xR 6) 17 (by decide +kernel),
    trace211110t17 x w z,
    idle x w z (wR 3) 14 17 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (wR 3) 13 (by decide +kernel),
    idle x w z (wR 3) 12 13 (by decide) (by decide +kernel) (by decide),
    show (wR 3) = root 11 from rfl,
    self_step x w z 11 (by decide),
    show root 11 = (wR 3) from rfl,
    diag_val x w z 11 (by decide),
    hit x w z (wR 3) ![0,0,0,0,1,0] 10 (by decide +kernel),
    trace000010t10 x w z,
    hit x w z (wR 3) ![1,0,0,0,1,0] 9 (by decide +kernel),
    trace100010t9 x w z,
    hit x w z (wR 3) ![1,1,0,0,1,0] 8 (by decide +kernel),
    trace110010t8 x w z,
    idle x w z (wR 3) 7 8 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 3) (zR 1) 6 (by decide +kernel),
    trace000011t6 x w z,
    hit x w z (wR 3) (zR 2) 5 (by decide +kernel),
    trace100011t5 x w z,
    idle x w z (wR 3) 4 5 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 3) (zR 4) 3 (by decide +kernel),
    trace110011t3 x w z,
    idle x w z (wR 3) 1 3 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 3) (zR 7) 0 (by decide +kernel),
    trace211021t0 x w z,
    begin_row x w z (wR 3) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 212111 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace212111t24 : (run x w z 24).1 (wR 4) =
    X * x 1 * z 0 + w 0 * x 4 + w 1 * x 2 + w 2 * x 1 + w 4 * z 0 + w 5 + x 0 * x 1 * z 6 + x 0 * x 2 * z 5 + x 0 * x 4 * z 3 + x 1 * x 6 * z 0 + x 2 * x 5 * z 0 + x 2 * z 6 + x 3 * x 4 * z 0 + x 3 * z 5 + x 4 * z 5 + x 5 * z 3 := by
  rw [idle x w z (wR 4) 23 24 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 4) (xR 1) 22 (by decide +kernel),
    trace001100t22 x w z,
    hit x w z (wR 4) (xR 2) 21 (by decide +kernel),
    trace101100t21 x w z,
    idle x w z (wR 4) 20 21 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 4) (xR 4) 19 (by decide +kernel),
    trace111100t19 x w z,
    idle x w z (wR 4) 17 19 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 4) (xR 7) 16 (by decide +kernel),
    trace212110t16 x w z,
    idle x w z (wR 4) 14 16 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (wR 4) 13 (by decide +kernel),
    show (wR 4) = root 12 from rfl,
    self_step x w z 12 (by decide),
    show root 12 = (wR 4) from rfl,
    diag_val x w z 12 (by decide),
    idle x w z (wR 4) 11 12 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 4) ![0,0,1,0,0,0] 10 (by decide +kernel),
    trace001000t10 x w z,
    hit x w z (wR 4) ![1,0,1,0,0,0] 9 (by decide +kernel),
    trace101000t9 x w z,
    hit x w z (wR 4) ![1,1,1,0,0,0] 8 (by decide +kernel),
    trace111000t8 x w z,
    hit x w z (wR 4) (zR 0) 7 (by decide +kernel),
    trace000001t7 x w z,
    idle x w z (wR 4) 5 7 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 4) (zR 3) 4 (by decide +kernel),
    trace101011t4 x w z,
    idle x w z (wR 4) 3 4 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 4) (zR 5) 2 (by decide +kernel),
    trace111011t2 x w z,
    hit x w z (wR 4) (zR 6) 1 (by decide +kernel),
    trace211011t1 x w z,
    idle x w z (wR 4) 0 1 (by decide) (by decide +kernel) (by decide),
    begin_row x w z (wR 4) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 212121 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace212121t24 : (run x w z 24).1 (wR 5) =
    X * x 1 * z 1 + w 0 * x 5 + w 0 * z 5 + w 1 * x 3 + w 1 * z 3 + w 3 * x 1 + w 4 * z 1 + w 6 + x 0 * x 1 * z 7 + x 0 * x 3 * z 5 + x 0 * x 5 * z 3 + x 1 * x 6 * z 1 + x 2 * x 5 * z 1 + x 2 * z 7 + x 3 * x 4 * z 1 + x 5 * z 5 + x 6 * z 3 := by
  rw [hit x w z (wR 5) (xR 1) 23 (by decide +kernel),
    trace001100t23 x w z,
    idle x w z (wR 5) 22 23 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 5) (xR 3) 21 (by decide +kernel),
    trace101110t21 x w z,
    idle x w z (wR 5) 20 21 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 5) (xR 5) 19 (by decide +kernel),
    trace111110t19 x w z,
    idle x w z (wR 5) 18 19 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 5) (xR 7) 17 (by decide +kernel),
    trace212110t17 x w z,
    idle x w z (wR 5) 15 17 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (wR 5) 14 (by decide +kernel),
    show (wR 5) = root 13 from rfl,
    self_step x w z 13 (by decide),
    show root 13 = (wR 5) from rfl,
    diag_val x w z 13 (by decide),
    hit x w z (wR 5) ![0,0,0,0,1,0] 12 (by decide +kernel),
    trace000010t12 x w z,
    hit x w z (wR 5) ![0,0,1,0,0,0] 11 (by decide +kernel),
    trace001000t11 x w z,
    idle x w z (wR 5) 10 11 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 5) ![1,0,1,0,1,0] 9 (by decide +kernel),
    trace101010t9 x w z,
    hit x w z (wR 5) ![1,1,1,0,1,0] 8 (by decide +kernel),
    trace111010t8 x w z,
    hit x w z (wR 5) (zR 1) 7 (by decide +kernel),
    trace000011t7 x w z,
    idle x w z (wR 5) 6 7 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 5) (zR 3) 5 (by decide +kernel),
    trace101011t5 x w z,
    idle x w z (wR 5) 4 5 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 5) (zR 5) 3 (by decide +kernel),
    trace111011t3 x w z,
    idle x w z (wR 5) 2 3 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 5) (zR 7) 1 (by decide +kernel),
    trace211021t1 x w z,
    idle x w z (wR 5) 0 1 (by decide) (by decide +kernel) (by decide),
    begin_row x w z (wR 5) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 312121 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace312121t24 : (run x w z 24).1 (wR 6) =
    X * w 0 + X * x 0 * z 3 + X * x 1 * z 2 + w 0 * x 6 + w 0 * z 6 + w 2 * x 3 + w 2 * z 3 + w 3 * x 2 + w 4 * z 2 + w 7 + x 0 * x 2 * z 7 + x 0 * x 3 * z 6 + x 0 * x 6 * z 3 + x 1 * x 6 * z 2 + x 2 * x 5 * z 2 + x 3 * x 4 * z 2 + x 3 * z 7 + x 4 * z 7 + x 5 * z 6 + x 7 * z 3 := by
  rw [hit x w z (wR 6) (xR 2) 23 (by decide +kernel),
    trace101100t23 x w z,
    hit x w z (wR 6) (xR 3) 22 (by decide +kernel),
    trace101110t22 x w z,
    idle x w z (wR 6) 20 22 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 6) (xR 6) 19 (by decide +kernel),
    trace211110t19 x w z,
    hit x w z (wR 6) (xR 7) 18 (by decide +kernel),
    trace212110t18 x w z,
    idle x w z (wR 6) 16 18 (by decide) (by decide +kernel) (by decide),
    from_simple x w z (wR 6) 15 (by decide +kernel),
    show (wR 6) = root 14 from rfl,
    self_step x w z 14 (by decide),
    show root 14 = (wR 6) from rfl,
    diag_val x w z 14 (by decide),
    hit x w z (wR 6) ![1,0,0,0,0,0] 13 (by decide +kernel),
    trace100000t13 x w z,
    hit x w z (wR 6) ![1,0,0,0,1,0] 12 (by decide +kernel),
    trace100010t12 x w z,
    hit x w z (wR 6) ![1,0,1,0,0,0] 11 (by decide +kernel),
    trace101000t11 x w z,
    hit x w z (wR 6) ![1,0,1,0,1,0] 10 (by decide +kernel),
    trace101010t10 x w z,
    idle x w z (wR 6) 9 10 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 6) ![2,1,1,0,1,0] 8 (by decide +kernel),
    trace211010t8 x w z,
    hit x w z (wR 6) (zR 2) 7 (by decide +kernel),
    trace100011t7 x w z,
    hit x w z (wR 6) (zR 3) 6 (by decide +kernel),
    trace101011t6 x w z,
    idle x w z (wR 6) 4 6 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 6) (zR 6) 3 (by decide +kernel),
    trace211011t3 x w z,
    hit x w z (wR 6) (zR 7) 2 (by decide +kernel),
    trace211021t2 x w z,
    idle x w z (wR 6) 0 2 (by decide) (by decide +kernel) (by decide),
    begin_row x w z (wR 6) (by decide +kernel)]
  simp +decide [val]
  ring

-- Coordinate 322121 after 24 root actions.
set_option maxHeartbeats 2500000 in
theorem trace322121t24 : (run x w z 24).1 (wR 7) =
    X * w 1 + X * x 0 * z 5 + X * x 1 * z 4 + w 1 * x 6 + w 1 * z 6 + w 2 * x 5 + w 2 * z 5 + w 3 * x 4 + w 4 * z 4 + x 0 * x 4 * z 7 + x 0 * x 5 * z 6 + x 0 * x 6 * z 5 + x 1 * x 6 * z 4 + x 2 * x 5 * z 4 + x 3 * x 4 * z 4 + x 5 * z 7 + x 6 * z 6 + x 7 * z 5 := by
  rw [hit x w z (wR 7) (xR 4) 23 (by decide +kernel),
    trace111100t23 x w z,
    hit x w z (wR 7) (xR 5) 22 (by decide +kernel),
    trace111110t22 x w z,
    hit x w z (wR 7) (xR 6) 21 (by decide +kernel),
    trace211110t21 x w z,
    hit x w z (wR 7) (xR 7) 20 (by decide +kernel),
    trace212110t20 x w z,
    idle x w z (wR 7) 16 20 (by decide) (by decide +kernel) (by decide),
    show (wR 7) = root 15 from rfl,
    self_step x w z 15 (by decide),
    show root 15 = (wR 7) from rfl,
    diag_val x w z 15 (by decide),
    hit x w z (wR 7) ![0,1,0,0,0,0] 14 (by decide +kernel),
    trace010000t14 x w z,
    hit x w z (wR 7) ![1,1,0,0,0,0] 13 (by decide +kernel),
    trace110000t13 x w z,
    hit x w z (wR 7) ![1,1,0,0,1,0] 12 (by decide +kernel),
    trace110010t12 x w z,
    hit x w z (wR 7) ![1,1,1,0,0,0] 11 (by decide +kernel),
    trace111000t11 x w z,
    hit x w z (wR 7) ![1,1,1,0,1,0] 10 (by decide +kernel),
    trace111010t10 x w z,
    hit x w z (wR 7) ![2,1,1,0,1,0] 9 (by decide +kernel),
    trace211010t9 x w z,
    idle x w z (wR 7) 8 9 (by decide) (by decide +kernel) (by decide),
    hit x w z (wR 7) (zR 4) 7 (by decide +kernel),
    trace110011t7 x w z,
    hit x w z (wR 7) (zR 5) 6 (by decide +kernel),
    trace111011t6 x w z,
    hit x w z (wR 7) (zR 6) 5 (by decide +kernel),
    trace211011t5 x w z,
    hit x w z (wR 7) (zR 7) 4 (by decide +kernel),
    trace211021t4 x w z,
    idle x w z (wR 7) 0 4 (by decide) (by decide +kernel) (by decide),
    begin_row x w z (wR 7) (by decide +kernel)]
  simp +decide [val]
  ring


end ETS.Chain
