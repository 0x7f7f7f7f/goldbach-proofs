import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Sparse

noncomputable section
open scoped Classical
open Polynomial
namespace ETS.Chain

variable {k : Type} [Field k] [CharP k 2] (x w z : Vec k)

-- Coordinate 000010 after 2 root actions.
omit [CharP k 2] in
theorem trace000010t2 : (run x w z 2).1 ![0,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![0,0,0,0,1,0] 0 2 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z ![0,0,0,0,1,0] (by decide +kernel))

-- Coordinate 000010 after 4 root actions.
omit [CharP k 2] in
theorem trace000010t4 : (run x w z 4).1 ![0,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![0,0,0,0,1,0] 2 4 (by decide) (by decide +kernel) (by decide)).trans (trace000010t2 x w z)

-- Coordinate 000010 after 10 root actions.
omit [CharP k 2] in
theorem trace000010t10 : (run x w z 10).1 ![0,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![0,0,0,0,1,0] 4 10 (by decide) (by decide +kernel) (by decide)).trans (trace000010t4 x w z)

-- Coordinate 000010 after 12 root actions.
omit [CharP k 2] in
theorem trace000010t12 : (run x w z 12).1 ![0,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![0,0,0,0,1,0] 10 12 (by decide) (by decide +kernel) (by decide)).trans (trace000010t10 x w z)

-- Coordinate 000010 after 16 root actions.
omit [CharP k 2] in
theorem trace000010t16 : (run x w z 16).1 ![0,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![0,0,0,0,1,0] 12 16 (by decide) (by decide +kernel) (by decide)).trans (trace000010t12 x w z)

-- Coordinate 000010 after 22 root actions.
omit [CharP k 2] in
theorem trace000010t22 : (run x w z 22).1 ![0,0,0,0,1,0] =
    z 1 := by
  rw [idle x w z ![0,0,0,0,1,0] 18 22 (by decide) (by decide +kernel) (by decide),
    from_simple x w z ![0,0,0,0,1,0] 17 (by decide +kernel),
    idle x w z ![0,0,0,0,1,0] 16 17 (by decide) (by decide +kernel) (by decide),
    trace000010t16 x w z]
  simp +decide [val]

-- Coordinate 001000 after 0 root actions.
omit [CharP k 2] in
theorem trace001000t0 : (run x w z 0).1 ![0,0,1,0,0,0] =
    0 := by
  exact begin_row x w z ![0,0,1,0,0,0] (by decide +kernel)

-- Coordinate 001000 after 6 root actions.
omit [CharP k 2] in
theorem trace001000t6 : (run x w z 6).1 ![0,0,1,0,0,0] =
    x 1 := by
  rw [idle x w z ![0,0,1,0,0,0] 2 6 (by decide) (by decide +kernel) (by decide),
    from_simple x w z ![0,0,1,0,0,0] 1 (by decide +kernel),
    idle x w z ![0,0,1,0,0,0] 0 1 (by decide) (by decide +kernel) (by decide),
    trace001000t0 x w z]
  simp +decide [val]

-- Coordinate 001000 after 10 root actions.
omit [CharP k 2] in
theorem trace001000t10 : (run x w z 10).1 ![0,0,1,0,0,0] =
    x 1 := by
  exact (idle x w z ![0,0,1,0,0,0] 6 10 (by decide) (by decide +kernel) (by decide)).trans (trace001000t6 x w z)

-- Coordinate 001000 after 11 root actions.
omit [CharP k 2] in
theorem trace001000t11 : (run x w z 11).1 ![0,0,1,0,0,0] =
    x 1 := by
  exact (idle x w z ![0,0,1,0,0,0] 10 11 (by decide) (by decide +kernel) (by decide)).trans (trace001000t10 x w z)

-- Coordinate 001000 after 18 root actions.
omit [CharP k 2] in
theorem trace001000t18 : (run x w z 18).1 ![0,0,1,0,0,0] =
    x 1 := by
  exact (idle x w z ![0,0,1,0,0,0] 11 18 (by decide) (by decide +kernel) (by decide)).trans (trace001000t11 x w z)

-- Coordinate 001000 after 20 root actions.
omit [CharP k 2] in
theorem trace001000t20 : (run x w z 20).1 ![0,0,1,0,0,0] =
    x 1 := by
  exact (idle x w z ![0,0,1,0,0,0] 18 20 (by decide) (by decide +kernel) (by decide)).trans (trace001000t18 x w z)

-- Coordinate 010000 after 2 root actions.
omit [CharP k 2] in
theorem trace010000t2 : (run x w z 2).1 ![0,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![0,1,0,0,0,0] 0 2 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z ![0,1,0,0,0,0] (by decide +kernel))

-- Coordinate 010000 after 3 root actions.
omit [CharP k 2] in
theorem trace010000t3 : (run x w z 3).1 ![0,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![0,1,0,0,0,0] 2 3 (by decide) (by decide +kernel) (by decide)).trans (trace010000t2 x w z)

-- Coordinate 010000 after 8 root actions.
omit [CharP k 2] in
theorem trace010000t8 : (run x w z 8).1 ![0,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![0,1,0,0,0,0] 3 8 (by decide) (by decide +kernel) (by decide)).trans (trace010000t3 x w z)

-- Coordinate 010000 after 14 root actions.
omit [CharP k 2] in
theorem trace010000t14 : (run x w z 14).1 ![0,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![0,1,0,0,0,0] 8 14 (by decide) (by decide +kernel) (by decide)).trans (trace010000t8 x w z)

-- Coordinate 010000 after 18 root actions.
omit [CharP k 2] in
theorem trace010000t18 : (run x w z 18).1 ![0,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![0,1,0,0,0,0] 14 18 (by decide) (by decide +kernel) (by decide)).trans (trace010000t14 x w z)

-- Coordinate 010000 after 19 root actions.
omit [CharP k 2] in
theorem trace010000t19 : (run x w z 19).1 ![0,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![0,1,0,0,0,0] 18 19 (by decide) (by decide +kernel) (by decide)).trans (trace010000t18 x w z)

-- Coordinate 100000 after 1 root actions.
omit [CharP k 2] in
theorem trace100000t1 : (run x w z 1).1 ![1,0,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,0,0] 0 1 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z ![1,0,0,0,0,0] (by decide +kernel))

-- Coordinate 100000 after 5 root actions.
omit [CharP k 2] in
theorem trace100000t5 : (run x w z 5).1 ![1,0,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,0,0] 1 5 (by decide) (by decide +kernel) (by decide)).trans (trace100000t1 x w z)

-- Coordinate 100000 after 9 root actions.
omit [CharP k 2] in
theorem trace100000t9 : (run x w z 9).1 ![1,0,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,0,0] 5 9 (by decide) (by decide +kernel) (by decide)).trans (trace100000t5 x w z)

-- Coordinate 100000 after 13 root actions.
omit [CharP k 2] in
theorem trace100000t13 : (run x w z 13).1 ![1,0,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,0,0] 9 13 (by decide) (by decide +kernel) (by decide)).trans (trace100000t9 x w z)

-- Coordinate 100000 after 17 root actions.
omit [CharP k 2] in
theorem trace100000t17 : (run x w z 17).1 ![1,0,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,0,0] 13 17 (by decide) (by decide +kernel) (by decide)).trans (trace100000t13 x w z)

-- Coordinate 100000 after 21 root actions.
omit [CharP k 2] in
theorem trace100000t21 : (run x w z 21).1 ![1,0,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,0,0] 17 21 (by decide) (by decide +kernel) (by decide)).trans (trace100000t17 x w z)

-- Coordinate 100010 after 1 root actions.
omit [CharP k 2] in
theorem trace100010t1 : (run x w z 1).1 ![1,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,1,0] 0 1 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z ![1,0,0,0,1,0] (by decide +kernel))

-- Coordinate 100010 after 4 root actions.
omit [CharP k 2] in
theorem trace100010t4 : (run x w z 4).1 ![1,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,1,0] 1 4 (by decide) (by decide +kernel) (by decide)).trans (trace100010t1 x w z)

-- Coordinate 100010 after 9 root actions.
omit [CharP k 2] in
theorem trace100010t9 : (run x w z 9).1 ![1,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,1,0] 4 9 (by decide) (by decide +kernel) (by decide)).trans (trace100010t4 x w z)

-- Coordinate 100010 after 12 root actions.
omit [CharP k 2] in
theorem trace100010t12 : (run x w z 12).1 ![1,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,1,0] 9 12 (by decide) (by decide +kernel) (by decide)).trans (trace100010t9 x w z)

-- Coordinate 100010 after 16 root actions.
omit [CharP k 2] in
theorem trace100010t16 : (run x w z 16).1 ![1,0,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,0,0,0,1,0] 12 16 (by decide) (by decide +kernel) (by decide)).trans (trace100010t12 x w z)

-- Coordinate 100010 after 21 root actions.
omit [CharP k 2] in
theorem trace100010t21 : (run x w z 21).1 ![1,0,0,0,1,0] =
    z 2 := by
  rw [idle x w z ![1,0,0,0,1,0] 19 21 (by decide) (by decide +kernel) (by decide),
    from_simple x w z ![1,0,0,0,1,0] 18 (by decide +kernel),
    idle x w z ![1,0,0,0,1,0] 16 18 (by decide) (by decide +kernel) (by decide),
    trace100010t16 x w z]
  simp +decide [val]

-- Coordinate 101000 after 0 root actions.
omit [CharP k 2] in
theorem trace101000t0 : (run x w z 0).1 ![1,0,1,0,0,0] =
    0 := by
  exact begin_row x w z ![1,0,1,0,0,0] (by decide +kernel)

-- Coordinate 101000 after 5 root actions.
omit [CharP k 2] in
theorem trace101000t5 : (run x w z 5).1 ![1,0,1,0,0,0] =
    x 2 := by
  rw [idle x w z ![1,0,1,0,0,0] 3 5 (by decide) (by decide +kernel) (by decide),
    from_simple x w z ![1,0,1,0,0,0] 2 (by decide +kernel),
    idle x w z ![1,0,1,0,0,0] 0 2 (by decide) (by decide +kernel) (by decide),
    trace101000t0 x w z]
  simp +decide [val]

-- Coordinate 101000 after 9 root actions.
omit [CharP k 2] in
theorem trace101000t9 : (run x w z 9).1 ![1,0,1,0,0,0] =
    x 2 := by
  exact (idle x w z ![1,0,1,0,0,0] 5 9 (by decide) (by decide +kernel) (by decide)).trans (trace101000t5 x w z)

-- Coordinate 101000 after 11 root actions.
omit [CharP k 2] in
theorem trace101000t11 : (run x w z 11).1 ![1,0,1,0,0,0] =
    x 2 := by
  exact (idle x w z ![1,0,1,0,0,0] 9 11 (by decide) (by decide +kernel) (by decide)).trans (trace101000t9 x w z)

-- Coordinate 101000 after 17 root actions.
omit [CharP k 2] in
theorem trace101000t17 : (run x w z 17).1 ![1,0,1,0,0,0] =
    x 2 := by
  exact (idle x w z ![1,0,1,0,0,0] 11 17 (by decide) (by decide +kernel) (by decide)).trans (trace101000t11 x w z)

-- Coordinate 101000 after 20 root actions.
omit [CharP k 2] in
theorem trace101000t20 : (run x w z 20).1 ![1,0,1,0,0,0] =
    x 2 := by
  exact (idle x w z ![1,0,1,0,0,0] 17 20 (by decide) (by decide +kernel) (by decide)).trans (trace101000t17 x w z)

-- Coordinate 110000 after 1 root actions.
omit [CharP k 2] in
theorem trace110000t1 : (run x w z 1).1 ![1,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,0,0] 0 1 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z ![1,1,0,0,0,0] (by decide +kernel))

-- Coordinate 110000 after 3 root actions.
omit [CharP k 2] in
theorem trace110000t3 : (run x w z 3).1 ![1,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,0,0] 1 3 (by decide) (by decide +kernel) (by decide)).trans (trace110000t1 x w z)

-- Coordinate 110000 after 8 root actions.
omit [CharP k 2] in
theorem trace110000t8 : (run x w z 8).1 ![1,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,0,0] 3 8 (by decide) (by decide +kernel) (by decide)).trans (trace110000t3 x w z)

-- Coordinate 110000 after 13 root actions.
omit [CharP k 2] in
theorem trace110000t13 : (run x w z 13).1 ![1,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,0,0] 8 13 (by decide) (by decide +kernel) (by decide)).trans (trace110000t8 x w z)

-- Coordinate 110000 after 17 root actions.
omit [CharP k 2] in
theorem trace110000t17 : (run x w z 17).1 ![1,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,0,0] 13 17 (by decide) (by decide +kernel) (by decide)).trans (trace110000t13 x w z)

-- Coordinate 110000 after 19 root actions.
omit [CharP k 2] in
theorem trace110000t19 : (run x w z 19).1 ![1,1,0,0,0,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,0,0] 17 19 (by decide) (by decide +kernel) (by decide)).trans (trace110000t17 x w z)

-- Coordinate 101010 after 0 root actions.
omit [CharP k 2] in
theorem trace101010t0 : (run x w z 0).1 ![1,0,1,0,1,0] =
    0 := by
  exact begin_row x w z ![1,0,1,0,1,0] (by decide +kernel)

-- Coordinate 101010 after 4 root actions.
omit [CharP k 2] in
theorem trace101010t4 : (run x w z 4).1 ![1,0,1,0,1,0] =
    x 3 := by
  rw [from_simple x w z ![1,0,1,0,1,0] 3 (by decide +kernel),
    idle x w z ![1,0,1,0,1,0] 0 3 (by decide) (by decide +kernel) (by decide),
    trace101010t0 x w z]
  simp +decide [val]

-- Coordinate 101010 after 9 root actions.
omit [CharP k 2] in
theorem trace101010t9 : (run x w z 9).1 ![1,0,1,0,1,0] =
    x 3 := by
  exact (idle x w z ![1,0,1,0,1,0] 4 9 (by decide) (by decide +kernel) (by decide)).trans (trace101010t4 x w z)

-- Coordinate 101010 after 10 root actions.
omit [CharP k 2] in
theorem trace101010t10 : (run x w z 10).1 ![1,0,1,0,1,0] =
    x 3 := by
  exact (idle x w z ![1,0,1,0,1,0] 9 10 (by decide) (by decide +kernel) (by decide)).trans (trace101010t9 x w z)

-- Coordinate 101010 after 16 root actions.
omit [CharP k 2] in
theorem trace101010t16 : (run x w z 16).1 ![1,0,1,0,1,0] =
    x 3 := by
  exact (idle x w z ![1,0,1,0,1,0] 10 16 (by decide) (by decide +kernel) (by decide)).trans (trace101010t10 x w z)

-- Coordinate 101010 after 20 root actions.
omit [CharP k 2] in
theorem trace101010t20 : (run x w z 20).1 ![1,0,1,0,1,0] =
    x 3 + z 3 := by
  rw [from_simple x w z ![1,0,1,0,1,0] 19 (by decide +kernel),
    idle x w z ![1,0,1,0,1,0] 16 19 (by decide) (by decide +kernel) (by decide),
    trace101010t16 x w z]
  simp +decide [val]

-- Coordinate 110010 after 1 root actions.
omit [CharP k 2] in
theorem trace110010t1 : (run x w z 1).1 ![1,1,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,1,0] 0 1 (by decide) (by decide +kernel) (by decide)).trans (begin_row x w z ![1,1,0,0,1,0] (by decide +kernel))

-- Coordinate 110010 after 2 root actions.
omit [CharP k 2] in
theorem trace110010t2 : (run x w z 2).1 ![1,1,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,1,0] 1 2 (by decide) (by decide +kernel) (by decide)).trans (trace110010t1 x w z)

-- Coordinate 110010 after 8 root actions.
omit [CharP k 2] in
theorem trace110010t8 : (run x w z 8).1 ![1,1,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,1,0] 2 8 (by decide) (by decide +kernel) (by decide)).trans (trace110010t2 x w z)

-- Coordinate 110010 after 12 root actions.
omit [CharP k 2] in
theorem trace110010t12 : (run x w z 12).1 ![1,1,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,1,0] 8 12 (by decide) (by decide +kernel) (by decide)).trans (trace110010t8 x w z)

-- Coordinate 110010 after 16 root actions.
omit [CharP k 2] in
theorem trace110010t16 : (run x w z 16).1 ![1,1,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,1,0] 12 16 (by decide) (by decide +kernel) (by decide)).trans (trace110010t12 x w z)

-- Coordinate 110010 after 19 root actions.
omit [CharP k 2] in
theorem trace110010t19 : (run x w z 19).1 ![1,1,0,0,1,0] =
    0 := by
  exact (idle x w z ![1,1,0,0,1,0] 16 19 (by decide) (by decide +kernel) (by decide)).trans (trace110010t16 x w z)

-- Coordinate 111000 after 0 root actions.
omit [CharP k 2] in
theorem trace111000t0 : (run x w z 0).1 ![1,1,1,0,0,0] =
    0 := by
  exact begin_row x w z ![1,1,1,0,0,0] (by decide +kernel)

-- Coordinate 111000 after 3 root actions.
omit [CharP k 2] in
theorem trace111000t3 : (run x w z 3).1 ![1,1,1,0,0,0] =
    0 := by
  exact (idle x w z ![1,1,1,0,0,0] 0 3 (by decide) (by decide +kernel) (by decide)).trans (trace111000t0 x w z)

-- Coordinate 111000 after 8 root actions.
omit [CharP k 2] in
theorem trace111000t8 : (run x w z 8).1 ![1,1,1,0,0,0] =
    x 4 := by
  rw [idle x w z ![1,1,1,0,0,0] 5 8 (by decide) (by decide +kernel) (by decide),
    from_simple x w z ![1,1,1,0,0,0] 4 (by decide +kernel),
    idle x w z ![1,1,1,0,0,0] 3 4 (by decide) (by decide +kernel) (by decide),
    trace111000t3 x w z]
  simp +decide [val]

-- Coordinate 111000 after 11 root actions.
omit [CharP k 2] in
theorem trace111000t11 : (run x w z 11).1 ![1,1,1,0,0,0] =
    x 4 := by
  exact (idle x w z ![1,1,1,0,0,0] 8 11 (by decide) (by decide +kernel) (by decide)).trans (trace111000t8 x w z)

-- Coordinate 111000 after 17 root actions.
omit [CharP k 2] in
theorem trace111000t17 : (run x w z 17).1 ![1,1,1,0,0,0] =
    x 4 := by
  exact (idle x w z ![1,1,1,0,0,0] 11 17 (by decide) (by decide +kernel) (by decide)).trans (trace111000t11 x w z)

-- Coordinate 111000 after 18 root actions.
omit [CharP k 2] in
theorem trace111000t18 : (run x w z 18).1 ![1,1,1,0,0,0] =
    x 4 := by
  exact (idle x w z ![1,1,1,0,0,0] 17 18 (by decide) (by decide +kernel) (by decide)).trans (trace111000t17 x w z)

-- Coordinate 111010 after 0 root actions.
omit [CharP k 2] in
theorem trace111010t0 : (run x w z 0).1 ![1,1,1,0,1,0] =
    0 := by
  exact begin_row x w z ![1,1,1,0,1,0] (by decide +kernel)

-- Coordinate 111010 after 2 root actions.
omit [CharP k 2] in
theorem trace111010t2 : (run x w z 2).1 ![1,1,1,0,1,0] =
    0 := by
  exact (idle x w z ![1,1,1,0,1,0] 0 2 (by decide) (by decide +kernel) (by decide)).trans (trace111010t0 x w z)

-- Coordinate 111010 after 8 root actions.
omit [CharP k 2] in
theorem trace111010t8 : (run x w z 8).1 ![1,1,1,0,1,0] =
    x 5 := by
  rw [idle x w z ![1,1,1,0,1,0] 6 8 (by decide) (by decide +kernel) (by decide),
    from_simple x w z ![1,1,1,0,1,0] 5 (by decide +kernel),
    idle x w z ![1,1,1,0,1,0] 2 5 (by decide) (by decide +kernel) (by decide),
    trace111010t2 x w z]
  simp +decide [val]

-- Coordinate 111010 after 10 root actions.
omit [CharP k 2] in
theorem trace111010t10 : (run x w z 10).1 ![1,1,1,0,1,0] =
    x 5 := by
  exact (idle x w z ![1,1,1,0,1,0] 8 10 (by decide) (by decide +kernel) (by decide)).trans (trace111010t8 x w z)

-- Coordinate 111010 after 16 root actions.
omit [CharP k 2] in
theorem trace111010t16 : (run x w z 16).1 ![1,1,1,0,1,0] =
    x 5 := by
  exact (idle x w z ![1,1,1,0,1,0] 10 16 (by decide) (by decide +kernel) (by decide)).trans (trace111010t10 x w z)

-- Coordinate 111010 after 18 root actions.
omit [CharP k 2] in
theorem trace111010t18 : (run x w z 18).1 ![1,1,1,0,1,0] =
    x 5 := by
  exact (idle x w z ![1,1,1,0,1,0] 16 18 (by decide) (by decide +kernel) (by decide)).trans (trace111010t16 x w z)

-- Coordinate 211010 after 0 root actions.
omit [CharP k 2] in
theorem trace211010t0 : (run x w z 0).1 ![2,1,1,0,1,0] =
    X := by
  exact seed x w z

-- Coordinate 211010 after 1 root actions.
omit [CharP k 2] in
theorem trace211010t1 : (run x w z 1).1 ![2,1,1,0,1,0] =
    X := by
  exact (idle x w z ![2,1,1,0,1,0] 0 1 (by decide) (by decide +kernel) (by decide)).trans (trace211010t0 x w z)

-- Coordinate 211010 after 8 root actions.
omit [CharP k 2] in
theorem trace211010t8 : (run x w z 8).1 ![2,1,1,0,1,0] =
    X + x 6 := by
  rw [idle x w z ![2,1,1,0,1,0] 7 8 (by decide) (by decide +kernel) (by decide),
    from_simple x w z ![2,1,1,0,1,0] 6 (by decide +kernel),
    idle x w z ![2,1,1,0,1,0] 1 6 (by decide) (by decide +kernel) (by decide),
    trace211010t1 x w z]
  simp +decide [val]

-- Coordinate 211010 after 9 root actions.
omit [CharP k 2] in
theorem trace211010t9 : (run x w z 9).1 ![2,1,1,0,1,0] =
    X + x 6 := by
  exact (idle x w z ![2,1,1,0,1,0] 8 9 (by decide) (by decide +kernel) (by decide)).trans (trace211010t8 x w z)

-- Coordinate 211010 after 16 root actions.
omit [CharP k 2] in
theorem trace211010t16 : (run x w z 16).1 ![2,1,1,0,1,0] =
    X + x 6 := by
  exact (idle x w z ![2,1,1,0,1,0] 9 16 (by decide) (by decide +kernel) (by decide)).trans (trace211010t9 x w z)

-- Coordinate 211010 after 17 root actions.
omit [CharP k 2] in
theorem trace211010t17 : (run x w z 17).1 ![2,1,1,0,1,0] =
    X + x 6 := by
  exact (idle x w z ![2,1,1,0,1,0] 16 17 (by decide) (by decide +kernel) (by decide)).trans (trace211010t16 x w z)


end ETS.Chain
