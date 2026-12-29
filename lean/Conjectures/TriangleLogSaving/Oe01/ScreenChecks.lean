import Conjectures.TriangleLogSaving.Oe01.Screen

/- SPDX-License-Identifier: Apache-2.0
The numerical checks are split into small intervals to limit memory
while normalizing the finite branching tests in the kernel. -/
namespace OEFrame

def acceptedAt (p q : ℕ) :=
  decide (q < p ∨ p = 0) || screen (board p q)

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile0_0 : ∀ z : Fin 4, acceptedAt 0 (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile0_4 : ∀ z : Fin 4, acceptedAt 0 (4 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile0_8 : ∀ z : Fin 4, acceptedAt 0 (8 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile0_12 : ∀ z : Fin 4, acceptedAt 0 (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile0_16 : ∀ z : Fin 4, acceptedAt 0 (16 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile0_20 : ∀ z : Fin 4, acceptedAt 0 (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile0_24 : ∀ z : Fin 4, acceptedAt 0 (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe0 : safeRow 0 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 0 j = true
  by_cases hb : j < 0
  · simp [acceptedAt,hb]
  by_cases e0 : j < 4
  · have t : acceptedAt 0 (0 + (j - 0)) = true :=
      tile0_0 ⟨j - 0,by omega⟩
    rwa [show 0 + (j - 0) = j by omega] at t
  by_cases e4 : j < 8
  · have t : acceptedAt 0 (4 + (j - 4)) = true :=
      tile0_4 ⟨j - 4,by omega⟩
    rwa [show 4 + (j - 4) = j by omega] at t
  by_cases e8 : j < 12
  · have t : acceptedAt 0 (8 + (j - 8)) = true :=
      tile0_8 ⟨j - 8,by omega⟩
    rwa [show 8 + (j - 8) = j by omega] at t
  by_cases e12 : j < 16
  · have t : acceptedAt 0 (12 + (j - 12)) = true :=
      tile0_12 ⟨j - 12,by omega⟩
    rwa [show 12 + (j - 12) = j by omega] at t
  by_cases e16 : j < 20
  · have t : acceptedAt 0 (16 + (j - 16)) = true :=
      tile0_16 ⟨j - 16,by omega⟩
    rwa [show 16 + (j - 16) = j by omega] at t
  by_cases e20 : j < 24
  · have t : acceptedAt 0 (20 + (j - 20)) = true :=
      tile0_20 ⟨j - 20,by omega⟩
    rwa [show 20 + (j - 20) = j by omega] at t
  have t : acceptedAt 0 (24 + (j - 24)) = true :=
    tile0_24 ⟨j - 24,by omega⟩
  rwa [show 24 + (j - 24) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile1_1 : ∀ z : Fin 4, acceptedAt 1 (1 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile1_5 : ∀ z : Fin 4, acceptedAt 1 (5 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile1_9 : ∀ z : Fin 4, acceptedAt 1 (9 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile1_13 : ∀ z : Fin 4, acceptedAt 1 (13 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile1_17 : ∀ z : Fin 4, acceptedAt 1 (17 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile1_21 : ∀ z : Fin 4, acceptedAt 1 (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile1_25 : ∀ z : Fin 3, acceptedAt 1 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe1 : safeRow 1 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 1 j = true
  by_cases hb : j < 1
  · simp [acceptedAt,hb]
  by_cases e1 : j < 5
  · have t : acceptedAt 1 (1 + (j - 1)) = true :=
      tile1_1 ⟨j - 1,by omega⟩
    rwa [show 1 + (j - 1) = j by omega] at t
  by_cases e5 : j < 9
  · have t : acceptedAt 1 (5 + (j - 5)) = true :=
      tile1_5 ⟨j - 5,by omega⟩
    rwa [show 5 + (j - 5) = j by omega] at t
  by_cases e9 : j < 13
  · have t : acceptedAt 1 (9 + (j - 9)) = true :=
      tile1_9 ⟨j - 9,by omega⟩
    rwa [show 9 + (j - 9) = j by omega] at t
  by_cases e13 : j < 17
  · have t : acceptedAt 1 (13 + (j - 13)) = true :=
      tile1_13 ⟨j - 13,by omega⟩
    rwa [show 13 + (j - 13) = j by omega] at t
  by_cases e17 : j < 21
  · have t : acceptedAt 1 (17 + (j - 17)) = true :=
      tile1_17 ⟨j - 17,by omega⟩
    rwa [show 17 + (j - 17) = j by omega] at t
  by_cases e21 : j < 25
  · have t : acceptedAt 1 (21 + (j - 21)) = true :=
      tile1_21 ⟨j - 21,by omega⟩
    rwa [show 21 + (j - 21) = j by omega] at t
  have t : acceptedAt 1 (25 + (j - 25)) = true :=
    tile1_25 ⟨j - 25,by omega⟩
  rwa [show 25 + (j - 25) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile2_2 : ∀ z : Fin 4, acceptedAt 2 (2 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile2_6 : ∀ z : Fin 4, acceptedAt 2 (6 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile2_10 : ∀ z : Fin 4, acceptedAt 2 (10 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile2_14 : ∀ z : Fin 4, acceptedAt 2 (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile2_18 : ∀ z : Fin 4, acceptedAt 2 (18 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile2_22 : ∀ z : Fin 4, acceptedAt 2 (22 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile2_26 : ∀ z : Fin 2, acceptedAt 2 (26 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe2 : safeRow 2 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 2 j = true
  by_cases hb : j < 2
  · simp [acceptedAt,hb]
  by_cases e2 : j < 6
  · have t : acceptedAt 2 (2 + (j - 2)) = true :=
      tile2_2 ⟨j - 2,by omega⟩
    rwa [show 2 + (j - 2) = j by omega] at t
  by_cases e6 : j < 10
  · have t : acceptedAt 2 (6 + (j - 6)) = true :=
      tile2_6 ⟨j - 6,by omega⟩
    rwa [show 6 + (j - 6) = j by omega] at t
  by_cases e10 : j < 14
  · have t : acceptedAt 2 (10 + (j - 10)) = true :=
      tile2_10 ⟨j - 10,by omega⟩
    rwa [show 10 + (j - 10) = j by omega] at t
  by_cases e14 : j < 18
  · have t : acceptedAt 2 (14 + (j - 14)) = true :=
      tile2_14 ⟨j - 14,by omega⟩
    rwa [show 14 + (j - 14) = j by omega] at t
  by_cases e18 : j < 22
  · have t : acceptedAt 2 (18 + (j - 18)) = true :=
      tile2_18 ⟨j - 18,by omega⟩
    rwa [show 18 + (j - 18) = j by omega] at t
  by_cases e22 : j < 26
  · have t : acceptedAt 2 (22 + (j - 22)) = true :=
      tile2_22 ⟨j - 22,by omega⟩
    rwa [show 22 + (j - 22) = j by omega] at t
  have t : acceptedAt 2 (26 + (j - 26)) = true :=
    tile2_26 ⟨j - 26,by omega⟩
  rwa [show 26 + (j - 26) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile3_3 : ∀ z : Fin 4, acceptedAt 3 (3 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile3_7 : ∀ z : Fin 4, acceptedAt 3 (7 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile3_11 : ∀ z : Fin 4, acceptedAt 3 (11 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile3_15 : ∀ z : Fin 4, acceptedAt 3 (15 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile3_19 : ∀ z : Fin 4, acceptedAt 3 (19 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile3_23 : ∀ z : Fin 4, acceptedAt 3 (23 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile3_27 : ∀ z : Fin 1, acceptedAt 3 (27 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe3 : safeRow 3 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 3 j = true
  by_cases hb : j < 3
  · simp [acceptedAt,hb]
  by_cases e3 : j < 7
  · have t : acceptedAt 3 (3 + (j - 3)) = true :=
      tile3_3 ⟨j - 3,by omega⟩
    rwa [show 3 + (j - 3) = j by omega] at t
  by_cases e7 : j < 11
  · have t : acceptedAt 3 (7 + (j - 7)) = true :=
      tile3_7 ⟨j - 7,by omega⟩
    rwa [show 7 + (j - 7) = j by omega] at t
  by_cases e11 : j < 15
  · have t : acceptedAt 3 (11 + (j - 11)) = true :=
      tile3_11 ⟨j - 11,by omega⟩
    rwa [show 11 + (j - 11) = j by omega] at t
  by_cases e15 : j < 19
  · have t : acceptedAt 3 (15 + (j - 15)) = true :=
      tile3_15 ⟨j - 15,by omega⟩
    rwa [show 15 + (j - 15) = j by omega] at t
  by_cases e19 : j < 23
  · have t : acceptedAt 3 (19 + (j - 19)) = true :=
      tile3_19 ⟨j - 19,by omega⟩
    rwa [show 19 + (j - 19) = j by omega] at t
  by_cases e23 : j < 27
  · have t : acceptedAt 3 (23 + (j - 23)) = true :=
      tile3_23 ⟨j - 23,by omega⟩
    rwa [show 23 + (j - 23) = j by omega] at t
  have t : acceptedAt 3 (27 + (j - 27)) = true :=
    tile3_27 ⟨j - 27,by omega⟩
  rwa [show 27 + (j - 27) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile4_4 : ∀ z : Fin 4, acceptedAt 4 (4 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile4_8 : ∀ z : Fin 4, acceptedAt 4 (8 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile4_12 : ∀ z : Fin 4, acceptedAt 4 (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile4_16 : ∀ z : Fin 4, acceptedAt 4 (16 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile4_20 : ∀ z : Fin 4, acceptedAt 4 (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile4_24 : ∀ z : Fin 4, acceptedAt 4 (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe4 : safeRow 4 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 4 j = true
  by_cases hb : j < 4
  · simp [acceptedAt,hb]
  by_cases e4 : j < 8
  · have t : acceptedAt 4 (4 + (j - 4)) = true :=
      tile4_4 ⟨j - 4,by omega⟩
    rwa [show 4 + (j - 4) = j by omega] at t
  by_cases e8 : j < 12
  · have t : acceptedAt 4 (8 + (j - 8)) = true :=
      tile4_8 ⟨j - 8,by omega⟩
    rwa [show 8 + (j - 8) = j by omega] at t
  by_cases e12 : j < 16
  · have t : acceptedAt 4 (12 + (j - 12)) = true :=
      tile4_12 ⟨j - 12,by omega⟩
    rwa [show 12 + (j - 12) = j by omega] at t
  by_cases e16 : j < 20
  · have t : acceptedAt 4 (16 + (j - 16)) = true :=
      tile4_16 ⟨j - 16,by omega⟩
    rwa [show 16 + (j - 16) = j by omega] at t
  by_cases e20 : j < 24
  · have t : acceptedAt 4 (20 + (j - 20)) = true :=
      tile4_20 ⟨j - 20,by omega⟩
    rwa [show 20 + (j - 20) = j by omega] at t
  have t : acceptedAt 4 (24 + (j - 24)) = true :=
    tile4_24 ⟨j - 24,by omega⟩
  rwa [show 24 + (j - 24) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile5_5 : ∀ z : Fin 4, acceptedAt 5 (5 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile5_9 : ∀ z : Fin 4, acceptedAt 5 (9 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile5_13 : ∀ z : Fin 4, acceptedAt 5 (13 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile5_17 : ∀ z : Fin 4, acceptedAt 5 (17 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile5_21 : ∀ z : Fin 4, acceptedAt 5 (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile5_25 : ∀ z : Fin 3, acceptedAt 5 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe5 : safeRow 5 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 5 j = true
  by_cases hb : j < 5
  · simp [acceptedAt,hb]
  by_cases e5 : j < 9
  · have t : acceptedAt 5 (5 + (j - 5)) = true :=
      tile5_5 ⟨j - 5,by omega⟩
    rwa [show 5 + (j - 5) = j by omega] at t
  by_cases e9 : j < 13
  · have t : acceptedAt 5 (9 + (j - 9)) = true :=
      tile5_9 ⟨j - 9,by omega⟩
    rwa [show 9 + (j - 9) = j by omega] at t
  by_cases e13 : j < 17
  · have t : acceptedAt 5 (13 + (j - 13)) = true :=
      tile5_13 ⟨j - 13,by omega⟩
    rwa [show 13 + (j - 13) = j by omega] at t
  by_cases e17 : j < 21
  · have t : acceptedAt 5 (17 + (j - 17)) = true :=
      tile5_17 ⟨j - 17,by omega⟩
    rwa [show 17 + (j - 17) = j by omega] at t
  by_cases e21 : j < 25
  · have t : acceptedAt 5 (21 + (j - 21)) = true :=
      tile5_21 ⟨j - 21,by omega⟩
    rwa [show 21 + (j - 21) = j by omega] at t
  have t : acceptedAt 5 (25 + (j - 25)) = true :=
    tile5_25 ⟨j - 25,by omega⟩
  rwa [show 25 + (j - 25) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile6_6 : ∀ z : Fin 4, acceptedAt 6 (6 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile6_10 : ∀ z : Fin 4, acceptedAt 6 (10 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile6_14 : ∀ z : Fin 4, acceptedAt 6 (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile6_18 : ∀ z : Fin 4, acceptedAt 6 (18 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile6_22 : ∀ z : Fin 4, acceptedAt 6 (22 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile6_26 : ∀ z : Fin 2, acceptedAt 6 (26 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe6 : safeRow 6 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 6 j = true
  by_cases hb : j < 6
  · simp [acceptedAt,hb]
  by_cases e6 : j < 10
  · have t : acceptedAt 6 (6 + (j - 6)) = true :=
      tile6_6 ⟨j - 6,by omega⟩
    rwa [show 6 + (j - 6) = j by omega] at t
  by_cases e10 : j < 14
  · have t : acceptedAt 6 (10 + (j - 10)) = true :=
      tile6_10 ⟨j - 10,by omega⟩
    rwa [show 10 + (j - 10) = j by omega] at t
  by_cases e14 : j < 18
  · have t : acceptedAt 6 (14 + (j - 14)) = true :=
      tile6_14 ⟨j - 14,by omega⟩
    rwa [show 14 + (j - 14) = j by omega] at t
  by_cases e18 : j < 22
  · have t : acceptedAt 6 (18 + (j - 18)) = true :=
      tile6_18 ⟨j - 18,by omega⟩
    rwa [show 18 + (j - 18) = j by omega] at t
  by_cases e22 : j < 26
  · have t : acceptedAt 6 (22 + (j - 22)) = true :=
      tile6_22 ⟨j - 22,by omega⟩
    rwa [show 22 + (j - 22) = j by omega] at t
  have t : acceptedAt 6 (26 + (j - 26)) = true :=
    tile6_26 ⟨j - 26,by omega⟩
  rwa [show 26 + (j - 26) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile7_7 : ∀ z : Fin 4, acceptedAt 7 (7 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile7_11 : ∀ z : Fin 4, acceptedAt 7 (11 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile7_15 : ∀ z : Fin 4, acceptedAt 7 (15 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile7_19 : ∀ z : Fin 4, acceptedAt 7 (19 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile7_23 : ∀ z : Fin 4, acceptedAt 7 (23 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile7_27 : ∀ z : Fin 1, acceptedAt 7 (27 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe7 : safeRow 7 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 7 j = true
  by_cases hb : j < 7
  · simp [acceptedAt,hb]
  by_cases e7 : j < 11
  · have t : acceptedAt 7 (7 + (j - 7)) = true :=
      tile7_7 ⟨j - 7,by omega⟩
    rwa [show 7 + (j - 7) = j by omega] at t
  by_cases e11 : j < 15
  · have t : acceptedAt 7 (11 + (j - 11)) = true :=
      tile7_11 ⟨j - 11,by omega⟩
    rwa [show 11 + (j - 11) = j by omega] at t
  by_cases e15 : j < 19
  · have t : acceptedAt 7 (15 + (j - 15)) = true :=
      tile7_15 ⟨j - 15,by omega⟩
    rwa [show 15 + (j - 15) = j by omega] at t
  by_cases e19 : j < 23
  · have t : acceptedAt 7 (19 + (j - 19)) = true :=
      tile7_19 ⟨j - 19,by omega⟩
    rwa [show 19 + (j - 19) = j by omega] at t
  by_cases e23 : j < 27
  · have t : acceptedAt 7 (23 + (j - 23)) = true :=
      tile7_23 ⟨j - 23,by omega⟩
    rwa [show 23 + (j - 23) = j by omega] at t
  have t : acceptedAt 7 (27 + (j - 27)) = true :=
    tile7_27 ⟨j - 27,by omega⟩
  rwa [show 27 + (j - 27) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile8_8 : ∀ z : Fin 4, acceptedAt 8 (8 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile8_12 : ∀ z : Fin 4, acceptedAt 8 (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile8_16 : ∀ z : Fin 4, acceptedAt 8 (16 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile8_20 : ∀ z : Fin 4, acceptedAt 8 (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile8_24 : ∀ z : Fin 4, acceptedAt 8 (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe8 : safeRow 8 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 8 j = true
  by_cases hb : j < 8
  · simp [acceptedAt,hb]
  by_cases e8 : j < 12
  · have t : acceptedAt 8 (8 + (j - 8)) = true :=
      tile8_8 ⟨j - 8,by omega⟩
    rwa [show 8 + (j - 8) = j by omega] at t
  by_cases e12 : j < 16
  · have t : acceptedAt 8 (12 + (j - 12)) = true :=
      tile8_12 ⟨j - 12,by omega⟩
    rwa [show 12 + (j - 12) = j by omega] at t
  by_cases e16 : j < 20
  · have t : acceptedAt 8 (16 + (j - 16)) = true :=
      tile8_16 ⟨j - 16,by omega⟩
    rwa [show 16 + (j - 16) = j by omega] at t
  by_cases e20 : j < 24
  · have t : acceptedAt 8 (20 + (j - 20)) = true :=
      tile8_20 ⟨j - 20,by omega⟩
    rwa [show 20 + (j - 20) = j by omega] at t
  have t : acceptedAt 8 (24 + (j - 24)) = true :=
    tile8_24 ⟨j - 24,by omega⟩
  rwa [show 24 + (j - 24) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile9_9 : ∀ z : Fin 4, acceptedAt 9 (9 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile9_13 : ∀ z : Fin 4, acceptedAt 9 (13 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile9_17 : ∀ z : Fin 4, acceptedAt 9 (17 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile9_21 : ∀ z : Fin 4, acceptedAt 9 (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile9_25 : ∀ z : Fin 3, acceptedAt 9 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe9 : safeRow 9 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 9 j = true
  by_cases hb : j < 9
  · simp [acceptedAt,hb]
  by_cases e9 : j < 13
  · have t : acceptedAt 9 (9 + (j - 9)) = true :=
      tile9_9 ⟨j - 9,by omega⟩
    rwa [show 9 + (j - 9) = j by omega] at t
  by_cases e13 : j < 17
  · have t : acceptedAt 9 (13 + (j - 13)) = true :=
      tile9_13 ⟨j - 13,by omega⟩
    rwa [show 13 + (j - 13) = j by omega] at t
  by_cases e17 : j < 21
  · have t : acceptedAt 9 (17 + (j - 17)) = true :=
      tile9_17 ⟨j - 17,by omega⟩
    rwa [show 17 + (j - 17) = j by omega] at t
  by_cases e21 : j < 25
  · have t : acceptedAt 9 (21 + (j - 21)) = true :=
      tile9_21 ⟨j - 21,by omega⟩
    rwa [show 21 + (j - 21) = j by omega] at t
  have t : acceptedAt 9 (25 + (j - 25)) = true :=
    tile9_25 ⟨j - 25,by omega⟩
  rwa [show 25 + (j - 25) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_10 : ∀ z : Fin 1, acceptedAt 10 (10 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_11 : ∀ z : Fin 1, acceptedAt 10 (11 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_12 : ∀ z : Fin 1, acceptedAt 10 (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_13 : ∀ z : Fin 1, acceptedAt 10 (13 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_14 : ∀ z : Fin 1, acceptedAt 10 (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_15 : ∀ z : Fin 1, acceptedAt 10 (15 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_16 : ∀ z : Fin 1, acceptedAt 10 (16 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_17 : ∀ z : Fin 1, acceptedAt 10 (17 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_18 : ∀ z : Fin 1, acceptedAt 10 (18 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_19 : ∀ z : Fin 1, acceptedAt 10 (19 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_20 : ∀ z : Fin 1, acceptedAt 10 (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_21 : ∀ z : Fin 1, acceptedAt 10 (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_22 : ∀ z : Fin 1, acceptedAt 10 (22 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_23 : ∀ z : Fin 1, acceptedAt 10 (23 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_24 : ∀ z : Fin 1, acceptedAt 10 (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_25 : ∀ z : Fin 1, acceptedAt 10 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_26 : ∀ z : Fin 1, acceptedAt 10 (26 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile10_27 : ∀ z : Fin 1, acceptedAt 10 (27 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe10 : safeRow 10 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 10 j = true
  by_cases hb : j < 10
  · simp [acceptedAt,hb]
  by_cases e10 : j < 11
  · have t : acceptedAt 10 (10 + (j - 10)) = true :=
      tile10_10 ⟨j - 10,by omega⟩
    rwa [show 10 + (j - 10) = j by omega] at t
  by_cases e11 : j < 12
  · have t : acceptedAt 10 (11 + (j - 11)) = true :=
      tile10_11 ⟨j - 11,by omega⟩
    rwa [show 11 + (j - 11) = j by omega] at t
  by_cases e12 : j < 13
  · have t : acceptedAt 10 (12 + (j - 12)) = true :=
      tile10_12 ⟨j - 12,by omega⟩
    rwa [show 12 + (j - 12) = j by omega] at t
  by_cases e13 : j < 14
  · have t : acceptedAt 10 (13 + (j - 13)) = true :=
      tile10_13 ⟨j - 13,by omega⟩
    rwa [show 13 + (j - 13) = j by omega] at t
  by_cases e14 : j < 15
  · have t : acceptedAt 10 (14 + (j - 14)) = true :=
      tile10_14 ⟨j - 14,by omega⟩
    rwa [show 14 + (j - 14) = j by omega] at t
  by_cases e15 : j < 16
  · have t : acceptedAt 10 (15 + (j - 15)) = true :=
      tile10_15 ⟨j - 15,by omega⟩
    rwa [show 15 + (j - 15) = j by omega] at t
  by_cases e16 : j < 17
  · have t : acceptedAt 10 (16 + (j - 16)) = true :=
      tile10_16 ⟨j - 16,by omega⟩
    rwa [show 16 + (j - 16) = j by omega] at t
  by_cases e17 : j < 18
  · have t : acceptedAt 10 (17 + (j - 17)) = true :=
      tile10_17 ⟨j - 17,by omega⟩
    rwa [show 17 + (j - 17) = j by omega] at t
  by_cases e18 : j < 19
  · have t : acceptedAt 10 (18 + (j - 18)) = true :=
      tile10_18 ⟨j - 18,by omega⟩
    rwa [show 18 + (j - 18) = j by omega] at t
  by_cases e19 : j < 20
  · have t : acceptedAt 10 (19 + (j - 19)) = true :=
      tile10_19 ⟨j - 19,by omega⟩
    rwa [show 19 + (j - 19) = j by omega] at t
  by_cases e20 : j < 21
  · have t : acceptedAt 10 (20 + (j - 20)) = true :=
      tile10_20 ⟨j - 20,by omega⟩
    rwa [show 20 + (j - 20) = j by omega] at t
  by_cases e21 : j < 22
  · have t : acceptedAt 10 (21 + (j - 21)) = true :=
      tile10_21 ⟨j - 21,by omega⟩
    rwa [show 21 + (j - 21) = j by omega] at t
  by_cases e22 : j < 23
  · have t : acceptedAt 10 (22 + (j - 22)) = true :=
      tile10_22 ⟨j - 22,by omega⟩
    rwa [show 22 + (j - 22) = j by omega] at t
  by_cases e23 : j < 24
  · have t : acceptedAt 10 (23 + (j - 23)) = true :=
      tile10_23 ⟨j - 23,by omega⟩
    rwa [show 23 + (j - 23) = j by omega] at t
  by_cases e24 : j < 25
  · have t : acceptedAt 10 (24 + (j - 24)) = true :=
      tile10_24 ⟨j - 24,by omega⟩
    rwa [show 24 + (j - 24) = j by omega] at t
  by_cases e25 : j < 26
  · have t : acceptedAt 10 (25 + (j - 25)) = true :=
      tile10_25 ⟨j - 25,by omega⟩
    rwa [show 25 + (j - 25) = j by omega] at t
  by_cases e26 : j < 27
  · have t : acceptedAt 10 (26 + (j - 26)) = true :=
      tile10_26 ⟨j - 26,by omega⟩
    rwa [show 26 + (j - 26) = j by omega] at t
  have t : acceptedAt 10 (27 + (j - 27)) = true :=
    tile10_27 ⟨j - 27,by omega⟩
  rwa [show 27 + (j - 27) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_11 : ∀ z : Fin 1, acceptedAt 11 (11 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_12 : ∀ z : Fin 1, acceptedAt 11 (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_13 : ∀ z : Fin 1, acceptedAt 11 (13 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_14 : ∀ z : Fin 1, acceptedAt 11 (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_15 : ∀ z : Fin 1, acceptedAt 11 (15 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_16 : ∀ z : Fin 1, acceptedAt 11 (16 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_17 : ∀ z : Fin 1, acceptedAt 11 (17 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_18 : ∀ z : Fin 1, acceptedAt 11 (18 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_19 : ∀ z : Fin 1, acceptedAt 11 (19 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_20 : ∀ z : Fin 1, acceptedAt 11 (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_21 : ∀ z : Fin 1, acceptedAt 11 (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_22 : ∀ z : Fin 1, acceptedAt 11 (22 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_23 : ∀ z : Fin 1, acceptedAt 11 (23 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_24 : ∀ z : Fin 1, acceptedAt 11 (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_25 : ∀ z : Fin 1, acceptedAt 11 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_26 : ∀ z : Fin 1, acceptedAt 11 (26 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile11_27 : ∀ z : Fin 1, acceptedAt 11 (27 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe11 : safeRow 11 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 11 j = true
  by_cases hb : j < 11
  · simp [acceptedAt,hb]
  by_cases e11 : j < 12
  · have t : acceptedAt 11 (11 + (j - 11)) = true :=
      tile11_11 ⟨j - 11,by omega⟩
    rwa [show 11 + (j - 11) = j by omega] at t
  by_cases e12 : j < 13
  · have t : acceptedAt 11 (12 + (j - 12)) = true :=
      tile11_12 ⟨j - 12,by omega⟩
    rwa [show 12 + (j - 12) = j by omega] at t
  by_cases e13 : j < 14
  · have t : acceptedAt 11 (13 + (j - 13)) = true :=
      tile11_13 ⟨j - 13,by omega⟩
    rwa [show 13 + (j - 13) = j by omega] at t
  by_cases e14 : j < 15
  · have t : acceptedAt 11 (14 + (j - 14)) = true :=
      tile11_14 ⟨j - 14,by omega⟩
    rwa [show 14 + (j - 14) = j by omega] at t
  by_cases e15 : j < 16
  · have t : acceptedAt 11 (15 + (j - 15)) = true :=
      tile11_15 ⟨j - 15,by omega⟩
    rwa [show 15 + (j - 15) = j by omega] at t
  by_cases e16 : j < 17
  · have t : acceptedAt 11 (16 + (j - 16)) = true :=
      tile11_16 ⟨j - 16,by omega⟩
    rwa [show 16 + (j - 16) = j by omega] at t
  by_cases e17 : j < 18
  · have t : acceptedAt 11 (17 + (j - 17)) = true :=
      tile11_17 ⟨j - 17,by omega⟩
    rwa [show 17 + (j - 17) = j by omega] at t
  by_cases e18 : j < 19
  · have t : acceptedAt 11 (18 + (j - 18)) = true :=
      tile11_18 ⟨j - 18,by omega⟩
    rwa [show 18 + (j - 18) = j by omega] at t
  by_cases e19 : j < 20
  · have t : acceptedAt 11 (19 + (j - 19)) = true :=
      tile11_19 ⟨j - 19,by omega⟩
    rwa [show 19 + (j - 19) = j by omega] at t
  by_cases e20 : j < 21
  · have t : acceptedAt 11 (20 + (j - 20)) = true :=
      tile11_20 ⟨j - 20,by omega⟩
    rwa [show 20 + (j - 20) = j by omega] at t
  by_cases e21 : j < 22
  · have t : acceptedAt 11 (21 + (j - 21)) = true :=
      tile11_21 ⟨j - 21,by omega⟩
    rwa [show 21 + (j - 21) = j by omega] at t
  by_cases e22 : j < 23
  · have t : acceptedAt 11 (22 + (j - 22)) = true :=
      tile11_22 ⟨j - 22,by omega⟩
    rwa [show 22 + (j - 22) = j by omega] at t
  by_cases e23 : j < 24
  · have t : acceptedAt 11 (23 + (j - 23)) = true :=
      tile11_23 ⟨j - 23,by omega⟩
    rwa [show 23 + (j - 23) = j by omega] at t
  by_cases e24 : j < 25
  · have t : acceptedAt 11 (24 + (j - 24)) = true :=
      tile11_24 ⟨j - 24,by omega⟩
    rwa [show 24 + (j - 24) = j by omega] at t
  by_cases e25 : j < 26
  · have t : acceptedAt 11 (25 + (j - 25)) = true :=
      tile11_25 ⟨j - 25,by omega⟩
    rwa [show 25 + (j - 25) = j by omega] at t
  by_cases e26 : j < 27
  · have t : acceptedAt 11 (26 + (j - 26)) = true :=
      tile11_26 ⟨j - 26,by omega⟩
    rwa [show 26 + (j - 26) = j by omega] at t
  have t : acceptedAt 11 (27 + (j - 27)) = true :=
    tile11_27 ⟨j - 27,by omega⟩
  rwa [show 27 + (j - 27) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_12 : ∀ z : Fin 1, acceptedAt 12 (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_13 : ∀ z : Fin 1, acceptedAt 12 (13 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_14 : ∀ z : Fin 1, acceptedAt 12 (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_15 : ∀ z : Fin 1, acceptedAt 12 (15 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_16 : ∀ z : Fin 1, acceptedAt 12 (16 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_17 : ∀ z : Fin 1, acceptedAt 12 (17 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_18 : ∀ z : Fin 1, acceptedAt 12 (18 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_19 : ∀ z : Fin 1, acceptedAt 12 (19 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_20 : ∀ z : Fin 1, acceptedAt 12 (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_21 : ∀ z : Fin 1, acceptedAt 12 (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_22 : ∀ z : Fin 1, acceptedAt 12 (22 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_23 : ∀ z : Fin 1, acceptedAt 12 (23 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_24 : ∀ z : Fin 1, acceptedAt 12 (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_25 : ∀ z : Fin 1, acceptedAt 12 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_26 : ∀ z : Fin 1, acceptedAt 12 (26 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile12_27 : ∀ z : Fin 1, acceptedAt 12 (27 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe12 : safeRow 12 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 12 j = true
  by_cases hb : j < 12
  · simp [acceptedAt,hb]
  by_cases e12 : j < 13
  · have t : acceptedAt 12 (12 + (j - 12)) = true :=
      tile12_12 ⟨j - 12,by omega⟩
    rwa [show 12 + (j - 12) = j by omega] at t
  by_cases e13 : j < 14
  · have t : acceptedAt 12 (13 + (j - 13)) = true :=
      tile12_13 ⟨j - 13,by omega⟩
    rwa [show 13 + (j - 13) = j by omega] at t
  by_cases e14 : j < 15
  · have t : acceptedAt 12 (14 + (j - 14)) = true :=
      tile12_14 ⟨j - 14,by omega⟩
    rwa [show 14 + (j - 14) = j by omega] at t
  by_cases e15 : j < 16
  · have t : acceptedAt 12 (15 + (j - 15)) = true :=
      tile12_15 ⟨j - 15,by omega⟩
    rwa [show 15 + (j - 15) = j by omega] at t
  by_cases e16 : j < 17
  · have t : acceptedAt 12 (16 + (j - 16)) = true :=
      tile12_16 ⟨j - 16,by omega⟩
    rwa [show 16 + (j - 16) = j by omega] at t
  by_cases e17 : j < 18
  · have t : acceptedAt 12 (17 + (j - 17)) = true :=
      tile12_17 ⟨j - 17,by omega⟩
    rwa [show 17 + (j - 17) = j by omega] at t
  by_cases e18 : j < 19
  · have t : acceptedAt 12 (18 + (j - 18)) = true :=
      tile12_18 ⟨j - 18,by omega⟩
    rwa [show 18 + (j - 18) = j by omega] at t
  by_cases e19 : j < 20
  · have t : acceptedAt 12 (19 + (j - 19)) = true :=
      tile12_19 ⟨j - 19,by omega⟩
    rwa [show 19 + (j - 19) = j by omega] at t
  by_cases e20 : j < 21
  · have t : acceptedAt 12 (20 + (j - 20)) = true :=
      tile12_20 ⟨j - 20,by omega⟩
    rwa [show 20 + (j - 20) = j by omega] at t
  by_cases e21 : j < 22
  · have t : acceptedAt 12 (21 + (j - 21)) = true :=
      tile12_21 ⟨j - 21,by omega⟩
    rwa [show 21 + (j - 21) = j by omega] at t
  by_cases e22 : j < 23
  · have t : acceptedAt 12 (22 + (j - 22)) = true :=
      tile12_22 ⟨j - 22,by omega⟩
    rwa [show 22 + (j - 22) = j by omega] at t
  by_cases e23 : j < 24
  · have t : acceptedAt 12 (23 + (j - 23)) = true :=
      tile12_23 ⟨j - 23,by omega⟩
    rwa [show 23 + (j - 23) = j by omega] at t
  by_cases e24 : j < 25
  · have t : acceptedAt 12 (24 + (j - 24)) = true :=
      tile12_24 ⟨j - 24,by omega⟩
    rwa [show 24 + (j - 24) = j by omega] at t
  by_cases e25 : j < 26
  · have t : acceptedAt 12 (25 + (j - 25)) = true :=
      tile12_25 ⟨j - 25,by omega⟩
    rwa [show 25 + (j - 25) = j by omega] at t
  by_cases e26 : j < 27
  · have t : acceptedAt 12 (26 + (j - 26)) = true :=
      tile12_26 ⟨j - 26,by omega⟩
    rwa [show 26 + (j - 26) = j by omega] at t
  have t : acceptedAt 12 (27 + (j - 27)) = true :=
    tile12_27 ⟨j - 27,by omega⟩
  rwa [show 27 + (j - 27) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile13_13 : ∀ z : Fin 4, acceptedAt 13 (13 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile13_17 : ∀ z : Fin 4, acceptedAt 13 (17 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile13_21 : ∀ z : Fin 4, acceptedAt 13 (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile13_25 : ∀ z : Fin 3, acceptedAt 13 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe13 : safeRow 13 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 13 j = true
  by_cases hb : j < 13
  · simp [acceptedAt,hb]
  by_cases e13 : j < 17
  · have t : acceptedAt 13 (13 + (j - 13)) = true :=
      tile13_13 ⟨j - 13,by omega⟩
    rwa [show 13 + (j - 13) = j by omega] at t
  by_cases e17 : j < 21
  · have t : acceptedAt 13 (17 + (j - 17)) = true :=
      tile13_17 ⟨j - 17,by omega⟩
    rwa [show 17 + (j - 17) = j by omega] at t
  by_cases e21 : j < 25
  · have t : acceptedAt 13 (21 + (j - 21)) = true :=
      tile13_21 ⟨j - 21,by omega⟩
    rwa [show 21 + (j - 21) = j by omega] at t
  have t : acceptedAt 13 (25 + (j - 25)) = true :=
    tile13_25 ⟨j - 25,by omega⟩
  rwa [show 25 + (j - 25) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile14_14 : ∀ z : Fin 4, acceptedAt 14 (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile14_18 : ∀ z : Fin 4, acceptedAt 14 (18 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile14_22 : ∀ z : Fin 4, acceptedAt 14 (22 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile14_26 : ∀ z : Fin 2, acceptedAt 14 (26 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe14 : safeRow 14 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 14 j = true
  by_cases hb : j < 14
  · simp [acceptedAt,hb]
  by_cases e14 : j < 18
  · have t : acceptedAt 14 (14 + (j - 14)) = true :=
      tile14_14 ⟨j - 14,by omega⟩
    rwa [show 14 + (j - 14) = j by omega] at t
  by_cases e18 : j < 22
  · have t : acceptedAt 14 (18 + (j - 18)) = true :=
      tile14_18 ⟨j - 18,by omega⟩
    rwa [show 18 + (j - 18) = j by omega] at t
  by_cases e22 : j < 26
  · have t : acceptedAt 14 (22 + (j - 22)) = true :=
      tile14_22 ⟨j - 22,by omega⟩
    rwa [show 22 + (j - 22) = j by omega] at t
  have t : acceptedAt 14 (26 + (j - 26)) = true :=
    tile14_26 ⟨j - 26,by omega⟩
  rwa [show 26 + (j - 26) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile15_15 : ∀ z : Fin 4, acceptedAt 15 (15 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile15_19 : ∀ z : Fin 4, acceptedAt 15 (19 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile15_23 : ∀ z : Fin 4, acceptedAt 15 (23 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile15_27 : ∀ z : Fin 1, acceptedAt 15 (27 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe15 : safeRow 15 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 15 j = true
  by_cases hb : j < 15
  · simp [acceptedAt,hb]
  by_cases e15 : j < 19
  · have t : acceptedAt 15 (15 + (j - 15)) = true :=
      tile15_15 ⟨j - 15,by omega⟩
    rwa [show 15 + (j - 15) = j by omega] at t
  by_cases e19 : j < 23
  · have t : acceptedAt 15 (19 + (j - 19)) = true :=
      tile15_19 ⟨j - 19,by omega⟩
    rwa [show 19 + (j - 19) = j by omega] at t
  by_cases e23 : j < 27
  · have t : acceptedAt 15 (23 + (j - 23)) = true :=
      tile15_23 ⟨j - 23,by omega⟩
    rwa [show 23 + (j - 23) = j by omega] at t
  have t : acceptedAt 15 (27 + (j - 27)) = true :=
    tile15_27 ⟨j - 27,by omega⟩
  rwa [show 27 + (j - 27) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile16_16 : ∀ z : Fin 4, acceptedAt 16 (16 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile16_20 : ∀ z : Fin 4, acceptedAt 16 (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile16_24 : ∀ z : Fin 4, acceptedAt 16 (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe16 : safeRow 16 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 16 j = true
  by_cases hb : j < 16
  · simp [acceptedAt,hb]
  by_cases e16 : j < 20
  · have t : acceptedAt 16 (16 + (j - 16)) = true :=
      tile16_16 ⟨j - 16,by omega⟩
    rwa [show 16 + (j - 16) = j by omega] at t
  by_cases e20 : j < 24
  · have t : acceptedAt 16 (20 + (j - 20)) = true :=
      tile16_20 ⟨j - 20,by omega⟩
    rwa [show 20 + (j - 20) = j by omega] at t
  have t : acceptedAt 16 (24 + (j - 24)) = true :=
    tile16_24 ⟨j - 24,by omega⟩
  rwa [show 24 + (j - 24) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile17_17 : ∀ z : Fin 4, acceptedAt 17 (17 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile17_21 : ∀ z : Fin 4, acceptedAt 17 (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile17_25 : ∀ z : Fin 3, acceptedAt 17 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe17 : safeRow 17 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 17 j = true
  by_cases hb : j < 17
  · simp [acceptedAt,hb]
  by_cases e17 : j < 21
  · have t : acceptedAt 17 (17 + (j - 17)) = true :=
      tile17_17 ⟨j - 17,by omega⟩
    rwa [show 17 + (j - 17) = j by omega] at t
  by_cases e21 : j < 25
  · have t : acceptedAt 17 (21 + (j - 21)) = true :=
      tile17_21 ⟨j - 21,by omega⟩
    rwa [show 21 + (j - 21) = j by omega] at t
  have t : acceptedAt 17 (25 + (j - 25)) = true :=
    tile17_25 ⟨j - 25,by omega⟩
  rwa [show 25 + (j - 25) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile18_18 : ∀ z : Fin 4, acceptedAt 18 (18 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile18_22 : ∀ z : Fin 4, acceptedAt 18 (22 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile18_26 : ∀ z : Fin 2, acceptedAt 18 (26 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe18 : safeRow 18 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 18 j = true
  by_cases hb : j < 18
  · simp [acceptedAt,hb]
  by_cases e18 : j < 22
  · have t : acceptedAt 18 (18 + (j - 18)) = true :=
      tile18_18 ⟨j - 18,by omega⟩
    rwa [show 18 + (j - 18) = j by omega] at t
  by_cases e22 : j < 26
  · have t : acceptedAt 18 (22 + (j - 22)) = true :=
      tile18_22 ⟨j - 22,by omega⟩
    rwa [show 22 + (j - 22) = j by omega] at t
  have t : acceptedAt 18 (26 + (j - 26)) = true :=
    tile18_26 ⟨j - 26,by omega⟩
  rwa [show 26 + (j - 26) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile19_19 : ∀ z : Fin 4, acceptedAt 19 (19 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile19_23 : ∀ z : Fin 4, acceptedAt 19 (23 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile19_27 : ∀ z : Fin 1, acceptedAt 19 (27 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe19 : safeRow 19 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 19 j = true
  by_cases hb : j < 19
  · simp [acceptedAt,hb]
  by_cases e19 : j < 23
  · have t : acceptedAt 19 (19 + (j - 19)) = true :=
      tile19_19 ⟨j - 19,by omega⟩
    rwa [show 19 + (j - 19) = j by omega] at t
  by_cases e23 : j < 27
  · have t : acceptedAt 19 (23 + (j - 23)) = true :=
      tile19_23 ⟨j - 23,by omega⟩
    rwa [show 23 + (j - 23) = j by omega] at t
  have t : acceptedAt 19 (27 + (j - 27)) = true :=
    tile19_27 ⟨j - 27,by omega⟩
  rwa [show 27 + (j - 27) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile20_20 : ∀ z : Fin 4, acceptedAt 20 (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile20_24 : ∀ z : Fin 4, acceptedAt 20 (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe20 : safeRow 20 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 20 j = true
  by_cases hb : j < 20
  · simp [acceptedAt,hb]
  by_cases e20 : j < 24
  · have t : acceptedAt 20 (20 + (j - 20)) = true :=
      tile20_20 ⟨j - 20,by omega⟩
    rwa [show 20 + (j - 20) = j by omega] at t
  have t : acceptedAt 20 (24 + (j - 24)) = true :=
    tile20_24 ⟨j - 24,by omega⟩
  rwa [show 24 + (j - 24) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile21_21 : ∀ z : Fin 4, acceptedAt 21 (21 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile21_25 : ∀ z : Fin 3, acceptedAt 21 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe21 : safeRow 21 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 21 j = true
  by_cases hb : j < 21
  · simp [acceptedAt,hb]
  by_cases e21 : j < 25
  · have t : acceptedAt 21 (21 + (j - 21)) = true :=
      tile21_21 ⟨j - 21,by omega⟩
    rwa [show 21 + (j - 21) = j by omega] at t
  have t : acceptedAt 21 (25 + (j - 25)) = true :=
    tile21_25 ⟨j - 25,by omega⟩
  rwa [show 25 + (j - 25) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile22_22 : ∀ z : Fin 4, acceptedAt 22 (22 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile22_26 : ∀ z : Fin 2, acceptedAt 22 (26 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe22 : safeRow 22 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 22 j = true
  by_cases hb : j < 22
  · simp [acceptedAt,hb]
  by_cases e22 : j < 26
  · have t : acceptedAt 22 (22 + (j - 22)) = true :=
      tile22_22 ⟨j - 22,by omega⟩
    rwa [show 22 + (j - 22) = j by omega] at t
  have t : acceptedAt 22 (26 + (j - 26)) = true :=
    tile22_26 ⟨j - 26,by omega⟩
  rwa [show 26 + (j - 26) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile23_23 : ∀ z : Fin 4, acceptedAt 23 (23 + z.val) = true := by decide +kernel

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile23_27 : ∀ z : Fin 1, acceptedAt 23 (27 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe23 : safeRow 23 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 23 j = true
  by_cases hb : j < 23
  · simp [acceptedAt,hb]
  by_cases e23 : j < 27
  · have t : acceptedAt 23 (23 + (j - 23)) = true :=
      tile23_23 ⟨j - 23,by omega⟩
    rwa [show 23 + (j - 23) = j by omega] at t
  have t : acceptedAt 23 (27 + (j - 27)) = true :=
    tile23_27 ⟨j - 27,by omega⟩
  rwa [show 27 + (j - 27) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile24_24 : ∀ z : Fin 4, acceptedAt 24 (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe24 : safeRow 24 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 24 j = true
  by_cases hb : j < 24
  · simp [acceptedAt,hb]
  have t : acceptedAt 24 (24 + (j - 24)) = true :=
    tile24_24 ⟨j - 24,by omega⟩
  rwa [show 24 + (j - 24) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile25_25 : ∀ z : Fin 3, acceptedAt 25 (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe25 : safeRow 25 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 25 j = true
  by_cases hb : j < 25
  · simp [acceptedAt,hb]
  have t : acceptedAt 25 (25 + (j - 25)) = true :=
    tile25_25 ⟨j - 25,by omega⟩
  rwa [show 25 + (j - 25) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile26_26 : ∀ z : Fin 2, acceptedAt 26 (26 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe26 : safeRow 26 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 26 j = true
  by_cases hb : j < 26
  · simp [acceptedAt,hb]
  have t : acceptedAt 26 (26 + (j - 26)) = true :=
    tile26_26 ⟨j - 26,by omega⟩
  rwa [show 26 + (j - 26) = j by omega] at t

set_option maxHeartbeats 360000000 in
set_option maxRecDepth 32768 in
lemma tile27_27 : ∀ z : Fin 1, acceptedAt 27 (27 + z.val) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma safe27 : safeRow 27 = true := by
  apply List.all_eq_true.mpr
  intro j h
  have lt := List.mem_range.mp h
  change acceptedAt 27 j = true
  by_cases hb : j < 27
  · simp [acceptedAt,hb]
  have t : acceptedAt 27 (27 + (j - 27)) = true :=
    tile27_27 ⟨j - 27,by omega⟩
  rwa [show 27 + (j - 27) = j by omega] at t

set_option maxHeartbeats 4000000 in
lemma verifiedBoards : Screened := by
  intro i hi
  have h : i ∈ Finset.range 28 := Finset.mem_range.mpr hi
  fin_cases h
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4
  · exact safe5
  · exact safe6
  · exact safe7
  · exact safe8
  · exact safe9
  · exact safe10
  · exact safe11
  · exact safe12
  · exact safe13
  · exact safe14
  · exact safe15
  · exact safe16
  · exact safe17
  · exact safe18
  · exact safe19
  · exact safe20
  · exact safe21
  · exact safe22
  · exact safe23
  · exact safe24
  · exact safe25
  · exact safe26
  · exact safe27

end OEFrame
