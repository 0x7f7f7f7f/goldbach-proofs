import Conjectures.TriangleLogSaving.Oe01.Pairs

/- SPDX-License-Identifier: Apache-2.0
The pair certificate uses the verified quick test adapted from Jr11.Pairs.
Subdivide its finite checks for kernel evaluation. -/

namespace OEFrame
set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow0 : ∀ z : Fin 6, pairRow (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow1 : ∀ z : Fin 6, pairRow (6 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow2 : ∀ z : Fin 6, pairRow (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow3 : ∀ z : Fin 6, pairRow (18 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow4 : ∀ z : Fin 6, pairRow (24 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow5 : ∀ z : Fin 6, pairRow (30 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow6 : ∀ z : Fin 6, pairRow (36 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow7 : ∀ z : Fin 6, pairRow (42 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow8 : ∀ z : Fin 7, pairRow (48 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow9 : ∀ z : Fin 7, pairRow (55 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow10 : ∀ z : Fin 8, pairRow (62 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow11 : ∀ z : Fin 8, pairRow (70 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow12 : ∀ z : Fin 9, pairRow (78 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow13 : ∀ z : Fin 10, pairRow (87 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow14 : ∀ z : Fin 11, pairRow (97 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow15 : ∀ z : Fin 13, pairRow (108 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow16 : ∀ z : Fin 16, pairRow (121 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow17 : ∀ z : Fin 19, pairRow (137 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow18 : ∀ z : Fin 15, pairRow (156 + z.val) = true := by decide +kernel

lemma passRow {i : ℕ} (hi : i < 171) : pairRow i = true := by
  by_cases h0 : i < 6
  · have h : pairRow (0 + (i - 0)) = true := passRow0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 12
  · have h : pairRow (6 + (i - 6)) = true := passRow1 ⟨i - 6, by omega⟩
    rwa [show 6 + (i - 6) = i by omega] at h
  by_cases h2 : i < 18
  · have h : pairRow (12 + (i - 12)) = true := passRow2 ⟨i - 12, by omega⟩
    rwa [show 12 + (i - 12) = i by omega] at h
  by_cases h3 : i < 24
  · have h : pairRow (18 + (i - 18)) = true := passRow3 ⟨i - 18, by omega⟩
    rwa [show 18 + (i - 18) = i by omega] at h
  by_cases h4 : i < 30
  · have h : pairRow (24 + (i - 24)) = true := passRow4 ⟨i - 24, by omega⟩
    rwa [show 24 + (i - 24) = i by omega] at h
  by_cases h5 : i < 36
  · have h : pairRow (30 + (i - 30)) = true := passRow5 ⟨i - 30, by omega⟩
    rwa [show 30 + (i - 30) = i by omega] at h
  by_cases h6 : i < 42
  · have h : pairRow (36 + (i - 36)) = true := passRow6 ⟨i - 36, by omega⟩
    rwa [show 36 + (i - 36) = i by omega] at h
  by_cases h7 : i < 48
  · have h : pairRow (42 + (i - 42)) = true := passRow7 ⟨i - 42, by omega⟩
    rwa [show 42 + (i - 42) = i by omega] at h
  by_cases h8 : i < 55
  · have h : pairRow (48 + (i - 48)) = true := passRow8 ⟨i - 48, by omega⟩
    rwa [show 48 + (i - 48) = i by omega] at h
  by_cases h9 : i < 62
  · have h : pairRow (55 + (i - 55)) = true := passRow9 ⟨i - 55, by omega⟩
    rwa [show 55 + (i - 55) = i by omega] at h
  by_cases h10 : i < 70
  · have h : pairRow (62 + (i - 62)) = true := passRow10 ⟨i - 62, by omega⟩
    rwa [show 62 + (i - 62) = i by omega] at h
  by_cases h11 : i < 78
  · have h : pairRow (70 + (i - 70)) = true := passRow11 ⟨i - 70, by omega⟩
    rwa [show 70 + (i - 70) = i by omega] at h
  by_cases h12 : i < 87
  · have h : pairRow (78 + (i - 78)) = true := passRow12 ⟨i - 78, by omega⟩
    rwa [show 78 + (i - 78) = i by omega] at h
  by_cases h13 : i < 97
  · have h : pairRow (87 + (i - 87)) = true := passRow13 ⟨i - 87, by omega⟩
    rwa [show 87 + (i - 87) = i by omega] at h
  by_cases h14 : i < 108
  · have h : pairRow (97 + (i - 97)) = true := passRow14 ⟨i - 97, by omega⟩
    rwa [show 97 + (i - 97) = i by omega] at h
  by_cases h15 : i < 121
  · have h : pairRow (108 + (i - 108)) = true := passRow15 ⟨i - 108, by omega⟩
    rwa [show 108 + (i - 108) = i by omega] at h
  by_cases h16 : i < 137
  · have h : pairRow (121 + (i - 121)) = true := passRow16 ⟨i - 121, by omega⟩
    rwa [show 121 + (i - 121) = i by omega] at h
  by_cases h17 : i < 156
  · have h : pairRow (137 + (i - 137)) = true := passRow17 ⟨i - 137, by omega⟩
    rwa [show 137 + (i - 137) = i by omega] at h
  have h : pairRow (156 + (i - 156)) = true := passRow18 ⟨i - 156, by omega⟩
  rwa [show 156 + (i - 156) = i by omega] at h


lemma verifiedPairs : PairsChecked := fun hi => passRow hi

end OEFrame
