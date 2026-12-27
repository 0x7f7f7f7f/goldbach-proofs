import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Packet
import Conjectures.TriangleLogSaving.Pb06.Master

/-!
The six probes in OW05.Light (lausegeorge) consume six distinct zero labels.
On the remaining catalogue, four other probes have disjoint supports outside
the original fifteen rows. We check both claims directly on the OW05 packet.
-/

namespace F.FourEdits
open Finset Cup Cup.PB06

def anchors : Finset ℕ := {725,678,783,538,697,60}

def demands : Finset ℕ := {0,236,269,730}

def serves (P : Finset ℕ) (i : ℕ) := P.filter fun t => mt t i

def Rule (i : ℕ) : Prop :=
  (serves anchors i).card ≤ 1 ∧
  (0 < (serves anchors i).card → tag i = 0) ∧
  ((tag i ≠ 0 ∨ 0 < (serves anchors i).card) → 0 < (serves demands i).card →
    i ∉ masterIx ∧ (serves demands i).card ≤ 1)

instance (i : ℕ) : Decidable (Rule i) := by
  unfold Rule
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch0 : (List.range 320).all (fun j => decide (Rule (0 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch320 : (List.range 320).all (fun j => decide (Rule (320 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch640 : (List.range 320).all (fun j => decide (Rule (640 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch960 : (List.range 320).all (fun j => decide (Rule (960 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch1280 : (List.range 320).all (fun j => decide (Rule (1280 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch1600 : (List.range 320).all (fun j => decide (Rule (1600 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch1920 : (List.range 320).all (fun j => decide (Rule (1920 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch2240 : (List.range 320).all (fun j => decide (Rule (2240 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch2560 : (List.range 320).all (fun j => decide (Rule (2560 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch2880 : (List.range 320).all (fun j => decide (Rule (2880 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch3200 : (List.range 320).all (fun j => decide (Rule (3200 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch3520 : (List.range 320).all (fun j => decide (Rule (3520 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch3840 : (List.range 320).all (fun j => decide (Rule (3840 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch4160 : (List.range 320).all (fun j => decide (Rule (4160 + j))) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch4480 : (List.range 297).all (fun j => decide (Rule (4480 + j))) = true := by
  decide +kernel

private theorem inSegment (start len : ℕ)
    (h : (List.range len).all (fun j => decide (Rule (start + j))) = true)
    {i : ℕ} (lo : start ≤ i) (hi : i < start + len) : Rule i := by
  rw [List.all_eq_true] at h
  have g := of_decide_eq_true (h (i - start) (List.mem_range.mpr (by omega)))
  rwa [Nat.add_sub_of_le lo] at g

set_option maxHeartbeats 1000000 in
theorem rule {i : ℕ} (hi : i < 4777) : Rule i := by
  by_cases h0 : i < 320
  · exact inSegment 0 320 batch0 (by omega) (by omega)
  by_cases h320 : i < 640
  · exact inSegment 320 320 batch320 (by omega) (by omega)
  by_cases h640 : i < 960
  · exact inSegment 640 320 batch640 (by omega) (by omega)
  by_cases h960 : i < 1280
  · exact inSegment 960 320 batch960 (by omega) (by omega)
  by_cases h1280 : i < 1600
  · exact inSegment 1280 320 batch1280 (by omega) (by omega)
  by_cases h1600 : i < 1920
  · exact inSegment 1600 320 batch1600 (by omega) (by omega)
  by_cases h1920 : i < 2240
  · exact inSegment 1920 320 batch1920 (by omega) (by omega)
  by_cases h2240 : i < 2560
  · exact inSegment 2240 320 batch2240 (by omega) (by omega)
  by_cases h2560 : i < 2880
  · exact inSegment 2560 320 batch2560 (by omega) (by omega)
  by_cases h2880 : i < 3200
  · exact inSegment 2880 320 batch2880 (by omega) (by omega)
  by_cases h3200 : i < 3520
  · exact inSegment 3200 320 batch3200 (by omega) (by omega)
  by_cases h3520 : i < 3840
  · exact inSegment 3520 320 batch3520 (by omega) (by omega)
  by_cases h3840 : i < 4160
  · exact inSegment 3840 320 batch3840 (by omega) (by omega)
  by_cases h4160 : i < 4480
  · exact inSegment 4160 320 batch4160 (by omega) (by omega)
  exact inSegment 4480 297 batch4480 (by omega) (by omega)

end F.FourEdits
