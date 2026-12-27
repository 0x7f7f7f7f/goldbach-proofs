import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.WindowTranslate

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.

/-! A position-independent discrepancy for coefficient boxes.
The outer and inner estimates include the rounding error of the two endpoints. -/
noncomputable section
open Finset
open scoped Classical
namespace Quartic7.Sieve
open Supply

private def shiftedBlock (c : Quad) (Y : ℝ) := (box4 Y).image fun x => x + c

private lemma mem_block {c x : Quad} {Y : ℝ} :
    x ∈ shiftedBlock c Y ↔ ‖x-c‖ ≤ Y := by
  simp only [shiftedBlock,mem_image,box_mem]
  exact ⟨fun ⟨z,hz,he⟩ => by rw [← he,add_sub_cancel_right]; exact hz,
    fun h => ⟨x-c,h,sub_add_cancel _ _⟩⟩

private lemma block_card (c : Quad) {Y : ℝ} (hy : 0 ≤ Y) :
    ((shiftedBlock c Y).card:ℝ) = (2*⌊Y⌋+1)^4 := by
  rw [shiftedBlock,card_image_of_injective _ (add_left_injective c),box_card hy]

private lemma fourth_gap {X Y D : ℝ} (hx : 0 ≤ X) (hd : 1 ≤ D) (hy : D ≤ Y)
    (h : |X-2*Y| ≤ 3*D) : |X^4 - (2*Y)^4| ≤ 700 * D * Y^3 := by
  have hX : X ≤ 5*Y := by linarith only [hy,(abs_le.mp h).2]
  have hY : 0 < Y := by linarith
  rw [show X^4 - (2*Y)^4 = (X-2*Y)*(X+2*Y)*(X^2+(2*Y)^2) by ring,
      abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ X+2*Y),
      abs_of_nonneg (by positivity : 0 ≤ X^2+(2*Y)^2)]
  calc
    _ ≤ (3*D)*(5*Y+2*Y)*((5*Y)^2+(2*Y)^2) := by gcongr
    _ = 609*D*Y^3 := by ring
    _ ≤ _ := by gcongr; norm_num

private lemma block_gap (c : Quad) {X Y D : ℝ} (hd : 1 ≤ D) (hy : D ≤ Y)
    (h : |X-Y| ≤ D) :
    |((shiftedBlock c X).card:ℝ) - (2*Y)^4| ≤ 700 * D * Y^3 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hx : 0 ≤ X := by linarith
  rw [block_card c hx]
  have hf : (0:ℝ) ≤ ⌊X⌋ := by exact_mod_cast Int.floor_nonneg.mpr hx
  apply fourth_gap (by positivity) hd hy
  rw [abs_le]
  constructor <;> linarith [Int.floor_le X,Int.lt_floor_add_one X]

lemma uniform_block {C Y R : ℝ} (hC : 1 ≤ C) (hr : 1 ≤ R) (hy : 700*C*R ≤ Y) (c : Quad) :
    ∃ s : Finset Quad, (∀ x : Quad, x ∈ s ↔ ‖x-c‖ ≤ Y) ∧
      Uniform C R s ((2*Y)^4) (700*C*Y^3*R) := by
  refine ⟨shiftedBlock c Y,fun _ => mem_block,?_⟩
  intro G _ _ π hπ w
  let D := C*R
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC hr
  have hd₀ : 0 ≤ D := zero_le_one.trans hd
  have hd' : D ≤ Y := by unfold D at *; linarith only [hd,hy]
  have shift (a b : ℝ) (ha : a + D ≤ b) :
      ∀ g, ∃ z, π z = g ∧ ∀ x ∈ shiftedBlock c a, x+z ∈ shiftedBlock c b := by
    intro g
    obtain ⟨z,hz,hb⟩ := hπ g
    refine ⟨z,hz,fun x hx => mem_block.mpr ?_⟩
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans ((add_le_add (mem_block.mp hx) hb).trans ha)
  have hu := (translate_card π _ _ (shift Y (Y+D) le_rfl) w).1
  have hl := (translate_card π _ _ (shift (Y-D) Y (sub_add_cancel _ _).le) w).2
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr hu
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr hl
  rw [Nat.cast_mul] at h₁ h₂
  rw [show 700*C*Y^3*R = 700*D*Y^3 by unfold D; ring]
  have h₃ := block_gap c hd hd' (X:=Y+D) (by rw [add_sub_cancel_left,abs_of_nonneg hd₀])
  have h₄ := block_gap c hd hd' (X:=Y-D) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,
    abs_of_nonneg hd₀])
  exact abs_le.mpr ⟨(abs_le.mp h₄).1.trans (sub_le_sub h₂ le_rfl),
    (sub_le_sub h₁ le_rfl).trans (abs_le.mp h₃).2⟩

end Quartic7.Sieve
