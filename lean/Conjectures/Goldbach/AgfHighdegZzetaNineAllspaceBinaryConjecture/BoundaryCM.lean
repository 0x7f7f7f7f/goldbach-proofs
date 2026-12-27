import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BoxCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from FieldSupply, boundary inequalities in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Uniform boundary estimates for the coefficient box.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Supply


lemma cube_dif {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    x^6-y^6 ≤ 6*x^5*(x-y) := by
  have hx := hy.trans hxy
  have e : 6*x^5*(x-y)-(x^6-y^6) =
      (5*x^4+4*x^3*y+3*x^2*y^2+2*x*y^3+y^4)*(x-y)^2 := by ring
  rw [← sub_nonneg,e]
  positivity

lemma cube_loss (T D : ℕ) :
    ((box3 T).card:ℝ) - (box3 ((T-D:ℕ):ℝ)).card ≤ 12 * (2*(T:ℝ)+1)^5 * D := by
  rw [cube_card,cube_card]
  refine (cube_dif (by positivity) (by gcongr; exact Nat.sub_le _ _)).trans ?_
  have hi : (2*(T:ℝ)+1) - (2*((T-D:ℕ):ℝ)+1) ≤ 2*(D:ℝ) := by
    have hs : (T:ℝ) ≤ ((T-D:ℕ):ℝ)+D := by exact_mod_cast show T ≤ T-D+D by omega
    linarith
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 6 * (2*(T:ℝ)+1)^5)).trans
  exact le_of_eq (by ring)

theorem box_escape (T D : ℕ) (h : Triple) (hh : ‖h‖ ≤ (D:ℝ)) :
    (((box3 T).filter fun x => x+h ∉ box3 T).card:ℝ) ≤ 12 * (2*(T:ℝ)+1)^5 * D := by
  by_cases ht : D ≤ T
  · have hsub : ((box3 T).filter fun x => x+h ∉ box3 T) ⊆
        box3 T \ box3 ((T-D:ℕ):ℝ) := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨ha, fun he => hb (box_mem.mpr ?_)⟩
      apply (norm_add_le _ _).trans
      have hx' := box_mem.mp he
      rw [Nat.cast_sub ht] at hx'
      linarith
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_sdiff_of_subset (cube_subset (Nat.sub_le T D)),
      Nat.cast_sub (card_le_card (cube_subset (Nat.sub_le T D)))]
    exact cube_loss T D
  · refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [cube_card]
    have ht' : T + 1 ≤ D := by omega
    have h1 : (T:ℝ)+1 ≤ D := by exact_mod_cast ht'
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (show 2*(T:ℝ)+1 ≤ 12*D by
      linarith [Nat.cast_nonneg (α:=ℝ) D]) (show 0 ≤ (2*(T:ℝ)+1)^5 by positivity)]

end NineCM.Supply

end
end
