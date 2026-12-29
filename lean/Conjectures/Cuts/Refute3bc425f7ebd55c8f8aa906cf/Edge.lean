import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Sight

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open scoped Classical
noncomputable section

namespace Sight
variable {W : Width} (E : Sight W)

lemma follows {x y : ℝ} (hx : E.X x ≤ E.roof) (hy : E.Y y ≤ E.cap) :
    E.w (pt x y) ≤ E.level := by
  rw [split_pt]
  exact add_le_add hx hy

lemma Y_upper : E.Y (11026 + W.a) = E.Y W.a := by
  rw [map_add,show E.Y 11026 = 0 by simpa using E.Y_nat 11026,zero_add]

lemma Y_num : E.Y 11026 = 0 := by simpa using E.Y_nat 11026

lemma limit_zero : E.Y 1 ≤ E.cap := by rw [E.Y_zero];exact le_max_left _ _
lemma limit_a : E.Y W.a ≤ E.cap := le_max_right _ _
lemma limit_upper : E.Y (11026 + W.a) ≤ E.cap := E.Y_upper.trans_le E.limit_a
lemma limit_num : E.Y 11026 ≤ E.cap := by rw [E.Y_num];exact le_max_left _ _

def side (f : V → ℤ) (z : V) (x : ℝ) : ℤ :=
  (chosen E.w E.level f z x W.a - chosen E.w E.level f z x 1) +
  (chosen E.w E.level f z x 11026 - chosen E.w E.level f z x (11026 + W.a))

lemma side_ends (f : V → ℤ) :
    ∃ p q : ℝ, (q-p = 11026 ∨ p-q = 11025) ∧
      ∀ z x, E.X x ≤ E.roof →
        E.side f z x = if E.X x = E.roof then f (z - pt x p) - f (z - pt x q) else 0 := by
  rcases E.Y_sign with h | ⟨h,_⟩
  · refine ⟨W.a,11026 + W.a, Or.inl (by ring),?_⟩
    intro z x hx
    have eq : E.cap = 1 := by rw [cap,h];norm_num
    have hk : E.X x + 0 ≠ E.roof + E.cap := by linarith
    have he : E.X x + 1 = E.roof + E.cap ↔ E.X x = E.roof := by rw [eq, add_left_inj]
    simp only [side,chosen,split_pt,E.Y_num,E.Y_zero,E.Y_upper,h,level,hk,he,↓reduceIte]
    split <;> ring
  refine ⟨11026,1,Or.inr (by norm_num),?_⟩
  intro z x hx
  have eq : E.cap = 0 := by rw [cap,h];norm_num
  have hk : E.X x + -1 ≠ E.roof + E.cap := by linarith
  have he : E.X x + 0 = E.roof + E.cap ↔ E.X x = E.roof := by rw [eq, add_left_inj]
  simp only [side,chosen,split_pt,E.Y_num,E.Y_zero,E.Y_upper,h,level,hk,he,↓reduceIte]
  split <;> ring

end Sight

namespace Board

variable {I : Type} (D : Board I) (E : Sight D.w)

lemma below_left (i : I) : below E.w E.level (D.box (.inl i)) := by
  exact E.below_one (D.left i) (D.stripe i) 0 D.w.a (by linarith [D.w.pos])
    (by rw [map_zero]; exact E.X_pos.trans (le_max_right _ _)) (le_max_left _ _)

lemma below_right {i : I} (hi : i ≠ D.last) :
    below E.w E.level (D.box (.inr (.inl i))) := by
  have h := E.below_one (D.right i hi) (D.block i) D.w.a 1 (by linarith [D.w.lt])
    (le_max_left _ _) (le_max_right _ _)
  simpa only [box,D.base_other hi] using h

lemma under_box (i : Pieces I) : under E.w E.level (D.box i) := by
  have hl : E.X (66150 + D.w.a) ≤ E.roof := le_max_left _ _
  have hr : E.X (66150 + 1) ≤ E.roof := le_max_right _ _
  rcases i with i | i | i
  · exact (D.below_left E i).weak
  · by_cases hi : i = D.last
    · subst i
      rintro ⟨a,b⟩
      simp only [box,Rect.corner,D.far,Nat.cast_ofNat,D.low,D.base_last,zero_add]
      cases a <;> cases b
      · exact E.follows hr E.limit_zero
      · exact E.follows hr E.limit_a
      · exact E.follows hl E.limit_zero
      exact E.follows hl E.limit_a
    exact (D.below_right E hi).weak
  rintro ⟨a,b⟩
  simp only [box,Rect.corner,D.far,Nat.cast_ofNat]
  cases a <;> cases b
  · exact E.follows hr E.limit_upper
  · exact E.follows hr E.limit_num
  · exact E.follows hl E.limit_upper
  exact E.follows hl E.limit_num

variable [Fintype I] {T : Set V}

theorem sides_equal (ht : localSet T) (he : exactCover T D.box)
    (hg : fullGrid T) (hv : periods T ≤ E.w.ker) (z : V) :
    E.side (center T) z (66150 + D.w.a) = E.side (center T) z (66150 + 1) := by
  have e := high_balance ht he hg hv (D.under_box E) z
  simp only [Fintype.sum_sum_type, Fintype.sum_unique] at e
  rw [
    Finset.sum_eq_zero (fun i _ => (D.below_left E i).erase (center T) z),zero_add,
    Finset.sum_eq_single_of_mem D.last (Finset.mem_univ D.last)
      (fun i _ hi => (D.below_right E hi).erase (center T) z)] at e
  simp only [box,headTurn,D.far,Nat.cast_ofNat,D.low,D.base_last,zero_add] at e
  unfold Sight.side
  linarith

end Board
end
end TilingPlane
