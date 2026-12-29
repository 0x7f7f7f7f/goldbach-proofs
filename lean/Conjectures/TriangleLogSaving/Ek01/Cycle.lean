import Conjectures.TriangleLogSaving.Ek01.Labels
import Conjectures.TriangleLogSaving.Ek01.RingPack
import Conjectures.TriangleLogSaving.Ek01.Support

open Finset Filter Real
noncomputable section
namespace EK01


variable {u v Y Z d P z : ℕ} {D : Finset ℕ}

private theorem left_size {X m x : ℕ} (hx : X ≤ x) (hm : 0 < m) :
    X ≤ 35*m*x := hx.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hm))

private theorem right_size {X m x : ℕ} (hx : X ≤ z*x) (hm : z ≤ m) :
    X ≤ 35*m*x := hx.trans (Nat.mul_le_mul_right _
      (hm.trans (Nat.le_mul_of_pos_left _ (by decide))))

set_option maxHeartbeats 900000 in
theorem valid_at (s : Scale Y Z d P) (w : Thin Y d D)
    (f : Frame (Y^2000) Z z u v) (h : Parts Y z u v D) :
    ∃ r, valid (center z u v) z u v r := by
  obtain ⟨⟨A⟩,⟨B⟩,⟨C⟩,⟨E⟩⟩ := h
  have nh := f.normal.2
  have nl := f.normal.1
  obtain ⟨oz,ou,ov⟩ := f.congruences
  have ow : Nat.ModEq Q (z+2) 5 := oz.add_right 2
  obtain ⟨_,hw,ht,hu⟩ := f.factors s
  have hp : 0 < z := f.zone
  have h3 : 0 < (3:ℕ) := by decide
  have hw' : 0 < z+2 := by omega
  have ht' := Nat.mul_pos h3 hw'
  have hu' := Nat.mul_pos hp hw'
  have h3y : 35*3 ≤ Y := (by decide : 35*3 ≤ 200).trans s.ybig
  have hi := distinct_primes s f A B C E
  have e0 := A.edge B s nh (3*(z+2)) (z*(z+2))
    (by unfold center; ring) (left_size f.ub.1 ht')
    (right_size f.vb.1 (Nat.le_mul_of_pos_right _ hw'))
  have e1 := A.edge E s nh (z+2) (z+2)
    (by unfold center fourth; ring) (left_size f.ub.1 hw') (left_size f.fourths.1 hw')
  have e2 := C.edge B s nh (z+2) (z+2) f.sum_other
    (left_size f.thirds.1 hw') (right_size f.vb.1 (by omega))
  have e3 := C.edge E s nh z 3 f.sum_last
    (left_size f.thirds.1 hp) (left_size f.fourths.1 h3)
  let r : Ring4 := ![
    ((A.label (3*(z+2)),B.label (z*(z+2))),(A.p,B.p)),
    ((A.label (z+2),E.label (z+2)),(A.p,E.p)),
    ((C.label (z+2),B.label (z+2)),(C.p,B.p)),
    ((C.label z,E.label 3),(C.p,E.p))]
  have a₀ : wt (center z u v) (r 0).1.1 = -1 :=
    A.label_good s w nl nh ou (ow.mul_left 3) ht' ht
  have b₀ : wt (center z u v) (r 0).1.2 = -1 :=
    B.label_good s w nl nh ov (oz.mul ow) hu' hu
  have b₁ : wt (center z u v) (r 1).1.2 = 0 := E.label_zero s nl nh hw' hw
  have b₂ : wt (center z u v) (r 2).1.2 = 0 := B.label_blank s w nl nh ov ow hw' hw
  have b₃ : wt (center z u v) (r 3).1.2 = 0 := E.label_zero s nl nh h3 h3y
  have q₀ : (center z u v)^11 < (r 0).2.2^16 := B.visible s nh
  refine ⟨r,make_valid f ⟨?_,rfl,rfl,hi.1,rfl,rfl,hi.2,?_,?_,?_,?_,?_⟩ ?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · rw [weight,a₀,b₀]
    norm_num
  · rw [weight,b₁,mul_zero]
  · rw [weight,b₂,mul_zero]
  · rw [weight,b₃,mul_zero]
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [weight,a₀,b₀,ite_eq_left q₀,Real.sign_of_neg (by norm_num : (-1:ℝ) < 0)]
      norm_num
    · rw [weight,b₁,mul_zero,Real.sign_zero,neg_zero,ite_self]
    · rw [weight,b₂,mul_zero,Real.sign_zero,neg_zero,ite_self]
    · rw [weight,b₃,mul_zero,Real.sign_zero,neg_zero,ite_self]
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact (A.label_mul (3*(z+2))).trans (show 35*(3*(z+2))*u = 105*(z+2)*u by ring)
    · exact A.label_mul (z+2)
    · exact C.label_mul (z+2)
    · exact C.label_mul z

end EK01
