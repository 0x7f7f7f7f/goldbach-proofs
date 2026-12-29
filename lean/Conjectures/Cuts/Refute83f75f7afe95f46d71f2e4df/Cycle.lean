import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Labels
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.RingPack
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Support

open Finset Filter Real
noncomputable section
namespace EG02


/-- Equality of the two products after the four row factors and column factors cancel. -/
private theorem balance (z a b c e : ℕ) :
    ((3*(3*(z+2))*a : ℕ) : ℤ)*(3*z*c : ℕ)*(3*(z+2)*e : ℕ)*(3*(z+2)*b : ℕ) -
    ((3*(z*(z+2))*b : ℕ) : ℤ)*(3*(z+2)*a : ℕ)*(3*(z+2)*c : ℕ)*(3*3*e : ℕ) = 0 := by
  push_cast
  ring

variable {u v Y Z d P z : ℕ} {D : Finset ℕ}

private theorem left_size {X m x : ℕ} (hx : X ≤ x) (hm : 0 < m) :
    X ≤ 3*m*x := hx.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hm))

private theorem right_size {X m x : ℕ} (hx : X ≤ z*x) (hm : z ≤ m) :
    X ≤ 3*m*x := hx.trans (Nat.mul_le_mul_right _
      (hm.trans (Nat.le_mul_of_pos_left _ (by decide))))

set_option maxHeartbeats 900000 in
theorem valid_at (s : Scale Y Z d P) (w : Thin Y d D)
    (f : Frame (Y^2000) Z z u v) (h : Parts Y z u v D) :
    ∃ r, valid (center z u v) z u v r := by
  obtain ⟨⟨A⟩,⟨B⟩,⟨C⟩,⟨E⟩⟩ := h
  have nh := f.normal.2
  have nl := s.dval.trans_le f.normal.1
  obtain ⟨oz,ow,ou,ov,oc,oe,_⟩ := f.parity
  obtain ⟨hz,hw,ht,hu⟩ := f.factors s
  have od : Odd 3 := by decide
  have hp : 0 < z := f.zone
  have h3 : 0 < (3:ℕ) := by decide
  have hw' : 0 < z+2 := by omega
  have ht' := Nat.mul_pos h3 hw'
  have hu' := Nat.mul_pos hp hw'
  have h3y : 3 ≤ Y := (by decide : 3 ≤ 200).trans s.ybig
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
  refine ⟨r,⟨?_,rfl,rfl,hi.1,rfl,rfl,hi.2,?_,
    A.label_good s w nl nh ou (od.mul ow) ht' ht,
    A.label_good s w nl nh ou ow hw' hw,
    C.label_zero s nl nh hw' hw,C.label_zero s nl nh hp hz,
    B.label_good s w nl nh ov (oz.mul ow) hu' hu,
    B.label_good s w nl nh ov ow hw' hw,
    E.label_zero s nl nh hw' hw,E.label_zero s nl nh h3 h3y⟩,
    balance z A.seed B.seed C.seed E.seed,?_⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨A.label_odd ou (od.mul ow),B.label_odd ov (oz.mul ow)⟩
    · exact ⟨A.label_odd ou ow,E.label_odd oe ow⟩
    · exact ⟨C.label_odd oc ow,B.label_odd ov ow⟩
    · exact ⟨C.label_odd oc oz,E.label_odd oe od⟩
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact (A.label_mul (3*(z+2))).trans (show 3*(3*(z+2))*u = 9*(z+2)*u by ring)
    · exact A.label_mul (z+2)
    · exact C.label_mul (z+2)
    · exact C.label_mul z

end EG02
