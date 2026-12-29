import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.CartanTrack

noncomputable section
open scoped Classical
namespace ETS
namespace Chain

variable {k : Type} [Field k] (x w z : Vec k)

def diag (i : ℕ) : Pol k :=
  val x w z i * (((pair (root i) 3 : Pol k) * (if 0 < i then x 0 else 0)) +
    (pair (root i) 5 : Pol k) * (if 16 < i then z 0 else 0)) +
    val x w z i ^ 2 * (if negative (-(root i)) then 1 else 0)

private theorem torus_pairing {i : ℕ} (hi : i ≤ 24) :
    (∑ j, (pair (root i) j : Pol k) * (run x w z i).2 j) =
      (pair (root i) 3 : Pol k) * (if 0 < i then x 0 else 0) +
      (pair (root i) 5 : Pol k) * (if 16 < i then z 0 else 0) := by
  simp only [run_torus x w z hi, Fin.sum_univ_succ]
  norm_num

theorem self_step (i : ℕ) (hi : i < 24) :
    (run x w z (i+1)).1 (root i) = (run x w z i).1 (root i) + diag x w z i := by
  have hzero : ¬rt 0 := by simp [rt]
  have hneg : ht (-(root i)) < 0 := by
    have h := ht_root hi
    rw [show ht (-(root i)) = -ht (root i) by simp [ht]]
    exact neg_neg_of_pos h
  rw [run, applyOne]
  simp only [sub_self, ite_eq_right hzero, add_zero, ite_true,
    torus_pairing x w z hi.le, run_negative x w z hi.le hneg, diag]

private theorem cast_times_ite [CharP k 2] (r : ℤ) (P : Prop) [Decidable P] (p : Pol k) :
    (r : Pol k) * (if P then p else 0) = if P ∧ r % 2 ≠ 0 then p else 0 := by
  have hc : (r : Pol k) = ((r % 2 : ℤ) : Pol k) := CharP.intCast_eq_intCast_mod (Pol k) 2
  by_cases hr : r % 2 = 0
  · simp [hc, hr]
  · have hr' : r % 2 = 1 := by omega
    simp [hc, hr']

theorem diag_val [CharP k 2] (i : ℕ) (hi : i < 24) :
    diag x w z i = val x w z i *
      ((if 0 < i ∧ (pair (root i) 3) % 2 ≠ 0 then x 0 else 0) +
       (if 16 < i ∧ (pair (root i) 5) % 2 ≠ 0 then z 0 else 0)) +
      val x w z i ^ 2 * (if i = 0 ∨ i = 16 then 1 else 0) := by
  simp only [diag, cast_times_ite, negative_neg_root hi]

end Chain
end ETS
