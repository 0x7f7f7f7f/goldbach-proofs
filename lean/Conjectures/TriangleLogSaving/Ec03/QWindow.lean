import Conjectures.TriangleLogSaving.Ec03.QCover
import Conjectures.TriangleLogSaving.Ec03.MertWindow

open Finset ArithmeticFunction Filter
noncomputable section
namespace EC03.Q

def cut (U j : ℕ) := U * 2^(2000*(j+2))
def boxP (U j : ℕ) := (Ioc (2^(cut U j)) (2^(cut U j*(2^2000)))).filter Nat.Prime

theorem cut_pos {U : ℕ} (hu : 1 ≤ U) (j : ℕ) : 0 < cut U j :=
  Nat.mul_pos hu (Nat.pow_pos (by decide))

theorem cut_step (U j : ℕ) : cut U (j+1) = cut U j * (2^2000) := by
  unfold cut
  rw [show (j+1)+2 = (j+2)+1 by omega, Nat.mul_succ, pow_add, mul_assoc]

theorem box_prime (U j : ℕ) : Pr (boxP U j) := fun _ h => (mem_filter.mp h).2

theorem box_mem {U j p : ℕ} (h : p ∈ boxP U j) :
    2^(cut U j) < p ∧ p ≤ 2^(cut U (j+1)) := by
  rw [cut_step]
  exact mem_Ioc.mp (mem_filter.mp h).1

theorem cut_lo {U : ℕ} (_hu : 1 ≤ U) (j : ℕ) : 20*U ≤ cut U j := by
  have he : 20 ≤ 2^(2000*(j+2)) :=
    (show 20 ≤ 2^5 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_comm]
  exact Nat.mul_le_mul_left U he

theorem box_large {U : ℕ} (hu : 1 ≤ U) (j : ℕ) : ∀ p ∈ boxP U j, 2000 ≤ p := by
  intro p hp
  have hn : 11 ≤ cut U j := (show 11 ≤ 20*U by omega).trans (cut_lo hu j)
  exact ((by decide : 2000 ≤ 2^11).trans (Nat.pow_le_pow_right (by decide) hn)).trans
    (box_mem hp).1.le

def width (j : ℕ) : ℝ := 10000 / 2^(2000*(j+2))

theorem width_nonneg (j : ℕ) : 0 ≤ width j := by
  unfold width
  positivity

theorem collision_sum {U : ℕ} (hu : 1 ≤ U) (j : ℕ) {X : Parts} (hx : Pr X) :
    (∑ p ∈ boxP U j, (p:ℝ)⁻¹ * ((collisions (2^U) X p).card:ℝ)) ≤
      2^X.card * 2^X.card * width j := by
  classical
  let W := X.powerset ×ˢ X.powerset
  let Good (z : Parts × Parts) (p : ℕ) : Prop :=
    num z.1 * p ≤ num z.2 * (2^U)^10 ∧ num z.2 ≤ num z.1 * p * (2^U)^10
  have eq (p : ℕ) : ((collisions (2^U) X p).card:ℝ) =
      ∑ z ∈ W, if Good z p then (1:ℝ) else 0 := by
    rw [sum_boole]
    rfl
  simp_rw [eq, Finset.mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s := W) (g := fun _ => width j) (fun z hz => ?_)).trans_eq ?_
  · obtain ⟨ha,hb⟩ := mem_product.mp hz
    have h := window_upper (cut U j) U (cut_pos hu j) hu (num z.1) (num z.2)
      (hx.sub (mem_powerset.mp ha)).pos (hx.sub (mem_powerset.mp hb)).pos
    simp only [mul_ite,mul_one,mul_zero, ← Finset.sum_filter]
    refine h.trans_eq ?_
    rw [width,cut,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hu' : 0 < (U:ℝ) := Nat.cast_pos.mpr hu
    field_simp
  · simp only [sum_const, nsmul_eq_mul, W, card_product,card_powerset,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

end EC03.Q
