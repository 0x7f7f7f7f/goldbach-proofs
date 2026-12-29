import Conjectures.Collatz.InverseUniformGrowth.G020
import Conjectures.Collatz.InverseUniformGrowth.G037
section
 

noncomputable section
namespace MathFind.Signed

open MathFind.Bridge MathFind.Prefix Finset
open scoped Classical

theorem ones_eq (w : Word) : successes w = ones w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [successes,bit,ones,ih,Nat.add_comm]

theorem clear_output (r s : ℕ) (w : Word) :
    (2 : G r s)^w.length * output w = (numerator w : G r s) := by
  induction w with
  | nil => simp [output,numerator]
  | cons b w ih =>
    rw [List.length_cons,pow_succ (2 : G r s),mul_assoc,clear_one]
    cases b <;> simp [bit,numerator] <;> rw [← ih]
    ring

theorem cleared (r s : ℕ) (x : ℤ) (w : Word) :
    (2 : G r s)^w.length * (output w - (x : G r s)) =
      ((numerator w - 2^w.length*x : ℤ) : G r s) := by
  rw [mul_sub,clear_output]
  push_cast
  rfl

theorem cancel_dyadic (r s t : ℕ) (z : G r s) :
    (2 : G r s)^t * z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hu := two_inv t r s
    rw [mul_comm] at hu
    exact (show z = ((2 : G r s)^t)⁻¹ * (2^t*z) by rw [← mul_assoc,hu,one_mul]).trans
      (by rw [h,mul_zero])
  · intro h
    rw [h,mul_zero]

theorem top_hit (j : ℕ) (x : ℤ) (w : Word) :
    (output w : G j 1) - x = 0 ↔ hit (j+1) x w := by
  rw [← cancel_dyadic j 1 w.length,cleared,ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold hit
  rw [← neg_sub (2^w.length*x) (numerator w), dvd_neg, pow_succ (3:ℤ)]
  push_cast
  simp

theorem parent_hit (j : ℕ) (x : ℤ) (w : Word) :
    (output w : G j 1).val ≡ (x : G j 1).val [MOD 3^j] ↔ hit j x w := by
  rw [← annihilator_iff, ← cancel_dyadic j 1 w.length, mul_left_comm, cleared]
  have ht : (3 : G j 1)^1 * ((numerator w - 2^w.length*x : ℤ) : G j 1) =
      ((3*(numerator w - 2^w.length*x) : ℤ) : G j 1) := by push_cast; simp
  rw [ht,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hh : ((3^j * 3^1 : ℕ) : ℤ) = 3 * 3^j := by push_cast; ring
  rw [hh, Int.mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0),
      ← neg_sub (2^w.length*x) (numerator w), dvd_neg]
  rfl

theorem full_sum {N : ℕ} [NeZero N] (z : ZMod N) :
    ∑ v : ZMod N, phase (v*z) = if z = 0 then (N:ℂ) else 0 := by
  have he : ∑ v : ZMod N, phase (v*z) =
      ∑ i ∈ range N, phase ((i : ZMod N)*z) := by
    symm
    refine sum_bij (fun i _ => (i : ZMod N)) (fun _ _ => mem_univ _) ?_ ?_ (by intros; rfl)
    · intro i hi k hk h
      exact ((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hk)
    · exact fun v _ => ⟨v.val, mem_range.mpr (ZMod.val_lt v), ZMod.natCast_zmod_val v⟩
  rw [he,character_sum z N (by rw [ZMod.natCast_self,zero_mul])]

def primitive (j : ℕ) : Finset (G j 1) := univ.filter fun v => (3 : G j 1)^j * v ≠ 0

def stopped (d j h : ℕ) (w : Word) : Prop :=
  ones (w.take (h*d)) ≤ j ∧ j < ones w

def oscillation (d j h : ℕ) (x : ℤ) (w : Word) (v : G j 1) : ℂ :=
  if stopped d j h w then phase (v*(output w - (x : G j 1))) else 0

theorem flag_phase (d j h : ℕ) (x : ℤ) (w : Word) :
    (flag d j h x w : ℂ) = ∑ v ∈ primitive j, oscillation d j h x w v := by
  by_cases hstop : stopped d j h w
  · have hs : (∑ v ∈ primitive j, phase (v*(output w - (x : G j 1)))) =
        (∑ v : G j 1, phase (v*(output w - (x : G j 1)))) -
        ∑ v ∈ fiberAt 0 (0 : G j 1), phase (v*(output w - (x : G j 1))) := by
      have he : fiberAt 0 (0 : G j 1) = univ.filter (fun v => (3 : G j 1)^j*v=0) := by
        ext v
        simp only [fiberAt,mem_filter,mem_univ,true_and]
        rw [advance_eq (r:=j) (s:=1),sub_zero]
      rw [he,eq_sub_iff_add_eq',primitive]
      exact sum_filter_add_sum_filter_not _ _ _
    simp only [oscillation,ite_eq_left hstop]
    rw [hs,full_sum,coset_phase]
    simp only [flag,ite_eq_left hstop.1,score,ite_eq_left hstop.2,top_hit,parent_hit,
      zero_mul,phase_zero,mul_one]
    split_ifs <;> push_cast <;> ring
  · simp only [oscillation,ite_eq_right hstop,sum_const_zero]
    unfold stopped at hstop
    by_cases ha : ones (w.take (h*d)) ≤ j
    · have hb : ¬j < ones w := fun h => hstop ⟨ha,h⟩
      simp [flag,score,ha,hb]
    · simp [flag,ha]

theorem osc_norm (d j h : ℕ) (x : ℤ) (w : Word) (v : G j 1) :
    ‖oscillation d j h x w v‖ ≤ 1 := by
  unfold oscillation
  split <;> simp [phase_norm]

end MathFind.Signed
end
end
