import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseModCenter
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockResum
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.FrequencyBounds

open Finset Real

namespace P61.Base.BlockKernel
noncomputable section

variable {B : Base} {D : B.BlockKernel} {T H J P : ℝ} {g : ℝ → ℂ}

def lastWave (B : Base) (k j : ℕ) (t : ℕ × ℤ) : ℂ :=
  e (B.mu t * (1-B.α⁻¹) * B.α⁻¹^(k+j+1))

theorem lastWave_bound (B : Base) (k j : ℕ) (t : ℕ × ℤ) :
    ‖1 - lastWave B k j t‖ ≤ 2*π*B.mass t*B.α⁻¹^(k+j+1) := by
  have hv := e_lipschitz (B.mu t * (1-B.α⁻¹) * B.α⁻¹^(k+j+1)) 0
  rw [show e 0 = 1 by simp [e], sub_zero, abs_mul, abs_mul,
    abs_of_pos (sub_pos.mpr B.r_lt_one), abs_of_pos (pow_pos B.r_pos _)] at hv
  rw [norm_sub_rev]
  refine hv.trans ?_
  have hm := (mul_le_of_le_one_right (abs_nonneg (B.mu t))
    (sub_le_self 1 B.r_pos.le)).trans (B.abs_mu_le_mass t)
  rw [mul_assoc (2*π) (B.mass t)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (pow_nonneg B.r_pos.le _))
    (by positivity)

theorem FactorBounds.response_diff (h : D.FactorBounds (gevrey J) T) (hd : D.Deletes)
    (hr : 4*T*B.α⁻¹ ≤ 1/2) (hH : B.q*J ≤ H)
    (k j d : ℕ) (t : ℕ × ℤ) :
    gevrey (H*B.q^j) (fun y => D.response k j d t y - (1 - lastWave B k j t))
      (2*(8*π*T)*B.mass t*B.α⁻¹^(k+j+2)) := by
  let ν := B.mu t * B.α⁻¹^(k+j+2)
  let F := fun b y => D.tail d (B.lastState j b y) ν - 1
  let z := lastWave B k j t
  have hj := (h.single false).pos
  have hq := B.q_pos
  have hh : 0 < H := (mul_pos hq hj).trans_le hH
  have hu : 0 < H*B.q^j := by positivity
  have hv (b) : gevrey (H*B.q^j) (F b) (8*π*T*|ν|) := by
    have he : F b = fun y => D.tail d ((-B.q)^(j+1)*y + B.lastState j b 0) ν - 1 := by
      funext y
      have hm := B.lastState_sub j b y 0
      rw [sub_zero] at hm
      unfold F
      rw [sub_eq_iff_eq_add.mp hm]
    rw [he]
    apply (h.gevrey_tail_bound hd hr d ν).affine _ _ hu
    rw [abs_pow, abs_neg, abs_of_pos hq, pow_succ, mul_assoc, mul_comm H]
    exact mul_le_mul_of_nonneg_left hH (pow_nonneg hq.le _)
  have he : (fun y => D.response k j d t y - (1 - lastWave B k j t)) =
      fun y => F false y + -z * F true y := by
    funext y
    simp only [response, Fintype.sum_bool, Blocks.sign, bit, lastPhase,
      Bool.false_eq_true, ite_true, ite_false, neg_smul, one_smul, mul_zero, mul_one,
      show e 0 = 1 by simp [e], one_mul, F, ν, z, lastWave]
    ring
  rw [he]
  apply ((hv false).add ((gevrey.const hu (-z)).mul (hv true))).mono
  rw [norm_neg, show ‖z‖ = 1 by exact norm_e _, one_mul, ← two_mul, show |ν| =
      |B.mu t| * B.α⁻¹^(k+j+2) by unfold ν; rw [abs_mul, abs_of_pos (pow_pos B.r_pos _)]]
  have ht := h.pos
  refine le_trans (b := 2*(8*π*T*(B.mass t*B.α⁻¹^(k+j+2)))) ?_ (le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (B.abs_mu_le_mass t) (pow_nonneg B.r_pos.le _))
    (by positivity)) (by norm_num)

theorem FactorBounds.response_gevrey (h : D.FactorBounds (gevrey J) T) (hd : D.Deletes)
    (hr : 4*T*B.α⁻¹ ≤ 1/2) (hH : B.q*J ≤ H)
    (k j d : ℕ) (t : ℕ × ℤ) :
    gevrey H (D.response k j d t)
      ((2*π+2*(8*π*T))*B.mass t*B.α⁻¹^(k+j+1)) := by
  have hh := (mul_pos B.q_pos (h.single false).pos).trans_le hH
  have hu := (h.response_diff hd hr hH k j d t).mono_parameter
    (mul_le_of_le_one_right hh.le (pow_le_one₀ B.q_pos.le B.q_lt_one.le))
  have hs := hu.add (gevrey.const hh (1 - lastWave B k j t))
  simp only [sub_add_cancel] at hs
  apply hs.mono
  have ht := h.pos
  have hm : 0 ≤ B.mass t := abs_nonneg _
  have ha := pow_le_pow_of_le_one B.r_pos.le B.r_lt_one.le (show k+j+1 ≤ k+j+2 by omega)
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (lastWave_bound B k j t)).trans_eq (by ring)

theorem FactorBounds.response_centered (h : D.FactorBounds (gevrey J) T) (hd : D.Deletes)
    (hr : 4*T*B.α⁻¹ ≤ 1/2) (hH : B.q*J ≤ H)
    (hg : gevrey H g P) (hs : ∀ x, g x ≠ 0 → |x| ≤ 1/2)
    (k j d : ℕ) (t : ℕ × ℤ) :
    gevrey H (fun y => g y * (D.response k j d t y - D.response k j d t 0))
      (2*(8*π*T)*(1+H)*P*B.q^j*B.mass t*B.α⁻¹^(k+j+2)) := by
  have hu := hg.mul_centered (h.response_diff hd hr hH k j d t)
    (mul_le_of_le_one_right hg.pos.le (pow_le_one₀ B.q_pos.le B.q_lt_one.le)) hs
  simp only [sub_sub_sub_cancel_right] at hu
  apply hu.mono
  rw [mul_div_cancel_left₀ _ hg.pos.ne']
  exact le_of_eq (by ring)

end
end P61.Base.BlockKernel
