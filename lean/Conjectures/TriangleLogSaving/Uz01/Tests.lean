import Mathlib
import Conjectures.TriangleLogSaving.Ux01.Part6
import Conjectures.TriangleLogSaving.Za01.Theta.Result

noncomputable section

namespace UzTests
open MeasureTheory HalfLog Uz03Proof ZetaWindow Finset Filter Topology Real
open scoped Classical

def wave (l N : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv l phi (x - log N / 2) + (-1:ℝ)^l * iteratedDeriv l phi (x + log N / 2)

def coef (N j i : ℕ) : ℝ :=
  (j.choose i : ℝ) * (-((Real.log N / 2)^2))^(j-i) / (Real.log N)^j

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from xiao-qiu-qiu, Za01/Basis/Result.lean, for translated jets.
-- The moment argument uses pravda-86, Ux01/Part6.lean.

private theorem annihilate (l : ℕ) : vanish (iteratedDeriv l phi) := by
  have key (k : ℕ) (s : ℂ) :
      ZetaWindow.trans (iteratedDeriv k phi) s = (-(s - 1/2))^k * xi s := by
    induction k with
    | zero => simp [phi_transform]
    | succ k ih =>
      have hd := ContDiff.differentiable_iteratedDeriv' k (phi_smooth (k+1))
      have hc := ContDiff.continuous_iteratedDeriv' (k+1) (phi_smooth (k+1))
      have hg := phi_decay (k+1)
      rw [iteratedDeriv_succ] at hc hg ⊢
      rw [trans_derivative hd hc (phi_decay k) hg s, ih, pow_succ', mul_assoc]
  have hc := ContDiff.continuous_iteratedDeriv' l (phi_smooth l)
  exact (vanish_iff (trans_diff hc (phi_decay l)) (trans_deriv hc (phi_decay l))).mpr
    ⟨fun s => (-(s - 1/2))^l, by fun_prop, key l⟩

private theorem shifted (l : ℕ) (t : ℝ) (s : ℂ) (hs : ZetaWindow.zero s) (j : ℕ)
    (hj : j < analyticOrderNatAt riemannZeta s) :
    Integrable (fun x : ℝ => (x:ℂ)^j * Complex.exp ((s-1/2)*x) * Complex.ofReal (iteratedDeriv l phi (x-t))) ∧
    (∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * Complex.ofReal (iteratedDeriv l phi (x-t))) = 0 := by
  let D := iteratedDeriv l phi
  let v := fun i : ℕ => (t:ℂ)^(j-i) * (j.choose i : ℂ) * Complex.exp ((s-1/2)*t)
  let term := fun i : ℕ => fun y : ℝ =>
    v i * ((y:ℂ)^i * Complex.exp ((s-1/2)*y) * (D y:ℂ))
  have hid : (fun x : ℝ => (x:ℂ)^j * Complex.exp ((s-1/2)*x) * (D (x-t) : ℂ)) =
      fun x => ∑ i ∈ range (j+1), term i (x-t) := by
    funext x
    suffices ∀ y : ℝ, ((y+t:ℝ):ℂ)^j * Complex.exp ((s-1/2)*(y+t:ℝ)) * (D y : ℂ) =
        ∑ i ∈ range (j+1), term i y by
      simpa only [sub_add_cancel] using this (x-t)
    intro y
    rw [Complex.ofReal_add, add_pow, mul_add, Complex.exp_add, sum_mul, sum_mul]
    exact sum_congr rfl fun i _ => by unfold term v; ring
  have hint (i : ℕ) (_ : i ∈ range (j+1)) : Integrable (fun x => term i (x-t)) :=
    ((decay_integrable (ContDiff.continuous_iteratedDeriv' l (phi_smooth l))
      (phi_decay l) s i).const_mul (v i)).comp_sub_right t
  change Integrable (fun x : ℝ => (x:ℂ)^j * Complex.exp ((s-1/2)*x) * (D (x-t) : ℂ)) ∧
    (∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * (D (x-t) : ℂ)) = 0
  rw [hid]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  refine sum_eq_zero fun i hi => ?_
  rw [integral_sub_right_eq_self (term i)]
  unfold term
  rw [integral_const_mul]
  change v i * J (iteratedDeriv l phi) s i = 0
  rw [(annihilate l s hs).2 i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt hj), mul_zero]

private theorem reflected (l : ℕ) (x : ℝ) :
    iteratedDeriv l phi (-x) = (-1:ℝ)^l * iteratedDeriv l phi x := by
  have h := iteratedDeriv_comp_neg l phi (-x)
  rw [show (fun y => phi (-y)) = phi from funext phi_sym, neg_neg, smul_eq_mul] at h
  exact h

private theorem wave_sym (l N : ℕ) : ZetaWindow.sym (wave l N) := by
  intro x
  unfold wave
  rw [show -x - log N / 2 = -(x + log N / 2) by ring, reflected,
    show -x + log N / 2 = -(x - log N / 2) by ring, reflected, ← mul_assoc, ← mul_pow]
  norm_num [add_comm]

private theorem wave_reg (l N : ℕ) : HalfLog.reg (wave l N) := by
  let t := log N / 2
  let D := iteratedDeriv l phi
  have hD (j : ℕ) : ContDiff ℝ j D := Ux01Proof.contDiff_iteratedDeriv_of_all phi_smooth l j
  have h₁ (j : ℕ) : ContDiff ℝ j (fun x => D (x - t)) :=
    (hD j).comp (contDiff_id.sub contDiff_const)
  have h₂ (j : ℕ) : ContDiff ℝ j (fun x => D (x + t)) :=
    (hD j).comp (contDiff_id.add contDiff_const)
  refine ⟨fun j => (h₁ j).add (contDiff_const.mul (h₂ j)), fun j => ?_⟩
  obtain ⟨C, hC, hb⟩ := Ux01Proof.phi_iteratedDeriv_super (j+l) 1
  refine ⟨2*C*exp |t|, by positivity, fun x => ?_⟩
  change |iteratedDeriv j ((fun z => D (z-t)) + (fun z => (-1:ℝ)^l * D (z+t))) x| ≤ _
  rw [iteratedDeriv_add (h₁ j).contDiffAt (contDiff_const.mul (h₂ j)).contDiffAt,
    iteratedDeriv_const_mul _ (h₂ j).contDiffAt, iteratedDeriv_comp_sub_const,
    iteratedDeriv_comp_add_const]
  unfold D
  rw [Ux01Proof.iteratedDeriv_comp_iteratedDeriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h₃ : exp (-1 * |x-t|) ≤ exp (|t| + -|x|) := by
    apply exp_monotone
    linarith [abs_sub_abs_le_abs_sub x t]
  have h₄ : exp (-1 * |x+t|) ≤ exp (|t| + -|x|) := by
    apply exp_monotone
    have h := abs_sub_abs_le_abs_sub x (-t)
    rw [abs_neg, sub_neg_eq_add] at h
    linarith
  exact (add_le_add ((hb _).trans (mul_le_mul_of_nonneg_left h₃ hC.le))
    ((hb _).trans (mul_le_mul_of_nonneg_left h₄ hC.le))).trans_eq (by rw [exp_add]; ring)

theorem wave_ker (l N : ℕ) : HalfLog.ker (wave l N) := by
  refine ⟨wave_sym l N, wave_reg l N, fun s hs => ⟨(annihilate l s hs).1, fun j hj => ?_⟩⟩
  let t := log N / 2
  let w (a x : ℝ) := (x:ℂ)^j * Complex.exp ((s-1/2)*x) * Complex.ofReal (iteratedDeriv l phi (x-a))
  obtain ⟨h₁, e₁⟩ := shifted l t s hs j hj
  obtain ⟨h₂, e₂⟩ := shifted l (-t) s hs j hj
  calc
    J (wave l N) s j =
        (∫ x, w t x + ((-1:ℝ)^l : ℝ) * w (-t) x) := by
      unfold J
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [w, wave, t, sub_neg_eq_add, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    _ = 0 := by
      rw [integral_add h₁ (h₂.const_mul _), integral_const_mul]
      rw [e₁, e₂, mul_zero, add_zero]

private def centre (N : ℕ) (x : ℝ) : ℝ := (x^2 - (log N / 2)^2) / log N

private theorem centre_expand (N r j : ℕ) (hj : j ≤ r) (x : ℝ) :
    (∑ i : Fin (r+1), coef N j i.val * x^(2*i.val)) = centre N x ^ j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => coef N j i * x^(2*i))]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hj)) (f := fun i => coef N j i * x^(2*i)) (by
    intro i _ hi
    have hji : j < i := by simp only [mem_range] at hi; omega
    simp [coef, Nat.choose_eq_zero_of_lt hji])]
  unfold centre
  rw [div_pow, sub_eq_add_neg, add_pow, sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold coef
  rw [pow_mul]
  ring

private theorem centre_moment (N r j l : ℕ) (hj : j ≤ r) :
    (∑ i : Fin (r+1), coef N j i.val * mom i.val (wave l N)) =
      ∫ x : ℝ, centre N x ^ j * wave l N x := by
  let g := fun (i : Fin (r+1)) (x : ℝ) => coef N j i.val * (x^(2*i.val) * wave l N x)
  have hg (i : Fin (r+1)) (_ : i ∈ univ) : Integrable (g i) :=
    (HalfLog.Collision.moment_integrable (wave_ker l N) (2*i.val)).const_mul _
  calc
    _ = ∑ i : Fin (r+1), ∫ x : ℝ, g i x := by
      exact sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    _ = _ := by
      rw [← integral_finsetSum _ hg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [g, ← centre_expand N r j hj, sum_mul, mul_assoc]

private theorem deriv_int (l m : ℕ) :
    Integrable (fun x : ℝ => x^m * iteratedDeriv l phi x) := by
  obtain ⟨C, hC, hb⟩ := Ux01Proof.phi_iteratedDeriv_super l 2
  have hc := ContDiff.continuous_iteratedDeriv' l (phi_smooth l)
  refine ((Ux01Proof.pow_exp_neg_two_abs_integrable m).const_mul C).mono'
    (((continuous_pow m).mul hc).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb x) (by positivity)

private def profile (j l : ℕ) (a x : ℝ) : ℝ :=
  (a * x^2 + x)^j * iteratedDeriv l phi x

private theorem profile_facts (j l : ℕ) :
    (∀ a : ℝ, Integrable (profile j l a)) ∧
    Continuous (fun a : ℝ => ∫ x : ℝ, profile j l a x) := by
  let g := fun (a : ℝ) (i : ℕ) (x : ℝ) =>
    (a^i * (j.choose i : ℝ)) * (x^(j+i) * iteratedDeriv l phi x)
  have heq (a : ℝ) : profile j l a = fun x => ∑ i ∈ range (j+1), g a i x := by
    ext x
    unfold profile
    rw [add_pow, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold g
    rw [mul_pow, ← pow_mul, show j+i = 2*i+(j-i) by omega, pow_add]
    ring
  have hint (a : ℝ) (i : ℕ) (_ : i ∈ range (j+1)) : Integrable (g a i) :=
    (deriv_int l (j+i)).const_mul _
  constructor
  · intro a
    rw [heq]
    exact integrable_finsetSum _ (hint a)
  · have he (a : ℝ) : (∫ x : ℝ, profile j l a x) =
        ∑ i ∈ range (j+1), (a^i * (j.choose i : ℝ)) *
          ∫ x : ℝ, x^(j+i) * iteratedDeriv l phi x := by
      rw [heq, integral_finsetSum _ (hint a)]
      exact sum_congr rfl fun i _ => integral_const_mul _ _
    simp_rw [he]
    exact continuous_finsetSum _ fun i _ => by fun_prop

private theorem integral_centre_wave (N j l : ℕ) (hN : 1 < N) :
    (∫ x : ℝ, centre N x ^ j * wave l N x) =
      2 * ∫ x : ℝ, profile j l (log N)⁻¹ x := by
  let t := log N / 2
  let f (x : ℝ) := centre N x ^ j * iteratedDeriv l phi (x-t)
  have hz : log N ≠ 0 := (Real.log_pos (by exact_mod_cast hN : 1 < (N : ℝ))).ne'
  have heq (x : ℝ) : f x = profile j l (log N)⁻¹ (x - t) := by
    unfold f profile
    rw [show centre N x = (log N)⁻¹ * (x - t)^2 + (x - t) by
      unfold centre t
      field_simp
      ring]
  have hf : Integrable f := by
    rw [funext heq]
    exact ((profile_facts j l).1 _).comp_sub_right t
  have hint : (∫ x : ℝ, f x) = ∫ x : ℝ, profile j l (log N)⁻¹ x := by
    rw [funext heq, integral_sub_right_eq_self]
  calc
    _ = (∫ x : ℝ, f x + f (-x)) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [f, wave]
      rw [show centre N (-x) = centre N x by simp [centre],
        show -x - t = -(x+t) by ring, reflected]
      unfold t
      ring
    _ = _ := by rw [integral_add hf hf.comp_neg, integral_neg_eq_self, hint, two_mul]

theorem asymptotic (r : ℕ) :
    ∃ M : Matrix (Fin (r+1)) (Fin (r+1)) ℝ, M.det ≠ 0 ∧
      ∀ j l, Tendsto (fun N : ℕ => ∑ i : Fin (r+1), coef N j.val i.val *
        mom i.val (wave l.val N)) atTop (𝓝 (M j l)) := by
  let M : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
    Matrix.of fun j l => 2 * ∫ x : ℝ, x^j.val * iteratedDeriv l.val phi x
  have htri : M.IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    simp only [M, Matrix.of_apply, Ux01Proof.integral_pow_mul_iteratedDeriv_phi,
      hij', ↓reduceIte, mul_zero]
  refine ⟨M, ?_, ?_⟩
  · have hphi : 0 < ∫ x : ℝ, phi x :=
      integral_pos_of_integrable_nonneg_ne_zero phi_cont phi_integrable
        (fun x => (phi_pos x).le) (phi_pos 0).ne'
    rw [Matrix.det_of_isLowerTriangular M htri, prod_ne_zero_iff]
    intro i _
    simp only [M, Matrix.of_apply, Ux01Proof.integral_pow_mul_iteratedDeriv_phi,
      lt_self_iff_false, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, Nat.descFactorial_self]
    have hfac : 0 < (i.val.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i.val
    exact mul_ne_zero two_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hfac.ne') hphi.ne')
  · intro j l
    have ha : Tendsto (fun N : ℕ => (log N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun N : ℕ => 2 * ∫ x : ℝ, profile j.val l.val (log N)⁻¹ x)
        atTop (𝓝 (2 * ∫ x : ℝ, profile j.val l.val 0 x)) :=
      tendsto_const_nhds.mul ((profile_facts j.val l.val).2.continuousAt.tendsto.comp ha)
    have hz : 2 * (∫ x : ℝ, profile j.val l.val 0 x) = M j l := by simp [M, profile]
    rw [hz] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 1] with N hN
    rw [centre_moment N r j.val l.val (Nat.le_of_lt_succ j.isLt), integral_centre_wave N _ _ hN]

end UzTests
end
