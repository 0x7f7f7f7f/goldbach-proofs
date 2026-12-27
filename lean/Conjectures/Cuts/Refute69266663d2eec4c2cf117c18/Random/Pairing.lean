import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Stage

/- Each of the two complementary pairings yields two independent factors
of the bandwidth. The centers and the width may vary. -/

open MeasureTheory
noncomputable section
namespace Annulus.Random

def shifted (h z s : ℝ) : ℝ := bell (freq s/h - z)

variable {h T A D : ℝ} {k : ℕ}

lemma int_shifted (hh : 0 < h) (z : ℝ) : Integrable (shifted h z) := by
  have hi := (bell_int.comp_sub_right z).comp_mul_left'
    (by positivity : 2*Real.pi/h ≠ 0)
  apply hi.congr
  filter_upwards with s
  change bell (2*Real.pi/h*s-z) = _
  unfold shifted freq; ring_nf

lemma val_shifted (hh : 0 < h) (z : ℝ) : (∫ s : ℝ, shifted h z s) = h/2 := by
  have he : shifted h z = fun s => bell (2*Real.pi/h*s-z) := by
    ext s; unfold shifted freq; ring_nf
  rw [he,Measure.integral_comp_mul_left (fun s => bell (s-z)),
    integral_sub_right_eq_self,bell_val,smul_eq_mul,abs_of_pos (by positivity)]
  field_simp

lemma kernel_le (h z s : ℝ) : kernel (freq s/h) z ≤ shifted h z s := by
  unfold shifted kernel bell
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by
    nlinarith [sq_abs (freq s/h-z),abs_nonneg (freq s/h-z)])

lemma shift_nn (h z s : ℝ) : 0 ≤ shifted h z s := (bell_pos _).le

def Controlled (T : ℝ) (k : ℕ) (h D : ℝ) (b : ℝ → ℂ) : Prop :=
  ∀ s, ‖b s‖ * loss T k (freq s/h) ≤ D * bell s

lemma control_of_decay {W : ℝ → ℝ}
    (hw : ∀ s : ℝ, ‖ft W h s‖ * (1+|freq s|)^k ≤ D * bell s)
    (hh : 0 < h) (ht : 1 ≤ h * Real.sqrt (Real.log T)) {a : ℝ} (ha : 0 ≤ a) :
    Controlled T k h D (outer W h a) := by
  intro s
  have he : ‖outer W h a s‖ ≤ ‖ft W h s‖ := by
    rw [outer,norm_mul,norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hl : loss T k (freq s/h) ≤ (1+|freq s|)^k := by
    unfold loss
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_div,abs_of_pos hh,div_div]
    exact add_le_add le_rfl (div_le_self (abs_nonneg _) ht)
  exact (mul_le_mul he hl (loss_nonneg _ _ _) (norm_nonneg _)).trans (hw s)

lemma controlled_uniform {b : ℝ → ℂ} (hc : Controlled T k h D b) (hd : 0 < D) (s : ℝ) :
    ‖b s‖ * loss T k (freq s/h) ≤ D :=
  (hc s).trans (mul_le_of_le_one_right hd.le (bell_le s))

variable {F : ℝ → Toss T → ℂ} {b : ℝ → ℂ}

def project (h : ℝ) (b : ℝ → ℂ) (F : ℝ → Toss T → ℂ) : Toss T → ℂ :=
  mix b (fun s => F (freq s/h))

set_option maxHeartbeats 1000000 in
lemma first_pair (hh : 0 < h) (hd : 0 < D) (ha : 0 < A)
    (hb : PairBound T A k F) (hc : Controlled T k h D b)
    (hi : Defined b (fun s => F (freq s/h))) (v w r : ℝ) :
    ‖form (project h b F) (F v) (F w) (F r)‖ ≤
      D * (A * loss T k v * loss T k w * loss T k r) *
        ((h/2) * kernel v r + (h/2) * kernel v w) := by
  let L := A * loss T k v * loss T k w * loss T k r
  have hl : 0 ≤ L := by unfold L loss; positivity
  have int := (((int_shifted hh w).mul_const (kernel v r)).add
    ((int_shifted hh r).mul_const (kernel v w))).const_mul (D*L)
  refine (mix_bound hi _ _ _ int ?_).trans_eq ?_
  · intro s
    let u := freq s / h
    have ht : pairCost u v w r ≤ shifted h w s * kernel v r + shifted h r s * kernel v w := add_le_add
        (mul_le_mul_of_nonneg_right (kernel_le h w s) (kernel_nn v r))
        (mul_le_mul_of_nonneg_right (kernel_le h r s) (kernel_nn v w))
    calc
      _ ≤ ‖b s‖ * (A * loss T k u * loss T k v * loss T k w * loss T k r *
          pairCost u v w r) := mul_le_mul_of_nonneg_left (hb u v w r) (norm_nonneg _)
      _ = (‖b s‖ * loss T k u) * L * pairCost u v w r := by unfold L; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (controlled_uniform hc hd s) hl)
        ht (cost_nn u v w r) (by positivity)
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add ((int_shifted hh w).mul_const (kernel v r))
      ((int_shifted hh r).mul_const (kernel v w)),integral_mul_const,integral_mul_const,
      val_shifted hh,val_shifted hh]

set_option maxHeartbeats 1000000 in
lemma second_pair (hh : 0 < h) (hd : 0 < D) (ha : 0 < A)
    (hb : PairBound T A k F) (hc : Controlled T k h D b)
    (hi : Defined b (fun s => F (freq s/h))) (w r : ℝ) :
    ‖form (project h b F) (project h b F) (F w) (F r)‖ ≤
      A * D^2 * h^2 * loss T k w * loss T k r := by
  let L := A * D * (h/2) * loss T k w * loss T k r
  have hl : 0 ≤ L := by unfold L loss; positivity
  have int := ((int_shifted hh r).add (int_shifted hh w)).const_mul (D*L)
  refine (mix_bound₂ hi _ _ _ int ?_).trans ?_
  · intro s
    let v := freq s/h
    calc
      _ ≤ ‖b s‖ * (D * (A * loss T k v * loss T k w * loss T k r) *
          (h/2 * kernel v r + h/2 * kernel v w)) :=
        mul_le_mul_of_nonneg_left (first_pair hh hd ha hb hc hi v w r) (norm_nonneg _)
      _ = (‖b s‖ * loss T k v) * L * (kernel v r + kernel v w) := by unfold L; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (controlled_uniform hc hd s) hl)
        (add_le_add (kernel_le h r s) (kernel_le h w s))
        (add_nonneg (kernel_nn _ _) (kernel_nn _ _)) (by positivity)
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (int_shifted hh r) (int_shifted hh w),
      val_shifted hh,val_shifted hh]
    have : 0 ≤ A * D^2 * h^2 * loss T k w * loss T k r := by unfold loss; positivity
    unfold L
    linarith

lemma paired (hh : 0 < h) (hd : 0 < D) (ha : 0 < A)
    (hb : PairBound T A k F) (hc : Controlled T k h D b)
    (hi : Defined b (fun s => F (freq s/h))) :
    let R := project h b F
    ‖form R R R R‖ ≤ A * D^4 * Real.pi^2 * h^2 := by
  let R := project h b F
  have h3 (r : ℝ) :
      ‖form R R R (F r)‖ ≤ D * Real.pi * (A * D^2 * h^2 * loss T k r) := by
    let U := A * D^2 * h^2 * loss T k r
    have hu : 0 ≤ U := by unfold U loss; positivity
    refine (mix_bound₃ hi R R (F r) ((bell_int.const_mul D).mul_const U) ?_).trans_eq ?_
    · intro s
      calc
        _ ≤ ‖b s‖ * (A * D^2 * h^2 * loss T k (freq s/h) * loss T k r) :=
          mul_le_mul_of_nonneg_left (second_pair hh hd ha hb hc hi _ _) (norm_nonneg _)
        _ = ‖b s‖ * loss T k (freq s/h) * U := by unfold U; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hc s) hu
    · rw [integral_mul_const,integral_const_mul,bell_val]
  let U := D * Real.pi * (A * D^2 * h^2)
  have hu : 0 ≤ U := by unfold U; positivity
  refine (mix_bound₄ hi R R R ((bell_int.const_mul D).mul_const U) ?_).trans_eq ?_
  · intro s
    refine (mul_le_mul_of_nonneg_left (h3 (freq s/h)) (norm_nonneg _)).trans ?_
    rw [show ∀ z : ℝ, ‖b s‖ * (D * Real.pi * (A * D^2 * h^2 * z)) = ‖b s‖*z*U by
      intro z; unfold U; ring]
    exact mul_le_mul_of_nonneg_right (hc s) hu
  · rw [integral_mul_const,integral_const_mul,bell_val]
    unfold U; ring

end Annulus.Random
