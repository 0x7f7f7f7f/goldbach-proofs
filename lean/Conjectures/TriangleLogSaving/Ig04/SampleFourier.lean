import Conjectures.TriangleLogSaving.Ig04.Bridge

/-!
Transfer a smoothed cumulative sum by the two-sided trapezoid test of Z31Taper.
The cutoff is shifted on both sides of each sampled endpoint. Only the
continuous distribution incurs a boundary term.
-/
noncomputable section
namespace Ig04Core.Sample
open Shape Weave Finset MeasureTheory
open scoped Classical

def countAt (s : Finset ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ s, if Real.log p ≤ y then (1:ℝ) else 0

def totalAt (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in Set.Iic y, g x

def softSum (s : Finset ℕ) (ε y : ℝ) :=
  ∑ p ∈ s, soft true ε (y-Real.log p)

def softInt (g : ℝ → ℝ) (ε y : ℝ) :=
  ∫ x, g x * soft true ε (y-x)

def charge : ℝ := 3 / dust * ∫ t, weightT t

def allowance (Y : ℝ) : ℝ := (charge + tax) * (3+Y) * Real.exp (0.27*Y)

lemma charge_nn : 0 ≤ charge :=
  mul_nonneg (div_nonneg (by norm_num) dust_pos.le)
    (integral_nonneg fun t => (weightT_pos t).le)

lemma allowance_nn {Y : ℝ} (hY : 0 ≤ Y) : 0 ≤ allowance Y := by
  have := charge_nn
  have := tax_pos
  unfold allowance; positivity

lemma slow_weight (t : ℝ) : growth t * fade t ≤ (1/dust) * weightT t := by
  have hd := dust_pos
  have h1 : 1 ≤ (1+|t|)^(2*dust) :=
    Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
  have h2 : growth t * dust ≤ (1+|t|)^dust := by
    rw [Real.rpow_def_of_pos (by positivity)]
    exact le_trans (by unfold growth; linarith only [show dust ≤ 1 by norm_num [dust]])
      (Real.add_one_le_exp _)
  rw [← fade_weight, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (fade_pos t).le
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hd]
  exact h2.trans (le_mul_of_one_le_left (by positivity) h1)

variable {n j K : ℕ} {s : Finset ℕ} {Y l h A ε y : ℝ} {f ψ : Wave}

lemma smooth_upper (hf : Smooth l h A f) (t : ℝ) : ‖f t‖ ≤ A :=
  (hf.decay t).trans (div_le_self hf.nn
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))

lemma sum_action (hr : Reads true ε y 0 ψ) (s : Finset ℕ) :
    (softSum s ε y : ℂ) = ∫ t, (∑ p ∈ s, atom (Real.log p) t) * ψ t := by
  have hi (p : ℕ) : Integrable (fun t => atom (Real.log p) t * ψ t) := by
    simp_rw [mul_comm (atom _ _)]
    exact hr.int.mul_bdd (atom_cont _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (atom_norm _ _).le)
  simp only [sum_mul,softSum,Complex.ofReal_sum]
  rw [integral_finsetSum _ (fun p _ => hi p)]
  exact sum_congr rfl fun p _ => (hr.match_at _ (Real.log_natCast_nonneg _)).symm

lemma layer_action (hr : Reads true ε y 0 ψ) (hf : Smooth l h A f) (hl : 0 ≤ l) :
    (softInt (density f) ε y : ℂ) = act f ψ := by
  have hd := hf.supp.density_int hf.int
  have hu := average_swap hd continuous_id hr.int
  rw [hf.inverse] at hu
  rw [hu,softInt,← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_mul,id_eq]
  by_cases hx : 0 ≤ x
  · rw [hr.match_at x hx]
  · rw [hf.supp.density_out hf.int (show x ∉ Set.Icc l h from fun hh => hx (hl.trans hh.1))]
    simp

lemma discrepancy_action (hr : Reads true ε y 0 ψ) (hf : Smooth l h A f) (hl : 0 ≤ l) :
    ((softSum s ε y - softInt (density f) ε y : ℝ) : ℂ) =
      ∫ t, ((∑ p ∈ s, atom (Real.log p) t) - f t) * ψ t := by
  have hi (p : ℕ) : Integrable (fun t => atom (Real.log p) t * ψ t) := by
    simp_rw [mul_comm (atom _ _)]
    exact hr.int.mul_bdd (atom_cont _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (atom_norm _ _).le)
  have hi' : Integrable (fun t => (∑ p ∈ s, atom (Real.log p) t) * ψ t) := by
    simp only [sum_mul]
    exact integrable_finsetSum _ fun p _ => hi p
  have hj : Integrable (fun t => f t * ψ t) := by
    simp_rw [mul_comm (f _)]
    exact hr.int.mul_bdd hf.supp.cont.aestronglyMeasurable
      (Filter.Eventually.of_forall (smooth_upper hf))
  rw [Complex.ofReal_sub,sum_action hr,layer_action hr hf hl]
  unfold act
  simp only [sub_mul]
  exact (integral_sub hi' hj).symm

lemma stair_cost (hY : 0 ≤ Y) (hy : y ≤ Y+1) (hl : l ≤ Y) (t : ℝ) :
    Real.exp (0.26*l) * growth t * ‖stair 0 y (veil Y) t‖ ≤
    (3/dust * (3+Y) * Real.exp (0.27*Y)) * weightT t := by
  have hg := growth_pos t
  have hd := dust_pos
  have hw := weightT_pos t
  have he := stair_le (a:=0) (veil_pos Y) (veil_one hY) (show 0 ≤ Y+1 by positivity)
    (by linarith only [hy] : y ≤ 0+(Y+1)) t
  have hp : (1/veil Y)^feeExp = Real.exp (feeExp*Y) := by
    rw [veil,Real.exp_neg,one_div,inv_inv,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]
  have hx : Real.exp (0.26*l) * Real.exp (feeExp*Y) ≤ Real.exp (0.27*Y) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    unfold feeExp dust; linarith only [hY,hl]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Real.exp (0.26*l) * growth t)).trans ?_
  rw [expense,hp]
  calc
    _ = 3 * (3+Y) * (Real.exp (0.26*l) * Real.exp (feeExp*Y)) * (growth t * fade t) := by ring
    _ ≤ 3 * (3+Y) * Real.exp (0.27*Y) * (1/dust * weightT t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) (slow_weight _)
        (mul_nonneg hg.le (fade_pos _).le) (by positivity)
    _ = _ := by ring

lemma soft_transfer (hf : Smooth l h A f)
    (hs : ∀ t, ‖(∑ p ∈ s, atom (Real.log p) t) - f t‖ ≤ Real.exp (0.26*l) * growth t)
    (hl : 0 ≤ l) (hlY : l ≤ Y) (hy : y ≤ Y+1) :
    |softSum s (veil Y) y - softInt (density f) (veil Y) y| ≤
      charge * (3+Y) * Real.exp (0.27*Y) := by
  have hY := hl.trans hlY
  have hr := stair_reads 0 y (veil_pos Y) (veil_one hY)
  rw [← Real.norm_eq_abs,← Complex.norm_real, discrepancy_action hr hf hl]
  refine (norm_integral_le_of_norm_le
    (weightT_int.const_mul (3/dust * (3+Y) * Real.exp (0.27*Y)))
    (Filter.Eventually.of_forall fun t => ?_)).trans ?_
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hs t) (norm_nonneg _)).trans (stair_cost hY hy hlY t)
  · rw [integral_const_mul,charge]; exact le_of_eq (by ring)

lemma soft_range (he : 0 < ε) (x : ℝ) : 0 ≤ soft true ε x ∧ soft true ε x ≤ 1 := by
  rw [soft_formula he]
  exact ⟨le_max_right _ _, max_le (min_le_left _ _) zero_le_one⟩

lemma soft_full (he : 0 < ε) {x : ℝ} (hx : ε ≤ x) : soft true ε x = 1 := by
  rw [soft_formula he,min_eq_left ((le_div_iff₀ he).mpr (by simpa using hx)),max_eq_left zero_le_one]

lemma soft_sandwich (he : 0 < ε) (s : Finset ℕ) (y : ℝ) :
    softSum s ε y ≤ countAt s y ∧ countAt s y ≤ softSum s ε (y+ε) := by
  constructor <;> refine sum_le_sum fun p _ => ?_
  · split
    · exact (soft_range he _).2
    · rename_i h
      rw [soft_before he (by linarith : y-Real.log p ≤ 0)]
  · split
    · rename_i hp
      exact (soft_full he (by linarith only [hp] : ε ≤ y+ε-Real.log p)).ge
    · exact (soft_range he _).1

end Ig04Core.Sample
