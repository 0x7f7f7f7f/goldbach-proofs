import Conjectures.TriangleLogSaving.Zb01.Basic

/- Polynomial actions on pointwise functions and their integral norms. -/
noncomputable section
open MeasureTheory Polynomial
namespace ZeroWindow.Shift

variable {q : ℝ} {f g : ℝ → ℂ}

lemma act_one (h q : ℝ) (f : ℝ → ℂ) : act h q 1 f = f := by
  unfold act
  rw [map_one, one_apply_eq_self]

lemma act_const (h q : ℝ) (z : ℂ) (f : ℝ → ℂ) : act h q (C z) f = z • f := by
  unfold act
  rw [aeval_C, Module.algebraMap_end_apply]

lemma act_sub (h q : ℝ) (P Q : ℂ[X]) (f : ℝ → ℂ) :
    act h q (P - Q) f = act h q P f - act h q Q f := by
  unfold act
  rw [map_sub, LinearMap.sub_apply]

lemma act_mul (h q : ℝ) (P Q : ℂ[X]) (f : ℝ → ℂ) :
    act h q (P * Q) f = act h q P (act h q Q f) := by
  unfold act
  rw [map_mul, mul_apply_eq_comp]

lemma act_power (h q : ℝ) (k : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    act h q (X ^ k) f x = (q : ℂ) ^ k * f (x - (k : ℝ) * h) := by
  induction k generalizing x with
  | zero => simp [act_one]
  | succ k ih =>
    rw [pow_succ', act_mul]
    have hx (g : ℝ → ℂ) : act h q X g x = (q : ℂ) * g (x - h) := by
      unfold act
      rw [aeval_X]
      rfl
    rw [hx, ih, pow_succ', Nat.cast_succ, mul_assoc,
      show x - h - (k : ℝ) * h = x - (k + 1 : ℝ) * h by ring]

lemma act_sum {d : ℕ} {P : ℂ[X]} (hd : P.natDegree ≤ d) (h q : ℝ)
    (f : ℝ → ℂ) (x : ℝ) :
    act h q P f x = ∑ k ∈ Finset.range (d + 1),
      P.coeff k * ((q : ℂ) ^ k * f (x - (k : ℝ) * h)) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
  have hsum {ι : Type} (s : Finset ι) (p : ι → ℂ[X]) :
      act h q (∑ i ∈ s, p i) f x = ∑ i ∈ s, act h q (p i) f x := by
    simp only [act, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [act_mul, act_const, Pi.smul_apply, smul_eq_mul, act_power]

lemma integrable_act (h q : ℝ) (P : ℂ[X]) (hf : Integrable f) :
    Integrable (act h q P f) := by
  rw [funext (act_sum (le_refl P.natDegree) h q f)]
  refine integrable_finsetSum _ (f := fun k x =>
    P.coeff k * ((q : ℂ) ^ k * f (x - (k : ℝ) * h))) ?_
  intro k _
  exact ((hf.comp_sub_right ((k : ℝ) * h)).const_mul ((q : ℂ)^k)).const_mul (P.coeff k)

def mass (g : ℝ → ℂ) : ℝ := ∫ x : ℝ, ‖g x‖

lemma mass_nonneg (f : ℝ → ℂ) : 0 ≤ mass f :=
  integral_nonneg fun x => norm_nonneg (f x)

lemma mass_mono (hf : Integrable f) (hg : Integrable g) (hfg : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    mass f ≤ mass g := integral_mono hf.norm hg.norm hfg

lemma mass_smul (z : ℂ) (f : ℝ → ℂ) : mass (z • f) = ‖z‖ * mass f := by
  simp only [mass, Pi.smul_apply, norm_smul, integral_const_mul]

lemma mass_sub (hf : Integrable f) (hg : Integrable g) :
    mass (f - g) ≤ mass f + mass g := by
  unfold mass
  rw [← integral_add hf.norm hg.norm]
  exact integral_mono (hf.sub hg).norm (hf.norm.add hg.norm)
    (fun x => norm_sub_le (f x) (g x))

lemma mass_le_sub (hf : Integrable f) (hg : Integrable g) :
    mass g ≤ mass f + mass (f - g) := by
  simpa only [sub_sub_cancel] using mass_sub hf (hf.sub hg)

lemma mass_power (h : ℝ) (hq : 0 ≤ q) (k : ℕ) (f : ℝ → ℂ) :
    mass (act h q (X ^ k) f) = q ^ k * mass f := by
  simp only [mass, act_power, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hq, integral_const_mul]
  rw [integral_sub_right_eq_self (fun x => ‖f x‖)]

end ZeroWindow.Shift
