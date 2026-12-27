import Conjectures.TriangleLogSaving.Zb01.Shift.Action

/- Conjugate the shift by an exponential weight, then cut off at the ends of the window. -/
noncomputable section
open MeasureTheory Set Polynomial
namespace ZeroWindow.Shift

variable {u : ℝ → ℝ} {h q α b x : ℝ} {d : ℕ} {P : ℂ[X]}

def weighted (u : ℝ → ℝ) (α b x : ℝ) : ℂ :=
  (Real.exp (-α * (x + b)) : ℂ) * (u x : ℂ)

lemma norm_weighted (u : ℝ → ℝ) (α b x : ℝ) :
    ‖weighted u α b x‖ = tail u α b x := by
  simp only [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, tail]

lemma mass_indicator {s : Set ℝ} (hs : MeasurableSet s) (u : ℝ → ℝ) (α b : ℝ) :
    mass (s.indicator (weighted u α b)) = ∫ x in s, tail u α b x := by
  simp only [mass, norm_indicator_eq_indicator_norm, norm_weighted, integral_indicator hs]

lemma integrable_weighted (hu : Continuous u) (hi : IntegrableOn (tail u α b) (Ici (-b))) :
    IntegrableOn (weighted u α b) (Ici (-b)) := by
  have hc : Continuous (weighted u α b) := by
    unfold weighted
    fun_prop
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  simpa only [IntegrableOn, norm_weighted] using hi

lemma weighted_core (ha : 0 < α) (hu : Continuous u)
    (hi : IntegrableOn (tail u α b) (Ici (-b))) :
    mass ((Icc (-b) b).indicator (weighted u α b)) ≤ core u b := by
  rw [mass_indicator measurableSet_Icc, core]
  have hu' : IntegrableOn (fun x => |u x|) (Icc (-b) b) := hu.abs.integrableOn_Icc
  apply setIntegral_mono_on (hi.mono_set Icc_subset_Ici_self) hu' measurableSet_Icc
  intro x hx
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
    (by linarith [hx.1]))

lemma act_left (hd : P.natDegree ≤ d) (hh : 0 < h) (hx : x ≤ b) (q : ℝ) (f : ℝ → ℂ) :
    act h q P ((Ici (-b)).indicator f) x = act h q P ((Icc (-b) b).indicator f) x := by
  rw [act_sum hd, act_sum hd]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ht : x - (k : ℝ) * h ≤ b :=
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hh.le)).trans hx
  simp only [indicator, mem_Ici, mem_Icc, ht, and_true]

lemma act_right (hd : P.natDegree ≤ d) (hh : 0 < h) (hq : q = Real.exp (-α * h))
    (hb : 2 * b = (d : ℝ) * h) (hx : b ≤ x) (u : ℝ → ℝ) :
    act h q P ((Ici (-b)).indicator (weighted u α b)) x =
      (Real.exp (-α * (x + b)) : ℂ) * act h 1 P (fun y => (u y : ℂ)) x := by
  rw [act_sum hd, act_sum hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : (k : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have ht : x - (k : ℝ) * h ∈ Ici (-b) := by
    rw [mem_Ici]
    linarith [mul_le_mul_of_nonneg_right hkd hh.le]
  have hw : q ^ k * Real.exp (-α * (x - (k : ℝ) * h + b)) = Real.exp (-α * (x + b)) := by
    rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [indicator_of_mem ht, weighted, ← mul_assoc ((q : ℂ) ^ k), ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, hw, Complex.ofReal_one, one_pow, one_mul]
  ring

lemma truncate_le (hd : P.natDegree ≤ d) (hh : 0 < h) (hq : q = Real.exp (-α * h))
    (hb : 2 * b = (d : ℝ) * h) (hz : act h 1 P (fun x => (u x : ℂ)) = 0) (x : ℝ) :
    ‖act h q P ((Ici (-b)).indicator (weighted u α b)) x‖ ≤
      ‖act h q P ((Icc (-b) b).indicator (weighted u α b)) x‖ := by
  rcases le_total x b with hx | hx
  · rw [act_left hd hh hx]
  · rw [act_right hd hh hq hb hx, hz, Pi.zero_apply, mul_zero, norm_zero]
    exact norm_nonneg _

end ZeroWindow.Shift
