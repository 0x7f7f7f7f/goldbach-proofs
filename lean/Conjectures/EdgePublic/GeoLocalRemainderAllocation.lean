import Mathlib
namespace Allocation
open MeasureTheory Set Filter
noncomputable def decay (k x : ℝ) := Real.exp (-k * |x|)
lemma integrable_decay {k : ℝ} (hk : 0 < k) : Integrable (decay k) := by
  have l : IntegrableOn (decay k) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic hk 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [decay,abs_of_nonpos (show x ≤ 0 from hx)]
  have r : IntegrableOn (decay k) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [decay,abs_of_pos (show 0 < x from hx)]
  simpa using l.union r

lemma point {a k D r t x y : ℝ} (hk : 0 < k) (ka : 2*k ≤ a) (k1 : 2*k ≤ 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hx : |x| ≤ r) (hy : |y| ≤ r)
    {R B : ℝ} (hp : |R| ≤ Real.exp (D-a*t)) (hb : Real.exp (-Real.sqrt (1+r^2)) ≤ B)
    (hc : Real.exp (-Real.sqrt (1+t^2)) ≤ B) :
    |R * Real.exp (-Real.sqrt (1+r^2)) / B| ≤
      (Real.exp 1 * Real.exp D) * (decay k x * decay k y) := by
  have rr : r ≤ Real.sqrt (1+r^2) := by
    rw [Real.le_sqrt hr (by positivity)]
    linarith
  have tt : Real.sqrt (1+t^2) ≤ 1+t := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩
  have hb' := lt_of_lt_of_le (Real.exp_pos _) hb
  rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hb',div_le_iff₀ hb']
  apply le_trans (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  by_cases h : r ≤ t
  · apply le_trans _ (mul_le_mul_of_nonneg_left hb (by unfold decay; positivity))
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold decay
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right ka ht,mul_le_mul_of_nonneg_left (hx.trans h) hk.le,
      mul_le_mul_of_nonneg_left (hy.trans h) hk.le]
  · apply le_trans _ (mul_le_mul_of_nonneg_left hc (by unfold decay; positivity))
    unfold decay
    simp only [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right ka ht,mul_le_mul_of_nonneg_left hx hk.le,
      mul_le_mul_of_nonneg_left hy hk.le,mul_le_mul_of_nonneg_right k1 (sub_nonneg.mpr (le_of_not_ge h))]

lemma planar {k L : ℝ} (hk : 0 < k) (p : ℂ) (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ L * (decay k (z.1-p.re) * decay k (z.2-p.im))) :
    Integrable f (volume.prod volume) ∧
    |∫ x, ∫ y, f (x,y)| ≤ L * (∫ x : ℝ, decay k x)^2 := by
  have h := integrable_decay hk
  have g := ((h.comp_sub_right p.re).mul_prod (h.comp_sub_right p.im)).const_mul L
  have z : ∀ᵐ t ∂(volume.prod volume), ‖f t‖ ≤ L * (decay k (t.1-p.re) * decay k (t.2-p.im)) :=
    Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hb t
  have hi := g.mono' hf.aestronglyMeasurable z
  refine ⟨hi,?_⟩
  rw [← integral_prod _ hi,← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le g z)
  rw [integral_const_mul,integral_prod_mul (fun x => decay k (x-p.re)) (fun y => decay k (y-p.im)),integral_sub_right_eq_self,
    integral_sub_right_eq_self,pow_two]
end Allocation

open Allocation MeasureTheory in

set_option maxHeartbeats 1700000 in
theorem Conjectures.EdgePublic.GeoLocalRemainderAllocation : (by
  classical
  exact (∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
∀ (n : ℕ) (p : Fin n → ℂ) (d : ℝ) (R : ℂ → ℝ),
 0 < n → 1 ≤ d → (∀ i j, i ≠ j → d ≤ ‖p i-p j‖) → Continuous R →
 (∀ z, ∃ j, |R z| ≤ Real.exp (-(1+a)*d-a*‖z-p j‖)) →
let int := fun (f : ℂ → ℝ) => ∫ x : ℝ, ∫ y : ℝ, f ((x:ℂ)+Complex.I*(y:ℂ))
let w := fun i z => Real.exp (-Real.sqrt (1+‖z-p i‖^2))
let g := fun i => int (fun z => R z*w i z/(∑ j, w j z))
(∑ i, g i) = int R ∧ ∀ i, |g i| ≤ C*Real.exp (-(1+a)*d))) := by
  classical
  intro a ha
  let k := min a 1 / 2
  have hk : 0 < k := by unfold k;positivity
  have ka : 2*k ≤ a := by unfold k; linarith [min_le_left a (1:ℝ)]
  have k1 : 2*k ≤ 1 := by unfold k; linarith [min_le_right a (1:ℝ)]
  let U := (∫ x : ℝ, decay k x)^2
  refine ⟨Real.exp 1 * U + 1,by unfold U; positivity,?_⟩
  intro n p d R hn _ _ hr hb int w g
  let Z := fun z : ℝ × ℝ => (z.1:ℂ)+Complex.I*(z.2:ℂ)
  let f := fun i (z : ℝ × ℝ) => R (Z z)*w i (Z z)/(∑ j, w j (Z z))
  let D := -(1+a)*d
  have wp (i) (z) : 0 < w i z := Real.exp_pos _
  have ws (i) (z) : w i z ≤ ∑ j, w j z :=
    Finset.single_le_sum (fun j _ => (wp j z).le) (Finset.mem_univ i)
  have wn (z) : 0 < ∑ j, w j z := (wp ⟨0,hn⟩ z).trans_le (ws _ _)
  have each (i) : Integrable (f i) (volume.prod volume) ∧
      |g i| ≤ Real.exp 1 * Real.exp D * U := by
    have cont : Continuous (f i) := by
      have wh (j) : Continuous fun z : ℝ × ℝ => w j (Z z) := by unfold w Z;fun_prop
      have wc : Continuous fun z : ℝ × ℝ => ∑ j, w j (Z z) := continuous_finsetSum _ fun j _ => wh j
      exact ((hr.comp (show Continuous Z by unfold Z;fun_prop)).mul (wh i)).div wc (fun z => (wn _).ne')
    apply planar hk (p i) (f i) cont
    intro z
    obtain ⟨j,hj⟩ := hb (Z z)
    have u : |z.1-(p i).re| ≤ ‖Z z-p i‖ := by simpa [Z] using Complex.abs_re_le_norm (Z z-p i)
    have v : |z.2-(p i).im| ≤ ‖Z z-p i‖ := by simpa [Z] using Complex.abs_im_le_norm (Z z-p i)
    exact point hk ka k1 (norm_nonneg _) (norm_nonneg _) u v hj (ws i _) (ws j _)
  constructor
  · have h (i) : g i = ∫ z, f i z ∂(volume.prod volume) := (integral_prod _ (each i).1).symm
    have eq : (fun z => ∑ i, f i z) = fun z => R (Z z) := by
      funext z
      unfold f
      rw [← Finset.sum_div,← Finset.mul_sum,mul_div_cancel_right₀ _ (wn _).ne']
    have hi := integrable_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => (each i).1)
    rw [eq] at hi
    simp_rw [h]
    rw [← integral_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => (each i).1),eq,integral_prod _ hi]
  · intro i
    exact (each i).2.trans (by change _ ≤ _ * Real.exp D; nlinarith [Real.exp_pos D])
