import Conjectures.TriangleLogSaving.Rl05.Core

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory Ruler
open PrimeRows (X coord)
open scoped Classical ComplexConjugate

variable {b : Base} {R : Ruler b} {u : Trio}

/-- The discrepancy of the two signs confines the first coordinate to a short
interval with centre depending on the other two coordinates. -/
def nearCut (b : Base) (u : Trio) : ℝ :=
  if |u.1 - u.2.1^2 / (2*u.2.2)| ≤ b.w (-176796) then broad b u else 0

def danger (R : Ruler b) (u : Trio) := R.peril u + b.w 30 * nearCut b u

private lemma cut_nn (b : Base) (u : Trio) : 0 ≤ nearCut b u := by
  unfold nearCut
  split
  · exact crate_nn ..
  exact le_rfl

private lemma cut_le (b : Base) (u : Trio) : nearCut b u ≤ 1 := by
  unfold nearCut
  split
  · exact crate_le ..
  exact zero_le_one

private lemma cut_sub (u : Trio) (h : nearCut b u ≠ 0) :
    u ∈ parcel (b.w (-117799)) (b.w (-58799)) (b.w 200) := by
  by_contra hu
  apply h
  unfold nearCut
  split
  · exact Set.indicator_of_notMem hu (fun _ => (1:ℝ))
  rfl

private lemma cut_test (b : Base) : Test (nearCut b) := by
  refine bounded_test ?_ zero_le_one (fun z => ?_) (cut_sub (b := b))
  · unfold nearCut
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (crate_test ..).meas measurable_const
  rw [abs_of_nonneg (cut_nn ..)]
  exact cut_le ..

private lemma cut_line (b : Base) (p : ℝ × ℝ) :
    (∫ a, nearCut b (a,p)) ≤
      ∫ a, crate (b.w (-176796)) (b.w (-58799)) (b.w 200) (a,p) := by
  rw [crate_line (b.nn _)]
  split
  next hp =>
    let c := p.1^2 / (2*p.2)
    let A := b.w (-176796)
    let I := Set.Icc (c-A) (c+A)
    have ha : 0 ≤ A := b.nn _
    refine le_trans (b := ∫ a : ℝ, I.indicator (fun _ => (1:ℝ)) a) ?_ ?_
    · refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun a => cut_nn ..)
        ((integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
          measurableSet_Icc) (Filter.Eventually.of_forall fun a => ?_)
      by_cases hi : a ∈ I
      · rw [Set.indicator_of_mem hi]
        exact cut_le ..
      rw [Set.indicator_of_notMem hi]
      have hn : ¬ |a-c| ≤ A := by
        intro he
        obtain ⟨hl,hr⟩ := abs_le.mp he
        exact hi ⟨by linarith, by linarith⟩
      exact le_of_eq (if_neg hn)
    change (∫ a : ℝ, (Set.Icc (c-A) (c+A)).indicator (fun _ => (1:ℝ)) a) ≤ 2*A
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
        max_eq_left (by linarith),smul_eq_mul]
    exact le_of_eq (by ring)
  next hp =>
    have he (a : ℝ) : nearCut b (a,p) = 0 := by
      by_contra hn
      exact hp (parcel_mem.mp (cut_sub _ hn)).2
    simp only [he, integral_zero, le_refl]

private lemma cut_low (hr : Rich b) : Cheap b (nearCut b) (-235394) := by
  let f := crate (b.w (-176796)) (b.w (-58799)) (b.w 200)
  have hf : Cheap b f (-235394) := Cheap.crate_cost hr (by decide)
  have hi : Integrable f (volume.prod volume) := hf.int
  have hj : Integrable (nearCut b) (volume.prod volume) := (cut_test b).int
  refine ⟨cut_test b, cut_nn b, le_trans ?_ hf.mass⟩
  change (∫ z, nearCut b z ∂volume.prod volume) ≤ ∫ z, f z ∂volume.prod volume
  rw [integral_prod_symm _ hj,integral_prod_symm _ hi]
  exact integral_mono hj.integral_prod_right hi.integral_prod_right (cut_line b)

lemma danger_low (R : Ruler b) : Cheap b (danger R) (-233070) :=
  R.peril_low.plus ((cut_low R.rich).times 30 (k := -235364) (by decide))
    (by decide) (by decide)

lemma peril_le_danger (R : Ruler b) (u : Trio) : R.peril u ≤ danger R u :=
  le_add_of_nonneg_right (mul_nonneg (b.nn _) (cut_nn ..))

private lemma opposite_abs {s d : ℝ} (hne : ¬(0 ≤ s ↔ 0 ≤ d)) :
    |d| ≤ |s-d| := by
  by_cases hs : 0 ≤ s
  · have hd := lt_of_not_ge (fun h : 0 ≤ d => hne (iff_of_true hs h))
    rw [abs_of_neg hd]
    exact le_trans (by linarith : -d ≤ s-d) (le_abs_self _)
  have hd : 0 ≤ d := by
    by_contra h
    exact hne (iff_of_false hs h)
  rw [abs_of_nonneg hd]
  exact le_trans (by linarith : d ≤ -(s-d)) (neg_le_abs _)

lemma danger_flip {x y : ℂ} {w : ℝ} (hk : Known R w x y u) (hm : Matched x y)
    (hne : ¬(0 ≤ splitSq x y ↔ 0 ≤ discr u)) : b.w 30 ≤ danger R u := by
  rcases le_total |u.2.2| R.m with hc|hc
  · exact (hk.seen.peril_flat hc).trans (peril_le_danger ..)
  have hz := abs_pos.mp (R.mp.trans_le hc)
  have hh := (mul_le_mul_of_nonneg_right (opposite_abs hne) (abs_nonneg u.2.2)).trans
    (hk.square hm hc)
  have he : discr u * u.2.2 = -2 * (u.1 - u.2.1^2 / (2*u.2.2)) := by
    unfold discr axis
    field_simp
    ring
  rw [← abs_mul,he,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0)] at hh
  have hh' : |u.1 - u.2.1^2 / (2*u.2.2)| ≤ b.w (-176796) := by
    linarith [abs_nonneg (u.1 - u.2.1^2 / (2*u.2.2))]
  rw [danger,nearCut,if_pos hh',hk.seen.all,mul_one]
  exact le_add_of_nonneg_left (R.peril_nn _)

end Twist.RL
end
