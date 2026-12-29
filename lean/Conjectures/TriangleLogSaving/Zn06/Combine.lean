import Conjectures.TriangleLogSaving.Zn06.Tail

noncomputable section
open MeasureTheory Set
namespace OneSide

lemma add_size {U V : ℝ → ℂ} {A B : ℝ} (hi : Integrable U) (hj : Integrable V)
    (ha : (∫ x, ‖U x‖) ≤ A) (hb : (∫ x, ‖V x‖) ≤ B) :
    (∫ x, ‖(U x + V x)‖) ≤ A+B := by
  refine (integral_mono (hi.add hj).norm (hi.norm.add hj.norm)
    (fun x => norm_add_le _ _)).trans ?_
  rw [integral_add' hi.norm hj.norm]
  exact add_le_add ha hb

lemma Probe.add {U V : ℝ → ℂ} {A B D E : ℝ} (hu : Probe U A B) (hv : Probe V D E)
    (ha : 0 ≤ A) (hd : 0 ≤ D) : Probe (fun x => U x + V x) (A+D) (B+E) := by
  let W := fun x => U x + V x
  have hc := hu.cont.add hv.cont
  have hw : wt W = fun x => wt U x + wt V x := funext fun _ => mul_add _ _ _
  have hdv : deriv (wt W) = fun x => deriv (wt U) x + deriv (wt V) x := by
    rw [hw]
    exact funext fun x => deriv_fun_add (hu.diff x) (hv.diff x)
  have he (x : ℝ) : err W x ≤ err U x + err V x := by
    unfold err W
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
  have hce : Continuous (err W) := by have := hu.cont; have := hv.cont; unfold err W; fun_prop
  have hei := (hu.error.add hv.error).mono' hce.aestronglyMeasurable (ae_of_all _ fun x =>
    (show ‖err W x‖ = err W x by rw [Real.norm_eq_abs,err,abs_of_nonneg (by positivity)]).trans_le (he x))
  have hq : A^2+D^2 ≤ (A+D)^2 := by nlinarith
  refine ⟨hc,hu.base.add hv.base,add_size hu.base hv.base hu.size hv.size,
    ?_,?_,?_,?_,hei,?_,?_⟩
  · rw [hw]
    exact hu.tilt.add hv.tilt
  · rw [hw]
    exact hu.diff.add hv.diff
  · rw [hdv]
    exact hu.der.add hv.der
  · rw [hdv]
    exact add_size hu.der hv.der hu.flux hv.flux
  · refine (integral_mono hei (hu.error.add hv.error) he).trans ?_
    rw [integral_add' hu.error hv.error]
    exact (add_le_add hu.small hv.small).trans hq
  · rw [integral_add hu.base hv.base]
    exact (norm_add_le _ _).trans ((add_le_add hu.cancel hv.cancel).trans hq)

lemma Pair.add {U V : ℝ → ℂ} {F G : ℂ → ℂ} {a : ℝ} (p : Pair a F U) (q : Pair a G V) :
    Pair a (fun s => F s + G s) (fun x => U x + V x) := by
  refine ⟨p.cont.add q.cont,p.line.add q.line,fun x => ?_⟩
  simp_rw [add_mul,integral_add (p.wgt x) (q.wgt x),p.inv,q.inv]

lemma box_l1 {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {D R : ℝ}
    (hc : Continuous g) (hs : ∀ x, R < |x| → g x = 0) (hr : 0 ≤ R)
    (h : ∀ x, |x| ≤ R → ‖g x‖ ≤ D) :
    Integrable g ∧ (∫ x, ‖g x‖) ≤ 2 * R * D := by
  have hi : Integrable g := hc.integrable_of_hasCompactSupport (compact hs)
  refine ⟨hi,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R) R)]
  · apply (setIntegral_mono_on hi.norm.integrableOn
      (integrableOn_const (C := D) (by simp)) measurableSet_Icc
      (fun x hx => h x (abs_le.mpr hx))).trans
    rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
    exact (by ring_nf; exact le_rfl)
  · intro x hx
    rw [hs x (lt_of_not_ge (fun he => hx (abs_le.mp he))),norm_zero]

end OneSide
