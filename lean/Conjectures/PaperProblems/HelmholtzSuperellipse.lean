import Mathlib

/-!
# Global Helmholtz waves on a superellipse

An independent answer to Agranovsky and Quinto, Injectivity of the spherical
mean operator and related problems (1996), §11, after Proposition 11.1.
Author version at
https://bpb-us-e1.wpmucdn.com/sites.tufts.edu/dist/e/6333/files/2021/01/proc.pdf .

The parameter k is the square of the frequency. We establish entire extension
from a local derivative bound, continue the trace and use a maximum principle
after complex scaling. The argument requires no Fourier measure.
-/

noncomputable section
open scoped ContDiff

namespace SuperellipseGrad

def dir (v : ℂ) (u : ℂ → ℝ) (z : ℂ) := fderiv ℝ u z v

def helm (k : ℝ) (u : ℂ → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ z, dir 1 (dir 1 u) z + dir Complex.I (dir Complex.I u) z = -k * u z

theorem contDiff_dir {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v : ℂ) :
    ContDiff ℝ ∞ (dir v u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact hd.clm_apply (contDiff_const (c := v))

theorem dir_comm {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (v w : ℂ) :
    dir v (dir w u) = dir w (dir v u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  funext z
  have hd' := hd.differentiable (by simp) z
  unfold dir
  rw [fderiv_clm_apply hd' (differentiableAt_const w),
    fderiv_clm_apply hd' (differentiableAt_const v)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hu.contDiffAt.isSymmSndFDerivAt (by simp) v w

theorem helm.dir {k : ℝ} {u : ℂ → ℝ} (hu : helm k u) (v : ℂ) :
    helm k (SuperellipseGrad.dir v u) := by
  refine ⟨contDiff_dir hu.1 v, fun z => ?_⟩
  have hdiff (w : ℂ) : DifferentiableAt ℝ (SuperellipseGrad.dir w (SuperellipseGrad.dir w u)) z :=
    (contDiff_dir (contDiff_dir hu.1 w) w).differentiable (by simp) z
  have heq := congrArg (fun f : ℂ → ℝ => fderiv ℝ f z v) (funext hu.2)
  rw [fderiv_fun_add (hdiff 1) (hdiff Complex.I),
    fderiv_const_mul (hu.1.differentiable (by simp) z)] at heq
  rw [dir_comm hu.1 1 v, dir_comm hu.1 Complex.I v,
    dir_comm (contDiff_dir hu.1 1) 1 v, dir_comm (contDiff_dir hu.1 Complex.I) Complex.I v]
  exact heq

theorem iteratedFDeriv_dir_apply {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (n : ℕ) (z v : ℂ) (m : Fin n → ℂ) :
    iteratedFDeriv ℝ n (dir v u) z m = iteratedFDeriv ℝ n (fderiv ℝ u) z m v := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  change iteratedFDeriv ℝ n ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ u) z m = _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hd.contDiffAt (by simp)]
  rfl

theorem norm_iteratedFDeriv_succ_le {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (n : ℕ) (z : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖iteratedFDeriv ℝ n (dir v u) z‖ ≤ C) :
    ‖iteratedFDeriv ℝ (n + 1) u z‖ ≤ C := by
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  rw [← iteratedFDeriv_dir_apply hu n z v m]
  exact ContinuousMultilinearMap.le_of_opNorm_le (h v hv.le) m

end SuperellipseGrad

end

namespace SuperellipseGrad

theorem higher {k : ℝ} (hk : 0 < k)
    (hgrad : ∀ {u : ℂ → ℝ}, helm k u → ∀ (z : ℂ) (r M : ℝ), 0 < r → k * r ^ 2 ≤ 1 →
      0 ≤ M → (∀ x : ℂ, dist x z ≤ r → |u x| ≤ M) →
      ∀ v : ℂ, ‖v‖ ≤ 1 → |dir v u z| ≤ 20 * M / r)
    {u : ℂ → ℝ} (hu : helm k u) (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n u z‖ ≤ M * (n.factorial : ℝ) / R ^ n := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (81 * R)).exists_bound_of_continuousOn
    hu.1.continuous.continuousOn
  let B := |C| + 1
  have hB : 0 < B := by unfold B; positivity
  -- The offset makes the gradient estimate applicable even for the first few orders.
  let A := 80 * R * (k + 1)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨B * Real.exp A, by positivity, ?_⟩
  intro z hz n
  let r := 80 * R / ((n : ℝ) + A)
  have hr : 0 < r := by unfold r; positivity
  have hrn : (n : ℝ) * r ≤ 80 * R := by
    unfold r
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hR hA]
  have hkr : k * r ^ 2 ≤ 1 := by
    have ht : (k + 1) * r ≤ 1 := by
      unfold r
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      unfold A
      nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
    have h₁ : r ≤ 1 := by nlinarith [mul_pos hk hr]
    have h₂ : k * r ≤ 1 := by nlinarith
    calc
      k * r ^ 2 = (k * r) * r := by ring
      _ ≤ 1 * 1 := mul_le_mul h₂ h₁ hr.le zero_le_one
      _ = 1 := one_mul _
  have step (j : ℕ) : ∀ {f : ℂ → ℝ}, helm k f → ∀ L : ℝ, 0 ≤ L →
      (∀ x : ℂ, dist x z ≤ (j : ℝ) * r → |f x| ≤ L) →
      ‖iteratedFDeriv ℝ j f z‖ ≤ L * (20 / r) ^ j := by
    induction j with
    | zero =>
      intro f _ L _ h
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one]
      exact h z (by simp)
    | succ j ih =>
      intro f hf L hL h
      refine norm_iteratedFDeriv_succ_le hf.1 j z (by positivity) ?_
      intro v hv
      rw [pow_succ', ← mul_assoc, ← mul_div_assoc, mul_comm L]
      refine ih (hf.dir v) (20 * L / r) (by positivity) ?_
      intro x hx
      refine hgrad hf x r L hr hkr hL (fun y hy => h y ?_) v hv
      rw [Nat.cast_succ]
      linarith [dist_triangle y x z]
  have hball (x : ℂ) (hx : dist x z ≤ (n : ℝ) * r) : |u x| ≤ B := by
    have hx' : x ∈ Metric.closedBall (0 : ℂ) (81 * R) := by
      rw [Metric.mem_closedBall]
      have hdist := dist_triangle x z 0
      rw [dist_zero_right z] at hdist
      linarith
    rw [← Real.norm_eq_abs]
    exact (hC x hx').trans ((le_abs_self C).trans (by unfold B; linarith))
  have hpow : ((n : ℝ) + A) ^ n ≤ Real.exp A * 4 ^ n * (n.factorial : ℝ) := by
    have he := Real.pow_div_factorial_le_exp (x := (n : ℝ) + A) (by positivity) n
    apply ((div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp he).trans
    have hexp : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
      simp
    rw [Real.exp_add, hexp, mul_comm _ (Real.exp A)]
    gcongr
    linarith [Real.exp_one_lt_three]
  have hratio : 20 / r = ((n : ℝ) + A) / (4 * R) := by
    unfold r
    field_simp
    ring
  calc
    ‖iteratedFDeriv ℝ n u z‖ ≤ B * (20 / r) ^ n := step n hu B hB.le hball
    _ = B * ((n : ℝ) + A) ^ n / (4 * R) ^ n := by
      rw [hratio, div_pow, mul_div_assoc]
    _ ≤ B * (Real.exp A * 4 ^ n * (n.factorial : ℝ)) / (4 * R) ^ n := by gcongr
    _ = B * Real.exp A * (n.factorial : ℝ) / R ^ n := by
      rw [mul_pow]
      field_simp

end SuperellipseGrad

/-!
# Complexifying an everywhere convergent real Taylor expansion

The two variables are the independent complexifications of the real and
imaginary coordinates. A choice of one of the two basis vectors in each slot
yields a complex multilinear monomial. Bounding all these monomials gives
a formal multilinear series with infinite radius of convergence.
-/

noncomputable section

open Finset
open scoped NNReal ENNReal

namespace SuperellipsePower

private def axis : Bool → ℂ
  | false => 1
  | true => Complex.I

private def coord : Bool → (ℂ × ℂ) →L[ℂ] ℂ
  | false => ContinuousLinearMap.fst ℂ ℂ ℂ
  | true => ContinuousLinearMap.snd ℂ ℂ ℂ

private def component (z : ℂ) : Bool → ℝ
  | false => z.re
  | true => z.im

private lemma axis_norm (b : Bool) : ‖axis b‖ = 1 := by
  cases b <;> simp [axis]

private lemma coord_norm (b : Bool) : ‖coord b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  cases b
  · exact norm_fst_le z
  · exact norm_snd_le z

private lemma coord_real (z : ℂ) (b : Bool) :
    coord b ((z.re : ℂ),(z.im : ℂ)) = (component z b : ℂ) := by
  cases b <;> rfl

private lemma axes_sum (z : ℂ) : (∑ b, component z b • axis b) = z := by
  simp [axis,component,Complex.real_smul,add_comm,Complex.re_add_im]

private def monomial {n : ℕ} (s : Fin n → Bool) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun i => coord (s i))

private lemma monomial_norm {n : ℕ} (s : Fin n → Bool) : ‖monomial s‖ ≤ 1 := by
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [ContinuousMultilinearMap.norm_mkPiAlgebra,one_mul]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => coord_norm (s i))

private def series (u : ℂ → ℝ) : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ :=
  fun n => ∑ s : Fin n → Bool,
    (((iteratedFDeriv ℝ n u 0 (fun i => axis (s i))) / (n.factorial : ℝ) : ℝ) : ℂ) •
      monomial s

private lemma expand {n : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℝ) (z : ℂ) :
    D (fun _ => z) =
      ∑ s : Fin n → Bool, (∏ i, component z (s i)) * D (fun i => axis (s i)) := by
  have h := D.map_sum (α := fun _ => Bool) (fun _ b => component z b • axis b)
  simp only [axes_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact D.map_smul_univ (fun i => component z (s i)) (fun i => axis (s i))

private lemma on_real (u : ℂ → ℝ) (z : ℂ) (n : ℕ) :
    series u n (fun _ => ((z.re : ℂ),(z.im : ℂ))) =
      ((iteratedFDeriv ℝ n u 0 (fun _ => z) / (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [expand (iteratedFDeriv ℝ n u 0) z,Finset.sum_div,Complex.ofReal_sum]
  simp only [series,sum_apply,smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [monomial,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,coord_real,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_prod]
  ring

private lemma series_norm (u : ℂ → ℝ) (n : ℕ) :
    ‖series u n‖ ≤ (2:ℝ)^n * (‖iteratedFDeriv ℝ n u 0‖ / n.factorial) := by
  unfold series
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _s : Fin n → Bool, ‖iteratedFDeriv ℝ n u 0‖ / (n.factorial : ℝ) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [norm_smul,Complex.norm_real]
      refine (mul_le_of_le_one_right (norm_nonneg _) (monomial_norm s)).trans ?_
      rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
      exact div_le_div_of_nonneg_right
        (by simpa [axis_norm] using
          (iteratedFDeriv ℝ n u 0).le_opNorm (fun i => axis (s i))) (by positivity)
    _ = _ := by simp

/-- The real Taylor identity and coefficient estimates at zero suffice.
The complex variables specialize independently to the two real coordinates. -/
theorem holomorphic_extension (u : ℂ → ℝ) (M : ℝ → ℝ)
    (hM : ∀ R : ℝ, 0 < R → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n u 0‖ ≤ M R * (n.factorial : ℝ) / R^n)
    (hTaylor : ∀ z : ℂ, HasSum (fun n : ℕ =>
      iteratedFDeriv ℝ n u 0 (fun _ => z) / (n.factorial : ℝ)) (u z)) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
      ∀ z : ℂ, F ((z.re : ℂ),(z.im : ℂ)) = (u z : ℂ) := by
  refine ⟨(series u).sum, ?_, ?_⟩
  · intro z _
    let r : ℝ≥0 := ‖z‖₊ + 1
    have hr : (0 : ℝ) < r := by simp [r]; positivity
    have hrad : (r : ℝ≥0∞) ≤ (series u).radius := by
      apply (series u).le_radius_of_bound (M (2 * r))
      intro n
      apply (mul_le_mul_of_nonneg_right (series_norm u n) (by positivity : 0 ≤ (r : ℝ) ^ n)).trans
      have hn := hM (2 * r) (by positivity) n
      rw [le_div_iff₀ (by positivity), mul_pow] at hn
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact le_trans (le_of_eq (by ring)) hn
    apply (series u).analyticOnNhd z
    apply lt_of_lt_of_le _ hrad
    rw [edist_zero_right]
    exact ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < r from lt_add_one _)
  · intro z
    unfold FormalMultilinearSeries.sum
    simp_rw [on_real]
    exact (Complex.hasSum_ofReal.mpr (hTaylor z)).tsum_eq

end SuperellipsePower
end

/-! Real Taylor series under uniform factorial estimates on all centered balls. -/

namespace SuperellipseSum
open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}

private theorem term_bound {R M : ℝ} (hR : 0 < R) (z w : E) (n : ℕ)
    (h : ‖iteratedFDeriv ℝ n u w‖ ≤ M * (n.factorial : ℝ) / R ^ n) :
    ‖iteratedFDeriv ℝ n u w (fun _ => z) / (n.factorial : ℝ)‖ ≤ M * (‖z‖ / R) ^ n := by
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have he := (iteratedFDeriv ℝ n u w).le_opNorm (fun _ => z)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  rw [norm_div, Real.norm_of_nonneg hn.le, div_pow]
  refine (div_le_div_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_right h (by positivity))) hn.le).trans_eq ?_
  field_simp

/-- The ordinary Taylor remainder on the line t ↦ t • z is a single
diagonal derivative evaluated between the origin and z. -/
private theorem line_remainder (hu : ContDiff ℝ ∞ u) (z : E) (n : ℕ) :
    ∃ w : E, ‖w‖ ≤ ‖z‖ ∧
      u z - (∑ i ∈ Finset.range (n + 1),
        iteratedFDeriv ℝ i u 0 (fun _ => z) / (i.factorial : ℝ)) =
        iteratedFDeriv ℝ (n + 1) u w (fun _ => z) / ((n + 1).factorial : ℝ) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ z
  have hL (t : ℝ) : L t = t • z := rfl
  have h1 : L 1 = z := by rw [hL, one_smul]
  have hf : ContDiff ℝ ∞ (u ∘ L) := hu.comp L.contDiff
  have hd (i : ℕ) (t : ℝ) :
      iteratedDeriv i (u ∘ L) t = iteratedFDeriv ℝ i u (L t) (fun _ => z) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hu t (by simp)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, h1]
  have htay : taylorWithinEval (u ∘ L) n (uIcc 0 1) 0 1 =
      ∑ i ∈ Finset.range (n + 1),
        iteratedFDeriv ℝ i u 0 (fun _ => z) / (i.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hfi : ContDiffAt ℝ i (u ∘ L) 0 := (hf.of_le (by simp)).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      hfi left_mem_uIcc, hd, map_zero, sub_zero, one_pow, mul_one, smul_eq_mul,
      div_eq_mul_inv, mul_comm]
  obtain ⟨t, ht, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n)
    (zero_ne_one : (0 : ℝ) ≠ 1) (hf.of_le (by simp)).contDiffOn
  rw [uIoo_of_lt zero_lt_one] at ht
  refine ⟨L t, ?_, ?_⟩
  · rw [hL, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  · rw [Function.comp_apply, h1, htay, hd, sub_zero, one_pow, mul_one] at h
    exact h

/-- Uniform factorial estimates on each closed ball give an absolutely
convergent Taylor series at the origin with sum u z. -/
theorem taylor (hu : ContDiff ℝ ∞ u)
    (hb : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧ ∀ w : E, ‖w‖ ≤ R → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n u w‖ ≤ M * (n.factorial : ℝ) / R ^ n)
    (z : E) :
    HasSum (fun n : ℕ => iteratedFDeriv ℝ n u 0 (fun _ => z) / (n.factorial : ℝ)) (u z) := by
  let R := ‖z‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hz : ‖z‖ < R := by unfold R; linarith
  obtain ⟨M, _, hM⟩ := hb R hR
  let a (n : ℕ) := iteratedFDeriv ℝ n u 0 (fun _ => z) / (n.factorial : ℝ)
  have hg : Summable (fun n : ℕ => M * (‖z‖ / R) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hR).mpr hz)).mul_left M
  have hs : Summable (fun n => ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => term_bound hR z 0 n (hM 0 (by simpa using hR.le) n)) hg
  refine hasSum_of_subseq_of_summable hs (s := fun n => Finset.range (n + 1))
    (tendsto_finset_range.comp (tendsto_add_atTop_nat 1)) ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (hg.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1))
  intro n
  obtain ⟨w, hw, h⟩ := line_remainder hu z n
  change ‖(∑ i ∈ Finset.range (n + 1), a i) - u z‖ ≤ M * (‖z‖ / R) ^ (n + 1)
  rw [norm_sub_rev]
  unfold a
  rw [h]
  exact term_bound hR z w _ (hM w (hw.trans hz.le) _)

end SuperellipseSum

namespace SuperellipseExtend

open SuperellipseGrad

/-- A uniform local gradient estimate for the Helmholtz equation gives an entire
extension in the two independent complexified coordinates. -/
theorem extend {k : ℝ} (hk : 0 < k)
    (hgrad : ∀ {u : ℂ → ℝ}, helm k u → ∀ (z : ℂ) (r M : ℝ), 0 < r → k * r ^ 2 ≤ 1 →
      0 ≤ M → (∀ x : ℂ, dist x z ≤ r → |u x| ≤ M) →
      ∀ v : ℂ, ‖v‖ ≤ 1 → |dir v u z| ≤ 20 * M / r)
    {u : ℂ → ℝ} (hu : helm k u) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
      ∀ z : ℂ, F ((z.re : ℂ),(z.im : ℂ)) = (u z : ℂ) := by
  have hb := SuperellipseGrad.higher hk hgrad hu
  let M (R : ℝ) := if hR : 0 < R then (hb R hR).choose else 0
  refine SuperellipsePower.holomorphic_extension u M ?_ (SuperellipseSum.taylor hu.1 hb)
  intro R hR n
  rw [show M R = (hb R hR).choose from dite_eq_left hR]
  exact (hb R hR).choose_spec.2 0 (by simpa using hR.le) n

end SuperellipseExtend

/-!
# Continuing entire functions across a real Fermat oval

Inside the unit disk the analytic graph of the principal root of 1 - z^d
avoids a branch cut. A change to the other coordinate of the graph permits
an arbitrary d-th root of unity as the new phase. This proves rotation
without a connectivity theorem for complex algebraic curves.
-/

namespace SuperellipseCurve

open Set Metric

noncomputable section

private def root (d : ℕ) (z : ℂ) : ℂ :=
  (1 - z ^ d) ^ (((d : ℝ)⁻¹ : ℝ) : ℂ)

private def graph (d : ℕ) (v z : ℂ) : ℂ × ℂ :=
  (z, v * root d z)

private def Vanishes (U : ℂ × ℂ → ℂ) (d : ℕ) (v : ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → U (graph d v z) = 0

variable {d : ℕ} {U : ℂ × ℂ → ℂ}

private lemma swap_diff (hu : Differentiable ℂ U) :
    Differentiable ℂ (U ∘ Prod.swap) :=
  hu.comp (differentiable_snd.prodMk differentiable_fst)

private lemma root_diff (hd : d ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (root d) z := by
  have hh : (z ^ d).re < 1 := by
    apply (Complex.re_le_norm (z ^ d)).trans_lt
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hd
  apply ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.pow d)).cpow_const
  apply Complex.mem_slitPlane_iff.mpr
  left
  change 0 < ((1 : ℂ) - z ^ d).re
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr hh

private lemma graph_analytic (hu : Differentiable ℂ U) (hd : d ≠ 0) (v : ℂ) :
    AnalyticOnNhd ℂ (fun z => U (graph d v z)) (ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  have hg : DifferentiableAt ℂ (graph d v) z :=
    differentiableAt_id.prodMk ((differentiableAt_const v).mul (root_diff hd hz))
  exact ((hu _).comp z hg).differentiableWithinAt

private lemma graph_continues (hu : Differentiable ℂ U) (hd : d ≠ 0)
    {v : ℂ} {r : ℝ} (hr : r < 1) {s : Set ℂ} (hs : s.Infinite)
    (hsr : ∀ z ∈ s, ‖z‖ ≤ r) (hsz : ∀ z ∈ s, U (graph d v z) = 0) :
    Vanishes U d v := by
  obtain ⟨p, hp, hacc⟩ := hs.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 r)
    (fun z hz => by rw [mem_closedBall, dist_zero_right]; exact hsr z hz)
  have hp' : p ∈ ball (0 : ℂ) 1 :=
    mem_ball.mpr ((mem_closedBall.mp hp).trans_lt hr)
  have h := (graph_analytic hu hd v).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected hp'
    ((accPt_iff_frequently_nhdsNE.mp hacc).mono hsz)
  intro z hz
  exact h (show z ∈ ball (0 : ℂ) 1 by rwa [mem_ball, dist_zero_right])

private lemma root_eval (hd : d ≠ 0) (he : Even d) {v : ℂ} (hv : v ^ d = 1)
    {x y : ℝ} (h : x ^ d + y ^ d = 1) :
    root d (v * x) = (↑|y| : ℂ) := by
  have h' : (1 : ℂ) - (v * x) ^ d = ((|y| ^ d : ℝ) : ℂ) := by
    rw [mul_pow, hv, one_mul, he.pow_abs]
    exact_mod_cast (show 1 - x ^ d = y ^ d by linarith)
  unfold root
  rw [h', ← Complex.ofReal_cpow (pow_nonneg (abs_nonneg _) _),
    Real.pow_rpow_inv_natCast (abs_nonneg _) hd]

private lemma root_real (hd : d ≠ 0) (he : Even d) {x y : ℝ}
    (h : x ^ d + y ^ d = 1) :
    root d x = (↑|y| : ℂ) := by
  simpa using root_eval hd he (one_pow d : (1 : ℂ) ^ d = 1) h

private lemma phase_norm (hd : d ≠ 0) {v : ℂ} (hv : v ^ d = 1) (t : ℝ) :
    ‖v * t‖ = |t| := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hv hd, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

private lemma phase_graph (hd : d ≠ 0) (he : Even d) {v u : ℂ}
    (hv : v ^ d = 1) (hu : u ^ d = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1/2))
    (hV : Vanishes U d v) :
    (U ∘ Prod.swap) (graph d u (v * t)) = 0 := by
  have ht0 := ht.1
  have ht1 : t ^ d < 1 := pow_lt_one₀ ht0.le (ht.2.trans (by norm_num)) hd
  let s := (1 - t ^ d) ^ ((d : ℝ)⁻¹)
  have hs0 : 0 < s := Real.rpow_pos_of_pos (sub_pos.mpr ht1) _
  have hts : t ^ d + s ^ d = 1 := by
    dsimp [s]
    rw [Real.rpow_inv_natCast_pow (sub_nonneg.mpr ht1.le) hd, add_sub_cancel]
  have hs1 : s < 1 := by
    apply lt_of_pow_lt_pow_left₀ d zero_le_one
    rw [one_pow]
    linarith [pow_pos ht0 d]
  have h' := hV (u * s) (by rw [phase_norm hd hu, abs_of_pos hs0]; exact hs1)
  have hst : s ^ d + t ^ d = 1 := (add_comm _ _).trans hts
  change U (u * (s : ℂ), v * root d (u * s)) = 0 at h'
  change U (u * root d (v * t), v * t) = 0
  rw [root_eval hd he hv hts, abs_of_pos hs0]
  rwa [root_eval hd he hu hst, abs_of_pos ht0] at h'

/-- On the shared arc, use the other coordinate as parameter. The new
phase is unrestricted since it disappears upon taking the d-th power. -/
private lemma cross_graph (hU : Differentiable ℂ U) (hd : d ≠ 0) (he : Even d)
    {v : ℂ} (hv : v ^ d = 1) (hV : Vanishes U d v) (u : ℂ) (hu : u ^ d = 1) :
    Vanishes (U ∘ Prod.swap) d u := by
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, zero_pow hd] at hv
    exact zero_ne_one hv
  let f : ℝ → ℂ := fun t => v * t
  have hf : Function.Injective f :=
    fun _ _ h => Complex.ofReal_injective (mul_left_cancel₀ hv0 h)
  apply graph_continues (swap_diff hU) hd (r := 1/2) (by norm_num)
    ((Ioo_infinite (show (0 : ℝ) < 1/2 by norm_num)).image hf.injOn)
  · rintro _ ⟨t, ht, rfl⟩
    change ‖v * t‖ ≤ 1/2
    rw [phase_norm hd hv, abs_of_pos ht.1]
    exact ht.2.le
  · rintro _ ⟨t, ht, rfl⟩
    exact phase_graph hd he hv hu ht hV

private def Full (U : ℂ × ℂ → ℂ) (d : ℕ) : Prop :=
  ∀ v : ℂ, v ^ d = 1 → Vanishes U d v

private lemma complete_graph (hU : Differentiable ℂ U) (hd : d ≠ 0) (he : Even d)
    {v : ℂ} (hv : v ^ d = 1) (hV : Vanishes U d v) :
    Full U d ∧ Full (U ∘ Prod.swap) d := by
  have h' : Full (U ∘ Prod.swap) d := cross_graph hU hd he hv hV
  exact ⟨cross_graph (swap_diff hU) hd he (one_pow d) (h' 1 (one_pow d)), h'⟩

private def patch (U : ℂ × ℂ → ℂ) (d : ℕ) (r : ℝ) (v : ℂ) : Set (ℂ × ℂ) :=
  graph d v '' {z | ‖z‖ ≤ r ∧ U (graph d v z) = 0}

private def band (U : ℂ × ℂ → ℂ) (d : ℕ) (r : ℝ) : Set (ℂ × ℂ) :=
  patch U d r 1 ∪ patch U d r (-1)

private lemma finite_band (hU : Differentiable ℂ U) (hd : d ≠ 0) (he : Even d)
    {r : ℝ} (hr : r < 1) (hf : ¬Full U d) :
    (band U d r).Finite := by
  have aux : ∀ v : ℂ, v ^ d = 1 → (patch U d r v).Finite := by
    intro v hv
    unfold patch
    apply Set.Finite.image
    by_contra hi
    have hz : Vanishes U d v :=
      graph_continues hU hd hr hi (fun _ h => h.1) (fun _ h => h.2)
    exact hf (complete_graph hU hd he hv hz).1
  exact (aux 1 (one_pow d)).union (aux (-1) (by rw [he.neg_pow, one_pow]))

private lemma mem_band (hd : d ≠ 0) (he : Even d) {r : ℝ} (hr : 0 ≤ r)
    {x y : ℝ} (hxy : x ^ d + y ^ d = 1) (hz : U (x, y) = 0)
    (hx : x ^ d ≤ r ^ d) :
    ((x : ℂ), (y : ℂ)) ∈ band U d r := by
  have hx' : ‖(x : ℂ)‖ ≤ r := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_of_pow_le_pow_left₀ hd hr ((he.pow_abs x).le.trans hx)
  have aux : ∀ v : ℂ, v * root d x = y → ((x : ℂ), (y : ℂ)) ∈ patch U d r v := by
    intro v hv
    have heq : graph d v x = ((x : ℂ), (y : ℂ)) := Prod.ext rfl hv
    exact ⟨x, ⟨hx', by rw [heq]; exact hz⟩, heq⟩
  rcases le_total 0 y with hy | hy
  · exact Or.inl (aux 1 (by rw [one_mul, root_real hd he hxy, abs_of_nonneg hy]))
  · exact Or.inr (aux (-1) (by
      rw [neg_one_mul, root_real hd he hxy, abs_of_nonpos hy, Complex.ofReal_neg, neg_neg]))

/-- The two compact coordinate strips cover the normalized oval. If no
graph continued, their four signed pieces would each have finite zero set. -/
private lemma full_of_infinite (hU : Differentiable ℂ U) (hd : d ≠ 0) (he : Even d)
    (hz : {p : ℝ × ℝ | p.1 ^ d + p.2 ^ d = 1 ∧ U (p.1, p.2) = 0}.Infinite) :
    Full U d ∧ Full (U ∘ Prod.swap) d := by
  by_contra h
  have h₁ : ¬ Full U d := fun hf =>
    h (complete_graph hU hd he (one_pow d) (hf 1 (one_pow d)))
  have h₂ : ¬ Full (U ∘ Prod.swap) d := fun hf =>
    h ⟨cross_graph (swap_diff hU) hd he (one_pow d) (hf 1 (one_pow d)), hf⟩
  let r := (1/2 : ℝ) ^ ((d : ℝ)⁻¹)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hr : r ^ d = (1/2 : ℝ) := Real.rpow_inv_natCast_pow (by norm_num) hd
  have hfinite := (finite_band hU hd he hr1 h₁).union
    ((finite_band (swap_diff hU) hd he hr1 h₂).image Prod.swap)
  apply hz
  refine Set.Finite.of_finite_image ?_
    (Complex.ofReal_injective.prodMap Complex.ofReal_injective).injOn
  apply hfinite.subset
  rintro _ ⟨⟨x, y⟩, ⟨hxy, hzero⟩, rfl⟩
  change x ^ d + y ^ d = 1 at hxy
  change U (x, y) = 0 at hzero
  rcases le_total (x ^ d) (y ^ d) with hle | hle
  · exact Or.inl (mem_band hd he hr0 hxy hzero (by linarith))
  · exact Or.inr ⟨((y : ℂ), (x : ℂ)), mem_band (U := U ∘ Prod.swap) hd he hr0
      ((add_comm _ _).trans hxy) hzero (by linarith), rfl⟩

private lemma eval_full (hd : d ≠ 0) (he : Even d) (hf : Full U d)
    {v w : ℂ} (hv : v ^ d = 1) (hw : w ^ d = 1)
    {x y : ℝ} (hxy : x ^ d + y ^ d = 1) (hx : x ^ d < 1) :
    U (v * x, w * y) = 0 := by
  have hx' : ‖v * x‖ < 1 := by
    rw [phase_norm hd hv]
    apply lt_of_pow_lt_pow_left₀ d zero_le_one
    rwa [he.pow_abs, one_pow]
  rcases le_total 0 y with hy | hy
  · have h := hf w hw (v * x) hx'
    simpa only [graph, root_eval hd he hv hxy, abs_of_nonneg hy] using h
  · have h := hf (-w) ((he.neg_pow w).trans hw) (v * x) hx'
    simpa only [graph, root_eval hd he hv hxy, abs_of_nonpos hy,
      Complex.ofReal_neg, neg_mul_neg] using h

private lemma rotate_unit (hU : Differentiable ℂ U) (hd : d ≠ 0) (he : Even d)
    (hz : {p : ℝ × ℝ | p.1 ^ d + p.2 ^ d = 1 ∧ U (p.1, p.2) = 0}.Infinite)
    {v w : ℂ} (hv : v ^ d = 1) (hw : w ^ d = 1)
    {x y : ℝ} (hxy : x ^ d + y ^ d = 1) :
    U (v * x, w * y) = 0 := by
  obtain ⟨hf, hg⟩ := full_of_infinite hU hd he hz
  rcases lt_or_ge (x ^ d) 1 with hx | hx
  · exact eval_full hd he hf hv hw hxy hx
  · exact eval_full hd he hg hw hv ((add_comm _ _).trans hxy) (by linarith)

/-- On a positive diagonal Fermat oval, infinitely many zeros force vanishing
after independent rotations in the two coordinates by d-th roots of unity. -/
theorem rotateBoth {U : ℂ × ℂ → ℂ} (hu : Differentiable ℂ U)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {d : ℕ} (hd : d ≠ 0) (he : Even d)
    (hz : {p : ℝ × ℝ | a * p.1 ^ d + b * p.2 ^ d = 1 ∧ U (p.1, p.2) = 0}.Infinite)
    {v w : ℂ} (hv : v ^ d = 1) (hw : w ^ d = 1) :
    ∀ x y : ℝ, a * x ^ d + b * y ^ d = 1 → U (v * x, w * y) = 0 := by
  let A := a ^ ((d : ℝ)⁻¹)
  let B := b ^ ((d : ℝ)⁻¹)
  have hA : 0 < A := Real.rpow_pos_of_pos ha _
  have hB : 0 < B := Real.rpow_pos_of_pos hb _
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hAd : A ^ d = a := Real.rpow_inv_natCast_pow ha.le hd
  have hBd : B ^ d = b := Real.rpow_inv_natCast_pow hb.le hd
  let V : ℂ × ℂ → ℂ := fun p => U (p.1 / A, p.2 / B)
  have hV : Differentiable ℂ V :=
    hu.comp ((differentiable_fst.mul_const (A : ℂ)⁻¹).prodMk
      (differentiable_snd.mul_const (B : ℂ)⁻¹))
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (A * p.1, B * p.2)
  have hFi : Function.Injective F := by
    intro p q h
    exact Prod.ext (mul_left_cancel₀ hA.ne' (congrArg Prod.fst h))
      (mul_left_cancel₀ hB.ne' (congrArg Prod.snd h))
  have hVz : {p : ℝ × ℝ | p.1 ^ d + p.2 ^ d = 1 ∧ V (p.1, p.2) = 0}.Infinite := by
    apply (hz.image hFi.injOn).mono
    rintro _ ⟨p, ⟨hp, hz'⟩, rfl⟩
    constructor
    · change (A * p.1) ^ d + (B * p.2) ^ d = 1
      rwa [mul_pow, mul_pow, hAd, hBd]
    · change U (((A * p.1 : ℝ) : ℂ) / A, ((B * p.2 : ℝ) : ℂ) / B) = 0
      rwa [Complex.ofReal_mul, Complex.ofReal_mul,
        mul_div_cancel_left₀ _ hA', mul_div_cancel_left₀ _ hB']
  intro x y hxy
  have hn : (A * x) ^ d + (B * y) ^ d = 1 := by
    rwa [mul_pow, mul_pow, hAd, hBd]
  have hvw := rotate_unit hV hd he hVz hv hw hn
  change U (v * ((A * x : ℝ) : ℂ) / A, w * ((B * y : ℝ) : ℂ) / B) = 0 at hvw
  rwa [Complex.ofReal_mul, Complex.ofReal_mul, mul_div_assoc,
    mul_div_cancel_left₀ _ hA', mul_div_assoc, mul_div_cancel_left₀ _ hB'] at hvw

/-- Analytic continuation from infinitely many real zeros to the simultaneous
root-of-unity rotations of the whole real oval, including its four vertices. -/
theorem rotate {U : ℂ × ℂ → ℂ} (hu : Differentiable ℂ U)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {d : ℕ} (hd : 4 ≤ d) (he : Even d)
    (hz : {p : ℝ × ℝ | a * p.1 ^ d + b * p.2 ^ d = 1 ∧ U (p.1, p.2) = 0}.Infinite)
    {w : ℂ} (hw : w ^ d = 1) :
    ∀ x y : ℝ, a * x ^ d + b * y ^ d = 1 → U (w * x, w * y) = 0 :=
  rotateBoth hu ha hb (by omega) he hz hw hw

end

end SuperellipseCurve

noncomputable section
open scoped ContDiff Topology
open Filter

namespace SuperellipseScale

/-- Squared modulus on a scalar multiple of the real plane in two complex variables. -/
def D (F : ℂ × ℂ → ℂ) (α : ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖F (α * p.1, α * p.2)‖ ^ 2

theorem continuous_D {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) (α : ℂ) :
    Continuous (D F α) := by
  have hf : Continuous F := (hF.contDiff (n := ∞)).continuous
  unfold D
  fun_prop

private def plane : ℂ →L[ℝ] ℂ × ℂ :=
  (Complex.ofRealCLM.comp Complex.reCLM).prod (Complex.ofRealCLM.comp Complex.imCLM)

private def dir (v : ℂ × ℂ) (F : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := fderiv ℂ F z v

private theorem smooth_dir {F : ℂ × ℂ → ℂ} (hF : ContDiff ℂ ∞ F) (v : ℂ × ℂ) :
    ContDiff ℂ ∞ (dir v F) := by
  have hf : ContDiff ℂ ∞ (fderiv ℂ F) := hF.fderiv_right (by simp)
  exact hf.clm_apply (contDiff_const (c := v))

/-- Restriction of a complex directional derivative in a real direction. -/
private theorem restrict_dir {u : ℂ → ℝ} {F : ℂ × ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hF : ContDiff ℂ ∞ F)
    (he : ∀ z, F (plane z) = (u z : ℂ)) (v z : ℂ) :
    dir (plane v) F (plane z) = (SuperellipseGrad.dir v u z : ℂ) := by
  have hl := (((hF.differentiable (by simp) (plane z)).hasFDerivAt.restrictScalars ℝ).comp
    z plane.hasFDerivAt)
  have hr := Complex.ofRealCLM.hasFDerivAt.comp z (hu.differentiable (by simp) z).hasFDerivAt
  have heq : F ∘ plane = Complex.ofRealCLM ∘ u := funext he
  rw [heq] at hl
  exact DFunLike.congr_fun (hl.unique hr) v

private theorem restrict_twice {u : ℂ → ℝ} {F : ℂ × ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hF : ContDiff ℂ ∞ F)
    (he : ∀ z, F (plane z) = (u z : ℂ)) (v z : ℂ) :
    dir (plane v) (dir (plane v) F) (plane z) = (SuperellipseGrad.dir v (SuperellipseGrad.dir v u) z : ℂ) :=
  restrict_dir (SuperellipseGrad.contDiff_dir hu v) (smooth_dir hF (plane v)) (restrict_dir hu hF he v) v z

private theorem identity_real {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (h : ∀ t : ℝ, g t = 0) (z : ℂ) : g z = 0 := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ _ ↦ by simp_all
  have hz : ∃ᶠ w in 𝓝[≠] ((0 : ℝ) : ℂ), g w = 0 :=
    ht.frequently (Frequently.of_forall h)
  have ha : AnalyticOnNhd ℂ g Set.univ := fun w _ => hg.analyticAt w
  exact congrFun (ha.eq_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const hz) z

/-- Continue the equation along the complex line through a prescribed real point. -/
private theorem scaled_helm {k : ℝ} {u : ℂ → ℝ} {F : ℂ × ℂ → ℂ}
    (hu : SuperellipseGrad.helm k u) (hF : ContDiff ℂ ∞ F)
    (he : ∀ z, F (plane z) = (u z : ℂ)) (α : ℂ) (p : ℝ × ℝ) :
    let z : ℂ × ℂ := (α * p.1, α * p.2)
    dir (1,0) (dir (1,0) F) z + dir (0,1) (dir (0,1) F) z = -(k : ℂ) * F z := by
  let G (z : ℂ × ℂ) := dir (1,0) (dir (1,0) F) z + dir (0,1) (dir (0,1) F) z -
    -(k : ℂ) * F z
  have hG : Differentiable ℂ G := by
    have hd (v : ℂ × ℂ) : Differentiable ℂ (dir v (dir v F)) :=
      (smooth_dir (smooth_dir hF v) v).differentiable (by simp)
    exact ((hd (1,0)).add (hd (0,1))).sub ((hF.differentiable (by simp)).const_mul _)
  have hr (z : ℂ) : G (plane z) = 0 := by
    have hx : plane 1 = (1,0) := by simp [plane]
    have hy : plane Complex.I = (0,1) := by simp [plane]
    unfold G
    rw [← hx, ← hy, restrict_twice hu.1 hF he, restrict_twice hu.1 hF he, he,
      ← Complex.ofReal_add, hu.2 z, Complex.ofReal_mul, Complex.ofReal_neg, sub_self]
  let line (a : ℂ) : ℂ × ℂ := (a * p.1, a * p.2)
  have hl : Differentiable ℂ line := by unfold line; fun_prop
  have hz (t : ℝ) : (G ∘ line) (t : ℂ) = 0 := by
    have hp : line t = plane ⟨t * p.1, t * p.2⟩ := by simp [line, plane]
    exact (congrArg G hp).trans (hr _)
  exact sub_eq_zero.mp (identity_real (hG.comp hl) hz α)

private theorem first {F : ℂ × ℂ → ℂ} {v : ℂ × ℂ} {α : ℂ} {g : ℝ → ℂ × ℂ}
    (hF : ContDiff ℂ ∞ F) (hg : ∀ t, HasDerivAt g (α • v) t) (t : ℝ) :
    HasDerivAt (fun s => F (g s)) (α * dir v F (g t)) t := by
  have hf := (hF.differentiable (by simp) (g t)).hasFDerivAt.restrictScalars ℝ
  have h := hf.comp_hasDerivAt t (hg t)
  change HasDerivAt (fun s => F (g s)) (fderiv ℂ F (g t) (α • v)) t at h
  rw [map_smul, smul_eq_mul] at h
  exact h

/-- Differentiate the squared modulus twice on an affine coordinate line.
The first derivative contributes a nonnegative energy. -/
private theorem second {F : ℂ × ℂ → ℂ} {v : ℂ × ℂ} {α : ℂ} {g : ℝ → ℂ × ℂ}
    (hF : ContDiff ℂ ∞ F) (hg : ∀ t, HasDerivAt g (α • v) t) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ => ‖F (g s)‖ ^ 2))
      (2 * (inner ℝ (F (g t)) (α ^ 2 * dir v (dir v F) (g t)) +
        ‖α * dir v F (g t)‖ ^ 2)) t := by
  have he : deriv (fun s : ℝ => ‖F (g s)‖ ^ 2) =
      fun s => 2 * inner ℝ (F (g s)) (α * dir v F (g s)) :=
    funext fun s => (first hF hg s).norm_sq.deriv
  have h₂ := (first (smooth_dir hF v) hg t).const_mul α
  rw [← mul_assoc, ← pow_two] at h₂
  rw [he, ← real_inner_self_eq_norm_sq]
  exact ((first hF hg t).inner ℝ h₂).const_mul 2

private theorem sum_pos {k : ℝ} {α z X Y : ℂ} (hk : 0 < k) (ha : (α ^ 2).re < 0)
    (hz : 0 < ‖z‖ ^ 2) (hh : X + Y = -(k : ℂ) * z) (a b : ℂ) :
    0 < 2 * (inner ℝ z (α ^ 2 * X) + ‖a‖ ^ 2) +
      2 * (inner ℝ z (α ^ 2 * Y) + ‖b‖ ^ 2) := by
  have e : inner ℝ z (α ^ 2 * X) + inner ℝ z (α ^ 2 * Y) =
      -((α ^ 2).re) * k * ‖z‖ ^ 2 := by
    rw [← inner_add_right, ← mul_add, hh, Complex.inner, mul_assoc, mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h := mul_pos (mul_pos (neg_pos.mpr ha) hk) hz
  rw [← e] at h
  linarith only [h, sq_nonneg ‖a‖, sq_nonneg ‖b‖]

/-- Strict positivity of the sum of coordinate second derivatives at every positive point. -/
theorem positive {k : ℝ} {u : ℂ → ℝ} {F : ℂ × ℂ → ℂ} {α : ℂ}
    (hk : 0 < k) (hu : SuperellipseGrad.helm k u) (hF : AnalyticOnNhd ℂ F Set.univ)
    (he : ∀ z : ℂ, F ((z.re : ℂ), (z.im : ℂ)) = (u z : ℂ))
    (ha : (α ^ 2).re < 0) (p : ℝ × ℝ) (hp : 0 < D F α p) :
    ∃ A B : ℝ, HasDerivAt (deriv (fun x : ℝ => D F α (x, p.2))) A p.1 ∧
      HasDerivAt (deriv (fun y : ℝ => D F α (p.1, y))) B p.2 ∧ 0 < A + B := by
  have hf : ContDiff ℂ ∞ F := hF.contDiff
  have hα (t : ℝ) : HasDerivAt (fun s : ℝ => α * s) α t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_mul α
  have hx (t : ℝ) : HasDerivAt (fun x : ℝ => (α * x, α * p.2))
      (α • ((1,0) : ℂ × ℂ)) t := by
    simpa using (hα t).prodMk (hasDerivAt_const t (α * p.2))
  have hy (t : ℝ) : HasDerivAt (fun y : ℝ => (α * p.1, α * y))
      (α • ((0,1) : ℂ × ℂ)) t := by
    simpa using (hasDerivAt_const t (α * p.1)).prodMk (hα t)
  exact ⟨_, _, second hf hx p.1, second hf hy p.2,
    sum_pos hk ha hp (scaled_helm hu hf he α p) _ _⟩

end SuperellipseScale

end

namespace SuperellipseRoot

theorem choose {d : ℕ} (hd : 4 ≤ d) :
    ∃ w : ℂ, w ^ d = 1 ∧ (w ^ 2).re < 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d (by omega)
  have hne : z ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by omega)
  have hs : ∑ i ∈ Finset.range d, (z ^ 2) ^ i = 0 := by
    rw [geom_sum_eq hne, pow_right_comm z 2 d, hz.pow_eq_one, one_pow, sub_self, zero_div]
  have hr := congrArg Complex.re hs
  rw [Complex.re_sum, Complex.zero_re] at hr
  by_contra! hn
  have hp : 0 < ∑ i ∈ Finset.range d, ((z ^ 2) ^ i).re := by
    apply Finset.sum_pos'
    · intro i _
      rw [pow_right_comm z 2 i]
      exact hn (z ^ i) (by rw [pow_right_comm z i d, hz.pow_eq_one, one_pow])
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  exact (ne_of_gt hp) hr

end SuperellipseRoot

open Filter Set
open scoped Topology

namespace SuperellipseMaximum

/-- At a local maximum a continuous real slice cannot have positive second derivative. -/
theorem snd_nonpos {f : ℝ → ℝ} {a c : ℝ} (hf : Continuous f) (hm : IsLocalMax f a)
    (h₂ : HasDerivAt (deriv f) c a) : c ≤ 0 := by
  by_contra! hc
  have hp : ∀ᶠ x in 𝓝[>] a, 0 < slope (deriv f) a x :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp h₂).2.eventually (lt_mem_nhds hc)
  have hd : ∀ᶠ x in 𝓝[>] a, f x ≤ f a :=
    (show ∀ᶠ x in 𝓝 a, f x ≤ f a from hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hab, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hp.and hd)
  change a < b at hab
  have hinc : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuousOn
    rw [interior_Icc]
    intro x hx
    have hpos : 0 < slope (deriv f) a x := (H ⟨hx.1, hx.2.le⟩).1
    rw [slope_def_field, hm.deriv_eq_zero, sub_zero] at hpos
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hx.1)).mp hpos
  exact (not_lt_of_ge (H (show b ∈ Ioc a b from ⟨hab, le_rfl⟩)).2)
    (hinc (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab)

/-- A positive maximum on a compact sublevel cannot lie on the zero boundary
or at a point where the sum of the two slice second derivatives is positive. -/
theorem nonpos (D h : ℝ × ℝ → ℝ) (hD : Continuous D) (hh : Continuous h)
    (hc : IsCompact {p | h p ≤ 1}) (hb : ∀ p, h p = 1 → D p = 0)
    (hΔ : ∀ p, h p < 1 → 0 < D p → ∃ A B : ℝ,
      HasDerivAt (deriv (fun x : ℝ => D (x, p.2))) A p.1 ∧
      HasDerivAt (deriv (fun y : ℝ => D (p.1, y))) B p.2 ∧ 0 < A + B) :
    ∀ p, h p ≤ 1 → D p ≤ 0 := by
  intro p hp
  by_contra! hpos
  obtain ⟨q, hq, hmax⟩ := hc.exists_isMaxOn ⟨p, hp⟩ hD.continuousOn
  have hqpos : 0 < D q := hpos.trans_le (isMaxOn_iff.mp hmax p hp)
  have hlt : h q < 1 := lt_of_le_of_ne hq fun e => hqpos.ne' (hb q e)
  have hm : IsLocalMax D q := hmax.isLocalMax (hh.continuousAt (Iic_mem_nhds hlt))
  obtain ⟨A, B, hA, hB, hsum⟩ := hΔ q hlt hqpos
  have hx : Continuous (fun x : ℝ => (x, q.2)) := by fun_prop
  have hy : Continuous (fun y : ℝ => (q.1, y)) := by fun_prop
  have hA' := snd_nonpos (hD.comp hx) (IsLocalMax.comp_continuous hm hx.continuousAt) hA
  have hB' := snd_nonpos (hD.comp hy) (IsLocalMax.comp_continuous hm hy.continuousAt) hB
  exact (not_lt_of_ge (add_nonpos hA' hB')) hsum

/-- A positive weighted sum of two even powers has a compact unit sublevel. -/
theorem compact (a b : ℝ) (d : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 4 ≤ d) (he : Even d) :
    IsCompact {p : ℝ × ℝ | a * p.1 ^ d + b * p.2 ^ d ≤ 1} := by
  let box (u : ℝ) := Icc (-(max 1 (1 / u))) (max 1 (1 / u))
  have hbox (u : ℝ) : IsCompact (box u) := isCompact_Icc
  have bound (u t : ℝ) (hu : 0 < u) (ht : u * t ^ d ≤ 1) : t ∈ box u := by
    apply abs_le.mp
    rcases le_total |t| 1 with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ((le_div_iff₀ hu).mpr ?_)
      have hpow : |t| ≤ t ^ d := by
        simpa only [pow_one, he.pow_abs] using pow_le_pow_right₀ h (show 1 ≤ d by omega)
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hpow hu.le).trans ht
  have closed : IsClosed {p : ℝ × ℝ | a * p.1 ^ d + b * p.2 ^ d ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  refine ((hbox a).prod (hbox b)).of_isClosed_subset closed ?_
  rintro ⟨x, y⟩ hxy
  change a * x ^ d + b * y ^ d ≤ 1 at hxy
  exact ⟨bound a x ha ((le_add_of_nonneg_right (mul_nonneg hb.le (he.pow_nonneg y))).trans hxy),
    bound b y hb ((le_add_of_nonneg_left (mul_nonneg ha.le (he.pow_nonneg x))).trans hxy)⟩

end SuperellipseMaximum

open Filter Set
open scoped Topology

namespace SuperellipseMaximum

/-- An entire function vanishing on a short real line through the origin vanishes everywhere. -/
theorem line_zero (f : ℂ → ℂ) (w : ℂ) (hf : Differentiable ℂ f) (hw : w ≠ 0)
    (hz : ∀ᶠ x : ℝ in 𝓝 0, f (w * (x : ℂ)) = 0) : ∀ z, f z = 0 := by
  have ht : Tendsto (fun x : ℝ => w * (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ => w * (x : ℂ)) 0 := by fun_prop
      have ht₀ : Tendsto (fun x : ℝ => w * (x : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
        simpa only [Complex.ofReal_zero, mul_zero] using hc.tendsto
      exact ht₀.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 0 at hx
      exact mul_ne_zero hw (Complex.ofReal_ne_zero.mpr hx)
  have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 :=
    ht.frequently (hz.filter_mono nhdsWithin_le_nhds).frequently
  have heq : f = fun _ => 0 := ha.eq_of_frequently_eq analyticOnNhd_const hfreq
  exact fun z => congrFun heq z

/-- Continue in the first coordinate for each sufficiently small real ordinate,
then continue in the second coordinate for every complex abscissa. -/
theorem continue_zero (F : ℂ × ℂ → ℂ) (S : Set (ℝ × ℝ)) (w : ℂ)
    (hF : Differentiable ℂ F) (ho : IsOpen S) (h₀ : (0, 0) ∈ S) (hw : w ≠ 0)
    (hz : ∀ p ∈ S, F (w * (p.1 : ℂ), w * (p.2 : ℂ)) = 0) : F = 0 := by
  have hy : ∀ᶠ y : ℝ in 𝓝 0, (0, y) ∈ S := by
    have hc : ContinuousAt (fun y : ℝ => ((0 : ℝ), y)) 0 := by fun_prop
    exact hc (ho.mem_nhds h₀)
  funext p
  change F (p.1, p.2) = 0
  refine line_zero (fun z => F (p.1, z)) w (by fun_prop) hw ?_ p.2
  filter_upwards [hy] with y hys
  refine line_zero (fun z => F (z, w * (y : ℂ))) w (by fun_prop) hw ?_ p.1
  have hc : ContinuousAt (fun x : ℝ => (x, y)) 0 := by fun_prop
  have hx : ∀ᶠ x : ℝ in 𝓝 0, (x, y) ∈ S := hc (ho.mem_nhds hys)
  exact hx.mono fun x hxs => hz (x, y) hxs

end SuperellipseMaximum

namespace SuperellipseFinish

open SuperellipseGrad

/-- A smooth Helmholtz solution with infinitely many zeros on a positive even
superellipse of degree at least four vanishes identically. -/
theorem finish {k : ℝ} (hk : 0 < k)
    (hgrad : ∀ {u : ℂ → ℝ}, helm k u → ∀ (z : ℂ) (r M : ℝ), 0 < r → k * r ^ 2 ≤ 1 →
      0 ≤ M → (∀ x : ℂ, dist x z ≤ r → |u x| ≤ M) →
      ∀ v : ℂ, ‖v‖ ≤ 1 → |dir v u z| ≤ 20 * M / r)
    {u : ℂ → ℝ} (hu : helm k u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (hz : {p : ℝ × ℝ | a * p.1 ^ n + b * p.2 ^ n = 1 ∧
      u ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = 0}.Infinite) : u = 0 := by
  obtain ⟨F, hA, ht⟩ := SuperellipseExtend.extend hk hgrad hu
  have hF : Differentiable ℂ F := fun z => (hA z (Set.mem_univ z)).differentiableAt
  have hzF : {p : ℝ × ℝ | a * p.1 ^ n + b * p.2 ^ n = 1 ∧ F (p.1, p.2) = 0}.Infinite := by
    apply hz.mono
    rintro p ⟨hp, hzero⟩
    refine ⟨hp, ?_⟩
    simpa [hzero] using ht ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  -- Choose a phase making the Laplacian of the squared modulus positive wherever it is nonzero.
  obtain ⟨w, hw, hwneg⟩ := SuperellipseRoot.choose hn
  have hw0 : w ≠ 0 := by
    intro e
    simp [e] at hwneg
  have hrot := SuperellipseCurve.rotate hF ha hb hn he hzF hw
  let g (p : ℝ × ℝ) := a * p.1 ^ n + b * p.2 ^ n
  have hg : Continuous g := by unfold g; fun_prop
  have hbd (p : ℝ × ℝ) (hp : g p = 1) : SuperellipseScale.D F w p = 0 := by
    simp [SuperellipseScale.D, hrot p.1 p.2 hp]
  have hmax := SuperellipseMaximum.nonpos (SuperellipseScale.D F w) g (SuperellipseScale.continuous_D hA w) hg
    (SuperellipseMaximum.compact a b n ha hb hn he) hbd
    (fun p _ => SuperellipseScale.positive hk hu hA ht hwneg p)
  -- Vanishing on the rotated interior extends successively in both complex coordinates.
  have h0 : (0, 0) ∈ {p | g p < 1} := by
    change g (0, 0) < 1
    simp [g, zero_pow (show n ≠ 0 by omega)]
  have hF0 : F = 0 := by
    refine SuperellipseMaximum.continue_zero F {p | g p < 1} w hF
      (isOpen_lt hg continuous_const) h0 hw0 ?_
    intro p hp
    have h : SuperellipseScale.D F w p = 0 :=
      le_antisymm (hmax p (le_of_lt hp)) (sq_nonneg _)
    simpa [SuperellipseScale.D] using h
  funext z
  exact Complex.ofReal_eq_zero.mp ((ht z).symm.trans (congrFun hF0 _))

end SuperellipseFinish

noncomputable section
open scoped ContDiff
namespace SuperellipseGrad

variable {u g : ℂ → ℝ} {k : ℝ}

/-- Directional derivatives are derivatives on the corresponding real line. -/
theorem along (hu : ContDiff ℝ ∞ u) (v z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (z + s • v)) (dir v u (z + t • v)) t := by
  have hd : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add z
  exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd

def bump (r : ℝ) (c z : ℂ) := r^2 - ((z-c).re^2 + (z-c).im^2)
def slope (c v z : ℂ) := -2 * ((z-c).re * v.re + (z-c).im * v.im)
def energy (r : ℝ) (c : ℂ) (g u : ℂ → ℝ) (z : ℂ) :=
  (bump r c z * g z)^2 + 40 * r^2 * (u z)^2

lemma bump_dist (r : ℝ) (c z : ℂ) : bump r c z = r^2 - dist z c ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp [bump, sq]

lemma along_bump (r : ℝ) (c v z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => bump r c (z + s • v)) (slope c v (z + t • v)) t := by
  simp only [bump, slope, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have dx := (((hasDerivAt_id' t).mul_const v.re).const_add z.re).sub_const c.re
  have dy := (((hasDerivAt_id' t).mul_const v.im).const_add z.im).sub_const c.im
  convert ((dx.pow 2).add (dy.pow 2)).const_sub (r^2) using 1
  ring

lemma along_slope (c v z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => slope c v (z + s • v)) (-2 * ‖v‖^2) t := by
  simp only [slope, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply]
  have dx := (((hasDerivAt_id' t).mul_const v.re).const_add z.re).sub_const c.re
  have dy := (((hasDerivAt_id' t).mul_const v.im).const_add z.im).sub_const c.im
  simpa only [Pi.add_apply, one_mul] using ((dx.mul_const v.re).add (dy.mul_const v.im)).const_mul (-2)

private lemma second_sq {f f' : ℝ → ℝ} {t d : ℝ}
    (hh : ∀ s, HasDerivAt f (f' s) s) (hd : HasDerivAt f' d t) :
    HasDerivAt (deriv (fun s => f s ^ 2)) (2 * f' t ^ 2 + 2 * f t * d) t := by
  have h : deriv (fun s => f s ^ 2) = fun s => 2 * f s * f' s := by
    ext s
    change deriv (f ^ 2) s = _
    simpa using ((hh s).pow 2).deriv
  rw [h]
  convert (((hh t).const_mul 2).mul hd) using 1
  ring

private lemma energy_snd (hu : ContDiff ℝ ∞ u) (hg : ContDiff ℝ ∞ g)
    (r : ℝ) (c v z : ℂ) (hv : ‖v‖ = 1) (hm : IsLocalMax (energy r c g u) z) :
    let B := bump r c z
    let L := slope c v z
    2 * (L * g z + B * dir v g z)^2 +
    2 * (B * g z) * (-2 * g z + 2 * L * dir v g z + B * dir v (dir v g) z) +
    40*r^2 * (2*(dir v u z)^2 + 2*u z*dir v (dir v u) z) ≤ 0 := by
  let p := fun t : ℝ => z + t • v
  let F := fun t => bump r c (p t) * g (p t)
  let G := fun t => u (p t)
  let F' := fun t => slope c v (p t) * g (p t) + bump r c (p t) * dir v g (p t)
  have hp : p 0 = z := by simp [p]
  have hf (t) : HasDerivAt F (F' t) t :=
    (along_bump r c v z t).mul (along hg v z t)
  have hF := ((along_slope c v z 0).mul (along hg v z 0)).add
    ((along_bump r c v z 0).mul (along (contDiff_dir hg v) v z 0))
  have hu' := along hu v z
  have h₁ := second_sq hf hF
  have h₂ := second_sq (f := G) (f' := fun t => dir v u (p t)) hu'
    (along (contDiff_dir hu v) v z 0)
  let E := fun t => F t ^ 2 + 40*r^2 * G t ^ 2
  have he : deriv E = deriv (fun t => F t ^ 2) + (fun t => 40*r^2 *
      deriv (fun t => G t ^ 2) t) := by
    funext t
    have hFt : DifferentiableAt ℝ F t := (hf t).differentiableAt
    have hGt : DifferentiableAt ℝ G t := (hu' t).differentiableAt
    have hA : DifferentiableAt ℝ (fun s => F s ^ 2) t := hFt.pow 2
    have hB : DifferentiableAt ℝ (fun s => G s ^ 2) t := hGt.pow 2
    exact (hA.hasDerivAt.add (hB.hasDerivAt.const_mul (40*r^2))).deriv
  have de := h₁.add (h₂.const_mul (40*r^2))
  rw [← he] at de
  have hc : Continuous E := by
    exact (continuous_iff_continuousAt.mpr fun t => by
      have hFt := (hf t).continuousAt
      have hGt : ContinuousAt G t := (hu' t).continuousAt
      exact (hFt.pow 2).add (continuousAt_const.mul (hGt.pow 2)))
  have hm' : IsLocalMax E 0 := by
    have tp : Filter.Tendsto p (nhds 0) (nhds z) := by
      simpa only [hp] using ((show Continuous p by unfold p; fun_prop).continuousAt (x := 0)).tendsto
    filter_upwards [tp.eventually (show ∀ᶠ y in nhds z, energy r c g u y ≤ energy r c g u z from hm)]
      with t ht
    change energy r c g u (p t) ≤ energy r c g u (p 0)
    rwa [hp]
  have dd := SuperellipseMaximum.snd_nonpos hc hm' de
  simp only [F, F', G, p, zero_smul, add_zero, hv, one_pow, mul_one] at dd
  dsimp only
  linarith only [dd]

/-- The orthonormal real coordinate frame controls every unit direction. -/
lemma frame (u : ℂ → ℝ) (z v : ℂ) (hv : ‖v‖ ≤ 1) :
    dir v u z ^ 2 ≤ dir 1 u z ^ 2 + dir Complex.I u z ^ 2 := by
  have hv' : v.re ^ 2 + v.im ^ 2 ≤ 1 := by
    have hh : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hh
  have h : dir v u z = v.re * dir 1 u z + v.im * dir Complex.I u z := by
    have hx : v.re • (1 : ℂ) + v.im • Complex.I = v := by
      apply Complex.ext <;> simp
    unfold dir
    conv_lhs => rw [← hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h]
  linarith only [mul_nonneg (sub_nonneg.mpr hv')
    (add_nonneg (sq_nonneg (dir 1 u z)) (sq_nonneg (dir Complex.I u z))),
    sq_nonneg (v.re * dir Complex.I u z - v.im * dir 1 u z)]

lemma slopes (c z : ℂ) : slope c 1 z ^ 2 + slope c Complex.I z ^ 2 = 4 * dist z c ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp [slope]
  ring

/-- Complete the square after differentiating a squared product. -/
private lemma axis (hu : ContDiff ℝ ∞ u) (hg : ContDiff ℝ ∞ g)
    (r : ℝ) (c v z : ℂ) (hv : ‖v‖ = 1) (hm : IsLocalMax (energy r c g u) z) :
    let B := bump r c z
    let L := slope c v z
    80*r^2 * ((dir v u z)^2 + u z*dir v (dir v u) z) +
    2 * B^2 * g z * dir v (dir v g) z ≤ (6 * L^2 + 4 * B) * g z ^ 2 := by
  have d := energy_snd hu hg r c v z hv hm
  dsimp only at d ⊢
  linarith only [d, sq_nonneg (bump r c z * dir v g z + 2 * slope c v z * g z)]

private lemma interior (hu : helm k u) {r : ℝ} {c z v : ℂ} (hv : ‖v‖ ≤ 1)
    (hz : dist z c ≤ r) (hk : 0 < k) (hkr : k * r^2 ≤ 1)
    (hm : IsLocalMax (energy r c (dir v u) u) z) :
    r^2 * (dir v u z)^2 ≤ 2 * (u z)^2 := by
  let g := dir v u
  let B := bump r c z
  have hg : helm k g := hu.dir v
  have hx := axis hu.1 hg.1 r c 1 z norm_one hm
  have hy := axis hu.1 hg.1 r c Complex.I z Complex.norm_I hm
  dsimp only at hx hy
  have hE : 80 * r^2 * g z ^ 2 ≤
      80 * k * r^2 * u z ^ 2 + (24 * dist z c ^ 2 + 8 * B + 2 * k * B^2) * g z ^ 2 := by
    have hU := congrArg (fun t => 80*r^2 * u z * t) (hu.2 z)
    have hG := congrArg (fun t => 2*B^2*g z*t) (hg.2 z)
    have hS := congrArg (fun t => 6 * g z ^ 2 * t) (slopes c z)
    have hV : g z ^ 2 ≤ _ := frame u z v hv
    unfold B at *
    linarith only [hx, hy, hU, hG, hS, mul_le_mul_of_nonneg_left hV (sq_nonneg r)]
  have hd : B = r^2 - dist z c ^ 2 := bump_dist r c z
  have hb : 0 ≤ B := by
    rw [hd]
    exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg hz 2)
  have hb' : B ≤ r^2 := by rw [hd]; exact sub_le_self _ (sq_nonneg _)
  have hkb : k * B ≤ 1 := (mul_le_mul_of_nonneg_left hb' hk.le).trans hkr
  have hC : 24 * dist z c ^ 2 + 8 * B + 2 * k * B^2 ≤ 24 * r^2 := by
    linarith only [hd, hb, mul_le_mul_of_nonneg_right hkb hb]
  change r^2 * g z ^ 2 ≤ _
  linarith only [hE, mul_le_mul_of_nonneg_right hC (sq_nonneg (g z)),
    mul_le_mul_of_nonneg_right hkr (sq_nonneg (u z)), sq_nonneg (u z)]

/-- Interior gradient estimate for the Helmholtz equation on the wavelength scale. -/
theorem grad (hk : 0 < k) {u : ℂ → ℝ} (hu : helm k u)
    (z : ℂ) (r M : ℝ) (hr : 0 < r) (hkr : k * r^2 ≤ 1)
    (hM : 0 ≤ M) (h : ∀ x : ℂ, dist x z ≤ r → |u x| ≤ M)
    (v : ℂ) (hv : ‖v‖ ≤ 1) : |dir v u z| ≤ 20 * M / r := by
  let g := dir v u
  have hg : Continuous g := (hu.dir v).1.continuous
  have hc : Continuous (energy r z g u) := by
    have hc := hu.1.continuous
    unfold energy bump
    fun_prop
  have hz := Metric.mem_closedBall_self (x := z) hr.le
  obtain ⟨p, hp, hm⟩ := (isCompact_closedBall z r).exists_isMaxOn ⟨z, hz⟩ hc.continuousOn
  have hmz := isMaxOn_iff.mp hm z hz
  have hd : dist p z ≤ r := Metric.mem_closedBall.mp hp
  have hM' : u p ^ 2 ≤ M ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h p hd) 2
  have hb : (bump r z p * g p)^2 ≤ 2 * r^2 * M^2 := by
    rcases hd.eq_or_lt with he | hl
    · rw [bump_dist, he, sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      positivity
    have hip : r^2 * g p ^ 2 ≤ 2 * u p ^ 2 :=
      interior hu hv hd hk hkr
        (hm.isLocalMax (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hl)) Metric.ball_subset_closedBall))
    have hb' : (bump r z p)^2 ≤ (r^2)^2 := by
      rw [bump_dist]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg hd 2))
        (sub_le_self _ (sq_nonneg _)) 2
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg (g p)),
      mul_le_mul_of_nonneg_left hip (sq_nonneg r),
      mul_le_mul_of_nonneg_left hM' (sq_nonneg r)]
  have hf : r^2 * (|g z| * r)^2 ≤ r^2 * (20 * M)^2 := by
    unfold energy at hmz
    rw [bump_dist r z z, dist_self, zero_pow (by decide : 2 ≠ 0), sub_zero] at hmz
    rw [mul_pow, sq_abs]
    linarith only [hmz, hb, mul_le_mul_of_nonneg_left hM' (sq_nonneg r),
      mul_nonneg (sq_nonneg r) (sq_nonneg (u z)), mul_nonneg (sq_nonneg r) (sq_nonneg M)]
  apply (le_div_iff₀ hr).mpr
  exact le_of_sq_le_sq (le_of_mul_le_mul_left hf (sq_pos_of_pos hr)) (by positivity)

end SuperellipseGrad
end

namespace SuperellipseFinish

/-- Rigidity on a superellipse with no growth restriction or sign assumption. -/
theorem rigidity {k : ℝ} (hk : 0 < k) {u : ℂ → ℝ} (hu : SuperellipseGrad.helm k u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (hz : {p : ℝ × ℝ | a * p.1 ^ n + b * p.2 ^ n = 1 ∧
      u ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = 0}.Infinite) : u = 0 :=
  finish hk (SuperellipseGrad.grad hk) hu ha hb hn he hz

end SuperellipseFinish

theorem Conjectures.PaperProblems.HelmholtzSuperellipse :
  (by
  exact ∀ (n : ℕ) (a b k : ℝ) (u : ℂ → ℝ),
    4 ≤ n → Even n → 0 < a → 0 < b → 0 < k →
    ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) u →
    let D := fun (v : ℂ) (f : ℂ → ℝ) (z : ℂ) => fderiv ℝ f z v
    (∀ z : ℂ, D 1 (D 1 u) z + D Complex.I (D Complex.I u) z = -k * u z) →
    {p : ℝ × ℝ | a * p.1 ^ n + b * p.2 ^ n = 1 ∧
      u ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = 0}.Infinite →
    u = 0) := by
  intro n a b k u hn he ha hb hk hu D h hz
  exact SuperellipseFinish.rigidity hk ⟨hu, h⟩ ha hb hn he hz
