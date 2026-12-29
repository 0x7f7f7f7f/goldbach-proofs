import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.Reflection
/-! ## Bounded-case shape
Translate both variables about a conjugate pair. A punctured bound gives
one triangle of zeros in the coefficient matrix, and reflection gives the
other. One noncentral trace point then determines the entire component. -/

noncomputable section
namespace LDShape
open Polynomial Filter LDReflect
open scoped Topology ComplexConjugate

/-- Peel off linear factors without any differentiability estimate. -/
theorem pow_dvd_of_bound {p : ℂ} {i : ℕ} {P : Polynomial ℂ}
    (h : ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖P.eval z / (z - p) ^ i‖ ≤ M) :
    (X - C p) ^ i ∣ P := by
  induction i generalizing P with
  | zero => simp
  | succ i ih =>
    obtain ⟨M, hM⟩ := h
    have hlim : ‖P.eval p‖ ≤ M * ‖(p - p) ^ (i + 1)‖ := by
      have hf : Continuous (fun z : ℂ => ‖P.eval z‖) := by fun_prop
      have hg : Continuous (fun z : ℂ => M * ‖(z - p) ^ (i + 1)‖) := by fun_prop
      apply le_of_tendsto_of_tendsto
        (hf.continuousWithinAt (s := {p}ᶜ) (x := p)).tendsto
        (hg.continuousWithinAt (s := {p}ᶜ) (x := p)).tendsto
      filter_upwards [hM, self_mem_nhdsWithin] with z hz hzp
      have hne := sub_ne_zero.mpr (show z ≠ p from hzp)
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero _ hne))] at hz
      exact hz
    have hp : P.IsRoot p := by
      change P.eval p = 0
      simpa using hlim
    obtain ⟨Q, he⟩ := dvd_iff_isRoot.mpr hp
    rw [he, pow_succ']
    apply mul_dvd_mul_left
    apply ih
    refine ⟨M, ?_⟩
    filter_upwards [hM, self_mem_nhdsWithin] with z hz hzp
    have hne := sub_ne_zero.mpr (show z ≠ p from hzp)
    rw [he, eval_mul, eval_sub, eval_X, eval_C, pow_succ', mul_div_mul_left _ _ hne] at hz
    exact hz

variable {K G : Poly} {E : Set ℂ} {p a : ℂ}

/-- The scaled monic coefficient estimates require no uniformity in the index. -/
theorem coeff_divisibility (ha : a ≠ 0)
    (hl : K.leadingCoeff = C a * (X - C p) ^ K.natDegree)
    (hb : ∀ i ≤ K.natDegree, ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] p,
      ‖(z - p) ^ (K.natDegree - i) * (K.coeff i).eval z / K.leadingCoeff.eval z‖ ≤ M)
    (i : ℕ) : (X - C p) ^ i ∣ K.coeff i := by
  rcases le_or_gt i K.natDegree with hi | hi
  · obtain ⟨M, hM⟩ := hb i hi
    apply pow_dvd_of_bound
    refine ⟨‖a‖ * M, ?_⟩
    filter_upwards [hM, self_mem_nhdsWithin] with z hz hzp
    have hne := sub_ne_zero.mpr (show z ≠ p from hzp)
    have he : (K.coeff i).eval z / (z - p) ^ i =
        a * ((z - p) ^ (K.natDegree - i) * (K.coeff i).eval z / K.leadingCoeff.eval z) := by
      have hpow : (z - p) ^ K.natDegree = (z - p) ^ (K.natDegree - i) * (z - p) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi]
      rw [hl, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, hpow]
      field_simp
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  · rw [coeff_eq_zero_of_natDegree_lt hi]
    exact dvd_zero _

/-- Translation of the coefficient variable by p, then of the outer variable
by its conjugate. The resulting involution on indices remains reflection. -/
def centered (K : Poly) (p : ℂ) : Poly :=
  taylor (C (conj p)) (K.map (taylorAlgHom p).toRingHom)

theorem eval_centered (K : Poly) (p z w : ℂ) :
    (centered K p).evalEval z w = K.evalEval (z + p) (w + conj p) := by
  have h : (evalRingHom z).comp (taylorAlgHom p).toRingHom = evalRingHom (z + p) := by
    apply RingHom.ext
    intro f
    exact taylor_eval p f z
  rw [← map_evalRingHom_eval, centered, map_taylor, Polynomial.map_map, h,
    coe_evalRingHom, eval_C, taylor_eval, map_evalRingHom_eval]

private theorem poly_ext {P Q : Poly}
    (h : ∀ z w : ℂ, P.evalEval z w = Q.evalEval z w) : P = Q := by
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro i
  apply Polynomial.funext
  intro z
  have he : P.map (evalRingHom z) = Q.map (evalRingHom z) := by
    apply Polynomial.funext
    intro w
    rw [map_evalRingHom_eval, map_evalRingHom_eval, h]
  have hi := congrArg (fun R : Polynomial ℂ => R.coeff i) he
  change (P.map (evalRingHom z)).coeff i = (Q.map (evalRingHom z)).coeff i at hi
  rw [coeff_map, coeff_map] at hi
  exact hi

theorem centered_reflect {c : ℂ} (hs : reflect K = K * C (C c)) (p : ℂ) :
    reflect (centered K p) = centered K p * C (C c) := by
  apply poly_ext
  intro z w
  rw [eval_reflect, eval_centered, evalEval_mul, eval_centered, evalEval_C, eval_C]
  have he := congrArg (evalEval (z + p) (w + conj p)) hs
  simpa only [eval_reflect, map_add, starRingEnd_self_apply, evalEval_mul, evalEval_C,
    eval_C] using he

private theorem taylor_outer_dvd (T : Poly) (h : ∀ i : ℕ, X ^ i ∣ T.coeff i)
    (b : Polynomial ℂ) (i : ℕ) : X ^ i ∣ (taylor b T).coeff i := by
  rw [as_sum_range_C_mul_X_pow T, map_sum, finsetSum_coeff]
  apply Finset.dvd_sum
  intro j _
  rw [taylor_mul, taylor_C, coeff_C_mul]
  rcases le_or_gt i j with hij | hij
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow X hij).trans (h j)) _
  · have hdeg : (taylor b (X ^ j)).natDegree < i := by
      rw [natDegree_taylor, natDegree_X_pow]
      exact hij
    rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    exact dvd_zero _

theorem centered_dvd (hd : ∀ i : ℕ, (X - C p) ^ i ∣ K.coeff i) (i : ℕ) :
    X ^ i ∣ (centered K p).coeff i := by
  apply taylor_outer_dvd
  intro j
  rw [coeff_map]
  change X ^ j ∣ taylor p (K.coeff j)
  obtain ⟨Q, he⟩ := hd j
  rw [he, taylor_mul, taylor_pow, taylor_X_sub_C]
  exact dvd_mul_right _ _

/-- Coefficients below the diagonal vanish by divisibility. Reflection
exchanges the two indices, forcing the same above the diagonal. -/
theorem centered_diagonal {c : ℂ} (hs : reflect K = K * C (C c))
    (hd : ∀ i : ℕ, (X - C p) ^ i ∣ K.coeff i)
    (i j : ℕ) (hne : i ≠ j) : ((centered K p).coeff i).coeff j = 0 := by
  rcases lt_or_gt_of_ne hne with hij | hij
  · have he := coeff_reflect (centered K p) j i
    rw [centered_reflect hs, coeff_mul_C, coeff_mul_C,
      X_pow_dvd_iff.mp (centered_dvd hd j) i hij, zero_mul] at he
    simpa only [starRingEnd_apply, star_eq_zero] using he.symm
  · exact X_pow_dvd_iff.mp (centered_dvd hd i) j hij

private theorem diagonal_eval {T : Poly}
    (hd : ∀ i j : ℕ, i ≠ j → (T.coeff i).coeff j = 0) (z w : ℂ) :
    T.evalEval z w = T.evalEval 1 (z * w) := by
  rw [as_sum_range_C_mul_X_pow T, evalEval_finsetSum, evalEval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  have he : T.coeff i = C ((T.coeff i).coeff i) * X ^ i := by
    apply AddMonoidAlgebra.ext
    apply DFunLike.ext
    intro j
    rw [coeff_C_mul_X_pow]
    by_cases hj : j = i
    · rw [ite_eq_left hj, hj]
    · rw [ite_eq_right hj, hd i j (Ne.symm hj)]
  rw [he]
  simp only [evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_mul, eval_C,
    eval_pow, eval_X, mul_pow, one_pow, mul_one, mul_assoc]

/-- A single nonzero univariate polynomial describes every fiber, including
the exceptional one. No further normalization is required. -/
theorem radial_poly (h : Component E G K)
    (hd : ∀ i : ℕ, (X - C p) ^ i ∣ K.coeff i) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ z w : ℂ,
      K.evalEval z w = Q.eval ((z - p) * (w - conj p)) := by
  obtain ⟨c, _, hc⟩ := h.proportional
  refine ⟨taylor (conj p) (K.map (evalRingHom (1 + p))), ?_, ?_⟩
  · exact mt (taylor_eq_zero _ _).mp (h.fiber_nonzero _)
  intro z w
  rw [taylor_eval, map_evalRingHom_eval]
  have he := diagonal_eval (centered_diagonal hc hd) (z - p) (w - conj p)
  rwa [eval_centered, eval_centered, sub_add_cancel, sub_add_cancel] at he

/-- For a radial component any one noncentral zero generates a whole
hyperbola in the two independent variables. Irreducibility forces every
zero onto that same hyperbola. -/
theorem common_product (h : Component E G K)
    (hd : ∀ i : ℕ, (X - C p) ^ i ∣ K.coeff i) {u v : ℂ}
    (huv : K.evalEval u v = 0) (z w : ℂ) :
    K.evalEval z w = 0 ↔ (z - p) * (w - conj p) = (u - p) * (v - conj p) := by
  obtain ⟨Q, _, hQ⟩ := radial_poly h hd
  let t := (u - p) * (v - conj p)
  have ht : Q.eval t = 0 := (hQ u v).symm.trans huv
  let R : Poly := C (X - C p) * (X - C (C (conj p))) - C (C t)
  have hR (x y : ℂ) : R.evalEval x y = (x - p) * (y - conj p) - t := by
    simp only [R, evalEval_sub, evalEval_mul, evalEval_C, evalEval_X, eval_sub, eval_X, eval_C]
  have hdiv : K ∣ R := by
    apply dvd_of_infinite_common h.irreducible h.positive
    refine (Set.infinite_univ.sdiff (Set.finite_singleton p)).mono ?_
    intro x hx
    have hne := sub_ne_zero.mpr (show x ≠ p from hx.2)
    have hmul : (x - p) * (t / (x - p) + conj p - conj p) = t := by
      rw [add_sub_cancel_right, mul_div_cancel₀ _ hne]
    refine ⟨t / (x - p) + conj p, ?_, ?_⟩
    · rw [hQ, hmul, ht]
    · rw [hR, hmul, sub_self]
  constructor
  · intro he
    have hval := evalEval_dvd z w hdiv
    rw [he, zero_dvd_iff, hR, sub_eq_zero] at hval
    exact hval
  · intro he
    rw [hQ, he]
    exact ht

/-- The diagonal zero locus of an irreducible radial component with
infinite trace is exactly one circle, necessarily of positive radius. -/
theorem trace_circle (h : Component E G K)
    (hd : ∀ i : ℕ, (X - C p) ^ i ∣ K.coeff i) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, K.evalEval z (conj z) = 0 ↔ ‖z - p‖ = r := by
  obtain ⟨u, hu, hup⟩ := (h.infinite.sdiff (Set.finite_singleton p)).nonempty
  refine ⟨‖u - p‖, norm_pos_iff.mpr (sub_ne_zero.mpr (show u ≠ p from hup)), ?_⟩
  intro z
  rw [common_product h hd hu.2, ← map_sub, ← map_sub]
  constructor
  · intro he
    have he' := congrArg norm he
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj] at he'
    exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp he'
  · intro he
    rw [Complex.mul_conj', Complex.mul_conj', he]

/-- Direct bounded-case conclusion using the leading polynomial and the
scaled fiber estimates. The infinite set remains inside the prescribed E. -/
theorem exists_circle (h : Component E G K)
    (hl : K.leadingCoeff = C a * (X - C p) ^ K.natDegree)
    (hb : ∀ i ≤ K.natDegree, ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] p,
      ‖(z - p) ^ (K.natDegree - i) * (K.coeff i).eval z / K.leadingCoeff.eval z‖ ≤ M) :
    ∃ r : ℝ, 0 < r ∧ (E ∩ Metric.sphere p r).Infinite := by
  have ha : a ≠ 0 := by
    intro h0
    exact (leadingCoeff_ne_zero.mpr h.irreducible.ne_zero) (by rw [hl, h0, map_zero, zero_mul])
  obtain ⟨r, hr, htrace⟩ := trace_circle h (coeff_divisibility ha hl hb)
  refine ⟨r, hr, h.infinite.mono ?_⟩
  intro z hz
  refine ⟨hz.1, ?_⟩
  rw [Metric.mem_sphere, dist_eq_norm]
  exact (htrace z).mp hz.2

end LDShape
end
