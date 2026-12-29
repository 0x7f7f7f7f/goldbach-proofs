import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Jet
/-! Circle continuation for a magnetic polynomial and uniqueness of the
center. The gauge is unnormalized, so no assumption on the sign of α is
needed. All the analytic assertions concern entire functions. -/

noncomputable section
namespace LDPoly

open Filter Topology Finset Polynomial ConfluentJet
open scoped ComplexConjugate

variable {α c d : ℂ} {r s : ℝ} {f : ℂ → ℂ} {q : ℕ} {S T : Set ℂ}

/-- Magnetic translation, up to a nonzero constant factor. -/
def centered (α c : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := tilt f c 1 (-α * conj c)

theorem centered_entire (hf : Differentiable ℂ f) (α c : ℂ) :
    Differentiable ℂ (centered α c f) :=
  tilt_entire hf _ _ _

theorem centered_ne_zero (hne : f ≠ 0) (α c : ℂ) : centered α c f ≠ 0 := by
  intro h
  apply hne
  funext z
  simpa [centered, tilt, Complex.exp_ne_zero] using congrFun h (z-c)

lemma magnetic_sum (α : ℂ) (q : ℕ) (f : ℂ → ℂ) (z w : ℂ) :
    (magnetic α q f z).eval w =
      ∑ j ∈ range (q+1), (-α*w)^(q-j) * (q.choose j : ℂ) * iteratedDeriv j f z := by
  rw [magnetic_eval, symbol, eval_finsetSum]
  apply sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, eval_pow, eval_X, neg_eq_neg_one_mul α]
  simp only [mul_pow]
  ring

theorem centered_diagonal (hf : Differentiable ℂ f) (α c : ℂ) (q : ℕ) (z : ℂ) :
    (magnetic α q (centered α c f) (z-c)).eval (conj (z-c)) =
      Complex.exp ((-α * conj c) * (z-c)) * (magnetic α q f z).eval (conj z) := by
  rw [centered, magnetic_eval,
    show α * conj (z-c) = -α * conj c + 1 * (α * conj z) by rw [map_sub]; ring,
    symbol_affine q hf, magnetic_eval]
  simp

theorem centered_diagonal_iff (hf : Differentiable ℂ f) (α c : ℂ) (q : ℕ) (z : ℂ) :
    (magnetic α q (centered α c f) (z-c)).eval (conj (z-c)) = 0 ↔
      (magnetic α q f z).eval (conj z) = 0 := by
  rw [centered_diagonal hf]
  simp [Complex.exp_ne_zero]

/-- Clearing the denominator after substituting the reciprocal reflection
makes a holomorphic equation valid at the center. -/
def radial (q : ℕ) (t : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (q+1), ((-t)^(q-j) * (q.choose j : ℂ)) * (z^j * iteratedDeriv j g z)

theorem radial_eq (q : ℕ) (α : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    radial q (α * (‖z‖ : ℂ)^2) g z = z^q * (magnetic α q g z).eval (conj z) := by
  rw [radial, magnetic_sum, Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjq := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← Complex.mul_conj', show -(α * (z * conj z)) = z * (-α*conj z) by ring,
    mul_pow, show z^q = z^(q-j) * z^j by rw [← pow_add, Nat.sub_add_cancel hjq]]
  ring

theorem radial_entire (hf : Differentiable ℂ f) (q : ℕ) (t : ℂ) :
    Differentiable ℂ (radial q t f) := by
  have hd (i : ℕ) : Differentiable ℂ (iteratedDeriv i f) :=
    hf.contDiff.differentiable_iteratedDeriv' i
  unfold radial
  fun_prop

/-- Compactness is used only to extract one accumulation point. -/
theorem radial_zero (hf : Differentiable ℂ f) (hs : S.Infinite)
    (hc : S ⊆ Metric.sphere c r)
    (hz : ∀ z ∈ S, (magnetic α q f z).eval (conj z) = 0) :
    radial q (α * (r : ℂ)^2) (centered α c f) = 0 := by
  obtain ⟨p, _, hp⟩ :=
    (isCompact_sphere c r).isCountablyCompact.exists_accPt_of_infinite hc hs
  let G := radial q (α * (r : ℂ)^2) (centered α c f)
  have hg : Differentiable ℂ G := radial_entire (centered_entire hf _ _) _ _
  have ha : AnalyticOnNhd ℂ (fun z => G (z-c)) Set.univ :=
    fun z _ => (show Differentiable ℂ (fun w => G (w-c)) by fun_prop).analyticAt z
  have he : (fun z => G (z-c)) = fun _ => 0 := by
    apply ha.eq_of_frequently_eq (z₀ := p) (by fun_prop)
    refine (accPt_iff_frequently_nhdsNE.mp hp).mono fun z h => ?_
    have hr : ‖z-c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hc h
    dsimp only [G]
    rw [← hr, radial_eq, (centered_diagonal_iff hf _ _ _ _).mpr (hz z h), mul_zero]
  funext z
  simpa [G] using congrFun he (z+c)

theorem full_circle (hf : Differentiable ℂ f) (hr : 0 < r) (hs : S.Infinite)
    (hc : S ⊆ Metric.sphere c r)
    (hz : ∀ z ∈ S, (magnetic α q f z).eval (conj z) = 0) :
    ∀ z ∈ Metric.sphere c r, (magnetic α q f z).eval (conj z) = 0 := by
  intro z h
  have he : ‖z-c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using h
  have hn : z-c ≠ 0 := norm_pos_iff.mp (he.symm ▸ hr)
  have h0 := congrFun (radial_zero hf hs hc hz) (z-c)
  rw [← he, radial_eq, Pi.zero_apply] at h0
  exact (centered_diagonal_iff hf _ _ _ _).mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero q hn))

/-- The Charlier factor on one Taylor mode. -/
def multiplier (q n : ℕ) (t : ℂ) : ℂ :=
  ∑ j ∈ range (q+1), (-t)^(q-j) * (q.choose j : ℂ) * n.descFactorial j

/-- The radial operator is diagonal in Taylor coordinates, over ℂ.
This is the complex-parameter version of the circle calculation in LandauEquality. -/
theorem radial_deriv (hf : Differentiable ℂ f) (q n : ℕ) (t : ℂ) :
    iteratedDeriv n (radial q t f) 0 = multiplier q n t * iteratedDeriv n f 0 := by
  have hd (j : ℕ) : Differentiable ℂ (iteratedDeriv j f) :=
    hf.contDiff.differentiable_iteratedDeriv' j
  have h (j : ℕ) : iteratedDeriv n (fun z => z^j * iteratedDeriv j f z) 0 =
      n.descFactorial j * iteratedDeriv n f 0 := by
    rw [iteratedDeriv_fun_mul (by fun_prop) (hd j).contDiff.contDiffAt]
    simp only [iteratedDeriv_fun_pow_zero]
    rw [sum_eq_single j]
    · simp only [ite_true]
      rcases le_or_gt j n with hj | hj
      · rw [iter_deriv, Nat.sub_add_cancel hj, Nat.descFactorial_eq_factorial_mul_choose,
          Nat.cast_mul, mul_comm (n.choose j : ℂ)]
      · simp [Nat.choose_eq_zero_of_lt hj, Nat.descFactorial_of_lt hj]
    · intro i _ hij
      simp [hij]
    · intro hj
      simp [Nat.choose_eq_zero_of_lt (show n < j from Nat.le_of_not_gt
        (fun h => hj (mem_range.mpr h)))]
  unfold radial
  rw [iteratedDeriv_fun_sum (by
    intro j _
    have hj : ContDiffAt ℂ n (iteratedDeriv j f) 0 := (hd j).contDiff.contDiffAt
    fun_prop)]
  simp only [iteratedDeriv_const_mul_field, h, multiplier, Finset.sum_mul, mul_assoc]

theorem jet_filter (hf : Differentiable ℂ f) (hs : S.Infinite)
    (hc : S ⊆ Metric.sphere c r)
    (hz : ∀ z ∈ S, (magnetic α q f z).eval (conj z) = 0) (n : ℕ)
    (hn : iteratedDeriv n (centered α c f) 0 ≠ 0) :
    multiplier q n (α * (r : ℂ)^2) = 0 := by
  have h := radial_deriv (centered_entire hf α c) q n (α * (r : ℂ)^2)
  rw [radial_zero hf hs hc hz, iteratedDeriv_const_zero, eq_comm, mul_eq_zero] at h
  exact h.resolve_right hn

/-- The same multiplier viewed as a monic polynomial in the index. -/
def indexPoly (q : ℕ) (t : ℂ) : ℂ[X] :=
  ∑ j ∈ range (q+1), C ((-t)^(q-j) * (q.choose j : ℂ)) * descPochhammer ℂ j

lemma indexPoly_eval (q n : ℕ) (t : ℂ) :
    (indexPoly q t).eval (n : ℂ) = multiplier q n t := by
  simp [indexPoly, eval_finsetSum, descPochhammer_eval_eq_descFactorial, multiplier]

lemma indexPoly_monic (q : ℕ) (t : ℂ) :
    (indexPoly q t).Monic ∧ (indexPoly q t).natDegree = q := by
  cases q with
  | zero => simp [indexPoly]
  | succ q =>
    rw [indexPoly, sum_range_succ]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, map_one, one_mul]
    have hd : (∑ j ∈ range (q+1), C ((-t)^(q+1-j) * ((q+1).choose j : ℂ)) *
        descPochhammer ℂ j).natDegree < (descPochhammer ℂ (q+1)).natDegree := by
      rw [descPochhammer_natDegree, Nat.lt_succ_iff]
      apply natDegree_sum_le_of_forall_le
      intro j hj
      exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hj))
    exact ⟨(monic_descPochhammer ℂ _).add_of_right (degree_lt_degree hd),
      (natDegree_add_eq_right_of_natDegree_lt hd).trans (descPochhammer_natDegree ℂ _)⟩

private lemma root_count {ι : Type*} {U : Set ι} {v : ι → ℂ} {P : ℂ[X]}
    (hp : P ≠ 0) (hi : U.InjOn v) (h : ∀ i ∈ U, P.eval (v i) = 0) :
    U.Finite ∧ U.ncard ≤ P.natDegree := by
  classical
  have hm : Set.MapsTo v U (P.roots.toFinset : Set ℂ) := by
    intro i hU
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (h i hU))
  have ht := P.roots.toFinset.finite_toSet
  refine ⟨ht.of_injOn hm hi, (Set.ncard_le_ncard_of_injOn v hm hi ht).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact card_le_degree_of_subset_roots fun _ ha => Multiset.mem_toFinset.mp ha

theorem indices_bound (q : ℕ) (t : ℂ) :
    {n | multiplier q n t = 0}.Finite ∧ {n | multiplier q n t = 0}.ncard ≤ q := by
  obtain ⟨hm,hd⟩ := indexPoly_monic q t
  have h := root_count (U := {n | multiplier q n t = 0}) (v := fun n : ℕ => (n:ℂ))
    hm.ne_zero Nat.cast_injective.injOn (fun n hn => (indexPoly_eval q n t).trans hn)
  rwa [hd] at h

theorem magnetic_power (q n : ℕ) (α z : ℂ) :
    z^q * (magnetic α q (fun t => t^n) z).eval (conj z) =
      multiplier q n (α * (‖z‖ : ℂ)^2) * z^n := by
  rw [← radial_eq, radial, multiplier, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_pow]
  rcases le_or_gt j n with h | h
  · rw [show z^n = z^j * z^(n-j) by rw [← pow_add, Nat.add_sub_of_le h]]
    ring
  · simp [Nat.descFactorial_of_lt h]

theorem magnetic_power_center (q n : ℕ) (α : ℂ) :
    (magnetic α q (fun t => t^n) 0).eval 0 = if q=n then (q.factorial : ℂ) else 0 := by
  rw [magnetic_sum, sum_range_succ, sum_eq_zero]
  · rw [iteratedDeriv_fun_pow_zero]
    by_cases h : q = n <;> simp [h]
  intro j hj
  simp [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hj))]

/-- A monomial expansion supported in a prescribed finite set. -/
def synthesis (K : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑ n ∈ K, a n * z^n

def taylorCoeff (g : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0

theorem entire_eq_synthesis (hf : Differentiable ℂ f) {K : Finset ℕ}
    (hK : ∀ n : ℕ, iteratedDeriv n f 0 ≠ 0 → n ∈ K) :
    f = synthesis K (taylorCoeff f) := by
  funext z
  have h := Complex.taylorSeries_eq_of_entire' 0 z hf
  rw [tsum_eq_sum (s := K)] at h
  · simpa [synthesis, taylorCoeff] using h.symm
  · intro n hn
    simp [not_ne_iff.mp (mt (hK n) hn)]

theorem circle_expansion (hf : Differentiable ℂ f) (hs : S.Infinite)
    (hc : S ⊆ Metric.sphere c r)
    (hz : ∀ z ∈ S, (magnetic α q f z).eval (conj z) = 0) :
    ∃ K : Finset ℕ, K.card ≤ q ∧ (∀ n, n ∈ K ↔ multiplier q n (α * (r : ℂ)^2) = 0) ∧
      centered α c f = synthesis K (taylorCoeff (centered α c f)) := by
  obtain ⟨hfin, hcard⟩ := indices_bound q (α * (r : ℂ)^2)
  refine ⟨hfin.toFinset, ?_, fun n => hfin.mem_toFinset, ?_⟩
  · simpa [Set.ncard_eq_toFinset_card _ hfin] using hcard
  · exact entire_eq_synthesis (centered_entire hf _ _)
      fun n hn => hfin.mem_toFinset.mpr (jet_filter hf hs hc hz n hn)

theorem circle_polynomial (hf : Differentiable ℂ f) (hs : S.Infinite)
    (hc : S ⊆ Metric.sphere c r)
    (hz : ∀ z ∈ S, (magnetic α q f z).eval (conj z) = 0) :
    ∃ P : ℂ[X], ∀ z, centered α c f z = P.eval z := by
  obtain ⟨K, _, _, h⟩ := circle_expansion hf hs hc hz
  refine ⟨∑ n ∈ K, C (taylorCoeff (centered α c f) n) * X^n, fun z => ?_⟩
  simpa [eval_finsetSum, synthesis] using congrFun h z

/-- Translating the polynomial variable converts a centered polynomial
representation into a polynomial exponential gauge of the original state. -/
lemma polynomial_gauge (hne : f ≠ 0) {P : ℂ[X]}
    (hp : ∀ z, centered α c f z = P.eval z) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ z, f z * Complex.exp ((-α * conj c) * z) = Q.eval z := by
  let a := -α * conj c
  let Q := C (Complex.exp (a*c)) * P.comp (X-C c)
  have he (z : ℂ) : f z * Complex.exp (a*z) = Q.eval z := by
    rw [show Q = C (Complex.exp (a*c)) * P.comp (X-C c) by rfl, eval_mul, eval_C,
      eval_comp, eval_sub, eval_X, eval_C, ← hp]
    simp only [centered, tilt, one_mul, add_sub_cancel, a]
    rw [mul_left_comm, ← Complex.exp_add]
    ring_nf
  refine ⟨Q, ?_, he⟩
  intro h
  apply hne
  funext z
  simpa [h, Complex.exp_ne_zero] using he z

private lemma deriv_gauge (hf : Differentiable ℂ f) {a : ℂ} {P : ℂ[X]}
    (hp : ∀ z, f z * Complex.exp (a*z) = P.eval z) (z : ℂ) :
    P.derivative.eval z = (deriv f z + a * f z) * Complex.exp (a*z) := by
  have h := (hf z).hasDerivAt.mul (((hasDerivAt_id' z).const_mul a).cexp)
  have e : f * (fun y => Complex.exp (a*y)) = fun y => P.eval y := funext hp
  rw [e] at h
  rw [(P.hasDerivAt z).unique h]
  ring

/-- Two exponential gauges cannot both be polynomials unless their slopes
agree. Their Wronskian has degree strictly less than the product. -/
theorem gauge_unique (hf : Differentiable ℂ f) {P Q : ℂ[X]} {a b : ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hp : ∀ z, f z * Complex.exp (a*z) = P.eval z)
    (hq : ∀ z, f z * Complex.exp (b*z) = Q.eval z) : a = b := by
  have h : C (a-b) * (P*Q) = P.derivative * Q - P * Q.derivative := by
    apply Polynomial.funext
    intro z
    simp only [eval_sub, eval_mul, eval_C, deriv_gauge hf hp, deriv_gauge hf hq, ← hp, ← hq]
    ring
  by_contra hne
  have hdeg : (P.derivative * Q - P * Q.derivative).degree < P.degree + Q.degree := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    rw [degree_mul, degree_mul]
    exact max_lt (WithBot.add_lt_add_right (degree_ne_bot.mpr hQ) (degree_derivative_lt hP))
      (WithBot.add_lt_add_left (degree_ne_bot.mpr hP) (degree_derivative_lt hQ))
  rw [← h, degree_mul, degree_C (sub_ne_zero.mpr hne), zero_add, degree_mul] at hdeg
  exact lt_irrefl _ hdeg

theorem center_unique (hα : α ≠ 0) (hf : Differentiable ℂ f) (hne : f ≠ 0)
    {P Q : ℂ[X]} (hp : ∀ z, centered α c f z = P.eval z)
    (hq : ∀ z, centered α d f z = Q.eval z) : c = d := by
  obtain ⟨_, hP, h⟩ := polynomial_gauge hne hp
  obtain ⟨_, hQ, k⟩ := polynomial_gauge hne hq
  exact (starRingEnd ℂ).injective
    (mul_left_cancel₀ (neg_ne_zero.mpr hα) (gauge_unique hf hP hQ h k))

/-- Even zero circles in two different levels of the same nonzero state
are necessarily concentric. -/
theorem circles_concentric {k : ℕ} (hα : α ≠ 0) (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (hs : S.Infinite) (hc : S ⊆ Metric.sphere c r)
    (hz : ∀ z ∈ S, (magnetic α q f z).eval (conj z) = 0)
    (ht : T.Infinite) (hd : T ⊆ Metric.sphere d s)
    (hw : ∀ z ∈ T, (magnetic α k f z).eval (conj z) = 0) : c = d := by
  obtain ⟨P, hp⟩ := circle_polynomial hf hs hc hz
  obtain ⟨Q, hq⟩ := circle_polynomial hf ht hd hw
  exact center_unique hα hf hne hp hq

/-- One fixed nonzero Taylor coefficient suffices to bound all radii. -/
def radiusPoly (q n : ℕ) : ℂ[X] :=
  ∑ j ∈ range (q+1), C ((q.choose j : ℂ) * (n.descFactorial j : ℂ)) * X^(q-j)

lemma radiusPoly_eval (q n : ℕ) (t : ℂ) :
    (radiusPoly q n).eval (-t) = multiplier q n t := by
  rw [radiusPoly, eval_finsetSum, multiplier]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  ring

lemma radiusPoly_monic (q n : ℕ) :
    (radiusPoly q n).Monic ∧ (radiusPoly q n).natDegree = q := by
  cases q with
  | zero => simp [radiusPoly]
  | succ q =>
    rw [radiusPoly, sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.choose_zero_right, Nat.descFactorial_zero,
      Nat.cast_one, mul_one, map_one, one_mul, Nat.sub_zero]
    have hd : (∑ j ∈ range (q+1), C (((q+1).choose (j+1) : ℂ) *
        (n.descFactorial (j+1) : ℂ)) * X^(q-j)).natDegree < (X^(q+1) : ℂ[X]).natDegree := by
      rw [natDegree_X_pow, Nat.lt_succ_iff]
      apply natDegree_sum_le_of_forall_le
      intro j _
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.sub_le q j)
    exact ⟨(monic_X_pow _).add_of_right (degree_lt_degree hd),
      (natDegree_add_eq_right_of_natDegree_lt hd).trans (natDegree_X_pow _)⟩

/-- Positive radii parametrized by αr², with radii counted without multiplicity. -/
theorem radii_bound {R : Set ℝ} (hα : α ≠ 0) (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (hr : ∀ r ∈ R, 0 < r) (hc : ∀ r ∈ R, ∃ S : Set ℂ, S.Infinite ∧
      S ⊆ Metric.sphere c r ∧ ∀ z ∈ S, (magnetic α q f z).eval (conj z) = 0) :
    R.Finite ∧ R.ncard ≤ q := by
  let g := centered α c f
  have hg : Differentiable ℂ g := centered_entire hf _ _
  have hfin : analyticOrderAt g 0 ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hg.analyticAt).mp
      (centered_ne_zero hne α c)
  let n := analyticOrderNatAt g 0
  have hn : iteratedDeriv n g 0 ≠ 0 :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hg.analyticAt 0)).mp
      (Nat.cast_analyticOrderNatAt hfin).symm).2
  let v := fun r : ℝ => -(α * (r : ℂ)^2)
  have hi : R.InjOn v := by
    intro r h s k e
    have he := mul_left_cancel₀ hα (neg_injective e)
    have e2 : r^2 = s^2 := by exact_mod_cast he
    nlinarith [hr r h, hr s k]
  obtain ⟨hm, hd⟩ := radiusPoly_monic q n
  rw [← hd]
  apply root_count hm.ne_zero hi
  intro r h
  obtain ⟨U, hu, hsub, hz⟩ := hc r h
  exact (radiusPoly_eval _ _ _).trans (jet_filter hf hu hsub hz n hn)

/-! Finite exceptional radii by a single resultant.

For a polynomial state the parameter u = 1/‖z‖² makes the diagonal
equation polynomial in (u,z). Its conjugate is polynomial after multiplication
by (uz)^d, where d is the largest active index. At u = 0 the first polynomial
keeps its top degree and the second reduces to a nonzero constant. Thus a
fixed-size resultant has nonzero constant term. This removes the need to
analyze escaping components of the algebraic curve. -/

namespace Elimination

variable {K : Finset ℕ} {d : ℕ} {a : ℕ → ℂ[X]}

def forward (K : Finset ℕ) (a : ℕ → ℂ[X]) : ℂ[X][X] :=
  ∑ k ∈ K, C (a k) * X^k

def reflected (K : Finset ℕ) (a : ℕ → ℂ[X]) (d : ℕ) : ℂ[X][X] :=
  ∑ k ∈ K, C ((a k).map (starRingEnd ℂ) * X^(d-k)) * X^(d-k)

lemma forward_degree (a : ℕ → ℂ[X]) (hd : ∀ k ∈ K, k ≤ d) :
    (forward K a).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact hd k hk)

lemma reflected_degree (K : Finset ℕ) (a : ℕ → ℂ[X]) (d : ℕ) :
    (reflected K a d).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.sub_le _ _)

lemma forward_top (a : ℕ → ℂ[X]) (hd : d ∈ K) :
    ((forward K a).map (evalRingHom 0)).coeff d = (a d).eval 0 := by
  rw [coeff_map, forward, finsetSum_coeff, sum_eq_single_of_mem d hd]
  · simp
  intro k _ hk
  simp [coeff_X_pow, Ne.symm hk]

lemma eval_conj (p : ℂ[X]) {u : ℂ} (hu : conj u = u) :
    (p.map (starRingEnd ℂ)).eval u = conj (p.eval u) := by
  rw [eval_map, ← eval₂_at_apply, hu]

lemma reflected_constant (a : ℕ → ℂ[X]) (hd : d ∈ K) (hb : ∀ k ∈ K, k ≤ d) :
    (reflected K a d).map (evalRingHom 0) = C (conj ((a d).eval 0)) := by
  rw [reflected, Polynomial.map_sum, sum_eq_single_of_mem d hd]
  · simp
  intro k hk hne
  have hlt : k < d := lt_of_le_of_ne (hb k hk) hne
  simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]

lemma forward_eval (K : Finset ℕ) (a : ℕ → ℂ[X]) (u z : ℂ) :
    ((forward K a).map (evalRingHom u)).eval z = ∑ k ∈ K, (a k).eval u * z^k := by
  simp [forward, Polynomial.map_sum, eval_finsetSum]

lemma reflected_eval (a : ℕ → ℂ[X]) (hb : ∀ k ∈ K, k ≤ d)
    {u z : ℂ} (hu : conj u = u) (hz : u*z * conj z = 1) :
    ((reflected K a d).map (evalRingHom u)).eval z =
      (u*z)^d * conj (∑ k ∈ K, (a k).eval u * z^k) := by
  rw [reflected, Polynomial.map_sum, eval_finsetSum, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    coe_evalRingHom, eval_mul, eval_pow, eval_X, eval_C, eval_conj _ hu, map_mul, map_pow]
  have e : (u*z)^d * conj z ^ k = (u*z)^(d-k) := by
    rw [show (u*z)^d = (u*z)^(d-k) * (u*z)^k by rw [← pow_add, Nat.sub_add_cancel (hb k hk)],
      mul_assoc, ← mul_pow, hz, one_pow, mul_one]
  rw [mul_left_comm _ (conj ((a k).eval u)), e, mul_pow, mul_assoc]

/-- The extra slot on the right covers degree zero as well. -/
theorem finite_parameters (hd : d ∈ K) (hb : ∀ k ∈ K, k ≤ d) (ha : (a d).eval 0 ≠ 0) :
    ∃ U : Finset ℂ, ∀ u z : ℂ, conj u = u → u*z * conj z = 1 →
      (∑ k ∈ K, (a k).eval u * z^k) = 0 → u ∈ U := by
  classical
  let F := forward K a
  let G := reflected K a d
  let R := F.resultant G d (d+1)
  have hR : R ≠ 0 := by
    have h0 : R.eval 0 ≠ 0 := by
      change evalRingHom 0 (F.resultant G d (d+1)) ≠ 0
      rw [← resultant_map_map, reflected_constant _ hd hb, resultant_C_right, forward_top _ hd]
      exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (by simpa using ha))
    intro e
    exact h0 (by rw [e, eval_zero])
  refine ⟨R.roots.toFinset, fun u z hu hz he => ?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hR).mpr
  obtain ⟨P, Q, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant F G (forward_degree a hb)
    ((reflected_degree K a d).trans (Nat.le_succ d)) (Or.inr (Nat.succ_ne_zero _))
  have h' := congrArg (fun H : ℂ[X][X] => (H.map (evalRingHom u)).eval z) h
  dsimp only [F, G] at h'
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, eval_add,
    eval_mul, eval_mul, eval_C, forward_eval, reflected_eval _ hb hu hz, he] at h'
  simpa [IsRoot, R, F, G] using h'.symm

/-- Reverse the Charlier coefficients in the radius variable. -/
def radialCoeff (α : ℂ) (q k : ℕ) : ℂ[X] :=
  ∑ j ∈ range (q+1), C ((-α)^(q-j) * (q.choose j : ℂ) * k.descFactorial j) * X^j

lemma radialCoeff_zero (α : ℂ) (q k : ℕ) : (radialCoeff α q k).eval 0 = (-α)^q := by
  rw [radialCoeff, eval_finsetSum, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp
  intro j _ hj
  simp [zero_pow hj]

lemma radialCoeff_inv (α : ℂ) (q k : ℕ) {t : ℂ} (ht : t ≠ 0) :
    (radialCoeff α q k).eval t⁻¹ = (t⁻¹)^q * multiplier q k (α*t) := by
  rw [radialCoeff, eval_finsetSum, multiplier, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjq := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : (t⁻¹)^q * t^(q-j) = (t⁻¹)^j := by
    rw [show (t⁻¹)^q = (t⁻¹)^j * (t⁻¹)^(q-j) by rw [← pow_add, Nat.add_sub_of_le hjq],
      mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, mul_one]
  rw [eval_mul, eval_C, eval_pow, eval_X, ← neg_mul, mul_pow]
  conv_lhs => rw [← he]
  ring

end Elimination

open Elimination

theorem magnetic_synthesis (α : ℂ) (q : ℕ) (K : Finset ℕ) (a : ℕ → ℂ) (z w : ℂ) :
    (magnetic α q (synthesis K a) z).eval w =
      ∑ k ∈ K, a k * (magnetic α q (fun y => y^k) z).eval w := by
  have he (j : ℕ) : iteratedDeriv j (synthesis K a) z =
      ∑ k ∈ K, a k * iteratedDeriv j (fun y => y^k) z := by
    unfold synthesis
    rw [iteratedDeriv_fun_sum (by intros; fun_prop)]
    simp only [iteratedDeriv_const_mul_field]
  simp only [magnetic_sum, he, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

private lemma trim_synthesis (K : Finset ℕ) (a : ℕ → ℂ) :
    synthesis K a = synthesis (K.filter (fun k => a k ≠ 0)) a := by
  classical
  funext z
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro k hk hn
  have h : a k = 0 := by simpa [hk] using hn
  simp [h]

theorem finite_radial_parameters (hα : α ≠ 0) (q : ℕ)
    {K : Finset ℕ} {a : ℕ → ℂ} (hn : synthesis K a ≠ 0) :
    ∃ U : Finset ℂ, ∀ z : ℂ, z ≠ 0 → (magnetic α q (synthesis K a) z).eval (conj z) = 0 →
      ((‖z‖ : ℂ)^2)⁻¹ ∈ U := by
  classical
  let I := K.filter (fun k => a k ≠ 0)
  have hi : I.Nonempty := by
    by_contra h
    apply hn
    rw [trim_synthesis, show K.filter (fun k => a k ≠ 0) = ∅ from not_nonempty_iff_eq_empty.mp h]
    funext z
    simp [synthesis]
  let d := I.max' hi
  have hd : d ∈ I := I.max'_mem hi
  have hb : ∀ k ∈ I, k ≤ d := fun k hk => I.le_max' k hk
  let b := fun k => C (a k) * radialCoeff α q k
  have ha : (b d).eval 0 ≠ 0 := by
    rw [show b d = C (a d) * radialCoeff α q d by rfl, eval_mul, eval_C, radialCoeff_zero]
    exact mul_ne_zero (mem_filter.mp hd).2 (pow_ne_zero _ (neg_ne_zero.mpr hα))
  obtain ⟨U, hu⟩ := finite_parameters hd hb ha
  refine ⟨U, fun z hz he => ?_⟩
  have ht : (‖z‖ : ℂ)^2 ≠ 0 := pow_ne_zero _ (by simpa using hz)
  apply hu _ z (by simp)
  · rw [mul_assoc, Complex.mul_conj', inv_mul_cancel₀ ht]
  · rw [trim_synthesis, magnetic_synthesis] at he
    calc
      _ = ((‖z‖ : ℂ)^2)⁻¹^q *
          (z^q * ∑ k ∈ I, a k * (magnetic α q (fun y => y^k) z).eval (conj z)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun k _ => ?_
            dsimp only [b]
            rw [eval_mul, eval_C, radialCoeff_inv α q k ht,
              mul_left_comm (z^q) (a k), magnetic_power]
            ring
      _ = 0 := by rw [show ∑ k ∈ I, a k * (magnetic α q (fun y => y^k) z).eval (conj z) = 0
        from he, mul_zero, mul_zero]

/-- Once a nonzero state has infinitely many zeros on a single circle,
even the isolated zeros occupy only finitely many further radii. -/
theorem finite_distances {E : Set ℂ} (hα : α ≠ 0) (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (hz : ∀ z ∈ E, (magnetic α q f z).eval (conj z) = 0)
    (hs : (E ∩ Metric.sphere c r).Infinite) :
    {t : ℝ | 0 < t ∧ (E ∩ Metric.sphere c t).Nonempty}.Finite := by
  obtain ⟨K, _, _, he⟩ := circle_expansion hf hs Set.inter_subset_right
    (fun z h => hz z h.1)
  obtain ⟨U, hu⟩ := finite_radial_parameters hα q
    (show synthesis K (taylorCoeff (centered α c f)) ≠ 0 from
      fun h => centered_ne_zero hne α c (he.trans h))
  let v := fun t : ℝ => ((t : ℂ)^2)⁻¹
  apply U.finite_toSet.of_injOn (f := v)
  · rintro t ⟨ht, z, hze, hzt⟩
    have hnorm : ‖z-c‖ = t := by simpa [Metric.mem_sphere, dist_eq_norm] using hzt
    have hn := norm_pos_iff.mp (hnorm.symm ▸ ht)
    have hm := (centered_diagonal_iff hf α c q z).mpr (hz z hze)
    rw [he] at hm
    simpa [v, hnorm] using hu (z-c) hn hm
  · rintro t ⟨ht, _⟩ s ⟨hs', _⟩ h
    have e : t^2 = s^2 := by exact_mod_cast inv_injective h
    nlinarith

/-- A single infinite intersection gives the whole finite cover. The
exceptional set is finite without any additional growth hypothesis. -/
theorem circle_cover {E : Set ℂ} (hα : α ≠ 0) (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (hz : ∀ z ∈ E, (magnetic α q f z).eval (conj z) = 0)
    (hr : 0 < r) (hs : (E ∩ Metric.sphere c r).Infinite) :
    ∃ R : Finset ℝ, R.Nonempty ∧ R.card ≤ q ∧
      (∀ t ∈ R, 0 < t ∧ (E ∩ Metric.sphere c t).Infinite ∧
        ∀ z ∈ Metric.sphere c t, (magnetic α q f z).eval (conj z) = 0) ∧
      (E \ ⋃ t ∈ R, Metric.sphere c t).Finite := by
  classical
  let D := {t : ℝ | 0 < t ∧ (E ∩ Metric.sphere c t).Nonempty}
  let R := {t : ℝ | 0 < t ∧ (E ∩ Metric.sphere c t).Infinite}
  have hD : D.Finite := finite_distances hα hf hne hz hs
  obtain ⟨hR, hcard⟩ := radii_bound (R := R) (c := c) (q := q) hα hf hne (fun _ h => h.1)
    (fun t h => ⟨E ∩ Metric.sphere c t, h.2, Set.inter_subset_right, fun z k => hz z k.1⟩)
  refine ⟨hR.toFinset, ⟨r, hR.mem_toFinset.mpr ⟨hr, hs⟩⟩, ?_, ?_, ?_⟩
  · simpa [Set.ncard_eq_toFinset_card _ hR] using hcard
  · intro t ht
    obtain ⟨htp, hti⟩ := hR.mem_toFinset.mp ht
    exact ⟨htp, hti, full_circle hf htp hti Set.inter_subset_right (fun z h => hz z h.1)⟩
  · have hrest : (⋃ t ∈ D \ R, E ∩ Metric.sphere c t).Finite := by
      refine hD.sdiff.biUnion fun t ht => ?_
      by_contra hi
      exact ht.2 ⟨ht.1.1, hi⟩
    apply (hrest.insert c).subset
    rintro z ⟨hzE, hzout⟩
    by_cases hzc : z = c
    · exact Or.inl hzc
    have hm : z ∈ E ∩ Metric.sphere c (dist z c) := ⟨hzE, rfl⟩
    apply Or.inr
    apply Set.mem_biUnion (show dist z c ∈ D \ R from ?_) hm
    refine ⟨⟨dist_pos.mpr hzc, z, hm⟩, fun h => hzout ?_⟩
    exact Set.mem_biUnion (hR.mem_toFinset.mpr h) hm.2

/-- Complete locus of a nonzero entire state once an infinite subset of
one circle is known. No Fock-space estimate enters this step. -/
theorem circle_classification (hα : α ≠ 0) (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (hr : 0 < r) (hs : S.Infinite) (hc : S ⊆ Metric.sphere c r)
    (hz : ∀ z ∈ S, (magnetic α q f z).eval (conj z) = 0) :
    ∃ P : ℂ[X], P ≠ 0 ∧ (∀ z, centered α c f z = P.eval z) ∧
      ∃ R : Finset ℝ, r ∈ R ∧ R.card ≤ q ∧ (∀ t ∈ R, 0 < t) ∧
        ∃ T : Set ℂ, T.Finite ∧ Disjoint T (⋃ t ∈ R, Metric.sphere c t) ∧
          {z | (magnetic α q f z).eval (conj z) = 0} = (⋃ t ∈ R, Metric.sphere c t) ∪ T := by
  obtain ⟨P, hp⟩ := circle_polynomial hf hs hc hz
  let Z := {z | (magnetic α q f z).eval (conj z) = 0}
  have hZ : (Z ∩ Metric.sphere c r).Infinite :=
    hs.mono fun z h => ⟨hz z h, hc h⟩
  obtain ⟨R, _, hcard, hfull, hfin⟩ := circle_cover (E := Z) (q := q)
    hα hf hne (fun _ h => h) hr hZ
  let U := ⋃ t ∈ R, Metric.sphere c t
  have hu : U ⊆ Z := by
    intro z h
    obtain ⟨t, ht, ht'⟩ := Set.mem_iUnion₂.mp h
    exact (hfull t ht).2.2 z ht'
  refine ⟨P, ?_, hp, R, ?_, hcard, fun t ht => (hfull t ht).1,
    Z \ U, hfin, Set.disjoint_sdiff_left, ?_⟩
  · intro h
    apply centered_ne_zero hne α c
    funext z
    simp [hp z, h]
  · by_contra hr'
    apply hs
    refine hfin.subset fun z h => ⟨hz z h, fun hu' => ?_⟩
    obtain ⟨t, ht, ht'⟩ := Set.mem_iUnion₂.mp hu'
    have he : t = r := (Metric.mem_sphere.mp ht').symm.trans (Metric.mem_sphere.mp (hc h))
    exact hr' (he ▸ ht)
  · exact (Set.union_sdiff_cancel hu).symm

end LDPoly
end
