import Mathlib

open Asymptotics Bornology Filter Set
open scoped Topology

namespace LDGrowth

/-- A continuous majorant survives simultaneous removal of a closed discrete
set. The original values assigned to the function at the holes are irrelevant. -/
theorem exists_entire_of_codiscrete_bound {U : Set ℂ} (hU : U ∈ codiscrete ℂ)
    {f : ℂ → ℂ} (hf : ∀ z ∈ U, DifferentiableAt ℂ f z)
    {B : ℂ → ℝ} (hB : Continuous B) (hb : ∀ z ∈ U, ‖f z‖ ≤ B z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ EqOn f g U ∧ ∀ z, ‖g z‖ ≤ B z := by
  let g : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) f
  have hopen : IsOpen U := (mem_codiscrete'.mp hU).1
  have hpun : ∀ z, U ∈ 𝓝[≠] z := mem_codiscrete_iff_forall_mem_nhdsNE.mp hU
  have hfg : EqOn f g U := by
    intro z hz
    have h : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := (hf z hz).continuousAt.continuousWithinAt
    exact h.limUnder_eq.symm
  have hBlim (z : ℂ) : Tendsto B (𝓝[≠] z) (𝓝 (B z)) :=
    hB.continuousAt.continuousWithinAt
  have hlim (z : ℂ) : Tendsto f (𝓝[≠] z) (𝓝 (g z)) := by
    apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    · filter_upwards [hpun z] with y hy using hf y hy
    · refine ⟨B z + 1 + ‖f z‖, eventually_map.mpr ?_⟩
      filter_upwards [hpun z, (hBlim z).eventually_lt_const (lt_add_one _)] with y hy hBy
      exact norm_sub_le_of_le ((hb y hy).trans hBy.le) le_rfl
  refine ⟨g, ?_, hfg, ?_⟩
  · intro z
    have hc : ContinuousAt g z := by
      rw [← continuousWithinAt_compl_self]
      apply (hlim z).congr'
      filter_upwards [hpun z] with y hy using hfg hy
    have hd : ∀ᶠ y in 𝓝[≠] z, DifferentiableAt ℂ g y := by
      filter_upwards [hpun z] with y hy
      apply (hf y hy).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hy] with x hx using (hfg hx).symm
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc).differentiableAt
  · intro z
    apply le_of_tendsto_of_tendsto (hlim z).norm (hBlim z)
    filter_upwards [hpun z] with y hy using hb y hy

/-- Polynomial growth on a codiscrete open domain gives a polynomial of the
same degree bound. No sign hypothesis on the majorizing constant is needed. -/
theorem exists_polynomial_of_codiscrete {U : Set ℂ} (hU : U ∈ codiscrete ℂ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {C : ℝ} {n : ℕ}
    (hb : ∀ z ∈ U, ‖f z‖ ≤ C * (1 + ‖z‖) ^ n) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ EqOn f p.eval U := by
  have hopen : IsOpen U := (mem_codiscrete'.mp hU).1
  obtain ⟨g, hg, hfg, hbg⟩ := exists_entire_of_codiscrete_bound hU
    (fun _ hz => hf.differentiableAt (hopen.mem_nhds hz))
    (B := fun z => C * (1 + ‖z‖) ^ n) (by fun_prop) hb
  have hO : g =O[cobounded ℂ] (fun z => z ^ n) := by
    refine IsBigO.of_bound (|C| * 2 ^ n) ?_
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
    calc
      ‖g z‖ ≤ C * (1 + ‖z‖) ^ n := hbg z
      _ ≤ |C| * (2 * ‖z‖) ^ n :=
        mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith) n)
          (by positivity) (abs_nonneg _)
      _ = |C| * 2 ^ n * ‖z ^ n‖ := by rw [norm_pow, mul_pow, mul_assoc]
  obtain ⟨p, hp, he⟩ := hg.exists_eq_polynomial_eval_of_isBigO_pow hO
  exact ⟨p, hp, he ▸ hfg⟩

/-- Analytic functions off a closed discrete exceptional set with global
growth of order at most n agree there with a polynomial of degree at most n. -/
theorem exists_polynomial_of_growth {S : Set ℂ} (hc : IsClosed S) (hd : IsDiscrete S)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Sᶜ) {C : ℝ} {n : ℕ}
    (hb : ∀ z ∉ S, ‖f z‖ ≤ C * (1 + ‖z‖) ^ n) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ z ∉ S, f z = p.eval z := by
  have hU : Sᶜ ∈ codiscrete ℂ := mem_codiscrete'.mpr ⟨hc.isOpen_compl, by simpa using hd⟩
  obtain ⟨p, hp, he⟩ := exists_polynomial_of_codiscrete hU hf.differentiableOn hb
  exact ⟨p, hp, fun _ hz => he hz⟩

end LDGrowth

/- The preceding text is an exact copy of Growth.lean for a standalone
   Mathlib check. When combining the files, take the section below once. -/

namespace LDGrowth

open Polynomial

variable {q : ℕ} {ι : Type*}

/-- The second equation is polynomial in z and entire in u. -/
noncomputable def B (β : Fin (q + 1) → ℂ → ℂ) (z u : ℂ) : ℂ :=
  ∑ h, β h u * z ^ h.val

private theorem sum_growth {a : Fin (q + 1) → ℂ} {M : Fin (q + 1) → ℝ}
    (ha : ∀ h, ‖a h‖ ≤ M h) (z : ℂ) :
    ‖∑ h, a h * z ^ h.val‖ ≤ (∑ h, M h) * (1 + ‖z‖) ^ q := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro h _
  rw [norm_mul, norm_pow]
  have h₁ : ‖z‖ ^ h.val ≤ (1 + ‖z‖) ^ h.val :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  have h₂ : (1 + ‖z‖) ^ h.val ≤ (1 + ‖z‖) ^ q :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_of_lt_succ h.isLt)
  exact mul_le_mul (ha h) (h₁.trans h₂) (by positivity) ((norm_nonneg _).trans (ha h))

/-- Near t the divided differences extend continuously as dslope. Away
from t, division by w - t does not increase the numerator bound. The same
constant works simultaneously for every common root and every branch. -/
theorem uniform_branch_bound {β : Fin (q + 1) → ℂ → ℂ}
    (hβ : ∀ h, Differentiable ℂ (β h)) (t : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ,
      ‖B β z t‖ ≤ M * (1 + ‖z‖) ^ q ∧
      ∀ w : ℂ, B β z w = 0 → w ≠ t →
        ‖B β z t / (w - t)‖ ≤ M * (1 + ‖z‖) ^ q := by
  have hlocal (h : Fin (q + 1)) : ∃ K : ℝ, ‖β h t‖ ≤ K ∧
      ∀ w : ℂ, ‖w - t‖ ≤ 1 → ‖dslope (β h) t w‖ ≤ K := by
    have hc : ContinuousOn (dslope (β h) t) (Metric.closedBall t 1) :=
      (continuousOn_dslope (Metric.closedBall_mem_nhds t zero_lt_one)).mpr
        ⟨(hβ h).continuous.continuousOn, hβ h t⟩
    obtain ⟨M, hM⟩ := (isCompact_closedBall t 1).exists_bound_of_continuousOn hc
    refine ⟨max ‖β h t‖ M, le_max_left _ _, fun w hw => ?_⟩
    exact (hM w (by rwa [Metric.mem_closedBall, dist_eq_norm])).trans (le_max_right _ _)
  choose K hK hd using hlocal
  refine ⟨∑ h, K h, Finset.sum_nonneg (fun h _ => (norm_nonneg _).trans (hK h)), ?_⟩
  intro z
  have hbt : ‖B β z t‖ ≤ (∑ h, K h) * (1 + ‖z‖) ^ q :=
    sum_growth (a := fun h => β h t) hK z
  refine ⟨hbt, ?_⟩
  intro w hw hne
  by_cases hnear : ‖w - t‖ ≤ 1
  · calc
      ‖B β z t / (w - t)‖ = ‖(B β z t - B β z w) / (w - t)‖ := by rw [hw, sub_zero]
      _ = ‖∑ h, -dslope (β h) t w * z ^ h.val‖ := by
        unfold B
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        congr 1
        apply Finset.sum_congr rfl
        intro h _
        rw [dslope_of_ne _ hne, slope_def_field]
        ring
      _ ≤ _ := sum_growth (a := fun h => -dslope (β h) t w)
        (fun h => by rw [norm_neg]; exact hd h w hnear) z
  · rw [norm_div]
    exact (div_le_self (norm_nonneg _) (not_le.mp hnear).le).trans hbt

/-- No global ordering is required. A permutation can depend arbitrarily
on the point y of the local chart, including at repeated roots. -/
def LocallyAnalyticBranches (U : Set ℂ) (w : ℂ → ι → ℂ) : Prop :=
  ∀ z ∈ U, ∃ v : ι → ℂ → ℂ, (∀ i, AnalyticAt ℂ (v i) z) ∧
    ∀ᶠ y in 𝓝[U] z, ∃ σ : Equiv.Perm ι, ∀ i, v i y = w y (σ i)

variable [Fintype ι]

/-- The product in the second polynomial variable. -/
noncomputable def branchProduct (β : Fin (q + 1) → ℂ → ℂ) (t : ℂ)
    (w : ℂ → ι → ℂ) (z : ℂ) : Polynomial ℂ :=
  ∏ i, (C (B β z t) - C (B β z t / (w z i - t)) * (X - C t))

theorem eval_branchProduct (β : Fin (q + 1) → ℂ → ℂ) (t : ℂ)
    (w : ℂ → ι → ℂ) (z u : ℂ) :
    (branchProduct β t w z).eval u =
      ∏ i, (B β z t - B β z t / (w z i - t) * (u - t)) := by
  simp [branchProduct, eval_prod]

theorem natDegree_branchProduct_le (β : Fin (q + 1) → ℂ → ℂ) (t : ℂ)
    (w : ℂ → ι → ℂ) (z : ℂ) :
    (branchProduct β t w z).natDegree ≤ Fintype.card ι := by
  unfold branchProduct
  refine (natDegree_prod_le _ _).trans ?_
  apply le_trans (b := ∑ _i : ι, (1 : ℕ))
  · apply Finset.sum_le_sum
    intro i _
    exact (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  · simp

/-- Local enumerations suffice for holomorphy of each evaluation. -/
theorem differentiableOn_eval_branchProduct {U : Set ℂ} (hU : IsOpen U)
    {w : ℂ → ι → ℂ} (hw : LocallyAnalyticBranches U w)
    (β : Fin (q + 1) → ℂ → ℂ) {t : ℂ} (hne : ∀ z ∈ U, ∀ i, w z i ≠ t) (u : ℂ) :
    DifferentiableOn ℂ (fun z => (branchProduct β t w z).eval u) U := by
  intro z hz
  obtain ⟨v, hv, hperm⟩ := hw z hz
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz)] at hperm
  obtain ⟨τ, hτ⟩ := hperm.self_of_nhds
  have hb : DifferentiableAt ℂ (fun y => B β y t) z := by unfold B; fun_prop
  have hp : DifferentiableAt ℂ
      (fun y => ∏ i, (B β y t - B β y t / (v i y - t) * (u - t))) z := by
    apply DifferentiableAt.fun_finsetProd
    intro i _
    have hvne : v i z - t ≠ 0 := sub_ne_zero.mpr (by rw [hτ]; exact hne z hz _)
    exact hb.sub ((hb.div ((hv i).differentiableAt.sub_const t) hvne).mul_const (u - t))
  apply DifferentiableAt.differentiableWithinAt
  apply hp.congr_of_eventuallyEq
  filter_upwards [hperm] with y hy
  obtain ⟨σ, hσ⟩ := hy
  simp only [eval_branchProduct, hσ]
  exact (Equiv.prod_comp σ (fun i => B β y t - B β y t / (w y i - t) * (u - t))).symm

/-- Fixing the second variable gives a polynomial of degree at most q times
the number of branches. The resulting constant may depend on u. -/
theorem exists_polynomial_eval_branchProduct {U : Set ℂ} (hU : U ∈ codiscrete ℂ)
    {β : Fin (q + 1) → ℂ → ℂ} (hβ : ∀ h, Differentiable ℂ (β h))
    {w : ℂ → ι → ℂ} (hw : LocallyAnalyticBranches U w)
    (hroot : ∀ z ∈ U, ∀ i, B β z (w z i) = 0)
    {t : ℂ} (hne : ∀ z ∈ U, ∀ i, w z i ≠ t) (u : ℂ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ q * Fintype.card ι ∧
      ∀ z ∈ U, (branchProduct β t w z).eval u = p.eval z := by
  obtain ⟨M, hM, hbound⟩ := uniform_branch_bound hβ t
  have hd := differentiableOn_eval_branchProduct (mem_codiscrete'.mp hU).1 hw β hne u
  have hb (z : ℂ) (hz : z ∈ U) : ‖(branchProduct β t w z).eval u‖ ≤
      (M + M * ‖u - t‖) ^ Fintype.card ι * (1 + ‖z‖) ^ (q * Fintype.card ι) := by
    rw [eval_branchProduct, norm_prod]
    calc
      _ ≤ ∏ _i : ι, ((M + M * ‖u - t‖) * (1 + ‖z‖) ^ q) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
        intro i _
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        calc
          _ ≤ M * (1 + ‖z‖) ^ q + M * (1 + ‖z‖) ^ q * ‖u - t‖ := by
            exact add_le_add (hbound z).1 (mul_le_mul_of_nonneg_right
              ((hbound z).2 _ (hroot z hz i) (hne z hz i)) (norm_nonneg _))
          _ = _ := by ring
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, mul_pow, pow_mul]
  obtain ⟨p, hp, he⟩ := exists_polynomial_of_codiscrete hU hd hb
  exact ⟨p, hp, fun _ hz => he hz⟩

/-- If a family has uniformly bounded degree in X and every fixed evaluation
is polynomial in z, recover its coefficients from e + 1 fixed samples. -/
theorem exists_polynomial_coeff_of_eval {U : Set ℂ} {G : ℂ → Polynomial ℂ} {e N : ℕ}
    (hdeg : ∀ z ∈ U, (G z).natDegree ≤ e)
    (heval : ∀ u : ℂ, ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧
      ∀ z ∈ U, (G z).eval u = p.eval z) (k : ℕ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧ ∀ z ∈ U, (G z).coeff k = p.eval z := by
  choose p hp he using heval
  let s := Finset.range (e + 1)
  let v : ℕ → ℂ := fun i => (i : ℂ)
  have hv : Set.InjOn v ↑s := by
    intro i _ j _ h
    exact Nat.cast_injective (R := ℂ) h
  refine ⟨∑ i ∈ s, p (v i) * C ((Lagrange.basis s v i).coeff k), ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_mul_C_le _ _).trans (hp _)
  · intro z hz
    have hl : (G z).degree < (s.card : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_le_of_natDegree_le (hdeg z hz)) ?_
      exact WithBot.coe_lt_coe.mpr (by simp [s])
    rw [Lagrange.eq_interpolate hv hl, Lagrange.interpolate_apply, finsetSum_coeff, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul, eval_mul, eval_C, he _ z hz]

/-- The ordinary X-coefficients of the branch product are polynomial in z.
The degree bound is uniform in the index k and allows an empty family. -/
theorem exists_polynomial_coeff_branchProduct {U : Set ℂ} (hU : U ∈ codiscrete ℂ)
    {β : Fin (q + 1) → ℂ → ℂ} (hβ : ∀ h, Differentiable ℂ (β h))
    {w : ℂ → ι → ℂ} (hw : LocallyAnalyticBranches U w)
    (hroot : ∀ z ∈ U, ∀ i, B β z (w z i) = 0)
    {t : ℂ} (hne : ∀ z ∈ U, ∀ i, w z i ≠ t) (k : ℕ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ q * Fintype.card ι ∧
      ∀ z ∈ U, (branchProduct β t w z).coeff k = p.eval z :=
  exists_polynomial_coeff_of_eval (G := branchProduct β t w)
    (fun z _ => natDegree_branchProduct_le β t w z)
    (exists_polynomial_eval_branchProduct hU hβ hw hroot hne) k

/-- Package every coefficient in a single bivariate polynomial. The outer
variable is the branch variable X and the coefficient variable is z. -/
theorem exists_bivariate_branchProduct {U : Set ℂ} (hU : U ∈ codiscrete ℂ)
    {β : Fin (q + 1) → ℂ → ℂ} (hβ : ∀ h, Differentiable ℂ (β h))
    {w : ℂ → ι → ℂ} (hw : LocallyAnalyticBranches U w)
    (hroot : ∀ z ∈ U, ∀ i, B β z (w z i) = 0)
    {t : ℂ} (hne : ∀ z ∈ U, ∀ i, w z i ≠ t) :
    ∃ G : Polynomial (Polynomial ℂ), G.natDegree ≤ Fintype.card ι ∧
      (∀ k, (G.coeff k).natDegree ≤ q * Fintype.card ι) ∧
      ∀ z ∈ U, G.map (evalRingHom z) = branchProduct β t w z := by
  choose p hp he using exists_polynomial_coeff_branchProduct hU hβ hw hroot hne
  let e := Fintype.card ι
  let G := ∑ i ∈ Finset.range (e + 1), monomial i (p i)
  have hc (k : ℕ) : G.coeff k = if k ≤ e then p k else 0 := by
    simp [G, coeff_monomial, Finsupp.single_apply]
  refine ⟨G, ?_, ?_, ?_⟩
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [hc, ite_eq_right (not_le.mpr hk)]
  · intro k
    rw [hc]
    split
    · exact hp k
    · simp
  · intro z hz
    ext k
    rw [coeff_map, hc]
    split
    · exact (he k z hz).symm
    · rename_i hk
      rw [map_zero, coeff_eq_zero_of_natDegree_lt
        ((natDegree_branchProduct_le β t w z).trans_lt (not_le.mp hk))]

/-- In particular this polynomial product cannot vanish identically if
B is nonzero at one test pair. -/
theorem eval_branchProduct_at_test (β : Fin (q + 1) → ℂ → ℂ) (t : ℂ)
    (w : ℂ → ι → ℂ) (z : ℂ) :
    (branchProduct β t w z).eval t = B β z t ^ Fintype.card ι := by
  simp [eval_branchProduct]

theorem branchProduct_ne_zero {β : Fin (q + 1) → ℂ → ℂ} {z t : ℂ}
    (w : ℂ → ι → ℂ) (hbt : B β z t ≠ 0) : branchProduct β t w z ≠ 0 := by
  intro h
  have hval := eval_branchProduct_at_test β t w z
  rw [h, eval_zero] at hval
  exact pow_ne_zero (Fintype.card ι) hbt hval.symm

/-- When the test value is nonzero the product introduces no extra roots. -/
theorem eval_branchProduct_eq_zero_iff {β : Fin (q + 1) → ℂ → ℂ} {z t : ℂ}
    {w : ℂ → ι → ℂ} (hbt : B β z t ≠ 0) (hne : ∀ i, w z i ≠ t) (u : ℂ) :
    (branchProduct β t w z).eval u = 0 ↔ ∃ i, w z i = u := by
  rw [eval_branchProduct, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  rw [sub_eq_zero, div_mul_eq_mul_div₀, eq_div_iff (sub_ne_zero.mpr (hne i)),
    mul_right_inj' hbt, sub_left_inj]

end LDGrowth

/-!
# Distinct roots of a polynomial with entire coefficients

For a nonzero family of bounded degree, one entire function cuts out all
exceptional parameters. On the complement a monic separable polynomial of
constant degree has exactly the original roots. At each regular parameter
these roots are given on a neighborhood by distinct holomorphic branches.

The algebraic step takes the radical over the fraction field of the entire
functions. Clearing the two divisibilities and one Bézout identity removes
the need for Newton sums, a rank stratification or a discriminant computation.

The family interface is exists_simple_family. Use SimpleFamily.restrict to
exclude extra discrete sets, SimpleFamily.branches to enumerate all roots
locally and SimpleFamily.common_atlas for the roots admitting common germs
with a second analytic equation. The latter includes local constancy of the
number of selected roots and a global enumeration up to local permutations.
-/

noncomputable section

namespace LandauRoots

open Polynomial Filter Set Topology
open scoped nonZeroDivisors

namespace Reduction

variable {R K L : Type*} [CommRing R] [IsDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field L]

private theorem clear (f : K[X]) :
    ∃ (a : R) (g : R[X]), a ≠ 0 ∧ g.map (algebraMap R K) = C (algebraMap R K a) * f := by
  obtain ⟨a,ha,hg⟩ := IsLocalization.integerNormalization_spec R⁰ f
  exact ⟨a, _, nonZeroDivisors.ne_zero ha,
    hg.trans (by rw [← IsScalarTower.algebraMap_smul K a f, smul_eq_C_mul])⟩

/-- A divisibility over the fraction field persists away from one denominator. -/
theorem spread_dvd {p q : R[X]}
    (h : p.map (algebraMap R K) ∣ q.map (algebraMap R K)) :
    ∃ a : R, a ≠ 0 ∧ ∀ φ : R →+* L, φ a ≠ 0 → p.map φ ∣ q.map φ := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,v,ha,hv⟩ := clear (R := R) u
  have he : C a * q = p * v := by
    apply Polynomial.map_injective _ (IsFractionRing.injective R K)
    rw [Polynomial.map_mul, map_C, Polynomial.map_mul, hu, hv, mul_left_comm]
  refine ⟨a,ha,fun φ hφ => ⟨C (φ a)⁻¹ * v.map φ, ?_⟩⟩
  have hh := congrArg (Polynomial.map φ) he
  rw [Polynomial.map_mul, map_C, Polynomial.map_mul] at hh
  rw [mul_left_comm, ← hh, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hφ, map_one, one_mul]

/-- A Bézout identity has a common denominator independent of the specialization. -/
theorem spread_coprime {p q : R[X]}
    (h : IsCoprime (p.map (algebraMap R K)) (q.map (algebraMap R K))) :
    ∃ d : R, d ≠ 0 ∧ ∀ φ : R →+* L, φ d ≠ 0 → IsCoprime (p.map φ) (q.map φ) := by
  obtain ⟨u,v,huv⟩ := h
  obtain ⟨a,s,ha,hs⟩ := clear (R := R) u
  obtain ⟨b,t,hb,ht⟩ := clear (R := R) v
  have he : C b * s * p + C a * t * q = C (a*b) := by
    apply Polynomial.map_injective _ (IsFractionRing.injective R K)
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hs, ht, map_mul]
    linear_combination C (algebraMap R K a) * C (algebraMap R K b) * huv
  refine ⟨a*b,mul_ne_zero ha hb,fun φ hφ =>
    ⟨C (φ (a*b))⁻¹ * (C b * s).map φ, C (φ (a*b))⁻¹ * (C a * t).map φ, ?_⟩⟩
  rw [mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul,
    ← Polynomial.map_add, he, map_C, ← map_mul, inv_mul_cancel₀ hφ, map_one]

open UniqueFactorizationMonoid

/-- A single exceptional scalar suffices for all good specializations of a
nonzero polynomial. The two divisibilities preserve its root set even after
multiplicities are discarded. -/
theorem generic_squarefree [CharZero R] (p : R[X]) (hp : p ≠ 0) :
    ∃ (s : R[X]) (n : ℕ) (d : R), d ≠ 0 ∧ s.natDegree ≤ p.natDegree ∧
      ∀ φ : R →+* L, φ d ≠ 0 →
        φ p.leadingCoeff ≠ 0 ∧ φ s.leadingCoeff ≠ 0 ∧ (s.map φ).Separable ∧
          s.map φ ∣ p.map φ ∧ p.map φ ∣ (s.map φ)^n := by
  classical
  let F := FractionRing R
  let i := algebraMap R F
  have hi : Function.Injective i := IsFractionRing.injective R F
  let : CharZero F := ⟨fun m n h => Nat.cast_injective (R := R)
    (hi (by simpa [i] using h))⟩
  have hp' : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff hi).mpr hp
  let t := radical (p.map i)
  have ht : t.Separable := PerfectField.separable_iff_squarefree.mpr squarefree_radical
  obtain ⟨n,hn⟩ := exists_dvd_radical_self_pow hp'
  obtain ⟨a,s,ha,hs⟩ := clear (R := R) t
  have hua : IsUnit (C (i a)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (fun h => ha (hi (h.trans (map_zero i).symm))))
  have hs' : (s.map i).Separable := by rw [hs]; exact Separable.unit_mul hua ht
  have hs0 : s ≠ 0 := (Polynomial.map_ne_zero_iff hi).mp hs'.ne_zero
  have h₁ : s.map i ∣ p.map i := by
    rw [hs]
    exact (associated_unit_mul_left t _ hua).dvd.trans radical_dvd_self
  have h₂ : p.map i ∣ (s^n).map i := by
    rw [Polynomial.map_pow, hs, mul_pow]
    exact dvd_mul_of_dvd_right hn _
  have hd : s.natDegree ≤ p.natDegree := by
    simpa only [natDegree_map_eq_of_injective hi] using natDegree_le_of_dvd h₁ hp'
  obtain ⟨b,hb,fb⟩ := spread_dvd (L := L) h₁
  obtain ⟨c,hc,fc⟩ := spread_dvd (L := L) h₂
  have hsep : IsCoprime (s.map i) ((derivative s).map i) := by
    rw [← derivative_map]
    exact hs'
  obtain ⟨e,he,fe⟩ := spread_coprime (L := L) hsep
  refine ⟨s,n,p.leadingCoeff * (s.leadingCoeff * (b * (c * e))), ?_,hd,?_⟩
  · simp only [ne_eq, mul_eq_zero, leadingCoeff_eq_zero, hp, hs0, hb, hc, he]
    simp
  intro φ hφ
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hφ
  obtain ⟨hpφ,hsφ,hbφ,hcφ,heφ⟩ := hφ
  refine ⟨hpφ,hsφ,?_,fb φ hbφ,?_⟩
  · rw [separable_def, derivative_map]
    exact fe φ heφ
  · rw [← Polynomial.map_pow]
    exact fc φ hcφ

end Reduction

/-! ## The integral domain of entire functions -/

namespace Entire

def ring : Subring (ℂ → ℂ) :=
  let s := {f : ℂ → ℂ | Differentiable ℂ f}
  let m : Submonoid (ℂ → ℂ) :=
    ⟨⟨s, fun {_ _} hf hg => Differentiable.mul hf hg⟩, differentiable_const _⟩
  let a : AddSubgroup (ℂ → ℂ) :=
    ⟨⟨⟨s, fun {_ _} hf hg => Differentiable.add hf hg⟩, differentiable_const _⟩,
      fun {_} hf => Differentiable.neg hf⟩
  Subring.mk' s m a rfl rfl

theorem hol (f : ring) : Differentiable ℂ f.val := f.property

theorem eq_zero_of_germ (f : ring) {z : ℂ} (hf : ∀ᶠ x in 𝓝 z, f.val x = 0) : f = 0 := by
  have ha : AnalyticOnNhd ℂ f.val univ := fun w _ => (hol f).analyticAt w
  exact Subtype.ext (ha.eq_of_eventuallyEq analyticOnNhd_const hf)

theorem isolated {f : ring} (hf : f ≠ 0) (z : ℂ) :
    ∀ᶠ x in 𝓝[≠] z, f.val x ≠ 0 :=
  ((hol f).analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h => hf (eq_zero_of_germ f h))

theorem domain : IsDomain ring := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨fun {f g} h => ?_⟩, inferInstance⟩
  by_cases hf : f = 0
  · exact Or.inl hf
  have he : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  obtain ⟨z,hz⟩ := Function.ne_iff.mp he
  refine Or.inr (eq_zero_of_germ g (z := z) ?_)
  filter_upwards [((hol f).continuous.continuousAt (x := z)).eventually_ne hz] with x hx
  have hh : f.val x * g.val x = 0 := congrArg (fun v : ring => v.val x) h
  exact (mul_eq_zero.mp hh).resolve_left hx

def atPoint (z : ℂ) : ring →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ => ℂ) z).comp ring.subtype

@[simp] theorem atPoint_apply (z : ℂ) (f : ring) : atPoint z f = f.val z := rfl

theorem lift_family {q : ℕ} (A : ℂ → ℂ[X])
    (ha : ∀ k, Differentiable ℂ (fun z => (A z).coeff k))
    (hq : ∀ z, (A z).natDegree ≤ q) :
    ∃ p : ring[X], p.natDegree ≤ q ∧ ∀ z, p.map (atPoint z) = A z := by
  let a : ℕ → ring := fun j => ⟨fun z => (A z).coeff j, ha j⟩
  let p := ∑ j ∈ Finset.range (q+1), C (a j) * X^j
  refine ⟨p,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans
      (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  intro z
  simp only [p, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, atPoint_apply, a]
  exact ((A z).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hq z))).symm

end Entire

/-- Properties of the reduced polynomial at a regular parameter. -/
structure SimpleAt (A P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ) : Prop where
  original_ne : A z ≠ 0
  monic : (P z).Monic
  degree : (P z).natDegree = d
  separable : (P z).Separable
  divides : P z ∣ A z
  same_roots : ∀ w, (A z).eval w = 0 ↔ (P z).eval w = 0
  analytic : ∀ j, AnalyticAt ℂ (fun y => (P y).coeff j) z

/-- Outside the zeros of D, P is a monic separable family of constant
degree with the same roots as A. The punctured-neighborhood conclusion
applies at every point of the plane, including the exceptional points. -/
theorem exists_simple_model {q : ℕ} (A : ℂ → ℂ[X])
    (ha : ∀ k, Differentiable ℂ (fun z => (A z).coeff k))
    (hq : ∀ z, (A z).natDegree ≤ q) (hne : ∃ z, A z ≠ 0) :
    ∃ (D : ℂ → ℂ) (d : ℕ) (P : ℂ → ℂ[X]),
      Differentiable ℂ D ∧ D ≠ 0 ∧ (∀ z, ∀ᶠ y in 𝓝[≠] z, D y ≠ 0) ∧
      d ≤ q ∧ (∀ z, (P z).natDegree ≤ d) ∧ ∀ z, D z ≠ 0 → SimpleAt A P d z := by
  let : IsDomain Entire.ring := Entire.domain
  obtain ⟨p,hp,hA⟩ := Entire.lift_family A ha hq
  have hp0 : p ≠ 0 := by
    obtain ⟨z,hz⟩ := hne
    rintro rfl
    exact hz ((hA z).symm.trans (Polynomial.map_zero _))
  obtain ⟨s,n,D,hD,hs,hgood⟩ := Reduction.generic_squarefree (L := ℂ) p hp0
  let P : ℂ → ℂ[X] := fun z =>
    C (Entire.atPoint z s.leadingCoeff)⁻¹ * s.map (Entire.atPoint z)
  refine ⟨D.val,s.natDegree,P,Entire.hol D,fun h => hD (Subtype.ext h),
    Entire.isolated hD,hs.trans hp,fun z => (natDegree_C_mul_le _ _).trans natDegree_map_le,?_⟩
  intro z hz
  let φ := Entire.atPoint z
  obtain ⟨hpz,hsz,hsep,hd,hpow⟩ := hgood φ hz
  have hl := leadingCoeff_map_of_leadingCoeff_ne_zero φ hsz
  have hu : IsUnit (φ s.leadingCoeff)⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero hsz)
  have hassoc : Associated (P z) (s.map φ) := associated_unit_mul_left _ _ (isUnit_C.mpr hu)
  have hdiv : P z ∣ A z := (hA z) ▸ (hassoc.dvd.trans hd)
  have hdiv' : A z ∣ (P z)^n := by
    rw [← hA]
    exact hpow.trans (pow_dvd_pow_of_dvd hassoc.dvd' _)
  refine ⟨?_,?_,?_,hassoc.symm.separable hsep,hdiv,?_,?_⟩
  · rw [← hA, ← leadingCoeff_ne_zero]
    exact (leadingCoeff_map_of_leadingCoeff_ne_zero φ hpz).symm ▸ hpz
  · exact monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hl, inv_mul_cancel₀ hsz])
  · exact (natDegree_C_mul_of_isUnit hu _).trans (natDegree_map_of_leadingCoeff_ne_zero φ hsz)
  · intro w
    constructor
    · intro h
      have he := eval_eq_zero_of_dvd_of_eval_eq_zero hdiv' h
      rw [eval_pow] at he
      exact eq_zero_of_pow_eq_zero he
    · exact eval_eq_zero_of_dvd_of_eval_eq_zero hdiv
  · intro j
    have h₁ := ((Entire.hol s.leadingCoeff).analyticAt z).inv hsz
    have h₂ := (Entire.hol (s.coeff j)).analyticAt z
    simp only [P, coeff_C_mul, coeff_map, Entire.atPoint_apply]
    exact h₁.mul h₂

/-! ## Holomorphic branches and uniqueness of their germs -/

open scoped ContDiff

/-- Scalar complex implicit function theorem, including the graph uniqueness
needed to compare local choices of roots on overlapping neighborhoods. -/
theorem analytic_implicit {f : ℂ × ℂ → ℂ} {z w b : ℂ}
    (hf : AnalyticAt ℂ f (z,w)) (h0 : f (z,w) = 0)
    (hd : HasDerivAt (fun y => f (z,y)) b w) (hb : b ≠ 0) :
    ∃ g : ℂ → ℂ, g z = w ∧ AnalyticAt ℂ g z ∧
      (∀ᶠ x in 𝓝 z, f (x,g x) = 0) ∧
      ∀ᶠ v in 𝓝 (z,w), f v = 0 ↔ g v.1 = v.2 := by
  have hu : (fderiv ℂ f (z,w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 b hb), ?_⟩
    exact (hd.hasFDerivAt_equiv hb).unique
      (hf.differentiableAt.hasFDerivAt.comp w (hasFDerivAt_prodMk_right z w))
  have hc : ContDiffAt ℂ ω f (z,w) := hf.contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hω hu, hc.implicitFunction_apply_self hω hu,
    (hc.contDiffAt_implicitFunction hω hu).analyticAt, ?_, ?_⟩
  · simpa only [h0] using hc.eventually_apply_implicitFunction hω hu
  · simpa only [h0] using hc.eventually_apply_eq_iff_implicitFunction hω hu

theorem analytic_polynomial {P : ℂ → ℂ[X]} {z : ℂ} {d : ℕ}
    (hd : ∀ x, (P x).natDegree ≤ d)
    (ha : ∀ j, AnalyticAt ℂ (fun x => (P x).coeff j) z) (w : ℂ) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => (P v.1).eval v.2) (z,w) := by
  have he : (fun v : ℂ × ℂ => (P v.1).eval v.2) =
      fun v : ℂ × ℂ => ∑ j ∈ Finset.range (d+1), (P v.1).coeff j * v.2^j := by
    funext v
    exact Polynomial.eval_eq_sum_range' (p := P v.1) (n := d+1)
      (Nat.lt_succ_of_le (hd v.1)) v.2
  rw [he]
  refine Finset.analyticAt_fun_sum
    (f := fun j (v : ℂ × ℂ) => (P v.1).coeff j * v.2^j) (Finset.range (d+1)) ?_
  intro j _
  have h₁ : AnalyticAt ℂ (fun v : ℂ × ℂ => (P v.1).coeff j) (z,w) :=
    (ha j).comp (f := Prod.fst) (x := (z,w)) analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun v : ℂ × ℂ => v.2) (z,w) := analyticAt_snd
  exact h₁.mul (h₂.pow j)

theorem SimpleAt.branch {A P : ℂ → ℂ[X]} {z w : ℂ} {d : ℕ} (hz : SimpleAt A P d z)
    (hd : ∀ x, (P x).natDegree ≤ d) (hw : (P z).eval w = 0) :
    ∃ g : ℂ → ℂ, g z = w ∧ AnalyticAt ℂ g z ∧
      (∀ᶠ x in 𝓝 z, (P x).eval (g x) = 0) ∧
      ∀ᶠ v in 𝓝 (z,w), (P v.1).eval v.2 = 0 ↔ g v.1 = v.2 := by
  have hdw : (derivative (P z)).eval w ≠ 0 := by
    obtain ⟨u,v,he⟩ := hz.separable
    intro h
    apply_fun Polynomial.eval w at he
    simp [hw,h] at he
  exact analytic_implicit (analytic_polynomial hd hz.analytic w) hw ((P z).hasDerivAt w) hdw

/-- An enumeration of the distinct complex zeros, valid for arbitrary
multiplicities in the polynomial being enumerated. -/
structure RootList {ι : Type*} (p : ℂ[X]) (v : ι → ℂ) : Prop where
  inj : Function.Injective v
  exact_roots : ∀ w, p.eval w = 0 ↔ ∃ i, v i = w

theorem RootList.root {ι : Type*} {p : ℂ[X]} {u : ι → ℂ} (hu : RootList p u) (i : ι) :
    p.eval (u i) = 0 :=
  (hu.exact_roots _).mpr ⟨i,rfl⟩

private theorem perm_of_range {ι : Type*} [Finite ι] {u v : ι → ℂ}
    (hu : Function.Injective u) (he : range u = range v) :
    ∃ σ : Equiv.Perm ι, ∀ i, u i = v (σ i) := by
  have hs (i : ι) : ∃ j, v j = u i := by
    change u i ∈ range v
    rw [← he]
    exact mem_range_self _
  choose f hf using hs
  have hi : Function.Injective f := by
    intro i j h
    apply hu
    rw [← hf i, ← hf j, h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), fun i => (hf i).symm⟩

theorem RootList.perm {ι : Type*} [Finite ι] {p : ℂ[X]} {u v : ι → ℂ}
    (hu : RootList p u) (hv : RootList p v) :
    ∃ σ : Equiv.Perm ι, ∀ i, u i = v (σ i) :=
  perm_of_range hu.inj (Set.ext fun w => (hu.exact_roots w).symm.trans (hv.exact_roots w))

theorem SimpleAt.list {A P : ℂ → ℂ[X]} {z : ℂ} {d : ℕ} (hz : SimpleAt A P d z) :
    ∃ v : Fin d → ℂ, RootList (A z) v := by
  classical
  have hc : (P z).roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hz.separable),
      IsAlgClosed.card_roots_eq_natDegree, hz.degree]
  let e := (Finset.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun w => ?_⟩
  rw [hz.same_roots, ← IsRoot.def, ← mem_roots hz.monic.ne_zero, ← Multiset.mem_toFinset]
  constructor
  · intro h
    exact ⟨e.symm ⟨w,h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w,h⟩)⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property

private theorem factor_list {d : ℕ} {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = d)
    {v : Fin d → ℂ} (hi : Function.Injective v) (hv : ∀ i, p.eval (v i) = 0) :
    p = ∏ i, (X - C (v i)) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) hm
  · apply Finset.prod_dvd_of_coprime (fun i _ j _ hn => pairwise_coprime_X_sub_C hi hn)
    intro i _
    exact dvd_iff_isRoot.mpr (hv i)
  · rw [hd,natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin]

private theorem eventually_inj {ι : Type*} [Finite ι] {g : ι → ℂ → ℂ} {z : ℂ}
    (hc : ∀ i, ContinuousAt (g i) z) (hi : Function.Injective (fun i => g i z)) :
    ∀ᶠ x in 𝓝 z, Function.Injective (fun i => g i x) := by
  suffices ∀ᶠ x in 𝓝 z, ∀ i j, g i x = g j x → i = j from
    this.mono (fun _ h => fun {_ _} he => h _ _ he)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  exact ((ContinuousAt.ne_iff_eventually_ne (hc i) (hc j)).mp
    (hi.ne h)).mono (fun _ h' he => (h' he).elim)

private theorem transfer_graph {A P : ℂ → ℂ[X]} {z w : ℂ} {d : ℕ} {g : ℂ → ℂ}
    (hu : ∀ᶠ y in 𝓝 z, SimpleAt A P d y) (hg : g z = w)
    (h : ∀ᶠ v in 𝓝 (z,w), (P v.1).eval v.2 = 0 ↔ g v.1 = v.2) :
    ∀ᶠ v in 𝓝 (z,g z), (A v.1).eval v.2 = 0 ↔ g v.1 = v.2 := by
  rw [hg]
  have hu' : ∀ᶠ v in 𝓝 (z,w), SimpleAt A P d v.1 :=
    continuousAt_fst.tendsto.eventually hu
  filter_upwards [hu',h] with v hv hv'
  exact (hv.same_roots v.2).trans hv'

private theorem lists_near {A P : ℂ → ℂ[X]} {z : ℂ} {d : ℕ} (g : Fin d → ℂ → ℂ)
    (hu : ∀ᶠ y in 𝓝 z, SimpleAt A P d y)
    (hc : ∀ i, ContinuousAt (g i) z) (hi : Function.Injective (fun i => g i z))
    (hg : ∀ i, ∀ᶠ y in 𝓝 z, (P y).eval (g i y) = 0) :
    ∀ᶠ y in 𝓝 z, RootList (A y) (fun i => g i y) ∧
      P y = ∏ i, (X - C (g i y)) := by
  filter_upwards [hu,eventually_all.mpr hg,eventually_inj hc hi] with y hy hroot hinj
  have hf := factor_list hy.monic hy.degree hinj hroot
  refine ⟨⟨hinj,fun w => ?_⟩,hf⟩
  rw [hy.same_roots,hf]
  simp only [eval_prod,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,
    eval_sub,eval_X,eval_C,sub_eq_zero]
  exact exists_congr fun _ => eq_comm

/-- A local list on one common neighborhood. Each graph is locally unique
even among zeros of the original polynomial with repeated factors. -/
theorem local_branches {A P : ℂ → ℂ[X]} {z : ℂ} {d : ℕ}
    (hd : ∀ x, (P x).natDegree ≤ d) (hu : ∀ᶠ y in 𝓝 z, SimpleAt A P d y) :
    ∃ w : ℂ → Fin d → ℂ,
      (∀ i, AnalyticAt ℂ (fun y => w y i) z) ∧
      (∀ i, ∀ᶠ v in 𝓝 (z,w z i), (A v.1).eval v.2 = 0 ↔ w v.1 i = v.2) ∧
      ∀ᶠ y in 𝓝 z, RootList (A y) (w y) ∧ P y = ∏ i, (X - C (w y i)) := by
  have hz := hu.self_of_nhds
  obtain ⟨r,hr⟩ := hz.list
  choose g hgz ha hg hgraph using fun i =>
    hz.branch hd ((hz.same_roots _).mp (hr.root i))
  have hi : Function.Injective (fun i => g i z) := by
    simpa only [hgz] using hr.inj
  exact ⟨fun y i => g i y, ha, fun i => transfer_graph hu (hgz i) (hgraph i),
    lists_near g hu (fun i => (ha i).continuousAt) hi hg⟩

/-! ## A common open connected domain -/

/-- This hypothesis on the parameter set is stable under finite intersections.
It also implies that no sequence of deleted points can accumulate in the plane. -/
def CoDiscrete (U : Set ℂ) : Prop := ∀ z : ℂ, ∀ᶠ x in 𝓝[≠] z, x ∈ U

theorem CoDiscrete.inter {U V : Set ℂ} (hu : CoDiscrete U) (hv : CoDiscrete V) :
    CoDiscrete (U ∩ V) :=
  fun z => (hu z).and (hv z)

theorem CoDiscrete.isOpen {U : Set ℂ} (hu : CoDiscrete U) : IsOpen U := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  filter_upwards [eventually_nhdsWithin_iff.mp (hu z)] with y hy
  rcases eq_or_ne y z with rfl|hne
  · exact hz
  · exact hy hne

theorem CoDiscrete.discrete {U : Set ℂ} (hu : CoDiscrete U) : IsDiscrete Uᶜ := by
  refine isDiscrete_iff_nhdsNE.mpr fun z _ => inf_principal_eq_bot.mpr ?_
  rw [compl_compl]
  exact hu z

theorem CoDiscrete.isPathConnected {U : Set ℂ} (hu : CoDiscrete U) : IsPathConnected U := by
  have hc := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hu.discrete
  have hdim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  simpa only [compl_compl] using hc.isPathConnected_compl_of_one_lt_rank hdim

theorem coDiscrete_nonzero {f : ℂ → ℂ} (ha : Differentiable ℂ f) (hf : f ≠ 0) :
    CoDiscrete {x | f x ≠ 0} :=
  Entire.isolated (f := ⟨f,ha⟩) (fun h => hf (congrArg Subtype.val h))

/-- The degree bound on the whole plane ensures joint analyticity on U
without needing any control of the coefficients at holes. -/
structure SimpleFamily (A P : ℂ → ℂ[X]) (U : Set ℂ) (d : ℕ) : Prop where
  domain : CoDiscrete U
  bound : ∀ x, (P x).natDegree ≤ d
  regular : ∀ z ∈ U, SimpleAt A P d z

theorem exists_simple_family {q : ℕ} (A : ℂ → ℂ[X])
    (ha : ∀ k, Differentiable ℂ (fun z => (A z).coeff k))
    (hq : ∀ z, (A z).natDegree ≤ q) (hne : ∃ z, A z ≠ 0) :
    ∃ (d : ℕ) (U : Set ℂ) (P : ℂ → ℂ[X]), d ≤ q ∧ SimpleFamily A P U d := by
  obtain ⟨D,d,P,_,_,hD,hdeg,hb,hreg⟩ := exists_simple_model A ha hq hne
  exact ⟨d,{z | D z ≠ 0},P,hdeg,hD,hb,hreg⟩

namespace SimpleFamily

variable {A P : ℂ → ℂ[X]} {U : Set ℂ} {d : ℕ}

theorem restrict (h : SimpleFamily A P U d) {V : Set ℂ} (hv : CoDiscrete V) :
    SimpleFamily A P (U ∩ V) d :=
  ⟨h.domain.inter hv,h.bound,fun z hz => h.regular z hz.1⟩

theorem near (h : SimpleFamily A P U d) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ y in 𝓝 z, SimpleAt A P d y :=
  (h.domain.isOpen.eventually_mem hz).mono h.regular

/-- Local lists with simultaneous product factorization and uniqueness. -/
theorem branches (h : SimpleFamily A P U d) {z : ℂ} (hz : z ∈ U) :
    ∃ w : ℂ → Fin d → ℂ,
      (∀ i, AnalyticAt ℂ (fun y => w y i) z) ∧
      (∀ i, ∀ᶠ v in 𝓝 (z,w z i), (A v.1).eval v.2 = 0 ↔ w v.1 i = v.2) ∧
      ∀ᶠ y in 𝓝 z, RootList (A y) (w y) ∧ P y = ∏ i, (X - C (w y i)) :=
  local_branches h.bound (h.near hz)

end SimpleFamily

/-- A global ordering requires no continuity. Near each point it can be
permuted, separately at each parameter, into a holomorphic list. -/
structure Atlas (S : ℂ → Set ℂ) (U : Set ℂ) (n : ℕ) (w : ℂ → Fin n → ℂ) : Prop where
  injective : ∀ z ∈ U, Function.Injective (w z)
  range_eq : ∀ z ∈ U, range (w z) = S z
  charts : ∀ z ∈ U, ∃ g : ℂ → Fin n → ℂ,
    (∀ i, AnalyticAt ℂ (fun y => g y i) z) ∧
      ∀ᶠ y in 𝓝 z, ∃ σ : Equiv.Perm (Fin n), ∀ i, g y i = w y (σ i)

theorem Atlas.card {S : ℂ → Set ℂ} {U : Set ℂ} {n : ℕ} {w : ℂ → Fin n → ℂ}
    (h : Atlas S U n w) {z : ℂ} (hz : z ∈ U) : (S z).ncard = n := by
  rw [← h.range_eq z hz, ncard_range_of_injective (h.injective z hz), Nat.card_fin]

namespace SimpleFamily

variable {A P : ℂ → ℂ[X]} {U : Set ℂ} {d : ℕ}

/-- The only local choice in the full root list is the order of its entries. -/
theorem atlas (h : SimpleFamily A P U d) :
    ∃ w : ℂ → Fin d → ℂ, Atlas (fun z => {u | (A z).eval u = 0}) U d w := by
  choose! w hw using fun z hz => (h.regular z hz).list
  refine ⟨w,fun z hz => (hw z hz).inj,fun z hz => ?_,fun z hz => ?_⟩
  · exact Set.ext fun u => ((hw z hz).exact_roots u).symm
  obtain ⟨g,ha,_,hg⟩ := h.branches hz
  refine ⟨g,ha,?_⟩
  filter_upwards [h.domain.isOpen.eventually_mem hz,hg] with y hy hy'
  exact hy'.1.perm (hw y hy)

/-- Any two continuous choices of roots agreeing at a regular point have
the same germ. This version works directly with the original equation. -/
theorem unique (h : SimpleFamily A P U d) {z : ℂ} (hz : z ∈ U)
    {f g : ℂ → ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z) (he : f z = g z)
    (hf' : ∀ᶠ y in 𝓝 z, (A y).eval (f y) = 0)
    (hg' : ∀ᶠ y in 𝓝 z, (A y).eval (g y) = 0) :
    f =ᶠ[𝓝 z] g := by
  obtain ⟨v,_,hgraph,hlist⟩ := h.branches hz
  obtain ⟨i,hi⟩ := (hlist.self_of_nhds.1.exact_roots _).mp hf'.self_of_nhds
  have ht₁ : Tendsto (fun y => (y,f y)) (𝓝 z) (𝓝 (z,v z i)) := by
    rw [hi]
    exact tendsto_id.prodMk_nhds hf
  have ht₂ : Tendsto (fun y => (y,g y)) (𝓝 z) (𝓝 (z,v z i)) := by
    rw [hi,he]
    exact tendsto_id.prodMk_nhds hg
  filter_upwards [ht₁.eventually (hgraph i), ht₂.eventually (hgraph i), hf', hg']
    with y hy₁ hy₂ hf₀ hg₀
  exact (hy₁.mp hf₀).symm.trans (hy₂.mp hg₀)

end SimpleFamily

/-! ## Selecting branches by a second holomorphic equation -/

/-- A root belongs to the selected set if a common continuous germ goes
through it. At a regular parameter uniqueness makes such germs holomorphic. -/
def commonGerms (A : ℂ → ℂ[X]) (B : ℂ → ℂ → ℂ) (z : ℂ) : Set ℂ :=
  {w | ∃ g : ℂ → ℂ, g z = w ∧ ContinuousAt g z ∧
     (∀ᶠ y in 𝓝 z, (A y).eval (g y) = 0) ∧ ∀ᶠ y in 𝓝 z, B y (g y) = 0}

theorem commonGerms.eval {A : ℂ → ℂ[X]} {B : ℂ → ℂ → ℂ} {z w : ℂ}
    (h : w ∈ commonGerms A B z) : (A z).eval w = 0 ∧ B z w = 0 := by
  obtain ⟨g,rfl,_,ha,hb⟩ := h
  exact ⟨ha.self_of_nhds,hb.self_of_nhds⟩

namespace SimpleFamily

variable {A P : ℂ → ℂ[X]} {U : Set ℂ} {d : ℕ} {B : ℂ → ℂ → ℂ}

theorem mem_common_iff (h : SimpleFamily A P U d) {z : ℂ} (hz : z ∈ U)
    {f : ℂ → ℂ} (hf : ContinuousAt f z) (ha : ∀ᶠ y in 𝓝 z, (A y).eval (f y) = 0) :
    f z ∈ commonGerms A B z ↔ ∀ᶠ y in 𝓝 z, B y (f y) = 0 := by
  refine ⟨?_,fun hb => ⟨f,rfl,hf,ha,hb⟩⟩
  rintro ⟨g,hg,hg',hA,hB⟩
  filter_upwards [h.unique hz hg' hf hg hA ha,hB] with x he hx
  exact he ▸ hx

/-- Membership along a branch is locally constant. At a discarded branch
the auxiliary equation has at most an isolated zero, even if the two
equations happen to agree at the center of the neighborhood. -/
theorem selection (h : SimpleFamily A P U d) {z : ℂ} (hz : z ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (ha : ∀ᶠ y in 𝓝 z, (A y).eval (f y) = 0)
    (hb : AnalyticAt ℂ (fun y => B y (f y)) z) :
    ∀ᶠ y in 𝓝 z, f y ∈ commonGerms A B y ↔ f z ∈ commonGerms A B z := by
  by_cases hmem : f z ∈ commonGerms A B z
  · have he := (h.mem_common_iff hz hf.continuousAt ha).mp hmem
    filter_upwards [hf.eventually_analyticAt, eventually_eventually_nhds.mpr ha,
      eventually_eventually_nhds.mpr he] with y hy hyA hyB
    exact iff_of_true ⟨f,rfl,hy.continuousAt,hyA,hyB⟩ hmem
  have hn := hb.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt (h.mem_common_iff hz hf.continuousAt ha).mpr hmem)
  filter_upwards [eventually_nhdsWithin_iff.mp hn] with y hy
  rcases eq_or_ne y z with rfl|hne
  · exact Iff.rfl
  · exact iff_of_false (fun m => hy hne (commonGerms.eval m).2) hmem

end SimpleFamily

/-- A local analytic enumeration without a choice of global ordering. -/
def ChartAt (S : ℂ → Set ℂ) (n : ℕ) (z : ℂ) : Prop :=
  ∃ g : ℂ → Fin n → ℂ, (∀ i, AnalyticAt ℂ (fun y => g y i) z) ∧
    ∀ᶠ y in 𝓝 z, Function.Injective (g y) ∧ range (g y) = S y

theorem ChartAt.card {S : ℂ → Set ℂ} {n : ℕ} {z : ℂ} (h : ChartAt S n z) :
    ∀ᶠ y in 𝓝 z, (S y).ncard = n := by
  obtain ⟨g,_,hg⟩ := h
  filter_upwards [hg] with y hy
  rw [← hy.2,ncard_range_of_injective hy.1,Nat.card_fin]

theorem atlas_of_charts {S : ℂ → Set ℂ} {U : Set ℂ} {d : ℕ} (hu : CoDiscrete U)
    (hc : ∀ z ∈ U, ∃ n ≤ d, ChartAt S n z) :
    ∃ n ≤ d, ∃ w : ℂ → Fin n → ℂ, Atlas S U n w := by
  have hcont : ContinuousOn (fun z => (S z).ncard) U := by
    intro z hz
    obtain ⟨n,_,hn⟩ := hc z hz
    exact (Filter.EventuallyEq.continuousAt (y := n) hn.card).continuousWithinAt
  obtain ⟨z₀,hz₀⟩ := hu.isPathConnected.nonempty
  obtain ⟨n,hn,h₀⟩ := hc z₀ hz₀
  have hfixed (z : ℂ) (hz : z ∈ U) : ChartAt S n z := by
    obtain ⟨k,_,hk⟩ := hc z hz
    have he : k = n :=
      hk.card.self_of_nhds.symm.trans
        ((hu.isPathConnected.isConnected.isPreconnected.constant hcont hz hz₀).trans
          h₀.card.self_of_nhds)
    exact he ▸ hk
  have hpoint (z : ℂ) (hz : z ∈ U) :
      ∃ w : Fin n → ℂ, Function.Injective w ∧ range w = S z := by
    obtain ⟨g,_,hg⟩ := hfixed z hz
    exact ⟨g z,hg.self_of_nhds⟩
  choose! w hwi hwr using hpoint
  refine ⟨n,hn,w,hwi,hwr,fun z hz => ?_⟩
  obtain ⟨g,ha,hg⟩ := hfixed z hz
  refine ⟨g,ha,?_⟩
  filter_upwards [hu.isOpen.eventually_mem hz,hg] with y hy hy'
  exact perm_of_range hy'.1 (hy'.2.trans (hwr y hy).symm)

namespace SimpleFamily

variable {A P : ℂ → ℂ[X]} {U : Set ℂ} {d : ℕ} {B : ℂ → ℂ → ℂ}

theorem common_chart (h : SimpleFamily A P U d)
    (hb : ∀ z ∈ U, ∀ f : ℂ → ℂ, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun y => B y (f y)) z) (z : ℂ) (hz : z ∈ U) :
    ∃ n ≤ d, ChartAt (commonGerms A B) n z := by
  classical
  obtain ⟨g,ha,_,hg⟩ := h.branches hz
  have hsel : ∀ᶠ y in 𝓝 z, ∀ i,
      g y i ∈ commonGerms A B y ↔ g z i ∈ commonGerms A B z := by
    refine eventually_all.mpr fun i => ?_
    exact h.selection hz (ha i) (hg.mono fun _ hy => hy.1.root i) (hb z hz _ (ha i))
  let I := Finset.univ.filter fun i => g z i ∈ commonGerms A B z
  let e := (Finset.equivFinOfCardEq (show I.card = I.card from rfl)).symm
  let j : Fin I.card → Fin d := fun k => (e k).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  refine ⟨I.card,(Finset.card_le_univ I).trans_eq (Fintype.card_fin _),
    fun y k => g y (j k),fun k => ha (j k),?_⟩
  filter_upwards [hg,hsel] with y hy hs
  refine ⟨hy.1.inj.comp hj,Set.ext fun w => ?_⟩
  constructor
  · rintro ⟨k,rfl⟩
    exact (hs _).mpr (Finset.mem_filter.mp (e k).property).2
  intro hw
  obtain ⟨i,rfl⟩ := (hy.1.exact_roots w).mp (commonGerms.eval hw).1
  have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs i).mp hw⟩
  have he : j (e.symm ⟨i,hi⟩) = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
  exact ⟨e.symm ⟨i,hi⟩,congrArg (g y) he⟩

/-- A finite, constant number of common germs, with holomorphic local
enumerations. The auxiliary equation need only be analytic on branches. -/
theorem common_atlas (h : SimpleFamily A P U d)
    (hb : ∀ z ∈ U, ∀ f : ℂ → ℂ, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun y => B y (f y)) z) :
    ∃ n ≤ d, ∃ w : ℂ → Fin n → ℂ, Atlas (commonGerms A B) U n w :=
  atlas_of_charts h.domain (h.common_chart hb)

end SimpleFamily

end LandauRoots

end

/-! ## Gluing the selected simple-root atlas to the bounded branch product

The preceding standalone check includes BoundedBranches and Simple.
For assembly take the part beginning at this heading once. -/

namespace LDGrowth

open LandauRoots Polynomial Filter Set
open scoped Topology ComplexConjugate

variable {q n d : ℕ} {A P : ℂ → Polynomial ℂ} {β : Fin (q + 1) → ℂ → ℂ}
  {U : Set ℂ} {t : ℂ} {w : ℂ → Fin n → ℂ} {G : Polynomial (Polynomial ℂ)}

/-- Each branch yields an analytic test function, so selection by the
second equation is locally constant even at isolated coincidences. -/
theorem analyticAt_B_branch (hβ : ∀ h, Differentiable ℂ (β h)) {z : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun y => B β y (f y)) z := by
  refine Finset.analyticAt_fun_sum
    (f := fun h (y : ℂ) => β h (f y) * y ^ h.val) Finset.univ ?_
  intro h _
  have hid : AnalyticAt ℂ (fun y : ℂ => y) z := analyticAt_id
  exact (((hβ h).analyticAt (f z)).comp hf).mul (hid.pow h.val)

/-- Pass from arbitrary pointwise labels with local analytic permutations
to the exact hypotheses of the growth theorem. -/
theorem analyticBranches_of_atlas {S : ℂ → Set ℂ} (hw : Atlas S U n w) :
    LocallyAnalyticBranches U w := by
  intro z hz
  obtain ⟨g, ha, hp⟩ := hw.charts z hz
  exact ⟨fun i y => g y i, ha, hp.filter_mono nhdsWithin_le_nhds⟩

theorem atlas_common_roots (hw : Atlas (commonGerms A (B β)) U n w)
    {z : ℂ} (hz : z ∈ U) (i : Fin n) :
    (A z).eval (w z i) = 0 ∧ B β z (w z i) = 0 := by
  apply commonGerms.eval
  rw [← hw.range_eq z hz]
  exact ⟨i, rfl⟩

theorem atlas_avoids_test (hw : Atlas (commonGerms A (B β)) U n w)
    (ht : ∀ z ∈ U, B β z t ≠ 0) (z : ℂ) (hz : z ∈ U) (i : Fin n) :
    w z i ≠ t := by
  intro he
  apply ht z hz
  rw [← he]
  exact (atlas_common_roots hw hz i).2

/-- The selected family and the resulting polynomial retain their
specialization identity. Each branch is counted exactly once. -/
structure CommonFactor (A : ℂ → Polynomial ℂ) (β : Fin (q + 1) → ℂ → ℂ)
    (U : Set ℂ) (t : ℂ) (n : ℕ) (w : ℂ → Fin n → ℂ)
    (G : Polynomial (Polynomial ℂ)) : Prop where
  domain : CoDiscrete U
  test_ne : ∀ z ∈ U, B β z t ≠ 0
  atlas : Atlas (commonGerms A (B β)) U n w
  degree_le : G.natDegree ≤ n
  coeff_bound : ∀ k, (G.coeff k).natDegree ≤ q * n
  specialize : ∀ z ∈ U, G.map (evalRingHom z) = branchProduct β t w z

/-- This step accepts any choice of labels for the selected roots. -/
theorem commonFactor_of_atlas (hu : CoDiscrete U)
    (hβ : ∀ h, Differentiable ℂ (β h)) (hw : Atlas (commonGerms A (B β)) U n w)
    (ht : ∀ z ∈ U, B β z t ≠ 0) :
    ∃ G : Polynomial (Polynomial ℂ), CommonFactor A β U t n w G := by
  have hu' : U ∈ codiscrete ℂ := mem_codiscrete_iff_forall_mem_nhdsNE.mpr hu
  obtain ⟨g, hg, hc, hs⟩ := exists_bivariate_branchProduct hu' hβ
    (analyticBranches_of_atlas hw) (fun _ hz i => (atlas_common_roots hw hz i).2)
    (atlas_avoids_test hw ht)
  rw [Fintype.card_fin] at hg hc
  exact ⟨g, hu, ht, hw, hg, hc, hs⟩

/-- The cardinal is selected by local constancy on the connected domain.
Only local holomorphic labels are used. -/
theorem commonFactor_of_simpleFamily (ha : SimpleFamily A P U d)
    (hβ : ∀ h, Differentiable ℂ (β h)) (ht : ∀ z ∈ U, B β z t ≠ 0) :
    ∃ n ≤ d, ∃ (w : ℂ → Fin n → ℂ) (G : Polynomial (Polynomial ℂ)),
      CommonFactor A β U t n w G := by
  obtain ⟨e, he, v, hv⟩ := ha.common_atlas (B := B β)
    (fun _ _ _ hf => analyticAt_B_branch hβ hf)
  exact ⟨e, he, v, commonFactor_of_atlas ha.domain hβ hv ht⟩

/-- Starting with an entire family of bounded degree, remove both the
exceptional parameters of the simple model and the zeros of the test value. -/
theorem exists_commonFactor {r : ℕ} (A : ℂ → Polynomial ℂ)
    (ha : ∀ k, Differentiable ℂ (fun z => (A z).coeff k))
    (hdeg : ∀ z, (A z).natDegree ≤ r) (hne : ∃ z, A z ≠ 0)
    (hβ : ∀ h, Differentiable ℂ (β h)) (ht : (fun z => B β z t) ≠ 0) :
    ∃ (U : Set ℂ) (n : ℕ), n ≤ r ∧
      ∃ (w : ℂ → Fin n → ℂ) (G : Polynomial (Polynomial ℂ)), CommonFactor A β U t n w G := by
  obtain ⟨d, V, P, hd, hs⟩ := exists_simple_family A ha hdeg hne
  have hb : Differentiable ℂ (fun z => B β z t) := by unfold B; fun_prop
  have hV := hs.restrict (coDiscrete_nonzero hb ht)
  obtain ⟨e, he, h⟩ := commonFactor_of_simpleFamily hV hβ (t := t) (fun _ hz => hz.2)
  exact ⟨_, e, he.trans hd, h⟩

namespace CommonFactor

variable (h : CommonFactor A β U t n w G)
include h

theorem dense : Dense U :=
  fun z => mem_closure_iff_frequently.mpr
    ((h.domain z).frequently.filter_mono nhdsWithin_le_nhds)

theorem card {z : ℂ} (hz : z ∈ U) : (commonGerms A (B β) z).ncard = n :=
  h.atlas.card hz

theorem fiber_ne_zero {z : ℂ} (hz : z ∈ U) : G.map (evalRingHom z) ≠ 0 := by
  rw [h.specialize z hz]
  exact branchProduct_ne_zero w (h.test_ne z hz)

theorem ne_zero : G ≠ 0 := by
  obtain ⟨z, hz⟩ := h.domain.isPathConnected.nonempty
  intro hzero
  exact h.fiber_ne_zero hz (by rw [hzero, Polynomial.map_zero])

/-- Each specialized polynomial is a nonzero scalar multiple of the
squarefree product of the selected linear factors. -/
theorem scalar_product {z : ℂ} (hz : z ∈ U) :
    ∃ c : ℂ, c ≠ 0 ∧ G.map (evalRingHom z) = C c * ∏ i, (X - C (w z i)) := by
  have ht := atlas_avoids_test h.atlas h.test_ne z hz
  refine ⟨∏ i, -(B β z t / (w z i - t)), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      neg_ne_zero.mpr (div_ne_zero (h.test_ne z hz) (sub_ne_zero.mpr (ht i)))
  rw [h.specialize z hz, branchProduct, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have he : C (B β z t) = C (B β z t / (w z i - t)) * (C (w z i) - C t) := by
    rw [← map_sub, ← map_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr (ht i))]
  rw [he, map_neg]
  ring

theorem fiber_degree {z : ℂ} (hz : z ∈ U) : (G.map (evalRingHom z)).natDegree = n := by
  obtain ⟨c, hc, he⟩ := h.scalar_product hz
  rw [he, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, Fintype.card_fin]

theorem degree : G.natDegree = n := by
  obtain ⟨z, hz⟩ := h.domain.isPathConnected.nonempty
  exact le_antisymm h.degree_le ((h.fiber_degree hz).symm.trans_le natDegree_map_le)

theorem leadingCoeff_ne {z : ℂ} (hz : z ∈ U) : G.leadingCoeff.eval z ≠ 0 := by
  intro he
  have hl := natDegree_map_lt (f := evalRingHom z) (p := G) he (h.fiber_ne_zero hz)
  exact (ne_of_lt hl) ((h.fiber_degree hz).trans h.degree.symm)

/-- Divisibility uses injectivity of the selected list, without any
multiplicity assumption on the original family. -/
theorem divides : ∀ z ∈ U, G.map (evalRingHom z) ∣ A z := by
  intro z hz
  obtain ⟨c, hc, he⟩ := h.scalar_product hz
  rw [he]
  refine (isUnit_C.mpr hc.isUnit).mul_left_dvd.mpr ?_
  refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (h.atlas.injective z hz)) ?_
  exact fun i => dvd_iff_isRoot.mpr (atlas_common_roots h.atlas hz i).1

theorem roots {z : ℂ} (hz : z ∈ U) (u : ℂ) :
    G.evalEval z u = 0 ↔ u ∈ commonGerms A (B β) z := by
  rw [← map_evalRingHom_eval, h.specialize z hz, eval_branchProduct_eq_zero_iff
    (h.test_ne z hz) (atlas_avoids_test h.atlas h.test_ne z hz), ← h.atlas.range_eq z hz]
  rfl

/-- The center itself may be excluded from the domain. Punctured
neighborhoods still retain the local family of witnesses. -/
theorem retained_hits {E : Set ℂ} {p : ℂ}
    (hh : ∃ᶠ z in 𝓝[≠] p, z ∈ E ∧ conj z ∈ commonGerms A (B β) z) :
    0 < n ∧ AccPt p (𝓟 {z : ℂ | z ∈ E ∧ G.evalEval z (conj z) = 0}) := by
  have hu := hh.and_eventually (h.domain p)
  constructor
  · obtain ⟨z, ⟨_, hm⟩, hz⟩ := hu.exists
    rw [← h.atlas.range_eq z hz] at hm
    obtain ⟨i, _⟩ := hm
    exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  · exact accPt_iff_frequently_nhdsNE.mpr (hu.mono fun z hz =>
      ⟨hz.1.1, (h.roots hz.2 (conj z)).mpr hz.1.2⟩)

end CommonFactor

/-- An ordinary bivariate factor with a dense specialization locus and
infinitely many prescribed diagonal zeros accumulating at the original p. -/
theorem exists_dense_factor {r : ℕ} {H : ℂ → ℂ → ℂ} {E : Set ℂ} {p : ℂ}
    (A : ℂ → Polynomial ℂ) (ha : ∀ k, Differentiable ℂ (fun z => (A z).coeff k))
    (hdeg : ∀ z, (A z).natDegree ≤ r) (hne : ∃ z, A z ≠ 0)
    (hβ : ∀ h, Differentiable ℂ (β h))
    (hH : ∀ z u, H z u = ∑ h : Fin (q + 1), β h u * z ^ h.val)
    (ht : ∃ t, (fun z => H z t) ≠ 0)
    (hh : ∃ᶠ z in 𝓝[≠] p, z ∈ E ∧ conj z ∈ commonGerms A H z) :
    ∃ G : Polynomial (Polynomial ℂ), G ≠ 0 ∧ 0 < G.natDegree ∧ G.natDegree ≤ r ∧
      (∀ k, (G.coeff k).natDegree ≤ q * G.natDegree) ∧
      AccPt p (𝓟 {z : ℂ | z ∈ E ∧ G.evalEval z (conj z) = 0}) ∧
      {z : ℂ | z ∈ E ∧ G.evalEval z (conj z) = 0}.Infinite ∧
      ∃ U : Set ℂ, Dense U ∧ ∀ z ∈ U, G.map (evalRingHom z) ∣ A z := by
  have he : H = B β := funext fun z => funext (hH z)
  subst H
  obtain ⟨t, ht⟩ := ht
  obtain ⟨V, e, hd, v, g, hg⟩ := exists_commonFactor A ha hdeg hne hβ ht
  obtain ⟨hpos, hacc⟩ := hg.retained_hits hh
  refine ⟨g, hg.ne_zero, ?_, ?_, ?_, hacc, Set.Infinite.of_accPt hacc, V, hg.dense, hg.divides⟩
  · rw [hg.degree]; exact hpos
  · rw [hg.degree]; exact hd
  · rw [hg.degree]; exact hg.coeff_bound

end LDGrowth
