import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1Frobenius
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1bCauchy
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1cEigen
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1dEq65
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1fLimsup
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P2Simplex
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P3aCoupling
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P3bKernelLimit
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P3cMeasure
noncomputable section

open MeasureTheory Filter Topology Equiv TothP1 TothP1B TothP1C TothP1D TothP2 RefreshPath
open scoped Classical BigOperators RealInnerProductSpace

namespace TothP3

/-! ### Section E: Power-sum Stone–Weierstrass density, spectral density on `D`, and extension to `H₀` -/

/-! #### Part 1: Continuity, bounds, and point-separation of `powSumY b` (`b ≥ 2`) on `simplex` -/

lemma simplex_summable {x : Y} (hx : x ∈ simplex) : Summable x :=
  summable_of_sum_le hx.2.1 hx.2.2

lemma simplex_tsum_le_one {x : Y} (hx : x ∈ simplex) : ∑' i : ℕ, x i ≤ 1 := by
  have hs := simplex_summable hx
  exact le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => hx.2.2 (Finset.range N))

lemma simplex_coord_le_inv {x : Y} (hx : x ∈ simplex) (M i : ℕ) (hi : M ≤ i) :
    x i ≤ 1 / ((M : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  have hle : ∑ j ∈ Finset.range (M + 1), x i ≤ ∑ j ∈ Finset.range (M + 1), x j :=
    Finset.sum_le_sum fun j hj => hx.1 (by have := Finset.mem_range.mp hj; omega)
  have hconst : ∑ _j ∈ Finset.range (M + 1), x i = x i * ((M : ℝ) + 1) := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith [hx.2.2 (Finset.range (M + 1))]

lemma powSumY_summable {b : ℕ} (hb : 2 ≤ b) {x : Y} (hx : x ∈ simplex) :
    Summable (fun i : ℕ => (x i) ^ b) :=
  Summable.of_nonneg_of_le (fun i => pow_nonneg (hx.2.1 i) b)
    (fun i => pow_le_of_le_one (hx.2.1 i) (unit hx i) (by omega))
    (simplex_summable hx)

lemma powSumY_nonneg_le_one {b : ℕ} (hb : 2 ≤ b) {x : Y} (hx : x ∈ simplex) :
    0 ≤ powSumY b x ∧ powSumY b x ≤ 1 := by
  unfold powSumY
  refine ⟨tsum_nonneg fun i => pow_nonneg (hx.2.1 i) b, ?_⟩
  calc ∑' i : ℕ, (x i) ^ b
      ≤ ∑' i : ℕ, x i := (powSumY_summable hb hx).tsum_le_tsum
          (fun i => pow_le_of_le_one (hx.2.1 i) (unit hx i) (by omega)) (simplex_summable hx)
    _ ≤ 1 := simplex_tsum_le_one hx

lemma powSumMonY_nonneg_le_one {m : ℕ} {b : Fin m → ℕ} (hb : ∀ j, 2 ≤ b j)
    {x : Y} (hx : x ∈ simplex) :
    0 ≤ powSumMonY b x ∧ powSumMonY b x ≤ 1 := by
  unfold powSumMonY
  exact ⟨Finset.prod_nonneg fun j _ => (powSumY_nonneg_le_one (hb j) hx).1,
    Finset.prod_le_one₀ (fun j _ => (powSumY_nonneg_le_one (hb j) hx).1)
      (fun j _ => (powSumY_nonneg_le_one (hb j) hx).2)⟩

lemma powSumY_continuous_simplex {b : ℕ} (hb : 2 ≤ b) :
    Continuous (fun x : simplex => powSumY b x.1) := by
  have hunif : TendstoUniformly (fun N (x : simplex) => ∑ i ∈ Finset.range N, (x.1 i) ^ b)
      (fun x : simplex => powSumY b x.1) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hε zero_lt_one)
    filter_upwards [eventually_ge_atTop N] with M hM x
    have hs : Summable (fun i : ℕ => (x.1 i) ^ b) := powSumY_summable hb x.2
    have hxs : Summable x.1 := simplex_summable x.2
    have htail : powSumY b x.1 - ∑ i ∈ Finset.range M, (x.1 i) ^ b =
        ∑' k : ℕ, (x.1 (k + M)) ^ b := by
      unfold powSumY
      linarith [hs.sum_add_tsum_nat_add M]
    have htail_nn : 0 ≤ ∑' k : ℕ, (x.1 (k + M)) ^ b :=
      tsum_nonneg fun k => pow_nonneg (x.2.2.1 _) b
    have hinv_le : 1 / ((M : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    have hinv_lt1 : 1 / ((N : ℝ) + 1) < 1 := lt_of_lt_of_le hN (min_le_right _ _)
    have hinv_ltε : 1 / ((N : ℝ) + 1) < ε := lt_of_lt_of_le hN (min_le_left _ _)
    have hterm_le : ∀ k : ℕ, (x.1 (k + M)) ^ b ≤ (1 / ((N : ℝ) + 1)) * x.1 (k + M) := fun k => by
      have hcoord : x.1 (k + M) ≤ 1 / ((N : ℝ) + 1) :=
        (simplex_coord_le_inv x.2 M (k + M) (Nat.le_add_left M k)).trans hinv_le
      have hpow : (x.1 (k + M)) ^ b = (x.1 (k + M)) ^ (b - 1) * x.1 (k + M) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [hpow]
      have hbm1 : (x.1 (k + M)) ^ (b - 1) ≤ 1 / ((N : ℝ) + 1) :=
        (pow_le_of_le_one (x.2.2.1 _) (unit x.2 _) (by omega)).trans hcoord
      exact mul_le_mul_of_nonneg_right hbm1 (x.2.2.1 _)
    have hshift_s : Summable (fun k : ℕ => x.1 (k + M)) :=
      (summable_nat_add_iff M).mpr hxs
    have hshift_le1 : ∑' k : ℕ, x.1 (k + M) ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range M, x.1 i :=
        Finset.sum_nonneg fun i _ => x.2.2.1 i
      linarith [hxs.sum_add_tsum_nat_add M, simplex_tsum_le_one x.2]
    have hbound : ∑' k : ℕ, (x.1 (k + M)) ^ b ≤ 1 / ((N : ℝ) + 1) := by
      calc ∑' k : ℕ, (x.1 (k + M)) ^ b
          ≤ ∑' k : ℕ, (1 / ((N : ℝ) + 1)) * x.1 (k + M) :=
            ((summable_nat_add_iff M).mpr hs).tsum_le_tsum hterm_le (hshift_s.mul_left _)
        _ = (1 / ((N : ℝ) + 1)) * ∑' k : ℕ, x.1 (k + M) := tsum_mul_left
        _ ≤ (1 / ((N : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hshift_le1 (by positivity)
        _ = 1 / ((N : ℝ) + 1) := mul_one _
    rw [Real.dist_eq, htail, abs_of_nonneg htail_nn]
    exact lt_of_le_of_lt hbound hinv_ltε
  refine hunif.continuous (Eventually.frequently (Eventually.of_forall fun N => ?_))
  exact continuous_finsetSum _ fun i _ => (coord_cont i).pow b

lemma powSumMonY_continuous_simplex {m : ℕ} {b : Fin m → ℕ} (hb : ∀ j, 2 ≤ b j) :
    Continuous (fun x : simplex => powSumMonY b x.1) :=
  continuous_finsetProd _ fun j _ => powSumY_continuous_simplex (hb j)

lemma powSumY_separatesPoints (x y : simplex)
    (h : ∀ b : ℕ, 2 ≤ b → powSumY b x.1 = powSumY b y.1) : x = y := by
  apply Subtype.ext
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have htail : ∀ b : ℕ, 2 ≤ b →
        ∑' i : ℕ, (x.1 (i + k)) ^ b = ∑' i : ℕ, (y.1 (i + k)) ^ b := by
      intro b hb
      have hx_eq := (powSumY_summable hb x.2).sum_add_tsum_nat_add k
      have hy_eq := (powSumY_summable hb y.2).sum_add_tsum_nat_add k
      have hpre : ∑ i ∈ Finset.range k, (x.1 i) ^ b = ∑ i ∈ Finset.range k, (y.1 i) ^ b :=
        Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
      have htot := h b hb
      unfold powSumY at htot
      linarith
    have hle : ∀ (u v : simplex),
        (∀ b : ℕ, 2 ≤ b → ∑' i : ℕ, (u.1 (i + k)) ^ b = ∑' i : ℕ, (v.1 (i + k)) ^ b) →
        u.1 k ≤ v.1 k := by
      intro u v huv
      by_contra hlt
      push Not at hlt
      set a : ℝ := u.1 k
      have ha_pos : 0 < a := lt_of_le_of_lt (v.2.2.1 k) hlt
      have hr_nn : 0 ≤ v.1 k / a := div_nonneg (v.2.2.1 k) ha_pos.le
      have hr_lt : v.1 k / a < 1 := (div_lt_one ha_pos).mpr hlt
      have hbound : ∀ n : ℕ, 1 ≤ n → a ≤ (v.1 k / a) ^ n := by
        intro n hn
        set b : ℕ := n + 1
        have hb : 2 ≤ b := by omega
        have hu_s : Summable (fun i : ℕ => (u.1 (i + k)) ^ b) :=
          (summable_nat_add_iff k).mpr (powSumY_summable hb u.2)
        have hv_s : Summable (fun i : ℕ => (v.1 (i + k)) ^ b) :=
          (summable_nat_add_iff k).mpr (powSumY_summable hb v.2)
        have hv1_s : Summable (fun i : ℕ => v.1 (i + k)) :=
          (summable_nat_add_iff k).mpr (simplex_summable v.2)
        have hv1_le1 : ∑' i : ℕ, v.1 (i + k) ≤ 1 := by
          have hpre_nn : 0 ≤ ∑ i ∈ Finset.range k, v.1 i :=
            Finset.sum_nonneg fun i _ => v.2.2.1 i
          linarith [(simplex_summable v.2).sum_add_tsum_nat_add k, simplex_tsum_le_one v.2]
        have hlo : a ^ b ≤ ∑' i : ℕ, (u.1 (i + k)) ^ b := by
          have := hu_s.le_tsum 0 (fun i _ => pow_nonneg (u.2.2.1 _) b)
          simpa [a] using this
        have hhi : ∑' i : ℕ, (v.1 (i + k)) ^ b ≤ (v.1 k) ^ n := by
          calc ∑' i : ℕ, (v.1 (i + k)) ^ b
              ≤ ∑' i : ℕ, (v.1 k) ^ n * v.1 (i + k) := by
                refine hv_s.tsum_le_tsum (fun i => ?_) (hv1_s.mul_left _)
                rw [show b = n + 1 from rfl, pow_succ]
                have hvi : v.1 (i + k) ≤ v.1 k := v.2.1 (Nat.le_add_left k i)
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (v.2.2.1 _) hvi n) (v.2.2.1 _)
            _ = (v.1 k) ^ n * ∑' i : ℕ, v.1 (i + k) := tsum_mul_left
            _ ≤ (v.1 k) ^ n * 1 := mul_le_mul_of_nonneg_left hv1_le1 (pow_nonneg (v.2.2.1 k) n)
            _ = (v.1 k) ^ n := mul_one _
        have hpow_le : a ^ (n + 1) ≤ (v.1 k) ^ n := hlo.trans ((huv b hb).trans_le hhi)
        rw [div_pow, le_div_iff₀ (pow_pos ha_pos n)]
        simpa [pow_succ, mul_comm] using hpow_le
      have htend : Tendsto (fun n : ℕ => (v.1 k / a) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
      have ha_le0 : a ≤ 0 :=
        ge_of_tendsto htend (eventually_ge_atTop 1 |>.mono fun n hn => hbound n hn)
      linarith
    exact le_antisymm (hle x y htail) (hle y x fun b hb => (htail b hb).symm)

/-- Generator set of monomials in power sums `powSumY b` (`b ≥ 2`) inside `C(simplex, ℝ)`. -/
def powSumGenSet : Set C(simplex, ℝ) :=
  { h | ∃ (m : ℕ) (b : Fin m → ℕ), (∀ j, 2 ≤ b j) ∧ ∀ x : simplex, h x = powSumMonY b x.1 }

lemma one_mem_powSumGenSet : (1 : C(simplex, ℝ)) ∈ powSumGenSet :=
  ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun x => by simp [powSumMonY]⟩

lemma mul_mem_powSumGenSet {h₁ h₂ : C(simplex, ℝ)}
    (h1 : h₁ ∈ powSumGenSet) (h2 : h₂ ∈ powSumGenSet) : h₁ * h₂ ∈ powSumGenSet := by
  obtain ⟨m₁, b₁, hb₁, eq₁⟩ := h1
  obtain ⟨m₂, b₂, hb₂, eq₂⟩ := h2
  refine ⟨m₁ + m₂, Fin.append b₁ b₂, ?_, fun x => ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hb₁ i
    · simpa [Fin.append_right] using hb₂ i
  · simp only [ContinuousMap.mul_apply, eq₁ x, eq₂ x, powSumMonY, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by simp [Fin.append_left]
    · refine Finset.prod_congr rfl fun i _ => by simp [Fin.append_right]

/-- Subalgebra of `C(simplex, ℝ)` spanned by power-sum monomials with exponents `≥ 2`. -/
def powSumSubalg : Subalgebra ℝ C(simplex, ℝ) :=
  { carrier := (Submodule.span ℝ powSumGenSet : Set C(simplex, ℝ)), add_mem' := Submodule.add_mem _
    zero_mem' := Submodule.zero_mem _
    one_mem' := Submodule.subset_span one_mem_powSumGenSet
    mul_mem' := fun {a b} ha hb => by
      refine Submodule.span_induction (p := fun x _ => x * b ∈ Submodule.span ℝ powSumGenSet) ?_ ?_ ?_ ?_ ha
      · intro x hx
        refine Submodule.span_induction (p := fun y _ => x * y ∈ Submodule.span ℝ powSumGenSet) ?_ ?_ ?_ ?_ hb
        · intro y hy; exact Submodule.subset_span (mul_mem_powSumGenSet hx hy)
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro y₁ y₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
        · intro c y _ hy; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro x₁ x₂ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
      · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    algebraMap_mem' := fun r => by
      have : algebraMap ℝ C(simplex, ℝ) r = r • (1 : C(simplex, ℝ)) := by ext x; simp
      rw [this]; exact Submodule.smul_mem _ r (Submodule.subset_span one_mem_powSumGenSet) }

lemma powSumSubalg_separatesPoints : powSumSubalg.SeparatesPoints := by
  intro x y hne
  have hex : ∃ b : ℕ, 2 ≤ b ∧ powSumY b x.1 ≠ powSumY b y.1 := by
    by_contra hall
    push Not at hall
    exact hne (powSumY_separatesPoints x y hall)
  obtain ⟨b, hb, hneq⟩ := hex
  let f : C(simplex, ℝ) := ⟨fun z => powSumY b z.1, powSumY_continuous_simplex hb⟩
  have hf_mem : f ∈ powSumSubalg := Submodule.subset_span ⟨1, fun _ => b, fun _ => hb, fun z => by
    simp [f, powSumMonY]⟩
  exact ⟨f, ⟨f, hf_mem, rfl⟩, hneq⟩

lemma powSumSubalg_repr {h : C(simplex, ℝ)} (hh : h ∈ powSumSubalg) :
    ∃ (M : ℕ) (c : Fin M → ℝ) (m : Fin M → ℕ) (b : (t : Fin M) → Fin (m t) → ℕ),
      (∀ t j, 2 ≤ b t j) ∧ ∀ x : simplex, h x = ∑ t : Fin M, c t * powSumMonY (b t) x.1 := by
  obtain ⟨w, hsupp, hw_eq⟩ := Submodule.mem_span_set.mp hh
  let e : Fin w.support.card ≃ w.support := (Fintype.equivFinOfCardEq (Fintype.card_coe w.support)).symm
  have hgen : ∀ t : Fin w.support.card, (e t).1 ∈ powSumGenSet := fun t => hsupp (e t).2
  let m : Fin w.support.card → ℕ := fun t => (hgen t).choose
  let b : (t : Fin w.support.card) → Fin (m t) → ℕ := fun t => (hgen t).choose_spec.choose
  have hb : ∀ t j, 2 ≤ b t j := fun t => (hgen t).choose_spec.choose_spec.1
  have heq : ∀ t (x : simplex), (e t).1 x = powSumMonY (b t) x.1 :=
    fun t => (hgen t).choose_spec.choose_spec.2
  refine ⟨w.support.card, fun t => w (e t).1, m, b, hb, fun x => ?_⟩
  rw [← hw_eq, Finsupp.sum]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_coe_sort w.support]
  refine (Equiv.sum_comp e (fun u : w.support => w u.1 * u.1 x)).symm.trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [heq t x]

/-! #### Part 2: Embedding `C(simplex, ℝ)` into `centeredSubspace μ_P` and density of `D` -/

section DenseSubmodule

variable {μ_P : Measure Y} [IsProbabilityMeasure μ_P]

def liftSimplex (f : C(simplex, ℝ)) : Y → ℝ := fun x => f (toSimplex x)

lemma measurable_liftSimplex (f : C(simplex, ℝ)) : Measurable (liftSimplex f) :=
  f.continuous.measurable.comp measurable_toSimplex

lemma liftSimplex_bounded (f : C(simplex, ℝ)) : ∃ C : ℝ, ∀ x : Y, |liftSimplex f x| ≤ C := by
  have : CompactSpace simplex := compactSpace_simplex
  obtain ⟨x₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (⟨⟨0, zero_mem_simplex⟩, Set.mem_univ _⟩) f.continuous.norm.continuousOn
  refine ⟨‖f x₀‖, fun x => ?_⟩
  have h := hmax (Set.mem_univ (toSimplex x))
  change ‖f (toSimplex x)‖ ≤ ‖f x₀‖ at h
  rwa [Real.norm_eq_abs] at h

lemma liftSimplex_memLp (f : C(simplex, ℝ)) : MemLp (liftSimplex f) 2 μ_P := by
  obtain ⟨C, hC⟩ := liftSimplex_bounded f
  exact MemLp.of_bound (measurable_liftSimplex f).aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

def toLpSimplex (μ_P : Measure Y) [IsProbabilityMeasure μ_P] (f : C(simplex, ℝ)) : Lp ℝ 2 μ_P :=
  (liftSimplex_memLp (μ_P := μ_P) f).toLp (liftSimplex f)

lemma toLpSimplex_coeFn (f : C(simplex, ℝ)) :
    (toLpSimplex μ_P f : Y → ℝ) =ᵐ[μ_P] liftSimplex f :=
  (liftSimplex_memLp (μ_P := μ_P) f).coeFn_toLp

def centerLp (μ_P : Measure Y) [IsProbabilityMeasure μ_P] (u : Lp ℝ 2 μ_P) : centeredSubspace μ_P :=
  let c : ℝ := ∫ x, (u : Y → ℝ) x ∂μ_P
  ⟨u - (memLp_const c).toLp (fun _ : Y => c), by
    change ∫ x, ((u - (memLp_const c).toLp (fun _ : Y => c) : Lp ℝ 2 μ_P) : Y → ℝ) x ∂μ_P = 0
    have hu_int : Integrable (u : Y → ℝ) μ_P := (Lp.memLp u).integrable one_le_two
    have hc_ae : (((memLp_const c).toLp (fun _ : Y => c) : Lp ℝ 2 μ_P) : Y → ℝ) =ᵐ[μ_P] fun _ => c :=
      (memLp_const (p := 2) c).coeFn_toLp
    have hsub_ae : ((u - (memLp_const c).toLp (fun _ : Y => c) : Lp ℝ 2 μ_P) : Y → ℝ) =ᵐ[μ_P]
        fun x => (u : Y → ℝ) x - c :=
      (Lp.coeFn_sub u _).trans (hc_ae.mono fun x _ => by simp [Pi.sub_apply])
    rw [integral_congr_ae hsub_ae, integral_sub hu_int (integrable_const c), integral_const]
    simp [c, Measure.real, measure_univ]⟩

lemma centerLp_dist_le (u : Lp ℝ 2 μ_P) (w : centeredSubspace μ_P) :
    ‖centerLp μ_P u - w‖ ≤ ‖u - w.1‖ := by
  have hnorm_sq : ∀ z : Lp ℝ 2 μ_P, ‖z‖ ^ 2 = ∫ x, ((z : Y → ℝ) x) ^ 2 ∂μ_P := fun z => by
    have h1 := real_inner_self_eq_norm_sq z
    rw [L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [sq]
  set c : ℝ := ∫ x, (u : Y → ℝ) x ∂μ_P
  set v : Lp ℝ 2 μ_P := u - w.1
  have hv_int : Integrable (v : Y → ℝ) μ_P := (Lp.memLp v).integrable one_le_two
  have hv_sq : Integrable (fun x => ((v : Y → ℝ) x) ^ 2) μ_P := (Lp.memLp v).integrable_sq
  have hv_mean : ∫ x, (v : Y → ℝ) x ∂μ_P = c := by
    have h1 : Integrable (u : Y → ℝ) μ_P := (Lp.memLp u).integrable one_le_two
    have h2 : Integrable (w.1 : Y → ℝ) μ_P := (Lp.memLp w.1).integrable one_le_two
    rw [integral_congr_ae (Lp.coeFn_sub u w.1)]
    simp only [Pi.sub_apply]
    rw [integral_sub h1 h2, w.2, sub_zero]
  have hval : (centerLp μ_P u - w).1 = v - (memLp_const c).toLp (fun _ : Y => c) := by
    change (u - (memLp_const c).toLp (fun _ : Y => c)) - w.1 = (u - w.1) - (memLp_const c).toLp (fun _ : Y => c)
    abel
  have hdiff_ae : (((centerLp μ_P u - w).1 : Lp ℝ 2 μ_P) : Y → ℝ) =ᵐ[μ_P]
      fun x => (v : Y → ℝ) x - c := by
    rw [hval]
    have hc_ae : (((memLp_const c).toLp (fun _ : Y => c) : Lp ℝ 2 μ_P) : Y → ℝ) =ᵐ[μ_P] fun _ => c :=
      (memLp_const (p := 2) c).coeFn_toLp
    exact (Lp.coeFn_sub v _).trans (hc_ae.mono fun x _ => by simp [Pi.sub_apply])
  have hsq_le : ‖centerLp μ_P u - w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    change ‖(centerLp μ_P u - w).1‖ ^ 2 ≤ ‖v‖ ^ 2
    rw [hnorm_sq, hnorm_sq]
    have heq : ∫ x, (((centerLp μ_P u - w).1 : Lp ℝ 2 μ_P) : Y → ℝ) x ^ 2 ∂μ_P =
        ∫ x, ((v : Y → ℝ) x - c) ^ 2 ∂μ_P :=
      integral_congr_ae (hdiff_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [heq]
    have hexp : (fun x => ((v : Y → ℝ) x - c) ^ 2) =
        fun x => (((v : Y → ℝ) x) ^ 2 - (2 * c) * (v : Y → ℝ) x) + c ^ 2 := by
      funext x; ring
    have hlin : Integrable (fun x => (2 * c) * (v : Y → ℝ) x) μ_P := hv_int.const_mul (2 * c)
    have hsub : Integrable (fun x => ((v : Y → ℝ) x) ^ 2 - (2 * c) * (v : Y → ℝ) x) μ_P := hv_sq.sub hlin
    rw [hexp, integral_add hsub (integrable_const (c ^ 2)),
      integral_sub hv_sq hlin, integral_const_mul, hv_mean, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    nlinarith [sq_nonneg c]
  have hle_abs : |‖centerLp μ_P u - w‖| ≤ |‖v‖| := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hle_abs

def centerSimplexLin (μ_P : Measure Y) [IsProbabilityMeasure μ_P] :
    C(simplex, ℝ) →ₗ[ℝ] centeredSubspace μ_P where
  toFun := fun f => centerLp μ_P (toLpSimplex μ_P f)
  map_add' := fun f g => by
    apply Subtype.ext
    apply Lp.ext
    have hf := toLpSimplex_coeFn (μ_P := μ_P) f
    have hg := toLpSimplex_coeFn (μ_P := μ_P) g
    have hfg := toLpSimplex_coeFn (μ_P := μ_P) (f + g)
    have hfi : Integrable (liftSimplex f) μ_P := (liftSimplex_memLp f).integrable one_le_two
    have hgi : Integrable (liftSimplex g) μ_P := (liftSimplex_memLp g).integrable one_le_two
    have hcf : ∫ x, (toLpSimplex μ_P f : Y → ℝ) x ∂μ_P = ∫ x, liftSimplex f x ∂μ_P :=
      integral_congr_ae hf
    have hcg : ∫ x, (toLpSimplex μ_P g : Y → ℝ) x ∂μ_P = ∫ x, liftSimplex g x ∂μ_P :=
      integral_congr_ae hg
    have hcfg : ∫ x, (toLpSimplex μ_P (f + g) : Y → ℝ) x ∂μ_P =
        (∫ x, liftSimplex f x ∂μ_P) + ∫ x, liftSimplex g x ∂μ_P := by
      rw [integral_congr_ae hfg]
      exact integral_add hfi hgi
    have hL := (Lp.coeFn_sub (toLpSimplex μ_P (f + g))
        ((memLp_const (p := 2) (∫ x, (toLpSimplex μ_P (f + g) : Y → ℝ) x ∂μ_P)).toLp _)).trans
      (Filter.EventuallyEq.sub hfg
        (memLp_const (p := 2) (∫ x, (toLpSimplex μ_P (f + g) : Y → ℝ) x ∂μ_P)).coeFn_toLp)
    have hRf := (Lp.coeFn_sub (toLpSimplex μ_P f)
        ((memLp_const (p := 2) (∫ x, (toLpSimplex μ_P f : Y → ℝ) x ∂μ_P)).toLp _)).trans
      (Filter.EventuallyEq.sub hf
        (memLp_const (p := 2) (∫ x, (toLpSimplex μ_P f : Y → ℝ) x ∂μ_P)).coeFn_toLp)
    have hRg := (Lp.coeFn_sub (toLpSimplex μ_P g)
        ((memLp_const (p := 2) (∫ x, (toLpSimplex μ_P g : Y → ℝ) x ∂μ_P)).toLp _)).trans
      (Filter.EventuallyEq.sub hg
        (memLp_const (p := 2) (∫ x, (toLpSimplex μ_P g : Y → ℝ) x ∂μ_P)).coeFn_toLp)
    have hR := (Lp.coeFn_add (centerLp μ_P (toLpSimplex μ_P f)).1 (centerLp μ_P (toLpSimplex μ_P g)).1).trans
      (Filter.EventuallyEq.add hRf hRg)
    filter_upwards [hL, hR] with x hxL hxR
    change ((toLpSimplex μ_P (f + g) -
      (memLp_const (p := 2) (∫ x, (toLpSimplex μ_P (f + g) : Y → ℝ) x ∂μ_P)).toLp _ : Lp ℝ 2 μ_P) : Y → ℝ) x =
      (((centerLp μ_P (toLpSimplex μ_P f)).1 + (centerLp μ_P (toLpSimplex μ_P g)).1 : Lp ℝ 2 μ_P) : Y → ℝ) x
    rw [hxL, hxR]
    simp only [Pi.sub_apply, Pi.add_apply, liftSimplex, ContinuousMap.add_apply, hcf, hcg, hcfg]
    ring
  map_smul' := fun r f => by
    apply Subtype.ext
    apply Lp.ext
    have hf := toLpSimplex_coeFn (μ_P := μ_P) f
    have hrf := toLpSimplex_coeFn (μ_P := μ_P) (r • f)
    have hcf : ∫ x, (toLpSimplex μ_P f : Y → ℝ) x ∂μ_P = ∫ x, liftSimplex f x ∂μ_P :=
      integral_congr_ae hf
    have hcrf : ∫ x, (toLpSimplex μ_P (r • f) : Y → ℝ) x ∂μ_P = r * ∫ x, liftSimplex f x ∂μ_P := by
      rw [integral_congr_ae hrf]
      exact integral_const_mul r (liftSimplex f)
    have hL := (Lp.coeFn_sub (toLpSimplex μ_P (r • f))
        ((memLp_const (p := 2) (∫ x, (toLpSimplex μ_P (r • f) : Y → ℝ) x ∂μ_P)).toLp _)).trans
      (Filter.EventuallyEq.sub hrf
        (memLp_const (p := 2) (∫ x, (toLpSimplex μ_P (r • f) : Y → ℝ) x ∂μ_P)).coeFn_toLp)
    have hRf := (Lp.coeFn_sub (toLpSimplex μ_P f)
        ((memLp_const (p := 2) (∫ x, (toLpSimplex μ_P f : Y → ℝ) x ∂μ_P)).toLp _)).trans
      (Filter.EventuallyEq.sub hf
        (memLp_const (p := 2) (∫ x, (toLpSimplex μ_P f : Y → ℝ) x ∂μ_P)).coeFn_toLp)
    have hR : ((r • (centerLp μ_P (toLpSimplex μ_P f)).1 : Lp ℝ 2 μ_P) : Y → ℝ) =ᵐ[μ_P]
        fun x => r * (liftSimplex f x - ∫ y, (toLpSimplex μ_P f : Y → ℝ) y ∂μ_P) := by
      filter_upwards [Lp.coeFn_smul r (centerLp μ_P (toLpSimplex μ_P f)).1, hRf] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul]
      change r * ((toLpSimplex μ_P f -
        (memLp_const (p := 2) (∫ y, (toLpSimplex μ_P f : Y → ℝ) y ∂μ_P)).toLp _ : Lp ℝ 2 μ_P) : Y → ℝ) x = _
      rw [hx2]; rfl
    filter_upwards [hL, hR] with x hxL hxR
    change ((toLpSimplex μ_P (r • f) -
      (memLp_const (p := 2) (∫ x, (toLpSimplex μ_P (r • f) : Y → ℝ) x ∂μ_P)).toLp _ : Lp ℝ 2 μ_P) : Y → ℝ) x =
      ((r • (centerLp μ_P (toLpSimplex μ_P f)).1 : Lp ℝ 2 μ_P) : Y → ℝ) x
    rw [hxL, hxR]
    simp only [Pi.sub_apply, liftSimplex, ContinuousMap.smul_apply, smul_eq_mul, hcf, hcrf]
    ring

def densePolySubmodule (μ_P : Measure Y) [IsProbabilityMeasure μ_P] :
    Submodule ℝ (centeredSubspace μ_P) :=
  powSumSubalg.toSubmodule.map (centerSimplexLin μ_P)

lemma densePolySubmodule_dense (hP_state : ∀ᵐ x ∂μ_P, State x) :
    Dense (densePolySubmodule μ_P : Set (centeredSubspace μ_P)) := by
  have : CompactSpace simplex := compactSpace_simplex
  have : PolishSpace simplex := polishSpace_simplex
  let μS : Measure simplex := μ_P.map toSimplex
  have : IsProbabilityMeasure μS :=
    ⟨by rw [Measure.map_apply measurable_toSimplex MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [Metric.dense_iff]
  intro w ε hε
  -- Step 1: Approximate w.1 by a continuous function g₀ on simplex using μS.Regular!
  let f₀ : Y → ℝ := (Lp.aestronglyMeasurable w.1).mk (w.1 : Y → ℝ)
  have hf₀_m : Measurable f₀ := (Lp.aestronglyMeasurable w.1).stronglyMeasurable_mk.measurable
  have hf₀_ae : (w.1 : Y → ℝ) =ᵐ[μ_P] f₀ := (Lp.aestronglyMeasurable w.1).ae_eq_mk
  let fS : simplex → ℝ := fun x => f₀ x.1
  have hfS_m : Measurable fS := hf₀_m.comp continuous_subtype_val.measurable
  have hfS_comp_ae : (fS ∘ toSimplex) =ᵐ[μ_P] f₀ := by
    filter_upwards [hP_state] with x hx
    simp only [Function.comp_apply, fS, toSimplex_val_of_mem (state_mem hx)]
  have hfS_memLp : MemLp fS 2 μS := by
    show eLpNorm fS 2 μS < ⊤
    rw [eLpNorm_map_measure hfS_m.aestronglyMeasurable measurable_toSimplex.aemeasurable,
      eLpNorm_congr_ae hfS_comp_ae, eLpNorm_congr_ae hf₀_ae.symm]
    exact (Lp.memLp w.1).eLpNorm_lt_top
  have hε4_ne : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨g₀, _, hg₀_dist, hg₀_cont, _⟩ :=
    hfS_memLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε4_ne
  let g₀C : C(simplex, ℝ) := ⟨g₀, hg₀_cont⟩
  have hdist1 : ‖toLpSimplex μ_P g₀C - w.1‖ ≤ ε / 4 := by
    rw [Lp.norm_def]
    have hsub_ae : ((toLpSimplex μ_P g₀C - w.1 : Lp ℝ 2 μ_P) : Y → ℝ) =ᵐ[μ_P]
        fun x => -(fS (toSimplex x) - g₀ (toSimplex x)) := by
      filter_upwards [Lp.coeFn_sub (toLpSimplex μ_P g₀C) w.1,
        toLpSimplex_coeFn (μ_P := μ_P) g₀C, hf₀_ae, hfS_comp_ae] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3]
      simp only [Function.comp_apply] at h4
      simp only [liftSimplex, g₀C, ContinuousMap.coe_mk, h4]; ring
    have heLp : eLpNorm ((toLpSimplex μ_P g₀C - w.1 : Lp ℝ 2 μ_P) : Y → ℝ) 2 μ_P ≤
        ENNReal.ofReal (ε / 4) := by
      calc eLpNorm ((toLpSimplex μ_P g₀C - w.1 : Lp ℝ 2 μ_P) : Y → ℝ) 2 μ_P
          = eLpNorm (fun x => -(fS (toSimplex x) - g₀ (toSimplex x))) 2 μ_P :=
              eLpNorm_congr_ae hsub_ae
        _ = eLpNorm (fun x => (fS - g₀) (toSimplex x)) 2 μ_P := eLpNorm_neg _ _ _
        _ = eLpNorm (fS - g₀) 2 μS :=
              (eLpNorm_map_measure (hfS_m.sub hg₀_cont.measurable).aestronglyMeasurable
                measurable_toSimplex.aemeasurable).symm
        _ ≤ ENNReal.ofReal (ε / 4) := hg₀_dist
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans
      (by rw [ENNReal.toReal_ofReal (by linarith)])
  -- Step 2: Approximate g₀C uniformly by g₁ ∈ powSumSubalg!
  have htop : powSumSubalg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints powSumSubalg
      powSumSubalg_separatesPoints
  have hmem : g₀C ∈ powSumSubalg.topologicalClosure := by
    rw [htop]; trivial
  change g₀C ∈ closure (powSumSubalg : Set C(simplex, ℝ)) at hmem
  obtain ⟨g₁, hg₁_mem, hg₁_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / 4) (by linarith)
  have hdist2 : ‖toLpSimplex μ_P g₁ - toLpSimplex μ_P g₀C‖ ≤ ε / 4 := by
    rw [Lp.norm_def]
    have hsub_ae : ((toLpSimplex μ_P g₁ - toLpSimplex μ_P g₀C : Lp ℝ 2 μ_P) : Y → ℝ) =ᵐ[μ_P]
        fun x => g₁ (toSimplex x) - g₀C (toSimplex x) := by
      filter_upwards [Lp.coeFn_sub (toLpSimplex μ_P g₁) (toLpSimplex μ_P g₀C),
        toLpSimplex_coeFn (μ_P := μ_P) g₁,
        toLpSimplex_coeFn (μ_P := μ_P) g₀C] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    have heLp : eLpNorm ((toLpSimplex μ_P g₁ - toLpSimplex μ_P g₀C : Lp ℝ 2 μ_P) : Y → ℝ) 2 μ_P ≤
        ENNReal.ofReal (ε / 4) := by
      rw [eLpNorm_congr_ae hsub_ae]
      have hbd : ∀ᵐ x ∂μ_P, ‖g₁ (toSimplex x) - g₀C (toSimplex x)‖ ≤ ε / 4 :=
        ae_of_all _ fun x => by
          have h := ContinuousMap.dist_apply_le_dist (toSimplex x) (f := g₁) (g := g₀C)
          rw [Real.dist_eq] at h
          rw [Real.norm_eq_abs]
          exact h.trans (by rw [dist_comm] at hg₁_dist; exact hg₁_dist.le)
      have hdiff_m : AEStronglyMeasurable (fun x : Y => g₁ (toSimplex x) - g₀C (toSimplex x)) μ_P :=
        ((g₁.continuous.sub g₀C.continuous).measurable.comp measurable_toSimplex).aestronglyMeasurable
      calc eLpNorm (fun x => g₁ (toSimplex x) - g₀C (toSimplex x)) 2 μ_P
          ≤ μ_P Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal (ε / 4) :=
            eLpNorm_le_of_ae_bound hdiff_m hbd
        _ = ENNReal.ofReal (ε / 4) := by simp [measure_univ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans
      (by rw [ENNReal.toReal_ofReal (by linarith)])
  -- Step 3: Project onto centeredSubspace using centerLp_dist_le!
  refine ⟨centerSimplexLin μ_P g₁, ?_, Submodule.mem_map.mpr ⟨g₁, hg₁_mem, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖centerLp μ_P (toLpSimplex μ_P g₁) - w‖
      ≤ ‖toLpSimplex μ_P g₁ - w.1‖ := centerLp_dist_le _ w
    _ = ‖(toLpSimplex μ_P g₁ - toLpSimplex μ_P g₀C) + (toLpSimplex μ_P g₀C - w.1)‖ := by
        congr 1; abel
    _ ≤ ‖toLpSimplex μ_P g₁ - toLpSimplex μ_P g₀C‖ + ‖toLpSimplex μ_P g₀C - w.1‖ :=
        norm_add_le _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add hdist2 hdist1
    _ < ε := by linarith

end DenseSubmodule

/-! #### Part 3: Finite-`n` algebraic helpers and spectral density on `densePolySubmodule` -/

lemma Kperm_const_one {n : ℕ} (hn : 2 ≤ n) : Kperm n (fun _ => 1) = fun _ => 1 := by
  funext σ
  unfold Kperm
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_offDiagPairs,
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]

lemma Kperm_iterate_const_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (Kperm n)^[k] (fun _ => 1) = fun _ => 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Kperm_const_one hn]

lemma Kperm_iterate_selfAdjoint (n k : ℕ) (f g : G n → ℝ) :
    ipPerm n f ((Kperm n)^[k] g) = ipPerm n ((Kperm n)^[k] f) g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, Kperm_selfAdjoint, ih]

lemma ipPerm_one_one (n : ℕ) : ipPerm n (fun _ => 1) (fun _ => 1) = 1 := by
  unfold ipPerm
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hpos]

lemma kernel_const (c : ℝ) {x : Y} (hx : State x) : kernel (fun _ => c) x = c := by
  have := κ_isProbability hx
  rw [← integral_κ_eq_kernel measurable_const hx (integrable_const c), integral_const]
  simp [Measure.real, measure_univ]

section SpectralDensity

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {U P : Θ → Y}

/-- Spectral density representation on every element of `densePolySubmodule (ν.map P)`! -/
lemma spectral_density_on_densePoly (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (hP_prob : IsProbabilityMeasure (ν.map P))
    (T : Lp ℝ 2 (ν.map P) →L[ℝ] Lp ℝ 2 (ν.map P))
    (hT_ker : ∀ (f : Y → ℝ), Measurable f → ∀ (hf : MemLp f 2 (ν.map P)),
      (T (hf.toLp f) : Y → ℝ) =ᵐ[ν.map P] kernel f)
    (hT_mean : ∀ u : Lp ℝ 2 (ν.map P),
      ∫ x, (T u : Y → ℝ) x ∂(ν.map P) = ∫ x, (u : Y → ℝ) x ∂(ν.map P))
    (g : centeredSubspace (ν.map P))
    (hg : g ∈ densePolySubmodule (ν.map P)) :
    ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
      ∀ k : ℕ, ⟪g, (restrict_T_K T hT_mean ^ k) g⟫ = ∫ s in (0 : ℝ)..2, (1 - s) ^ k * w s := by
  have : IsProbabilityMeasure (ν.map P) := hP_prob
  let μ_P : Measure Y := ν.map P
  have hP_state : ∀ᵐ x ∂μ_P, State x := ae_state_map_P hPm hu hlaw hp
  have hP_state_ν : ∀ᵐ θ ∂ν, State (P θ) := initial_states hu hlaw hp
  have hstat : (μ_joint μ_P).map Prod.snd = μ_P := μ_joint_map_snd_eq hUm hPm hu hlaw hp
  obtain ⟨h, hh_alg, rfl⟩ := Submodule.mem_map.mp hg
  obtain ⟨M, c, m, b, hb, hh_eq⟩ := powSumSubalg_repr hh_alg
  -- Build bounded continuous extension F_ext = B * fT with Test fT
  obtain ⟨hY, hhY⟩ := ContinuousMap.exists_restrict_eq closed_simplex h
  let B : ℝ := (∑ t : Fin M, |c t|) + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ t : Fin M, |c t| := Finset.sum_nonneg fun t _ => abs_nonneg _
    linarith
  let fT : Y → ℝ := fun x => max (-1) (min (hY x / B) 1)
  have hfT : Test fT := ⟨continuous_const.max ((hY.continuous.div_const B).min continuous_const),
    fun x => abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩
  have hfT_eq : ∀ x : simplex, B * fT x.1 = h x := fun x => by
    have h1 : hY x.1 = h x := DFunLike.congr_fun hhY x
    have hle : |h x| ≤ B := by
      rw [hh_eq x]
      calc |∑ t : Fin M, c t * powSumMonY (b t) x.1|
          ≤ ∑ t : Fin M, |c t * powSumMonY (b t) x.1| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t : Fin M, |c t| * |powSumMonY (b t) x.1| :=
            Finset.sum_congr rfl fun t _ => abs_mul _ _
        _ ≤ ∑ t : Fin M, |c t| * 1 := Finset.sum_le_sum fun t _ => by
            have hbd := powSumMonY_nonneg_le_one (hb t) x.2
            rw [abs_of_nonneg hbd.1]
            exact mul_le_mul_of_nonneg_left hbd.2 (abs_nonneg _)
        _ ≤ B := by simp only [mul_one, B]; linarith
    have habs : |h x / B| ≤ 1 := by
      rw [abs_div, abs_of_pos hB_pos]; exact (div_le_one hB_pos).mpr hle
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    simp only [fT, h1, min_eq_left hhi, max_eq_right hlo]
    field_simp [hB_pos.ne']
  -- Finite-n permutation function F_perm
  let F_perm (n : ℕ) (σ : G n) : ℝ := ∑ t : Fin M, c t * powSumMonPerm n (b t) σ
  have hF_perm_eq : ∀ (n : ℕ) (hn : 1 ≤ n) (σ : G n), F_perm n σ = B * fT (cycNorm n σ) := by
    intro n hn σ
    have hmem : cycNorm n σ ∈ simplex := state_mem (cycNorm_state hn σ)
    calc F_perm n σ
        = ∑ t : Fin M, c t * powSumMonY (b t) (cycNorm n σ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [powSumMonY_cycNorm hn (b t) (fun j => by have := hb t j; omega) σ]
      _ = h ⟨cycNorm n σ, hmem⟩ := (hh_eq ⟨cycNorm n σ, hmem⟩).symm
      _ = B * fT (cycNorm n σ) := (hfT_eq ⟨cycNorm n σ, hmem⟩).symm
  have hF_perm_conj : ∀ (n : ℕ) (hn : 1 ≤ n) (σ τ : G n), F_perm n (τ * σ * τ⁻¹) = F_perm n σ := by
    intro n hn σ τ
    rw [hF_perm_eq n hn, hF_perm_eq n hn, cycNorm_conj hn σ τ]
  -- Evaluate the limiting moment ⟪g, (T₀ ^ k) g⟫ explicitly in terms of fT!
  have hfT_memLp : MemLp fT 2 μ_P :=
    MemLp.of_bound hfT.1.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hfT.2 x)
  have hu_eq : toLpSimplex μ_P h = B • hfT_memLp.toLp fT := by
    apply Lp.ext
    filter_upwards [toLpSimplex_coeFn (μ_P := μ_P) h,
      Lp.coeFn_smul B (hfT_memLp.toLp fT), hfT_memLp.coeFn_toLp, hP_state] with x h1 h2 h3 hx
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    have h4 := hfT_eq (toSimplex x)
    rw [toSimplex_val_of_mem (state_mem hx)] at h4
    exact h4.symm
  set m_F : ℝ := ∫ x, (toLpSimplex μ_P h : Y → ℝ) x ∂μ_P
  have hm_F_eq : m_F = B * ∫ θ, fT (P θ) ∂ν := by
    have h1 : (toLpSimplex μ_P h : Y → ℝ) =ᵐ[μ_P] fun x => B * fT x := by
      rw [hu_eq]
      exact (Lp.coeFn_smul B (hfT_memLp.toLp fT)).trans
        (hfT_memLp.coeFn_toLp.mono fun x hx => by simp [Pi.smul_apply, hx])
    calc m_F = ∫ x, B * fT x ∂μ_P := integral_congr_ae h1
      _ = B * ∫ x, fT x ∂μ_P := integral_const_mul B fT
      _ = B * ∫ θ, fT (P θ) ∂ν := by
          rw [integral_map hPm.aemeasurable hfT.1.aestronglyMeasurable]
  have hT_pow_const : ∀ (k : ℕ) (r : ℝ),
      (T ^ k) ((memLp_const r).toLp (fun _ : Y => r)) = (memLp_const r).toLp (fun _ : Y => r) := by
    intro k r
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change T ((T ^ k) ((memLp_const r).toLp (fun _ : Y => r))) = _
      rw [ih]
      apply Lp.ext
      have hk_ae : kernel (fun _ => r) =ᵐ[μ_P] fun _ => r :=
        hP_state.mono fun x hx => kernel_const r hx
      exact (hT_ker (fun _ => r) measurable_const (memLp_const (p := 2) r)).trans
        (hk_ae.trans (memLp_const (p := 2) r).coeFn_toLp.symm)
  have hT_pow_mean : ∀ (k : ℕ) (u : Lp ℝ 2 μ_P),
      ∫ x, ((T ^ k) u : Y → ℝ) x ∂μ_P = ∫ x, (u : Y → ℝ) x ∂μ_P := by
    intro k u
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change ∫ x, (T ((T ^ k) u) : Y → ℝ) x ∂μ_P = _
      rw [hT_mean, ih]
  have hlim_val : ∀ k : ℕ,
      ⟪centerSimplexLin μ_P h, (restrict_T_K T hT_mean ^ k) (centerSimplexLin μ_P h)⟫ =
        B ^ 2 * (∫ θ, fT (P θ) * (kernel^[k] fT) (P θ) ∂ν) - (B * ∫ θ, fT (P θ) ∂ν) ^ 2 := by
    intro k
    set u_F : Lp ℝ 2 μ_P := toLpSimplex μ_P h
    set c_u : Lp ℝ 2 μ_P := (memLp_const m_F).toLp (fun _ : Y => m_F)
    have hinner_const : ∀ w : Lp ℝ 2 μ_P, ⟪w, c_u⟫ = m_F * ∫ x, (w : Y → ℝ) x ∂μ_P := fun w => by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ((memLp_const (p := 2) m_F).coeFn_toLp.mono fun x hx => ?_)
      dsimp only [c_u]
      simp only [RCLike.inner_apply, conj_trivial, hx]
    have hinner_const_left : ∀ w : Lp ℝ 2 μ_P, ⟪c_u, w⟫ = m_F * ∫ x, (w : Y → ℝ) x ∂μ_P := fun w => by
      rw [real_inner_comm, hinner_const]
    have hcc : ⟪c_u, c_u⟫ = m_F ^ 2 := by
      rw [hinner_const, integral_congr_ae (memLp_const (p := 2) m_F).coeFn_toLp, integral_const]
      simp [Measure.real, measure_univ, sq]
    change ⟪u_F - c_u, ((restrict_T_K T hT_mean ^ k) (centerSimplexLin μ_P h)).1⟫ = _
    rw [restrict_T_K_pow_val]
    change ⟪u_F - c_u, (T ^ k) (u_F - c_u)⟫ = _
    rw [map_sub, hT_pow_const k m_F, inner_sub_left, inner_sub_right, inner_sub_right,
      hinner_const u_F, hinner_const_left ((T ^ k) u_F), hT_pow_mean k u_F, hcc]
    have hu_inner : ⟪u_F, (T ^ k) u_F⟫ = B ^ 2 * ∫ θ, fT (P θ) * (kernel^[k] fT) (P θ) ∂ν := by
      have hu_eq' : u_F = B • hfT_memLp.toLp fT := hu_eq
      rw [hu_eq', map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← sq]
      congr 1
      rw [L2.inner_def]
      obtain ⟨fk, hfk_test, hfk_eq⟩ := kernel_iterate_extend k hfT
      have hT_ae := T_K_pow_apply_ae hP_state hstat T hT_ker hfT.1.measurable hfT_memLp k
      calc ∫ x, inner ℝ ((hfT_memLp.toLp fT : Y → ℝ) x) (((T ^ k) (hfT_memLp.toLp fT) : Y → ℝ) x) ∂μ_P
          = ∫ x, fT x * fk x ∂μ_P := by
            refine integral_congr_ae ?_
            filter_upwards [hfT_memLp.coeFn_toLp, hT_ae, hP_state] with x h1 h2 hx
            simp only [RCLike.inner_apply, conj_trivial, h1, h2, hfk_eq x hx]; ring
        _ = ∫ θ, fT (P θ) * fk (P θ) ∂ν :=
            integral_map hPm.aemeasurable (hfT.1.mul hfk_test.1).aestronglyMeasurable
        _ = ∫ θ, fT (P θ) * (kernel^[k] fT) (P θ) ∂ν :=
            integral_congr_ae (hP_state_ν.mono fun θ hθ => by dsimp only; rw [hfk_eq (P θ) hθ])
    rw [hu_inner, ← hm_F_eq]
    ring
  -- Finite-n moment convergence!
  have hmom : ∀ k : ℕ, Tendsto (fun n : ℕ =>
      ∑ a ∈ (Finset.univ : Finset (Shape (n + 2) (n + 2))).erase (trivShape (n + 2) (by omega)),
        (ipPerm (n + 2) (F_perm (n + 2)) (schurChar (n + 2) (n + 2) a)) ^ 2 *
          (1 - (1 - eigVal (n + 2) a)) ^ k)
      atTop (𝓝 ⟪centerSimplexLin μ_P h, (restrict_T_K T hT_mean ^ k) (centerSimplexLin μ_P h)⟫) := by
    intro k
    have hfin_eq : ∀ n : ℕ,
        ∑ a ∈ (Finset.univ : Finset (Shape (n + 2) (n + 2))).erase (trivShape (n + 2) (by omega)),
          (ipPerm (n + 2) (F_perm (n + 2)) (schurChar (n + 2) (n + 2) a)) ^ 2 *
            (1 - (1 - eigVal (n + 2) a)) ^ k =
        B ^ 2 * ipPerm (n + 2) (fT ∘ cycNorm (n + 2)) ((Kperm (n + 2))^[k] (fT ∘ cycNorm (n + 2))) -
          (B * ((1 / ((n + 2).factorial : ℝ)) * ∑ σ : G (n + 2), fT (cycNorm (n + 2) σ))) ^ 2 := by
      intro n
      set N : ℕ := n + 2
      have hN2 : 2 ≤ N := by omega
      have hN1 : 1 ≤ N := by omega
      set mN : ℝ := ipPerm N (F_perm N) (fun _ => 1)
      let Fc : G N → ℝ := fun σ => F_perm N σ - mN
      have hFc_conj : ∀ σ τ : G N, Fc (τ * σ * τ⁻¹) = Fc σ := fun σ τ => by
        simp only [Fc, hF_perm_conj N hN1 σ τ]
      have hFc_mean : ipPerm N Fc (fun _ => 1) = 0 := by
        have h1 : ipPerm N Fc (fun _ => 1) = ipPerm N (F_perm N) (fun _ => 1) - mN * ipPerm N (fun _ => 1) (fun _ => 1) := by
          unfold ipPerm Fc
          simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]; ring
        rw [h1, ipPerm_one_one]; ring
      have hFc_coeff : ∀ a ∈ (Finset.univ : Finset (Shape N N)).erase (trivShape N hN1),
          ipPerm N Fc (schurChar N N a) = ipPerm N (F_perm N) (schurChar N N a) := by
        intro a ha
        have hne : a ≠ trivShape N hN1 := (Finset.mem_erase.mp ha).1
        have h1 : ipPerm N Fc (schurChar N N a) =
            ipPerm N (F_perm N) (schurChar N N a) - mN * ipPerm N (fun _ => 1) (schurChar N N a) := by
          unfold ipPerm Fc
          simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]; ring
        rw [h1, ipPerm_one_schurChar N hN1 a, ite_eq_right hne, mul_zero, sub_zero]
      have hspec : ∑ a ∈ (Finset.univ : Finset (Shape N N)).erase (trivShape N hN1),
          (ipPerm N (F_perm N) (schurChar N N a)) ^ 2 * (1 - (1 - eigVal N a)) ^ k =
          ipPerm N Fc ((Kperm N)^[k] Fc) := by
        rw [ipPerm_Kperm_iterate_centered hN2 Fc hFc_conj hFc_mean k]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hFc_coeff a ha, sub_sub_cancel]
      have hFc_lin : (Kperm N)^[k] Fc = fun σ => (Kperm N)^[k] (F_perm N) σ - mN := by
        have hFc_repr : Fc = ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else -mN) •
            (if i = 0 then F_perm N else fun _ => 1) := by
          funext σ; simp [Fin.sum_univ_two, Fc]; ring
        rw [hFc_repr, Kperm_iterate_linear]
        funext σ
        simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, one_mul, Kperm_iterate_const_one hN2]
        ring
      have hcross : ipPerm N (fun _ => 1) ((Kperm N)^[k] (F_perm N)) = mN := by
        rw [Kperm_iterate_selfAdjoint, Kperm_iterate_const_one hN2]
        unfold ipPerm mN; congr 1; refine Finset.sum_congr rfl fun σ _ => mul_comm _ _
      have hexp : ipPerm N Fc ((Kperm N)^[k] Fc) =
          ipPerm N (F_perm N) ((Kperm N)^[k] (F_perm N)) - mN ^ 2 := by
        rw [hFc_lin]
        have h1 : ipPerm N Fc (fun σ => (Kperm N)^[k] (F_perm N) σ - mN) =
            ipPerm N (F_perm N) ((Kperm N)^[k] (F_perm N)) -
            mN * ipPerm N (F_perm N) (fun _ => 1) -
            mN * ipPerm N (fun _ => 1) ((Kperm N)^[k] (F_perm N)) +
            mN ^ 2 * ipPerm N (fun _ => 1) (fun _ => 1) := by
          unfold ipPerm Fc
          have hpt : ∀ σ : G N, (F_perm N σ - mN) * ((Kperm N)^[k] (F_perm N) σ - mN) =
              F_perm N σ * (Kperm N)^[k] (F_perm N) σ - mN * (F_perm N σ * 1) -
              mN * (1 * (Kperm N)^[k] (F_perm N) σ) + mN ^ 2 * (1 * 1) := fun σ => by ring
          simp_rw [hpt]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
        rw [h1, hcross, ipPerm_one_one]; ring
      have hscale_F : F_perm N = B • (fT ∘ cycNorm N) := by
        funext σ; simp [hF_perm_eq N hN1 σ]
      have hK_scale : (Kperm N)^[k] (F_perm N) = B • ((Kperm N)^[k] (fT ∘ cycNorm N)) := by
        have h1 : F_perm N = ∑ _i : Fin 1, B • (fT ∘ cycNorm N) := by
          funext σ; simp [hF_perm_eq N hN1 σ]
        rw [h1, Kperm_iterate_linear]
        funext σ; simp
      have hterm1 : ipPerm N (F_perm N) ((Kperm N)^[k] (F_perm N)) =
          B ^ 2 * ipPerm N (fT ∘ cycNorm N) ((Kperm N)^[k] (fT ∘ cycNorm N)) := by
        rw [hK_scale, hscale_F]
        unfold ipPerm
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
        have hpt : ∀ σ : G N, B * fT (cycNorm N σ) * (B * (Kperm N)^[k] (fT ∘ cycNorm N) σ) =
            B ^ 2 * (fT (cycNorm N σ) * (Kperm N)^[k] (fT ∘ cycNorm N) σ) := fun σ => by ring
        simp_rw [hpt, ← Finset.mul_sum]; ring
      have hmN_eq : mN = B * ((1 / (N.factorial : ℝ)) * ∑ σ : G N, fT (cycNorm N σ)) := by
        unfold mN ipPerm
        simp_rw [hF_perm_eq N hN1, mul_one, ← Finset.mul_sum]; ring
      rw [hspec, hexp, hterm1, hmN_eq]
    simp_rw [hfin_eq]
    rw [hlim_val k]
    have ht1 := (ipPerm_Kperm_iterate_tendsto_pd hUm hu hlaw hp k fT fT hfT hfT).comp
      (tendsto_add_atTop_nat 2)
    have ht2 := (unif_perm_tendsto_pd hUm hu hlaw hp fT hfT).comp (tendsto_add_atTop_nat 2)
    exact (ht1.const_mul (B ^ 2)).sub ((ht2.const_mul B).pow 2)
  -- Apply combinatorial domination + spectral_density_from_approx!
  obtain ⟨hd, hd_meas, hd_nn, hd_int, hdom⟩ :=
    TothP1D.powSumPolyComb_spectral_density_domination M c m b hb
  let wt : ∀ n, Shape (n + 2) (n + 2) → ℝ := fun n a =>
    if a = trivShape (n + 2) (by omega) then 0
    else (ipPerm (n + 2) (F_perm (n + 2)) (schurChar (n + 2) (n + 2) a)) ^ 2
  let ev : ∀ n, Shape (n + 2) (n + 2) → ℝ := fun n a => 1 - eigVal (n + 2) a
  have hsum_wt : ∀ (n : ℕ) (ψ : Shape (n + 2) (n + 2) → ℝ),
      ∑ a : Shape (n + 2) (n + 2), wt n a * ψ a =
        ∑ a ∈ (Finset.univ : Finset (Shape (n + 2) (n + 2))).erase (trivShape (n + 2) (by omega)),
          (ipPerm (n + 2) (F_perm (n + 2)) (schurChar (n + 2) (n + 2) a)) ^ 2 * ψ a := by
    intro n ψ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (trivShape (n + 2) (by omega)))]
    have h0 : wt n (trivShape (n + 2) (by omega)) * ψ (trivShape (n + 2) (by omega)) = 0 := by
      simp [wt]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [wt, ite_eq_right (Finset.mem_erase.mp ha).1]
  refine TothP2.spectral_density_from_approx
    (fun k => ⟪centerSimplexLin μ_P h, (restrict_T_K T hT_mean ^ k) (centerSimplexLin μ_P h)⟫)
    hd hd_meas hd_nn hd_int (fun n => Shape (n + 2) (n + 2)) wt ev
    (fun n a => by dsimp only [wt]; split_ifs <;> positivity)
    (fun n a => one_sub_eigVal_mem_Icc (by omega) a)
    (fun k => by
      simp_rw [hsum_wt _ (fun a => (1 - ev _ a) ^ k)]
      exact hmom k)
    (fun φ hφc hφnn ε hε => by
      obtain ⟨N, hN⟩ := hdom φ hφc hφnn ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [hsum_wt n (fun a => φ (ev n a))]
      exact hN (n + 2) (by omega) (by omega))

/-! #### Part 4: Main theorem for all centered `L²` observables! -/

theorem toth_centered_spectral_density_main (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (f : Y → ℝ) (hfm : Measurable f)
    (hmean : ∫ θ, f (P θ) ∂ν = 0)
    (hsq : Integrable (fun θ => f (P θ) ^ 2) ν) :
    ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
      ∀ n : ℕ, ∫ θ, f (P θ) * (kernel^[n] f) (P θ) ∂ν =
        ∫ s in (0 : ℝ)..2, (1 - s) ^ n * w s := by
  let μ_P : Measure Y := ν.map P
  have hP_prob : IsProbabilityMeasure μ_P :=
    ⟨by rw [Measure.map_apply hPm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_state : ∀ᵐ x ∂μ_P, State x := ae_state_map_P hPm hu hlaw hp
  have hrev : (μ_joint μ_P).map Prod.swap = μ_joint μ_P :=
    μ_joint_map_swap_eq hUm hPm hu hlaw hp
  have hstat : (μ_joint μ_P).map Prod.snd = μ_P :=
    μ_joint_map_snd_eq hUm hPm hu hlaw hp
  obtain ⟨T, hT_symm, hT_ker, hT_mean⟩ := build_T_K (μ_P := μ_P) hP_state hrev
  let T₀ := restrict_T_K T hT_mean
  have hT₀_symm : ∀ u v : centeredSubspace μ_P, ⟪u, T₀ v⟫ = ⟪T₀ u, v⟫ :=
    restrict_T_K_symm T hT_symm hT_mean
  have hD_dense : Dense (densePolySubmodule μ_P : Set (centeredSubspace μ_P)) :=
    densePolySubmodule_dense hP_state
  have hD_spec : ∀ g ∈ densePolySubmodule μ_P,
      ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
        ∀ n : ℕ, ⟪g, (T₀ ^ n) g⟫ = ∫ s in (0 : ℝ)..2, (1 - s) ^ n * w s :=
    fun g hg => spectral_density_on_densePoly hUm hPm hu hlaw hp hP_prob T hT_ker hT_mean g hg
  -- Embed f into centeredSubspace μ_P
  have hf_sq_map : Integrable (fun x => f x ^ 2) μ_P :=
    (integrable_map_measure (hfm.pow_const 2).aestronglyMeasurable hPm.aemeasurable).mpr hsq
  have hf2 : MemLp f 2 μ_P :=
    (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mpr hf_sq_map
  have hu_mem : hf2.toLp f ∈ centeredSubspace μ_P := by
    change ∫ x, (hf2.toLp f : Y → ℝ) x ∂μ_P = 0
    rw [integral_congr_ae hf2.coeFn_toLp,
      integral_map hPm.aemeasurable hfm.aestronglyMeasurable, hmean]
  let u_f : centeredSubspace μ_P := ⟨hf2.toLp f, hu_mem⟩
  obtain ⟨w, hw_nn, hw_int, hw_mom⟩ :=
    TothP2.spectral_density_extend T₀ hT₀_symm (densePolySubmodule μ_P) hD_dense hD_spec u_f
  refine ⟨w, hw_nn, hw_int, fun n => ?_⟩
  rw [← hw_mom n]
  set v : Lp ℝ 2 μ_P := (T ^ n) (hf2.toLp f)
  let g : Y → ℝ := (Lp.aestronglyMeasurable v).mk (v : Y → ℝ)
  have hgm : Measurable g := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hgae : (v : Y → ℝ) =ᵐ[μ_P] g := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hg_ker : g =ᵐ[μ_P] kernel^[n] f :=
    hgae.symm.trans (T_K_pow_apply_ae hP_state hstat T hT_ker hfm hf2 n)
  obtain ⟨E, hsub, hEm, hE0⟩ := exists_measurable_superset_of_null hg_ker
  have hνE0 : ν (P ⁻¹' E) = 0 := by
    rwa [← Measure.map_apply hPm hEm]
  have hpull : ∀ᵐ θ ∂ν, g (P θ) = (kernel^[n] f) (P θ) := by
    filter_upwards [compl_mem_ae_iff.mpr hνE0] with θ hθ
    by_contra hne
    exact hθ (hsub hne)
  calc ∫ θ, f (P θ) * (kernel^[n] f) (P θ) ∂ν
      = ∫ θ, f (P θ) * g (P θ) ∂ν :=
        integral_congr_ae (hpull.mono fun θ hθ => by dsimp only; rw [hθ])
    _ = ∫ x, f x * g x ∂μ_P :=
        (integral_map hPm.aemeasurable (hfm.mul hgm).aestronglyMeasurable).symm
    _ = ∫ x, inner ℝ ((hf2.toLp f : Y → ℝ) x) ((v : Y → ℝ) x) ∂μ_P := by
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp, hgae] with x h1 h2
        simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
    _ = ⟪u_f, (T₀ ^ n) u_f⟫ := by
        change _ = ⟪hf2.toLp f, ((T₀ ^ n) u_f).1⟫
        rw [restrict_T_K_pow_val]
        exact (L2.inner_def (hf2.toLp f) v).symm

end SpectralDensity

end TothP3
