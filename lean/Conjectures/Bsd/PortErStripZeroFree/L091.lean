import Conjectures.Bsd.PortErStripZeroFree.L050
import Conjectures.Bsd.PortErStripZeroFree.L057
import Conjectures.Bsd.PortErStripZeroFree.L061
import Conjectures.Bsd.PortErStripZeroFree.L062
import Conjectures.Bsd.PortErStripZeroFree.L069

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/ConditionalMeans/TestFunctions.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver window)
variable {Z : Flow} {B B' C ξ ε : ℝ} {f g φ : Z → ℝ}

theorem tendsto_of_abs {X : Type*} {l : Filter X} {u : X → ℝ} {a : ℝ} (K : ℝ) (h : ∀ ε > 0, ∀ᶠ x in l, |u x - a| ≤ K * ε) : Tendsto u l (𝓝 a) :=
  Metric.tendsto_nhds.2 fun ε e => by
    obtain ⟨δ, d, k⟩ := exists_pos_mul_lt e K
    exact (h δ d).mono fun x hx => hx.trans_lt k

theorem isCompact_within (Z : Flow) (B : ℝ) : IsCompact {ζ | |Z.pos ζ| ≤ B} := by simpa [abs_le] using Z.isCompact_setOf_pos_mem_Icc (-B) B

theorem locallyBounded (c : Continuous g) : IsLocallyBounded g := fun B =>
  (isCompact_within Z B).exists_bound_of_continuousOn c.continuousOn

theorem locallyBounded_op (op : ℝ → ℝ → ℝ) (h : IsLocallyBounded f) (k : IsLocallyBounded g)
    (c : Continuous fun x : ℝ × ℝ => op x.1 x.2 := by fun_prop) : IsLocallyBounded fun ζ => op (f ζ) (g ζ) := fun B => by
  obtain ⟨a, h⟩ := h B
  obtain ⟨b, k⟩ := k B
  obtain ⟨C, H⟩ := ((isCompact_closedBall (0 : ℝ) a).prod (isCompact_closedBall (0 : ℝ) b)).exists_bound_of_continuousOn c.continuousOn
  exact ⟨C, fun ζ m => H (f ζ, g ζ) ⟨by simpa using h ζ m, by simpa using k ζ m⟩⟩

structure Within (B : ℝ) (g : Z → ℝ) : Prop where
  measurable : Measurable g
  bounded : IsLocallyBounded g
  zero {ζ} : B < |Z.pos ζ| → g ζ = 0

namespace Within
variable (h : Within B g)
include h

theorem exists_le : ∃ C, ∀ ζ, |g ζ| ≤ C := by
  obtain ⟨C, k⟩ := h.bounded B
  refine ⟨max C 0, fun ζ => ?_⟩
  obtain m | m := le_or_gt |Z.pos ζ| B
  exacts [le_max_of_le_left (k ζ m), by simp [h.zero m]]

theorem mono (l : B ≤ B') : Within B' g := ⟨h.1, h.2, fun m => h.zero (l.trans_lt m)⟩
theorem neg : Within B fun ζ => -g ζ := ⟨h.1.neg, by simpa [IsLocallyBounded] using h.2, fun m => by simp [h.zero m]⟩
theorem abs : Within B fun ζ => |g ζ| := ⟨h.1.abs, by simpa [IsLocallyBounded] using h.2, fun m => by simp [h.zero m]⟩
theorem sub (k : Within B f) : Within B fun ζ => g ζ - f ζ := ⟨h.1.sub k.1, locallyBounded_op (· - ·) h.2 k.2, fun m => by simp [h.zero m, k.zero m]⟩
theorem mul (m : Measurable φ) (b : IsLocallyBounded φ) : Within B fun ζ => φ ζ * g ζ :=
  ⟨m.mul h.1, locallyBounded_op (· * ·) b h.2, fun m => by simp [h.zero m]⟩
theorem compact : HasCompactSupport g := .intro (isCompact_within Z B) fun _ m => h.zero (not_le.1 m)

theorem integrable : Integrable g := by
  obtain ⟨C, k⟩ := h.exists_le
  exact (Measure.integrableOn_of_bounded (isCompact_within Z B).measure_ne_top h.1.aestronglyMeasurable
    (.of_forall k)).integrable_of_forall_notMem_eq_zero fun _ m => h.zero (not_le.1 m)

theorem exists_continuous (e : 0 < ε) : ∃ f, Continuous f ∧ Within (B + 1) f ∧ ∫ ζ, |g ζ - f ζ| ≤ ε := by
  obtain ⟨f, -, l, c, i⟩ := h.integrable.exists_hasCompactSupport_integral_sub_le e
  have c' : Continuous fun ζ => min 1 (max 0 (B + 1 - |Z.pos ζ|)) * f ζ := by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)
  refine ⟨_, c', ⟨c'.measurable, locallyBounded c', fun m => by simp [m.le]⟩,
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (h.integrable.sub i).norm (.of_forall fun ζ => ?_)).trans l⟩
  obtain m | m := le_or_gt |Z.pos ζ| B
  · simp only; rw [min_eq_left (le_max_of_le_right (by linarith))]; simp
  · simp only [h.zero m, zero_sub, abs_neg, abs_mul, Pi.sub_apply, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg (by positivity)]; simp)

theorem exists_above (c : ∀ᵐ ζ, ContinuousAt g ζ) {a} (l : ∫ ζ, g ζ < a) : ∃ f B', Continuous f ∧ Within B' f ∧ g ≤ f ∧ ∫ ζ, f ζ < a := by
  obtain ⟨C, b⟩ := h.exists_le
  have C₀ := (abs_nonneg _).trans (b 1)
  have b' (n : ℕ) (x y) : g y - (n + 1) * dist x y ≤ C := (sub_le_self _ (by positivity)).trans (le_of_abs_le (b y))
  let G (n : ℕ) (x) := ⨆ y, g y - (n + 1) * dist x y
  have le (n : ℕ) (x y) : g y - (n + 1) * dist x y ≤ G n x := le_ciSup ⟨C, forall_mem_range.2 (b' n x)⟩ y
  have ge (n x) : g x ≤ G n x := by simpa using le n x x
  have cont (n) : Continuous (G n) := (LipschitzWith.of_le_add_mul' (n + 1) fun x x' => ciSup_le fun y => by
    nlinarith [le n x' y, dist_triangle_left x' y x, n.cast_nonneg (α := ℝ)]).continuous
  have w (n) : Within (B + C) (G n) := ⟨(cont n).measurable, locallyBounded (cont n), fun {x} m => by
    refine le_antisymm (ciSup_le fun y => ?_) (h.zero (ζ := x) (by linarith) ▸ ge n x)
    obtain k | k := le_or_gt |Z.pos y| B
    · nlinarith [le_of_abs_le (b y), Z.abs_pos_sub_le x y, abs_sub_abs_le_abs_sub (Z.pos x) (Z.pos y), n.cast_nonneg (α := ℝ)]
    · rw [h.zero k, sub_nonpos]; positivity⟩
  have t : Tendsto (fun n => ∫ ζ, G n ζ) atTop (𝓝 (∫ ζ, g ζ)) := by
    have K := isCompact_within Z (B + C)
    refine tendsto_integral_of_dominated_convergence _ (fun n => (cont n).aestronglyMeasurable)
      ((integrableOn_const (C := C) K.measure_ne_top).integrable_indicator K.measurableSet) (fun n => .of_forall fun x => ?_) (c.mono fun x c => ?_)
    · obtain k | k := le_or_gt |Z.pos x| (B + C)
      · simpa [k] using abs_le.2 ⟨(abs_le.1 (b x)).1.trans (ge n x), ciSup_le (b' n x)⟩
      · simp [(w n).zero k, k.not_ge]
    refine tendsto_of_abs 1 fun ε e => ?_
    obtain ⟨δ, d, k⟩ := Metric.continuousAt_iff.1 c ε e
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const d).eventually_ge_atTop (2 * C)] with n hn
    rw [abs_of_nonneg (sub_nonneg.2 (ge n x)), sub_le_iff_le_add]
    refine ciSup_le fun y => ?_
    obtain m | m := lt_or_ge (dist y x) δ
    · nlinarith [lt_of_abs_lt (k m), n.cast_nonneg (α := ℝ), dist_nonneg (x := x) (y := y)]
    · nlinarith [abs_le.1 (b x), abs_le.1 (b y), n.cast_nonneg (α := ℝ), dist_comm x y]
  obtain ⟨n, k⟩ := (t.eventually_lt_const l).exists
  exact ⟨_, _, cont n, w n, ge n, k⟩

end Within

theorem exists_within (c : Continuous g) (k : HasCompactSupport g) : ∃ B, Within B g := by
  obtain ⟨B, h⟩ := k.isCompact.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  exact ⟨B, c.measurable, locallyBounded c, fun m => image_eq_zero_of_notMem_tsupport fun s => m.not_ge (h _ s)⟩

def positionIntervalIndicator (a b : ℝ) : Z → ℝ := (Z.pos ⁻¹' Ico a b).indicator 1

theorem within_abs_add_slab (a b : ℝ) : Within (|a| + |b|) (positionIntervalIndicator a b : Z → ℝ) :=
  ⟨measurable_const.indicator (Z.measurable_pos measurableSet_Ico), fun _ => ⟨1, fun ζ _ => (norm_indicator_le_norm_self ..).trans (by simp)⟩,
    fun m => indicator_of_notMem (by simp only [mem_preimage, mem_Ico]; grind) _⟩

theorem ae_pos_ne (Z : Flow) (a : ℝ) : ∀ᵐ ζ, Z.pos ζ ≠ a :=
  (measure_eq_zero_iff_ae_notMem (s := Z.pos ⁻¹' {a})).1 (by simp [Z.volume_preimage_pos])

theorem ae_continuousAt_slab (a b : ℝ) : ∀ᵐ ζ : Z, ContinuousAt (positionIntervalIndicator a b) ζ := by
  filter_upwards [ae_pos_ne Z a, ae_pos_ne Z b] with ζ h k
  refine ContinuousAt.comp (g := (Ico a b).indicator (1 : ℝ → ℝ)) (continuousOn_const.continuousAt_indicator ?_) Z.continuous_pos.continuousAt
  by_cases l : a < b <;> simp [*]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

theorem measurable_log : Measurable fun ω : PrimePlace L => Real.log ω.1 :=
  (measurable_from_top (f := fun p : Nat.Primes => Real.log p)).comp measurable_fst

theorem window_eq (ℓ P : ℝ) : window D ℓ P = (weights D).restrict {ω | Real.log ω.1 ∈ Ico P (P + ℓ)} := by
  ext S s
  rw [Measure.restrict_apply s]
  exact Integers.Symmetry.window_eq ..

variable (D) in
def near (B ξ : ℝ) : Measure (PrimePlace L) := (weights D).restrict {ω | |Real.log ω.1 - ξ| ≤ B}

instance : IsFiniteMeasure (near D B ξ) := isFiniteMeasure_of_le (window D (2 * B + 1) (ξ - B)) <| by
  rw [window_eq]
  exact Measure.restrict_mono (fun ω h => by simp only [mem_ofPred_eq, mem_Ico] at *; grind) le_rfl

theorem ae_near {Q : PrimePlace L → Prop} : (∀ᵐ ω ∂near D B ξ, Q ω) ↔ ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ| ≤ B → Q ω :=
  ae_restrict_iff' (measurableSet_le (measurable_log.sub_const _).abs measurable_const)

variable (T : Tower D Z)

theorem pos_div (ω) (z : Z) : Z.pos (T.θ ω * z⁻¹) = Real.log ω.1 - Z.pos z := by simp [Z.pos_mul, T.pos_θ, sub_eq_add_neg]

theorem Within.integral_eq (h : Within B g) (ψ : PrimePlace L → ℝ) (z) :
    ∫ ω, ψ ω * g (T.θ ω * z⁻¹) ∂weights D = ∫ ω, ψ ω * g (T.θ ω * z⁻¹) ∂near D B (Z.pos z) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω m => by rw [h.zero (pos_div T ω z ▸ not_le.1 m), mul_zero]).symm

theorem Within.integrable_mul (h : Within B g) {ψ : Z → ℝ} {z} (m : Measurable ψ) (b : ∀ᵐ ω ∂near D B (Z.pos z), |ψ (T.θ ω)| ≤ C) :
    Integrable (fun ω => ψ (T.θ ω) * g (T.θ ω * z⁻¹)) (weights D) := by
  obtain ⟨K, k⟩ := h.exists_le
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero ((Integrable.of_bound (μ := near D B (Z.pos z))
    (h.1.comp (T.measurable_θ.mul_const z⁻¹)).aestronglyMeasurable K (.of_forall fun _ => k _)).bdd_mul (m.comp T.measurable_θ).aestronglyMeasurable b)
    fun ω m => by rw [h.zero (pos_div T ω z ▸ not_le.1 m), mul_zero]

theorem Within.integrable_comp (h : Within B g) (z) : Integrable (fun ω => g (T.θ ω * z⁻¹)) (weights D) := by
  simpa using h.integrable_mul T (ψ := 1) (z := z) (C := 1) measurable_const (by simp)

theorem Within.abs_integral_le (h : Within B g) {ψ : Z → ℝ} {z} (b : ∀ᵐ ω ∂near D B (Z.pos z), |ψ (T.θ ω)| ≤ C) :
    |∫ ω, ψ (T.θ ω) * g (T.θ ω * z⁻¹) ∂weights D| ≤ C * ∫ ω, |g (T.θ ω * z⁻¹)| ∂weights D := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((h.abs.integrable_comp T z).const_mul C) ((ae_near.1 b).mono fun ω k => ?_)
  obtain m | m := le_or_gt |Z.pos (T.θ ω * z⁻¹)| B
  exacts [by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (k (pos_div T ω z ▸ m)) (abs_nonneg _), by simp [h.zero m]]

theorem Within.tendsto_of_continuous (h : Within B g) (c : Continuous g) :
    Tendsto (fun ξ => ∫ ω, g (T.θ ω * (Z.real ξ)⁻¹) ∂weights D) atTop (𝓝 (∫ ζ, g ζ)) := by
  refine (T.equidistributed g c h.compact).congr fun ξ => ?_
  rw [weights, integral_sum_measure (h.integrable_comp T _)]
  refine tsum_congr fun p => ?_
  rw [integral_smul_measure, (measurableEmbedding_prodMk_left p).integral_map, ENNReal.toReal_ofReal (Integers.weight_pos p).le]
  simp only [← Z.real_neg, Z.real_comm, smul_eq_mul]

theorem Within.tendsto (h : Within B g) (c : ∀ᵐ ζ, ContinuousAt g ζ) :
    Tendsto (fun ξ => ∫ ω, g (T.θ ω * (Z.real ξ)⁻¹) ∂weights D) atTop (𝓝 (∫ ζ, g ζ)) := by
  have up {g : Z → ℝ} (h : Within B g) (c : ∀ᵐ ζ, ContinuousAt g ζ) (a) (l : ∫ ζ, g ζ < a) :
      ∀ᶠ ξ in atTop, ∫ ω, g (T.θ ω * (Z.real ξ)⁻¹) ∂weights D < a := by
    obtain ⟨f, B', c, w, le, l⟩ := h.exists_above c l
    exact ((w.tendsto_of_continuous T c).eventually_lt_const l).mono fun ξ =>
      (integral_mono (h.integrable_comp T _) (w.integrable_comp T _) fun _ => le _).trans_lt
  exact tendsto_order.2 ⟨fun a l => by simpa [integral_neg] using up h.neg (c.mono fun _ => .neg) (-a) (by simpa [integral_neg]), up h c⟩

theorem near_le (T : Tower D Z) (B : ℝ) : ∃ C, ∀ᶠ ξ in atTop, (near D B ξ).real univ ≤ C := by
  have w := within_abs_add_slab (Z := Z) (-B) (B + 1)
  refine ⟨_, ((w.tendsto T (ae_continuousAt_slab _ _)).eventually_le_const (lt_add_one _)).mono fun ξ => le_trans ?_⟩
  refine le_trans ?_ (setIntegral_le_integral (s := {ω | |Real.log ω.1 - ξ| ≤ B}) (w.integrable_comp T _)
    (.of_forall fun _ => indicator_nonneg (by simp) _))
  refine le_of_eq_of_le (by simp) (integral_congr_ae (μ := near D B ξ) (f := fun _ => 1) (ae_near.2 (.of_forall fun ω m => ?_))).le
  refine (indicator_of_mem ?_ (1 : Z → ℝ)).symm
  rw [mem_preimage, pos_div, Z.pos_real]; grind

theorem Within.tendsto_mul {X : Type*} {l : Filter X} {z : X → Z} {ψ : X → Z → ℝ} (h : Within B g) (m : ∀ x, Measurable (ψ x))
    (b : ∀ᶠ x in l, ∀ᵐ ω ∂near D (B + 1) (Z.pos (z x)), |ψ x (T.θ ω)| ≤ C) (mφ : Measurable φ) (bφ : IsLocallyBounded φ)
    (mean : ∀ f, Continuous f → Within (B + 1) f → Tendsto (fun x => ∫ ω, ψ x (T.θ ω) * f (T.θ ω * (z x)⁻¹) ∂weights D) l (𝓝 (∫ ζ, φ ζ * f ζ)))
    (even : ∀ f, Continuous f → Within (B + 1) (fun ζ => |g ζ - f ζ|) →
      Tendsto (fun x => ∫ ω, |g (T.θ ω * (z x)⁻¹) - f (T.θ ω * (z x)⁻¹)| ∂weights D) l (𝓝 (∫ ζ, |g ζ - f ζ|))) :
    Tendsto (fun x => ∫ ω, ψ x (T.θ ω) * g (T.θ ω * (z x)⁻¹) ∂weights D) l (𝓝 (∫ ζ, φ ζ * g ζ)) := by
  obtain ⟨K, k⟩ := bφ (B + 1)
  refine tendsto_of_abs (2 * |C| + 1 + |K|) fun ε e => ?_
  obtain ⟨f, c, w, le⟩ := h.exists_continuous e
  replace h := h.mono (lt_add_one B).le
  have d := h.sub w
  have h₁ : ‖∫ ζ, φ ζ * (g ζ - f ζ)‖ ≤ ∫ ζ, |K| * |g ζ - f ζ| := norm_integral_le_of_norm_le (d.abs.integrable.const_mul _) (.of_forall fun ζ => by
    obtain m | m := le_or_gt |Z.pos ζ| (B + 1)
    exacts [by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((k ζ m).trans (le_abs_self K)) (abs_nonneg _), by simp [d.zero m]])
  filter_upwards [b, Metric.tendsto_nhds.1 (mean f c w) ε e, (even f c d.abs).eventually_le_const (u := 2 * ε) (by linarith)] with x b h₂ h₃
  have h₄ := d.abs_integral_le T (b.mono fun _ h => h.trans (le_abs_self C))
  simp only [mul_sub] at h₁ h₄
  rw [integral_sub (h.mul mφ bφ).integrable (w.mul mφ bφ).integrable, integral_const_mul, Real.norm_eq_abs] at h₁
  rw [integral_sub (h.integrable_mul T (m x) b) (w.integrable_mul T (m x) b)] at h₄
  grw [le] at h₁; grw [h₃] at h₄
  rw [abs_le] at h₁ h₄ ⊢
  constructor <;> linarith [abs_lt.1 h₂]

end GaussianFoundations.SlidingFunctions.Means
end
end

-- SlidingFunctions/ConditionalMeans/Basic.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology MeasureTheory Set Means
open Integers (PrimePlace placesOver window)
variable {Z : Flow} {B : ℝ} {g φ φ' : Z → ℝ}

theorem Means.ae_nonneg {U : Set Z} (o : IsOpen U) (m : Measurable φ) (b : IsLocallyBounded φ)
    (h : ∀ g : Z → ℝ, Continuous g → HasCompactSupport g → 0 ≤ g → EqOn g 0 Uᶜ → 0 ≤ ∫ ζ, φ ζ * g ζ) : ∀ᵐ ζ, ζ ∈ U → 0 ≤ φ ζ := by
  by_contra n
  obtain ⟨K, s, k, p⟩ := (o.measurableSet.inter (measurableSet_lt m (measurable_const (a := 0)))).exists_lt_isCompact (μ := volume) (r := 0)
    (pos_iff_ne_zero.2 (by simpa [ae_iff, inter_def] using n))
  obtain ⟨g, one, zero, c, l⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ k k.isClosed.isGδ o.isClosed_compl
    (disjoint_compl_right_iff_subset.2 fun _ m => (s m).1)
  obtain ⟨B, w⟩ := exists_within g.continuous c
  have t : Tendsto (fun n : ℕ => ∫ ζ, φ ζ * (g ζ ^ n * g ζ)) atTop (𝓝 (∫ ζ, K.indicator φ ζ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => by fun_prop) (w.mul m b).integrable.norm (fun n => .of_forall fun ζ => ?_)
      (.of_forall fun ζ => ?_)
    · rw [mul_left_comm, norm_mul, norm_pow, Real.norm_of_nonneg (l ζ).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (l ζ).1 (l ζ).2)
    by_cases e : g ζ = 1
    · simp [one, e]
    · simpa [one, e] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (l ζ).1 ((l ζ).2.lt_of_ne e)).mul_const (g ζ)).const_mul (φ ζ)
  have := ge_of_tendsto' t fun n => h _ (by fun_prop) c.mul_left (fun ζ => mul_nonneg (pow_nonneg (l ζ).1 _) (l ζ).1) fun ζ m => by simp [zero m]
  have pos : 0 < ∫ ζ in K, -φ ζ := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem k.measurableSet fun ζ m => neg_nonneg.2 (s m).2.le)
      ((w.mul m b).neg.integrable.integrableOn.congr_fun (fun ζ m => by simp [show g ζ = 1 from one.le m]) k.measurableSet)).2 ?_
    exact p.trans_le (measure_mono fun ζ m => ⟨(neg_pos.2 (s m).2).ne', m⟩)
  rw [integral_indicator k.measurableSet] at this
  rw [integral_neg] at pos
  linarith

namespace Tower
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) {ξ : ℕ → ℝ} {ψ ψ' : ℕ → Z → ℝ}

theorem hasMean_const (r : Tendsto ξ atTop atTop) (a : ℝ) : T.HasMean ξ (fun _ _ => a) fun _ => a :=
  ⟨r, fun _ => measurable_const, fun _ => ⟨|a|, by simp⟩, measurable_const, locallyBounded continuous_const, fun g c k => by
    obtain ⟨B, w⟩ := exists_within c k
    simpa [integral_const_mul] using ((w.tendsto_of_continuous T c).comp r).const_mul a⟩

namespace HasMean
variable {T} (h : T.HasMean ξ ψ φ) (h' : T.HasMean ξ ψ' φ')
include h

theorem near (B) : ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂near D B (Z.pos (Z.real (ξ i))), |ψ i (T.θ ω)| ≤ C := by simpa only [ae_near, Z.pos_real] using h.uniform B

theorem integrable (w : Within B g) : ∀ᶠ i in atTop, Integrable (fun ω => ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹)) (weights D) :=
  (h.near B).choose_spec.mono fun i => w.integrable_mul T (h.measurable i)

theorem tendsto_of_ae (w : Within B g) (c : ∀ᵐ ζ, ContinuousAt g ζ) :
    Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) atTop (𝓝 (∫ ζ, φ ζ * g ζ)) :=
  w.tendsto_mul T h.measurable (h.near _).choose_spec h.measurable_mean h.bounded (fun f c w => h.tendsto f c w.compact)
    fun _ c' w => (w.tendsto T (c.mono fun _ c => (c.sub c'.continuousAt).abs)).comp h.recedes

theorem comp {k : ℕ → ℕ} (t : Tendsto k atTop atTop) : T.HasMean (fun i => ξ (k i)) (fun i => ψ (k i)) φ :=
  ⟨h.1.comp t, fun _ => h.2 _, fun B => (h.3 B).imp fun _ => t.eventually, h.4, h.5, fun g c s => (h.6 g c s).comp t⟩

theorem mul (m : Measurable g) (b : IsLocallyBounded g) (c : ∀ᵐ ζ, ContinuousAt g ζ) :
    T.HasMean ξ (fun i θ => ψ i θ * g (θ * (Z.real (ξ i))⁻¹)) fun ζ => φ ζ * g ζ := by
  refine ⟨h.1, fun i => (h.2 i).mul (m.comp (measurable_mul_const _)), fun B => ?_, h.4.mul m, locallyBounded_op (· * ·) h.5 b, fun f c' k => ?_⟩
  · obtain ⟨C, u⟩ := h.3 B
    obtain ⟨K, k⟩ := b B
    refine ⟨C * K, u.mono fun i u => u.mono fun ω u l => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (u l) (k _ (by rwa [pos_div, Z.pos_real])) (abs_nonneg _) ((abs_nonneg _).trans (u l))
  · obtain ⟨B, w⟩ := exists_within c' k
    simpa only [mul_assoc] using h.tendsto_of_ae (w.mul m b) (c.mono fun _ c => c.mul c'.continuousAt)

theorem mul_continuous (c : Continuous g) : T.HasMean ξ (fun i θ => ψ i θ * g (θ * (Z.real (ξ i))⁻¹)) fun ζ => φ ζ * g ζ :=
  h.mul c.measurable (locallyBounded c) (.of_forall fun _ => c.continuousAt)

theorem tendsto_mul {a : ℕ → ℝ} {b} (t : Tendsto a atTop (𝓝 b)) : T.HasMean ξ (fun i θ => a i * ψ i θ) fun ζ => b * φ ζ := by
  refine ⟨h.1, fun i => (h.2 i).const_mul _, fun B => ?_, h.4.const_mul _, locallyBounded_op (fun x _ => b * x) h.5 h.5, fun f c k => ?_⟩
  · obtain ⟨C, u⟩ := h.3 B
    refine ⟨(|b| + 1) * C, (t.abs.eventually_le_const (lt_add_one _)).mp (u.mono fun i u k => u.mono fun ω u l => ?_)⟩
    grw [abs_mul, k, u l]
  · simpa only [mul_assoc, integral_const_mul] using t.mul (h.6 f c k)

theorem const_mul (a : ℝ) : T.HasMean ξ (fun i θ => a * ψ i θ) fun ζ => a * φ ζ := h.tendsto_mul tendsto_const_nhds

theorem neg : T.HasMean ξ (fun i θ => -ψ i θ) fun ζ => -φ ζ := by simpa using h.const_mul (-1)

theorem translate (a : ℝ) : T.HasMean (fun i => ξ i + a) ψ fun ζ => φ (ζ * Z.real a) := by
  refine ⟨h.1.atTop_add tendsto_const_nhds, h.2, fun B => (h.3 (B + |a|)).imp fun C u => u.mono fun i u => u.mono fun ω u l => u (by grind),
    h.4.comp (measurable_mul_const _), fun B => (h.5 (B + |a|)).imp fun C u ζ l => u _ (by rw [Z.pos_mul, Z.pos_real]; grind), fun g c k => ?_⟩
  convert h.6 (fun ζ => g (ζ * (Z.real a)⁻¹)) (by fun_prop) (k.comp_homeomorph (.mulRight _)) using 2
  · simp only [add_comm _ a, Z.real_add, mul_inv_rev, mul_assoc]
  · simpa using integral_mul_right_eq_self (μ := volume) (fun ζ => φ ζ * g (ζ * (Z.real a)⁻¹)) (Z.real a)

theorem congr_mean (m : Measurable φ') (b : IsLocallyBounded φ') (e : φ =ᵐ[volume] φ') : T.HasMean ξ ψ φ' :=
  ⟨h.1, h.2, h.3, m, b, fun g c k => (integral_congr_ae (e.mono fun ζ e => congrArg (· * g ζ) e) : ∫ ζ, φ ζ * g ζ = ∫ ζ, φ' ζ * g ζ) ▸ h.6 g c k⟩

theorem of_near (m : ∀ i, Measurable (ψ' i))
    (e : ∀ B, ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → |ψ' i (T.θ ω) - ψ i (T.θ ω)| ≤ ε) : T.HasMean ξ ψ' φ := by
  refine ⟨h.1, m, fun B => ?_, h.4, h.5, fun g c k => ?_⟩
  · obtain ⟨C, u⟩ := h.3 B
    exact ⟨C + 1, (e B 1 one_pos).mp (u.mono fun i u e => e.mp (u.mono fun ω u e l => by linarith [u l, e l, abs_sub_abs_le_abs_sub (ψ' i (T.θ ω)) (ψ i (T.θ ω))]))⟩
  obtain ⟨B, w⟩ := exists_within c k
  refine tendsto_of_abs ((∫ ζ, |g ζ|) + 2) fun ε p => ?_
  filter_upwards [e B ε p, h.integrable w, Metric.tendsto_nhds.1 (h.6 g c k) ε p,
    h.1.eventually ((w.abs.tendsto_of_continuous T c.abs).eventually_le_const (lt_add_one _))] with i e int h₁ h₂
  rw [← Z.pos_real (ξ i), ← ae_near] at e
  have h₃ := w.abs_integral_le T (ψ := ψ' i - ψ i) e
  have h₄ := integral_add (w.integrable_mul T (ψ := ψ' i - ψ i) ((m i).sub (h.2 i)) e) int
  simp only [Pi.sub_apply, ← add_mul, sub_add_cancel] at h₃ h₄
  grw [h₂] at h₃
  rw [abs_le] at h₃ ⊢
  constructor <;> linarith [abs_lt.1 h₁]

theorem congr (m : ∀ i, Measurable (ψ' i))
    (e : ∀ B, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → ψ' i (T.θ ω) = ψ i (T.θ ω)) : T.HasMean ξ ψ' φ :=
  h.of_near m fun B ε p => (e B).mono fun i e => e.mono fun ω e l => by simp [e l, p.le]

theorem integrable_window (a l : ℝ) : ∀ᶠ i in atTop, Integrable (fun ω => ψ i (T.θ ω)) (window D l (ξ i + a)) := by
  obtain ⟨C, u⟩ := h.3 (|a| + |l|)
  refine u.mono fun i u => .of_bound ((h.2 i).comp T.measurable_θ).aestronglyMeasurable C ?_
  rw [window_eq]
  exact (ae_restrict_iff' (measurable_log measurableSet_Ico)).2 (u.mono fun ω u m => u (by have := m.1; have := m.2; grind))

theorem tendsto_window (a l : ℝ) :
    Tendsto (fun i => ∫ ω, ψ i (T.θ ω) ∂window D l (ξ i + a)) atTop (𝓝 (∫ ζ in Z.pos ⁻¹' Ico a (a + l), φ ζ)) := by
  convert h.tendsto_of_ae (within_abs_add_slab a (a + l)) (ae_continuousAt_slab _ _) using 2 with i
  · rw [window_eq, ← integral_indicator (by exact measurable_log measurableSet_Ico)]
    congr with ω
    simp only [positionIntervalIndicator, indicator, mem_preimage, pos_div, Z.pos_real, mem_Ico, mem_ofPred_eq, Pi.one_apply]
    grind
  · rw [← integral_indicator (Z.measurable_pos measurableSet_Ico)]
    simp [positionIntervalIndicator, indicator]

include h'

theorem add : T.HasMean ξ (fun i θ => ψ i θ + ψ' i θ) fun ζ => φ ζ + φ' ζ := by
  refine ⟨h.1, fun i => (h.2 i).add (h'.2 i), fun B => ?_, h.4.add h'.4, locallyBounded_op (· + ·) h.5 h'.5, fun g c k => ?_⟩
  · obtain ⟨C, u⟩ := h.3 B
    obtain ⟨C', u'⟩ := h'.3 B
    exact ⟨C + C', u'.mp (u.mono fun i u u' => u'.mp (u.mono fun ω u u' l => by grw [abs_add_le, u l, u' l]))⟩
  obtain ⟨B, w⟩ := exists_within c k
  simp only [add_mul, integral_add (w.mul h.4 h.5).integrable (w.mul h'.4 h'.5).integrable]
  exact ((h.6 g c k).add (h'.6 g c k)).congr' ((h'.integrable w).mp ((h.integrable w).mono fun i a b => (integral_add a b).symm))

theorem sub : T.HasMean ξ (fun i θ => ψ i θ - ψ' i θ) fun ζ => φ ζ - φ' ζ := h.add h'.neg

theorem le_on {U : Set Z} (o : IsOpen U)
    (l : ∀ B, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → T.θ ω * (Z.real (ξ i))⁻¹ ∈ U → ψ i (T.θ ω) ≤ ψ' i (T.θ ω)) :
    ∀ᵐ ζ, ζ ∈ U → φ ζ ≤ φ' ζ := by
  have d := h'.sub h
  refine (ae_nonneg o d.4 d.5 fun g c k p z => ?_).mono (by simp)
  obtain ⟨B, w⟩ := exists_within c k
  refine ge_of_tendsto (d.6 g c k) ((l B).mono fun i l => integral_nonneg_of_ae (l.mono fun ω l => ?_))
  by_cases e : g (T.θ ω * (Z.real (ξ i))⁻¹) = 0
  · simp [e]
  exact mul_nonneg (sub_nonneg.2 (l (by simpa only [pos_div, Z.pos_real, not_lt] using mt w.zero e) (by_contra fun n => e (z n)))) (p _)

theorem le (l : ∀ B, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → ψ i (T.θ ω) ≤ ψ' i (T.θ ω)) : φ ≤ᵐ[volume] φ' :=
  (h.le_on h' isOpen_univ (by simpa using l)).mono fun _ h => h trivial

theorem unique (e : ψ = ψ' := by rfl) : φ =ᵐ[volume] φ' := (h.le h' (by simp [e])).antisymm (h'.le h (by simp [e]))

omit h' in
theorem sq_le (h' : T.HasMean ξ (fun i θ => ψ i θ ^ 2) φ') : ∀ᵐ ζ, φ ζ ^ 2 ≤ φ' ζ := by
  have (q : ℚ) := (h.const_mul (2 * q)).le (h'.add (T.hasMean_const h.1 (q ^ 2))) fun _ => .of_forall fun i => .of_forall fun ω _ => by
    linarith [sq_nonneg (ψ i (T.θ ω) - q)]
  filter_upwards [ae_all_iff.2 this] with ζ k
  linarith [Rat.denseRange_cast.induction_on (p := fun q : ℝ => 2 * q * φ ζ ≤ φ' ζ + q ^ 2) (φ ζ) (isClosed_le (by fun_prop) (by fun_prop)) k]

end HasMean

theorem hasMean_sum {J : Type*} (s : Finset J) {ψ : J → ℕ → Z → ℝ} {φ : J → Z → ℝ} (r : Tendsto ξ atTop atTop) (h : ∀ j ∈ s, T.HasMean ξ (ψ j) (φ j)) :
    T.HasMean ξ (fun i θ => ∑ j ∈ s, ψ j i θ) fun ζ => ∑ j ∈ s, φ j ζ := by
  induction s using Finset.cons_induction with
  | empty => exact T.hasMean_const r 0
  | cons j s n ih => simpa only [Finset.sum_cons] using (h j (by simp)).add (ih fun j m => h j (by simp [m]))

end GaussianFoundations.SlidingFunctions.Tower
end
end

-- SlidingFunctions/ConditionalMeans/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology MeasureTheory Set Means CompactlySupported
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ξ : ℕ → ℝ}

namespace Means

theorem exists_dense (Z : Flow) : ∃ S : Set C_c(Z, ℝ), S.Countable ∧ ∀ g : C_c(Z, ℝ), ∀ ε > 0, ∃ f ∈ S, ∫ ζ, |g ζ - f ζ| < ε := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let j (g : C_c(Z, ℝ)) := (g.integrable (μ := volume)).toL1
  obtain ⟨S, c, s, d⟩ := TopologicalSpace.exists_countable_dense_subset (range j)
  refine ⟨_, c.image j.invFun, fun g ε e => ?_⟩
  obtain ⟨f, m, l⟩ := Metric.mem_closure_iff.1 (d (mem_range_self g)) ε e
  refine ⟨_, mem_image_of_mem _ m, ?_⟩
  rw [← Function.invFun_eq (s m), dist_eq_norm] at l
  generalize j.invFun f = f at l ⊢
  simpa only [j, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm, Pi.sub_apply, Real.norm_eq_abs] using l

variable {ψ : ℕ → Z → ℝ} {U : Ultrafilter ℕ}

theorem exists_measure (r : Tendsto ξ U atTop) (m : ∀ i, Measurable (ψ i)) (b : ∀ i θ, ψ i θ ∈ Icc 0 1) : ∃ μ : Measure Z, μ.Regular ∧
    ∀ g : C_c(Z, ℝ), Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) U (𝓝 (∫ ζ, g ζ ∂μ)) := by
  choose B w using fun g : C_c(Z, ℝ) => exists_within (g := g) g.continuous g.hasCompactSupport
  have b' (i θ) : |ψ i θ| ≤ 1 := (abs_of_nonneg (b i θ).1).trans_le (b i θ).2
  have int (i) (g : C_c(Z, ℝ)) := (w g).integrable_mul T (z := Z.real (ξ i)) (m i) (.of_forall fun _ => b' i _)
  have (g : C_c(Z, ℝ)) : ∃ a, Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) U (𝓝 a) := by
    refine ((isCompact_closedBall (0 : ℝ) ((∫ ζ, |g ζ|) + 1)).ultrafilter_le_nhds' (U.map _) ?_).imp fun _ => And.right
    refine (r.eventually (((w g).abs.tendsto_of_continuous T g.continuous.abs).eventually_le_const (lt_add_one _))).mono fun i l => ?_
    exact mem_closedBall_zero_iff.2 (((w g).abs_integral_le T (.of_forall fun _ => b' i _)).trans (by rwa [one_mul]))
  choose Λ t using this
  let Λ' : C_c(Z, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := Λ
      map_add' f g := tendsto_nhds_unique (t _) (by simpa [mul_add, integral_add (int _ f) (int _ g)] using (t f).add (t g))
      map_smul' a g := tendsto_nhds_unique (t _) (by simpa [mul_left_comm _ a, integral_const_mul] using (t g).const_mul a)
      monotone' f g l := le_of_tendsto_of_tendsto' (t f) (t g) fun i =>
        integral_mono (int i f) (int i g) fun ω => mul_le_mul_of_nonneg_left (l _) (b i _).1 }
  exact ⟨RealRMK.rieszMeasure Λ', inferInstance, fun g => RealRMK.integral_rieszMeasure Λ' g ▸ t g⟩

theorem exists_density (r : Tendsto ξ U atTop) (m : ∀ i, Measurable (ψ i)) (b : ∀ i θ, ψ i θ ∈ Icc 0 1) : ∃ φ : Z → ℝ, Measurable φ ∧ (∀ ζ, |φ ζ| ≤ 1) ∧
    ∀ g : C_c(Z, ℝ), Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) U (𝓝 (∫ ζ, φ ζ * g ζ)) := by
  obtain ⟨μ, _, t⟩ := exists_measure T r m b
  obtain ⟨ν, _, t'⟩ := exists_measure T r (fun i => (m i).const_sub 1) fun i θ => Icc.one_sub_mem (b i θ)
  have : IsFiniteMeasureOnCompacts (μ + ν) := ⟨fun K k => by simp [k.measure_lt_top]⟩
  have e : μ + ν = volume := Measure.ext_of_integral_eq_on_compactlySupported fun g => by
    obtain ⟨B, w⟩ := exists_within (g := g) g.continuous g.hasCompactSupport
    rw [integral_add_measure g.integrable g.integrable]
    refine tendsto_nhds_unique ((t g).add (t' g)) (((w.tendsto_of_continuous T g.continuous).comp r).congr fun i => ?_)
    simp [sub_mul, integral_sub (w.integrable_comp T _) (w.integrable_mul T (m i) (.of_forall fun _ => (abs_of_nonneg (b i _).1).trans_le (b i _).2))]
  have l : μ ≤ volume := e ▸ Measure.le_add_right le_rfl
  refine ⟨fun ζ => min (μ.rnDeriv volume ζ).toReal 1, by fun_prop, fun ζ => by rw [abs_of_nonneg (by positivity)]; simp, fun g => ?_⟩
  convert t g using 2
  rw [← integral_toReal_rnDeriv_mul l.absolutelyContinuous]
  exact integral_congr_ae ((Measure.rnDeriv_le_one_of_le l).mono fun ζ h => congrArg (· * g ζ) (min_eq_left (ENNReal.toReal_mono ENNReal.one_ne_top h)))

theorem exists_of_mem {J : Type*} [Countable J] {ψ : J → ℕ → Z → ℝ} (r : Tendsto ξ atTop atTop) (m : ∀ j i, Measurable (ψ j i))
    (b : ∀ j i θ, ψ j i θ ∈ Icc 0 1) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, ∃ φ, T.HasMean (fun i => ξ (k i)) (fun i => ψ j (k i)) φ := by
  choose φ mφ bφ t using fun j => exists_density T (r.mono_left (Ultrafilter.of_le _)) (m j) (b j)
  obtain ⟨S, c, d⟩ := exists_dense Z
  have := c.to_subtype
  obtain ⟨k, s, t⟩ := ((tendsto_pi_nhds.2 fun x : J × S => t x.1 x.2).mapClusterPt.mono (Ultrafilter.of_le _)).tendsto_subseq
  have b' (j i θ) : |ψ j i θ| ≤ 1 := (abs_of_nonneg (b j i θ).1).trans_le (b j i θ).2
  replace r := r.comp s.tendsto_atTop
  refine ⟨k, s, fun j => ?_⟩
  have lb : IsLocallyBounded (φ j) := fun _ => ⟨1, fun ζ _ => bφ j ζ⟩
  refine ⟨φ j, r, fun _ => m _ _, fun _ => ⟨1, by simp [b']⟩, mφ j, lb, fun g c K => tendsto_of_abs 3 fun ε e => ?_⟩
  obtain ⟨f, mf, (l : ∫ ζ, |g ζ - f ζ| < ε)⟩ := d ⟨⟨g, c⟩, K⟩ ε e
  obtain ⟨B, w⟩ := exists_within c K
  obtain ⟨B', w'⟩ := exists_within (g := f) f.continuous f.hasCompactSupport
  have d := (w.mono (le_max_left B B')).sub (w'.mono (le_max_right B B'))
  have h₁ : ‖∫ ζ, φ j ζ * (g ζ - f ζ)‖ ≤ _ := norm_integral_le_of_norm_le d.abs.integrable
    (.of_forall fun ζ => (norm_mul ..).trans_le (mul_le_of_le_one_left (abs_nonneg _) (bφ j ζ)))
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 t (j, ⟨f, mf⟩)) ε e,
    r.eventually ((d.abs.tendsto_of_continuous T (c.sub f.continuous).abs).eventually_le_const l)] with i h₂ h₃
  have h₄ := d.abs_integral_le T (z := Z.real (ξ (k i))) (.of_forall fun _ => b' j (k i) _)
  simp only [mul_sub, Function.comp] at h₁ h₂ h₃ h₄
  rw [integral_sub (w.mul (mφ j) lb).integrable (w'.mul (mφ j) lb).integrable, Real.norm_eq_abs] at h₁
  rw [integral_sub (w.integrable_mul T (m _ _) (.of_forall fun _ => b' ..)) (w'.integrable_mul T (m _ _) (.of_forall fun _ => b' ..))] at h₄
  rw [abs_le] at h₁ h₄ ⊢
  constructor <;> linarith [abs_lt.1 h₂]

end Means

theorem Tower.exists_hasMeans {J : Type*} [Countable J] {ψ : J → ℕ → Z → ℝ} (r : Tendsto ξ atTop atTop) (m : ∀ j i, Measurable (ψ j i))
    (b : ∀ j B, ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → |ψ j i (T.θ ω)| ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, ∃ φ, T.HasMean (fun i => ξ (k i)) (fun i => ψ j (k i)) φ := by
  choose C b using b
  let V (j) (n : ℤ) := |C j (|(n : ℝ)| + 1)| + 1
  let W (j) (ζ : Z) := V j ⌊Z.pos ζ⌋
  have mW (j) : Measurable (W j) := (measurable_of_countable (V j)).comp Z.measurable_pos.floor
  obtain ⟨k, s, h⟩ := exists_of_mem T (ψ := fun j i θ => min 1 (max 0 ((ψ j i θ / W j (θ * (Z.real (ξ i))⁻¹) + 1) / 2))) r
    (fun j i => measurable_const.min (measurable_const.max ((((m j i).div ((mW j).comp (measurable_mul_const _))).add_const 1).div_const 2))) (by simp)
  refine ⟨k, s, fun j => ?_⟩
  obtain ⟨φ, h⟩ := h j
  refine ⟨_, (((h.const_mul 2).sub (T.hasMean_const h.1 1)).mul (mW j) (fun B => ?_) ?_).congr (fun _ => m _ _) fun B => ?_⟩
  · obtain ⟨K, l⟩ := ((finite_Icc ⌊-B⌋ ⌊B⌋).image (‖V j ·‖)).bddAbove
    exact ⟨K, fun ζ m => l ⟨_, ⟨Int.floor_mono (abs_le.1 m).1, Int.floor_mono (abs_le.1 m).2⟩, rfl⟩⟩
  · filter_upwards [ae_all_iff.2 fun n : ℤ => ae_pos_ne Z n] with ζ n
    refine EventuallyEq.continuousAt (y := W j ζ) ?_
    filter_upwards [Z.continuous_pos.continuousAt (Ico_mem_nhds ((Int.floor_le _).lt_of_ne' (n _)) (Int.lt_floor_add_one _))] with x m
    exact congrArg (V j) (Int.floor_eq_iff.2 m)
  filter_upwards [s.tendsto_atTop.eventually ((finite_Icc ⌊-B⌋ ⌊B⌋).eventually_all.2 fun n _ => b j (|(n : ℝ)| + 1))] with i u
  filter_upwards [(finite_Icc _ _).eventually_all.2 u] with ω u m
  have l : |ψ j (k i) (T.θ ω) / W j (T.θ ω * (Z.real (ξ (k i)))⁻¹)| ≤ 1 := by
    simp only [W, V, pos_div, Z.pos_real, abs_div]
    refine div_le_one_of_le₀ ((u _ ⟨Int.floor_mono (abs_le.1 m).1, Int.floor_mono (abs_le.1 m).2⟩ ?_).trans ?_) (abs_nonneg _)
    · generalize Real.log ω.1 - _ = x
      exact abs_le.2 ⟨by linarith [Int.floor_le x, neg_abs_le (⌊x⌋ : ℝ)], by linarith [Int.lt_floor_add_one x, le_abs_self (⌊x⌋ : ℝ)]⟩
    · exact (le_abs_self _).trans ((lt_add_one _).le.trans (le_abs_self _))
  have p (ζ) : W j ζ ≠ 0 := by positivity
  rw [max_eq_right (by linarith [abs_le.1 l]), min_eq_right (by linarith [abs_le.1 l]), mul_div_cancel₀ _ two_ne_zero]
  simp [p]

theorem Tower.exists_hasMean {ψ : ℕ → Z → ℝ} (r : Tendsto ξ atTop atTop) (m : ∀ i, Measurable (ψ i))
    (b : ∀ B, ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → |ψ i (T.θ ω)| ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ φ, T.HasMean (fun i => ξ (k i)) (fun i => ψ (k i)) φ := by
  simpa using T.exists_hasMeans (J := Unit) r (fun _ => m) fun _ => b

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Digits/LeadingDigits/NearestFlag.lean
section
namespace GaussianFoundations.SlidingFunctions.Projection
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology
variable {L : Lin} [World L] {S U V : Set Site} {F y y' z w c c' : L.SubspaceFlag}

def Off (U : Set Site) (X : L.Sub Unit) : Prop := Neutral X ∧ On Uᶜ X

theorem factors_off (U) : Factors (Off (L := L) U) (On U ·) :=
  have h := factors_on (L := L) (disjoint_compl_left (a := U))
  ⟨(isLat_class _).and h.left, h.right, (closed_neutral _).inter h.closed_left, h.closed_right, fun a => h.rk_inf a.2⟩

theorem off_mid (h : w.In (Off U)) (k : z.In (Off U)) : (mid w z).In (Off U) := h.mid k (factors_off U).left (factors_off U).closed_left
theorem off_add (h : w.In (Off U)) (k : z.In (Off U)) : (w + z).In (Off U) := h.add k (factors_off U).left (factors_off U).closed_left

theorem on_compl_perm {X : L.Sub Unit} {g : Equiv.Perm Site} (h : On Uᶜ X) (e : ∀ s ∈ U, g s = s) : On Uᶜ (perm g X) := by
  simpa only [g.image_compl, Site.image_of_fix e] using On.image h g

theorem off_perm {g : Equiv.Perm Site} (h : w.In (Off U)) (e : ∀ s ∈ U, g s = s) : (w.map (.ofEmb (perm g))).In (Off U) :=
  fun t => ⟨(neutral_perm g).2 (h t).1, on_compl_perm (h t).2 e⟩

structure Nearest (U : Set Site) (F y c : L.SubspaceFlag) : Prop where
  on : F.In (On U ·)
  off : c.In (Off U)
  le {w : L.SubspaceFlag} : w.In (Off U) → d2 y (c + F) ≤ d2 y (w + F)

theorem exists_growth (f : F.In (On U ·)) (y : L.SubspaceFlag) :
    ∃ c : L.SubspaceFlag, c.In (Off U) ∧ ∀ w : L.SubspaceFlag, w.In (Off U) → d2 y (c + F) ^ 2 + d2 c w ^ 2 ≤ d2 y (w + F) ^ 2 := by
  have H := factors_off (L := L) U
  let C := {w : Sq (L.Sub Unit) | w.1.In (Off U)}
  have : IsClosed C := (isClosed_in H.closed_left).preimage Sq.continuous_val
  have i : Isometry fun w : C => Sq.mk (w.1.1 + F) := .of_dist_eq fun a b => H.d2_add_right a.2 b.2 f
  obtain ⟨_, ⟨c, rfl⟩, h⟩ := Curved.Strong.exists_min (F := (dist (Sq.mk y) · ^ 2)) (Curved.Nonpos.dist_mid _) (by fun_prop) (fun _ => sq_nonneg _)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨⟨⟨_⟩, off_mid a.2 b.2⟩, congrArg Sq.mk (H.mid_add_right a.2 b.2 f).symm⟩)
    i.isClosedEmbedding.isClosed_range ⟨_, ⟨⟨0⟩, H.left.zero⟩, rfl⟩
  exact ⟨c.1.1, c.2, fun w m => H.d2_add_right c.2 m f ▸ h _ ⟨⟨⟨w⟩, m⟩, rfl⟩⟩

theorem exists_nearest (f : F.In (On U ·)) (y : L.SubspaceFlag) : ∃ c, Nearest U F y c :=
  (exists_growth f y).imp fun _ h => ⟨f, h.1, fun m => le_of_sq_le_sq (le_of_add_le_of_nonneg_left (h.2 _ m) (sq_nonneg _)) (by simp)⟩

namespace Nearest

theorem self (f : F.In (On U ·)) (m : w.In (Off U)) : Nearest U F (w + F) w := ⟨f, m, by simp⟩

variable (h : Nearest U F y c) (h' : Nearest U F y' c')
include h

theorem growth (m : w.In (Off U)) : d2 y (c + F) ^ 2 + d2 c w ^ 2 ≤ d2 y (w + F) ^ 2 := by
  obtain ⟨b, o, g⟩ := exists_growth h.on y
  have e : b = c := d2_eq_zero.1 (by nlinarith [g c h.off, pow_le_pow_left₀ (d2_nonneg ..) (h.le o) 2])
  exact e ▸ g w m

theorem eq (m : w.In (Off U)) (e : d2 y (w + F) = d2 y (c + F)) : c = w := by simpa [e] using h.growth m

theorem unique (k : Nearest U F y w) : c = w := h.eq k.off ((k.le h.off).antisymm (h.le k.off))

include h' in
theorem d2_le : d2 c c' ≤ d2 y y' := by
  have x := d2_cross_le y y' (c + F) (c' + F); have g := h'.growth h.off
  rw [(factors_off U).d2_add_right h.off h'.off h.on] at x; rw [d2_comm c'] at g
  exact not_lt.1 fun l => by linarith [h.growth h'.off, mul_lt_mul_of_pos_right l ((d2_nonneg ..).trans_lt l)]

theorem le_pair (m : z.In (Off U)) : pair y z ≤ pair (c + F) z := by
  have H := factors_off (L := L) U
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun t : ℝ => pair (c + F) z + t * ‖z‖ ^ 2 / 2)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)
  have a := pow_le_pow_left₀ (d2_nonneg ..) (h.le (off_add h.off (m.smul H.left t))) 2
  have b := d2_add_sq_le y (c + F) (t • z)
  rw [H.add_right_comm h.off h.on (m.smul H.left t), Flag.norm_smul _ p.le, pair_smul_right _ _ p.le, pair_smul_right _ _ p.le] at b
  exact le_of_mul_le_mul_left (by linarith) p

theorem mean_eq : y.mean = c.mean + F.mean := by
  have e t := h.le_pair ((factors_off U).left.const t)
  simp only [pair_const_right, mean_add] at e; linarith [e 1, e (-1)]

include h' in
theorem mono (l : y ≤ y') : c ≤ c' := by
  have H := factors_off (L := L) U
  have e := inf_sup_add H h.off h'.off h.on
  have s := d2_sort_le l (c + F) (c' + F)
  rw [← e.1, e.2] at s
  exact left_eq_inf.1 (d2_eq_zero.1 (by nlinarith [h.growth (h.off.inf h'.off H.left), h'.growth (h.off.sup h'.off H.left)]))

theorem excess_le (t : ℝ) : excess c 0 t ≤ excess y F t := by
  obtain ⟨b, n⟩ := exists_nearest h.on (y ⊔ F.shift t)
  have l := mean_mono (sup_le (h.mono n le_sup_left) ((self h.on ((factors_off U).left.const t)).mono n (by simp [add_comm _ F])))
  have e (y z : L.SubspaceFlag) : excess y z t = (y ⊔ z.shift t).mean - (z.mean + t) := by
    have := integral_joint_comp y z .id (.add t) fun p => max (p.1 - p.2) 0
    rw [mean_sup, mean_shift]; simp_all [excess, shift, sub_sub]
  simpa [e, n.mean_eq, ← const_zero, ← sub_sub] using l

theorem cost_le {φ} (Y : IsYoung φ) : cost φ c 0 ≤ cost φ y F := Y.cost_differenceMean_mono (fun t _ => h.excess_le t) fun t _ => by
  have e (y z : L.SubspaceFlag) : excess z y t = excess y z (-t) + z.mean - y.mean - t := by
    rw [excess_eq, excess_eq, ← dist_shift _ _ t, dist_comm]; simp; ring
  rw [e, e y, h.mean_eq, mean_zero]; linarith [h.excess_le (-t)]

theorem aut {τ : Aut L} (o : On Uᶜ (Aut.graph τ)) (o' : On Uᶜ (Aut.graph τ⁻¹)) : Nearest U F (τ • y) (τ • c) := by
  have m {τ : Aut L} (o : On Uᶜ (Aut.graph τ)) {w : L.SubspaceFlag} (m : w.In (Off U)) : (τ • w).In (Off U) :=
    fun t => ⟨(in_neutral_aut τ).2 (fun t => (m t).1) t, In.aut (fun t => (m t).2) o t⟩
  have f : τ⁻¹ • F = F := Aut.smul_flag_eq_self o' (by simpa using h.on)
  exact ⟨h.on, m o h.off, fun k => by simpa only [← d2_aut τ⁻¹ (τ • y), aut_add, f, inv_smul_smul] using h.le (m o' k)⟩

variable (o : y.In (On S ·)) (l : U ⊆ S)
include o l

theorem d2_perm {g : Equiv.Perm Site} (e : ∀ s ∈ S, g s = s) (z w : L.SubspaceFlag) :
    d2 (y + z.map (.ofEmb (perm g))) (w.map (.ofEmb (perm g)) + F) = d2 (y + z) (w + F) := by
  have i := Flag.Map.isEmb_ofEmb (ι := Unit) (perm (L := L) g)
  rw [← i.d2 (y + z), i.map_add, i.map_add, o.perm_eq e, h.on.perm_eq fun s m => e s (l m)]

variable (s : S.Countable)
include s

theorem sites : c.In (On S ·) := fun t => (on_iff s).2 fun g e =>
  (let hCongr1 := h.eq (off_perm h.off fun s m => e s (l m)) (by simpa using h.d2_perm o l e 0 c); congr(($hCongr1) t)).symm

theorem add_idle (k : z.In (On V ·)) (d : Disjoint S V) : Nearest (U ∪ V) (F + z) (y + z) c := by
  have f : F.In (On (U ∪ V) ·) := fun t => On.inl (h.on t)
  have g : z.In (On (U ∪ V) ·) := fun t => On.inr (k t)
  have m : c.In (Off (U ∪ V)) := fun t => ⟨(h.off t).1, compl_union U V ▸ On.inter (h.off t).2 (On.compl (h.sites o l s t) d.symm)⟩
  refine ⟨f.add g (isLat_class _) (On.closed _ _), m, fun {w} n => ?_⟩
  rw [← (factors_off _).add_assoc m f g, ← (factors_off _).add_assoc n f g, (factors_on disjoint_compl_left).d2_add_right (z := w + F)
    (fun t => On.compl (o t) d.symm) (In.add (fun t => On.mono (n t).2 (by simp)) (fun t => On.compl (h.on t) (d.mono_left l).symm)
      (isLat_class _) (On.closed _ _)) k]
  exact (d2_add_le ..).trans (h.le fun t => ⟨(n t).1, On.mono (n t).2 (by simp)⟩)

theorem le_add (k : z.In (On Sᶜ ·)) (e : z.mean = 0) (m : w.In (Off U)) : d2 y (c + F) ≤ d2 (y + z) (w + F) := by
  suffices ∀ n : ℕ, d2 y (c + F) ≤ d2 (y + z) (w + F) + (3 / 4) ^ n * ‖z‖ by
    simpa using ge_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).const_add _) this
  intro n
  induction n generalizing z w with
  | zero => grw [h.le m, d2_triangle y (y + z), d2_comm y, d2_add_self]; linarith
  | succ n ih =>
    obtain ⟨T, u, t, k'⟩ := k.exists_countable
    obtain ⟨g, f, d⟩ := exists_copy s t t (disjoint_compl_right.mono_right u)
    have i := Flag.Map.isEmb_ofEmb (ι := Unit) (perm (L := L) g)
    have m' := off_perm m fun s m => f s (l m)
    have a : (z.map (.ofEmb (perm g))).In (On Sᶜ ·) := fun t => on_compl_perm (k t) f
    have b : ‖mid z (z.map (.ofEmb (perm g)))‖ ≤ 3 / 4 * ‖z‖ := le_of_sq_le_sq (by
      rw [norm_mid_sq, (factors_on d).pair_eq k' (k'.on_image g), e, i.norm]; linarith [sq_nonneg ‖z‖]) (by simp)
    have q := (factors_on disjoint_compl_right).mid_add o k o a
    rw [mid_self] at q
    grw [ih (k.mid a (isLat_class _) (On.closed _ _)) (by simp [i.mean, e]) (off_mid m m'), b, ← q, ← (factors_off U).mid_add_right m m' h.on,
      d2_mid_mid_le, h.d2_perm o l f]
    apply le_of_eq; ring

theorem add (k : z.In (Off S)) (e : z.mean = 0) : Nearest U F (y + z) (c + z) :=
  have m : z.In (Off U) := fun t => ⟨(k t).1, On.mono (k t).2 (by simpa)⟩
  ⟨h.on, off_add h.off m, fun n => (factors_off U).add_right_comm h.off h.on m ▸ (d2_add_le ..).trans (h.le_add o l s (fun t => (k t).2) e n)⟩

end GaussianFoundations.SlidingFunctions.Projection.Nearest
end

-- SlidingFunctions/Digits/LeadingDigits/Offset.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Projection
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function MeasureTheory ProbabilityTheory
variable {L : Lin} [World L] {ℓ N n : ℕ} {α : Type} (R : Digits L ℓ) {S T V : Finset Digit} {K K' : Control ℓ Digit} {k : State ℓ → α}
  {x x' z f : State ℓ → UnitAddCircle} {γ : Gate Digit (Fin ℓ)} {ε : ℝ}

def seen (N : ℕ) (T : Finset Digit) (z : State ℓ → UnitAddCircle) : L.SubspaceFlag := R.flag fun ω => (T.restrict ω, lead (ℓ ^ N) (z ω))

theorem on_ones (T : Finset Digit) : (R.q (ones T)).In (On (R.site '' T) ·) := by simpa using R.on_q (ones T)

def proj (N : ℕ) (T : Finset Digit) (z : State ℓ → UnitAddCircle) : L.SubspaceFlag := (exists_nearest (on_ones R T) (seen R N T z)).choose

theorem nearest (N) (T : Finset Digit) (z) : Nearest (R.site '' T) (R.q (ones T)) (seen R N T z) (proj R N T z) := Exists.choose_spec _

def err (N : ℕ) (K : Control ℓ Digit) (ε : ℝ) : ℝ := 2 * √(N + 6) * (2 * ((ℓ ^ N : ℕ) * (2 * ε + K.U⁻¹))) ^ (3⁻¹ : ℝ)

variable [l : Fact (1 < ℓ)]

theorem varies_pair (h : VariesOn N k x) (t : DependsOn k S) (s : DependsOn x S) (D : Disjoint S T) (d : DependsOn f T) :
    VariesOn N (fun ω => (T.restrict ω, k ω)) fun ω => x ω + f ω :=
  (h.apart ⟨S, t⟩ t s ((dependsOn_digits T).mono (Finset.disjoint_coe.2 D).subset_compl_left)).add ⟨T, d⟩
    fun _ _ e => d (restrict_eq_iff_eqOn.1 congr($e.1))

theorem varies (h : IsVariable N x) (s : DependsOn x S) (D : Disjoint S T) (d : DependsOn f T) : VariesOn N T.restrict fun ω => x ω + f ω :=
  (varies_pair h (fun _ _ _ => rfl) s D d).of_factors fun _ _ => congrArg Prod.fst

omit l in
theorem dependsOn_add (s : DependsOn x S) (d : DependsOn f T) :
    DependsOn (fun ω => (T.restrict ω, lead (ℓ ^ N) (x ω + f ω))) (S ∪ T : Set Digit) := fun _ _ e => by
  simp only [s (eqOn_union.1 e).1, d (eqOn_union.1 e).2, dependsOn_digits T (eqOn_union.1 e).2]

def cut (N : ℕ) (K : Control ℓ Digit) (x : State ℓ → UnitAddCircle) : L.SubspaceFlag := proj R N K.digits fun ω => x ω + K.offset ω

theorem seen_gate (v : VariesOn N T.restrict z) (e : ∀ a b, T.restrict (γ.1 a) = T.restrict (γ.1 b) ↔ T.restrict a = T.restrict b) :
    R.gate γ⁻¹ • seen R N T z = seen R N T fun ω => z (γ.1 ω) := (R.flag_comp_eq_gate_inv_smul (v.reads (.digits T)) γ).symm.trans (R.flag_congr (by simp [e]))

theorem proj_gate (v : VariesOn N T.restrict z) (g : GateOn T γ.1) : proj R N T (fun ω => z (γ.1 ω)) = proj R N T z := by
  have e {w : L.SubspaceFlag} (m : w.In (Off (R.site '' T))) : d2 (seen R N T fun ω => z (γ.1 ω)) (w + R.q (ones T)) = d2 (seen R N T z) (w + R.q (ones T)) := by
    rw [← d2_aut (R.gate γ), ← seen_gate R v (by simp [restrict_eq_iff_eqOn, g.eqOn]), aut_add, R.gate_smul_q_of_const_on g (by simp +contextual),
      Aut.smul_flag_eq_self (y := w) (R.on_gate g) fun t => (m t).2]; simp
  have a := nearest R N T z; have b := nearest R N T fun ω => z (γ.1 ω)
  exact b.eq a.off (le_antisymm (by simpa only [e a.off, e b.off] using a.le b.off) (b.le a.off))

theorem d2_proj_le (s : DependsOn x S) (D : Disjoint S K.digits) (v : VariesOn N T.restrict fun ω => x ω + K.offset ω) (v' : VariesOn N T.restrict z)
    (e : ∀ ω, dist (z ω) (x ω + K.offset ω) ≤ ε) : d2 (proj R N T fun ω => x ω + K.offset ω) (proj R N T z) ≤ err N K ε :=
  ((nearest ..).d2_le (nearest ..)).trans <| R.readings.d2_pair_le_of_rare (v.reads (.digits T)) (v'.reads (.digits T)) (by simp)
    (unif_lead_ne K _ ⟨S, s⟩ (s.mono (Finset.disjoint_coe.2 D).subset_compl_right) e)

variable (h : IsVariable N x) (s : DependsOn x S) (D : Disjoint S K.digits)
include h s D

theorem reads_seen : Reads (fun ω => (K.digits.restrict ω, lead (ℓ ^ N) (x ω + K.offset ω))) (K.digits.card + N) :=
  (varies h s D K.dependsOn_offset).reads (.digits _)

theorem on_seen : (seen R N K.digits fun ω => x ω + K.offset ω).In (On (R.site '' (S ∪ K.digits)) ·) :=
  R.on_flag (reads_seen h s D) (dependsOn_add s K.dependsOn_offset)

theorem on_cut : (cut R N K x).In (On (R.site '' S) ·) := fun t =>
  On.mono (On.inter (S := R.site '' (S ∪ K.digits)) ((nearest ..).sites (on_seen R h s D) (image_mono subset_union_right) (to_countable _) t)
    ((nearest ..).off t).2) (by grind)

theorem seen_add (r : Reads k n) (t : DependsOn k T) (d : Disjoint (S ∪ K.digits : Set Digit) T) :
    ∃ m, let y ω := ((K.digits.restrict ω, lead (ℓ ^ N) (x ω + K.offset ω)), k ω)
      Reads y m ∧ R.flag y = seen R N K.digits (fun ω => x ω + K.offset ω) + R.flag k :=
  have p := (reads_seen h s D).pair r (dependsOn_add s K.dependsOn_offset) (t.mono d.subset_compl_left)
  ⟨_, p, (R.flag_indep (reads_seen h s D) r p).1⟩

theorem d2_cut_proj (a : Disjoint S T) (b : Disjoint K.digits T) (t : DependsOn f T) :
    d2 (cut R N K x) (proj R N (K.digits ∪ T) fun ω => x ω + (K.offset ω + f ω)) ≤ err N K K.U⁻¹ := by
  have d : Disjoint (S ∪ K.digits : Set Digit) T := by simp [a, b]
  have v {f} := varies (T := K.digits ∪ T) (f := f) h s (by simp [D, a])
  have n := (nearest ..).add_idle (on_seen R h s D) (image_mono subset_union_right) (to_countable _) (on_ones R T) (R.disjoint_sites d)
  obtain ⟨_, -, e⟩ := seen_add R h s D (.digits T) (dependsOn_digits T) d
  rw [← image_union, ← Finset.coe_union, ← R.q_add, ← ones_union b, ← R.flag_digits T, ← e,
    R.flag_congr (k' := fun ω => ((K.digits ∪ T).restrict ω, lead (ℓ ^ N) (x ω + K.offset ω))) (by simp [restrict_eq_iff_eqOn]; tauto)] at n
  choose j near using Motives.Digit.exists_round (ℓ ^ K.digits.card)
  obtain ⟨δ, g, w, e⟩ := K.exists_add (dependsOn_map t (-j ·)) b.symm
  have u := v (f := fun ω => K.offset ω + f ω) (by simpa using dependsOn_map (dependsOn_union K.dependsOn_offset t) fun a => a.1 + a.2)
  rw [cut, n.unique (nearest ..), ← proj_gate R u (g.mono (by simp))]
  refine d2_proj_le R s D (v (K.dependsOn_offset.mono (by simp))) ((u.comp δ).of_factors fun _ _ => ?_) fun ω => ?_
  · simp only [restrict_eq_iff_eqOn]; exact (g.mono (by simp)).eqOn.1
  rw [e, s fun i m => w ω i (Finset.disjoint_left.1 D m), t fun i m => w ω i (Finset.disjoint_right.1 b m)]
  simpa [add_assoc, Control.U, dist_eq_norm_neg_add] using (dist_comm ..).trans_le (near (f ω))

theorem d2_cut_cut (a : Disjoint S K'.digits) (b : Disjoint K.digits K'.digits) : d2 (cut R N K x) (cut R N K' x) ≤ err N K K.U⁻¹ + err N K' K'.U⁻¹ := by
  grw [← d2_cut_proj R h s D a b K'.dependsOn_offset, ← d2_cut_proj R h s a D b.symm K.dependsOn_offset, d2_comm (cut R N K' x)]
  simpa only [Finset.union_comm K'.digits, add_comm (K'.offset _)] using d2_triangle ..

theorem mean_cut : (cut R N K x).mean = 0 := by simpa [cut] using (nearest R ..).mean_eq.symm.trans (R.mean_flag (reads_seen h s D))

theorem gate_cut (g : GateOn S γ.1) : R.gate γ • cut R N K x = cut R N K (x ∘ γ⁻¹.1) := by
  have d := Finset.disjoint_coe.2 D
  have g' : GateOn S γ⁻¹.1 := g.inv
  have l := (R.disjoint_sites d).subset_compl_right
  have e := seen_gate R (γ := γ⁻¹) (varies h s D K.dependsOn_offset) (by simp only [g'.fix (dependsOn_digits _) d.symm, implies_true])
  simp only [inv_inv, g'.fix K.dependsOn_offset d.symm] at e
  have n := e ▸ (nearest R ..).aut (On.mono (R.on_gate g) l) (map_inv R.gate γ ▸ On.mono (R.on_gate g') l)
  exact n.unique (nearest ..)

theorem cut_near : d2 (cut R N K x) (R.flag fun ω => lead (ℓ ^ N) (x ω)) ≤ 2 * √2 := by
  have v : VariesOn N K.digits.restrict x := by simpa using varies (f := 0) h s D fun _ _ _ => rfl
  have o : (1 : ℝ) < ℓ := mod_cast l.out
  refine ((nearest ..).d2_le (.self (on_ones R _) fun t =>
    ⟨R.neutral_flag h.reads_lead t, On.compl (R.on_flag h.reads_lead (dependsOn_map s _) t) (R.disjoint_sites (mod_cast D.symm))⟩)).trans ?_
  rw [add_comm, ← R.flag_digits, ← (v.flag _ (.digits _)).1]
  refine (R.d2_flag_le_of_carry (reads_seen h s D) (v.reads (.digits _)) (fun ω => carry_mem (ℓ ^ N) (x ω) (K.offset ω)) fun a b e => ?_).trans ?_
  · rw [Prod.mk.injEq] at e; simp [e, K.dependsOn_offset (restrict_eq_iff_eqOn.1 e.1)]
  gcongr; linarith [Real.logb_self_eq_one o, Real.logb_le_logb_of_le o (x := ({0, 1} : Finset (ZMod (ℓ ^ N))).card) (y := ℓ) (by simp)
    (mod_cast Finset.card_le_two.trans l.out)]

theorem cost_cut {φ} (Y : IsYoung φ) : cost φ (cut R N K x) 0 ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 N := by
  have v := varies h s D K.dependsOn_offset
  grw [cut, (nearest ..).cost_le Y, ← R.law_flag v.reads_lead, ← cost_differenceMean_zero _ Y.continuous.measurable, ← Y.cost_differenceMean_add_le _ 0 (R.q (ones K.digits)),
    seen, (v.flag _ (.digits _)).1]
  simp [add_comm]

theorem d2_cut_le (h' : IsVariable N x') (s' : DependsOn x' S) (e : ∀ ω, dist (x ω) (x' ω) ≤ ε) : d2 (cut R N K x) (cut R N K x') ≤ err N K ε :=
  d2_proj_le R s D (varies h s D K.dependsOn_offset) (varies h' s' D K.dependsOn_offset) (by simpa [dist_comm] using e)

theorem pair_cut_nonneg (r : Reads k n) (t : DependsOn k S) (v : VariesOn N k x) : 0 ≤ pair (cut R N K x) (R.flag k) := by
  have d := Finset.disjoint_coe.2 D
  have m : (R.flag k).In (Off (R.site '' K.digits)) := fun u => ⟨R.neutral_flag r u, On.compl (R.on_flag r t u) (R.disjoint_sites d.symm)⟩
  have n := nearest R N K.digits fun ω => x ω + K.offset ω
  have p := (varies_pair v t s D K.dependsOn_offset).reads ((Reads.digits _).pair r (dependsOn_digits _) (t.mono d.subset_compl_right))
  rw [add_right_comm] at p
  simpa [cut, seen, (factors_off _).pair_add_left n.off n.on m, (R.flag_indep (reads_seen h s D) r (p.congr (by simp; tauto))).2] using n.le_pair m

theorem carry_cut {f : α → UnitAddCircle} (r : Reads k n) (t : DependsOn k T) (a : Disjoint S T) (b : Disjoint T K.digits) (g : GateOn V γ.1)
    (c : Disjoint V K.digits) (H : ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) (fine : ∀ ω, ∃ j : ZMod (ℓ ^ K.digits.card), j.toAddCircle = f (k ω)) :
    R.gate γ • (cut R N K x + R.flag k) = cut R N K x + R.flag k := by
  have d : Disjoint (S ∪ K.digits : Set Digit) T := by simp [a, b.symm]
  replace c := Finset.disjoint_coe.2 c
  have l := (R.disjoint_sites c).subset_compl_right
  obtain ⟨δ, G, w, e⟩ := K.exists_add (dependsOn_map t fun a => invFun ZMod.toAddCircle (f a)) b
  simp only [invFun_eq (fine _)] at e
  have dx ω := s fun i m => w ω i (Finset.disjoint_left.1 D m)
  have dk ω := t fun i m => w ω i (Finset.disjoint_left.1 b m)
  have o (a b) : K.digits.restrict a = K.digits.restrict b ↔ K.offset a = K.offset b := restrict_eq_iff_eqOn.trans K.offset_eq.symm
  have n := (nearest ..).add (on_seen R h s D) (image_mono subset_union_right) (to_countable _)
    (fun u => ⟨R.neutral_flag r u, On.compl (R.on_flag r t u) (R.disjoint_sites d)⟩) (R.mean_flag r)
  have fix : R.gate δ⁻¹ • (cut R N K x + R.flag k + R.q (ones K.digits)) = cut R N K x + R.flag k + R.q (ones K.digits) := by
    have p := r.pair (.digits K.digits) t ((dependsOn_digits _).mono (Finset.disjoint_coe.2 b).subset_compl_left)
    have d : Disjoint (S : Set Digit) (T ∪ K.digits) := by simp [a, D]
    rw [← R.flag_digits, (R.factors d).add_assoc (on_cut R h s D) (R.on_flag r (t.mono (by simp))) (R.on_flag (.digits _) ((dependsOn_digits _).mono (by simp))),
      ← (R.flag_indep r (.digits _) p).1, aut_add, R.gate_eq_self (γ := δ⁻¹) G.inv (on_cut R h s D) d, ← R.flag_comp_eq_gate_inv_smul p]
    exact congrArg _ (R.flag_congr (by simp +contextual [dk, o, e]))
  obtain ⟨_, p, y⟩ := seen_add R h s D r t d
  rw [← y] at n
  refine (inv_smul_eq_iff.1 <| (n.aut (map_inv R.gate γ ▸ On.mono (R.on_gate (γ := γ⁻¹) g.inv) l) (On.mono (R.on_gate g) l)).eq n.off ?_).symm
  conv_rhs => rw [← d2_aut (R.gate γ), aut_add, smul_inv_smul, smul_inv_smul, R.gate_eq_self g (on_ones R _) c.symm, ← d2_aut (R.gate δ⁻¹)]
  refine congrArg₂ _ ?_ fix.symm
  rw [← map_inv, ← R.flag_comp_eq_gate_inv_smul p, ← R.flag_comp_eq_gate_inv_smul p]
  exact R.flag_congr (by simp +contextual [H, dk, dx, o, e, g.fix K.dependsOn_offset c.symm, add_assoc, add_comm (f _)])

end GaussianFoundations.SlidingFunctions.Projection
end
end

-- SlidingFunctions/Digits/LeadingDigits/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology MeasureTheory ProbabilityTheory
variable {L : Lin} [World L] {ℓ N : ℕ} {x : State ℓ → UnitAddCircle}

namespace Projection
variable (R : Digits L ℓ)

def fine (ℓ : ℕ) : Filter (Control ℓ Digit) := comap (fun K => K.digits.card) atTop ⊓ comap (fun K => (K.digits : Set Digit)) cofinite.smallSets

theorem tendsto_card : Tendsto (fun K => K.digits.card) (fine ℓ) atTop := tendsto_inf_left tendsto_comap

theorem avoids (S : Finset Digit) : ∀ᶠ K in fine ℓ, Disjoint S K.digits :=
  ((tendsto_inf_right tendsto_comap).eventually (eventually_smallSets_subset.2 S.finite_toSet.compl_mem_cofinite)).mono
    fun _ h => Finset.disjoint_right.2 h

instance : (fine ℓ).NeBot := ((atTop_basis.comap _).inf (hasBasis_cofinite.smallSets.comap _)).neBot_iff.2 fun {a} h => by
  obtain ⟨T, s, c⟩ := h.2.infinite_compl.exists_subset_card_eq a.1
  obtain ⟨K, rfl⟩ := Control.exists_digits (ℓ := ℓ) T
  exact ⟨K, c.ge, s⟩

variable [l : Fact (1 < ℓ)]

open Classical in
def limit (N : ℕ) (x : State ℓ → UnitAddCircle) : L.SubspaceFlag :=
  if IsVariable N x then (@limUnder _ _ _ ⟨⟨0⟩⟩ (fine ℓ) fun K => Sq.mk (cut R N K x)).1 else 0

theorem limit_eq_zero (h : ¬IsVariable N x) : limit R N x = 0 := by simp [limit, h]

theorem tendsto_mesh : Tendsto (fun K => K.U⁻¹) (fine ℓ) (𝓝 0) :=
  ((tendsto_pow_atTop_atTop_of_one_lt (r := (ℓ : ℝ)) (mod_cast l.out)).comp tendsto_card).inv_tendsto_atTop

theorem tendsto_err (N : ℕ) {e : Control ℓ Digit → ℝ} {ε} (t : Tendsto e (fine ℓ) (𝓝 ε)) :
    Tendsto (fun K => err N K (e K)) (fine ℓ) (𝓝 (2 * √(N + 6) * (4 * (ε * ℓ ^ N)) ^ (3⁻¹ : ℝ))) := by
  rw [show 4 * (ε * ℓ ^ N) = 2 * ((ℓ ^ N : ℕ) * (2 * ε + 0)) by push_cast; ring]
  exact (((((t.const_mul _).add tendsto_mesh).const_mul _).const_mul _).rpow_const (by simp)).const_mul _

theorem converges (h : IsVariable N x) : Converges (cut R N · x) (fine ℓ) (limit R N x) := by
  obtain ⟨S, s⟩ := h.2
  simp only [limit, h, ite_true, converges_iff]
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε p => ?_⟩))
  have e := (avoids S).and ((tendsto_err (ℓ := ℓ) N tendsto_mesh).eventually_lt_const (u := ε / 4) (by simpa))
  obtain ⟨K, d, b⟩ := e.exists
  refine ⟨{y | dist (Sq.mk (cut R N K x)) y < ε / 2}, (e.and (avoids K.digits)).mono fun _ a => ?_, fun y a z b => ?_⟩
  · exact (d2_cut_cut R h s d a.1.1 a.2).trans_lt ((add_lt_add b a.1.2).trans_eq (show ε / 4 + ε / 4 = ε / 2 by ring))
  · linarith [a.out, b.out, dist_triangle_left y z ⟨cut R N K x⟩]

open Classical in
theorem limit_in {P} (lat : IsLat P) (cl : IsClosed {X | P X}) (H : IsVariable N x → ∀ᶠ K in fine ℓ, (cut R N K x).In P) :
    ((√N)⁻¹ • limit R N x).In P :=
  In.smul (if h : IsVariable N x then (converges R h).isIn cl (H h) else limit_eq_zero R h ▸ lat.zero) lat _

def printed : Lead R where
  flag N x := (√N)⁻¹ • limit R N x
  neutral N x := limit_in R (isLat_class _) (closed_neutral _) fun _ => .of_forall fun _ t => ((nearest ..).off t).1
  mean_eq N x := by
    by_cases h : IsVariable N x; swap; · simp [limit_eq_zero R h]
    obtain ⟨S, s⟩ := h.2
    rw [mean_smul _ (by positivity),
      tendsto_nhds_unique_of_eventuallyEq (converges R h).mean tendsto_const_nhds ((avoids S).mono fun _ => mean_cut R h s), mul_zero]
  on N x S d := limit_in R (isLat_class _) (On.closed _ _) fun h =>
    let ⟨T, l, s⟩ := h.2.exists_subset d; (avoids T).mono fun _ D t => On.mono (on_cut R h s D t) (image_mono l)
  gate N γ x := by
    rw [aut_smul]; congr 1
    by_cases h : IsVariable N x; swap
    · rw [limit_eq_zero R h, limit_eq_zero R fun v => h (by simpa using v.comp γ), aut_zero]
    obtain ⟨S, s, g⟩ := h.2.exists_dependsOn_and_gateOn γ
    refine Converges.unique (Tendsto.congr' ?_ ((converges R h).aut (R.gate γ))) (converges R (x := x ∘ γ⁻¹.1) (h.comp γ⁻¹))
    filter_upwards [avoids S] with K D; rw [gate_cut R h s D g]
  C := 2 * √7 * 4 ^ (3⁻¹ : ℝ)
  C_pos := by positivity
  near {N x} h := by
    obtain ⟨S, s⟩ := h.2
    grw [d2_smul _ _ (by positivity), le_of_tendsto ((converges R h).d2 (.const _)) ((avoids S).mono fun _ => cut_near R h s), inv_mul_eq_div,
      ← Real.one_le_rpow (x := 4) (by simp) (by simp), mul_one]
    gcongr; norm_num
  moment N x φ Y := by
    have m := Y.continuous.measurable
    rw [← cost_differenceMean_zero _ m]
    by_cases h : IsVariable N x; swap; · simp [limit_eq_zero R h, Y.cost_diffMean_self]
    obtain ⟨S, s⟩ := h.2
    have g : gaussianReal 0 1 = (gaussianReal 0 N).map ((√N)⁻¹ * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp [h.pos.ne']
    rw [← Flag.smul_zero (√N)⁻¹, cost_differenceMean_smul _ _ m (by positivity), g, lintegral_map (by fun_prop) (by fun_prop)]
    exact (Y.mul _).cost_diffMean_le_of_tendsto (converges R h).tendsto tendsto_const_nhds ((avoids S).mono fun _ D => cost_cut R h s D (Y.mul _))
  d2_le {N x x' ε} h h' e := by
    obtain ⟨S, s⟩ := h.2.pair h'.2
    have o : (1 : ℝ) ≤ N := mod_cast h.pos
    have q : (0 : ℝ) < ℓ ^ N := mod_cast NeZero.pos _
    have p : 0 ≤ ε := by simpa [le_div_iff₀ q] using dist_nonneg.trans (e 0)
    grw [d2_smul _ _ (by positivity), le_of_tendsto_of_tendsto ((converges R h).d2 (converges R h')) (tendsto_err N tendsto_const_nhds)
      ((avoids S).mono fun _ D => d2_cut_le R h (dependsOn_map s Prod.fst) D h' (dependsOn_map s Prod.snd) e), div_mul_cancel₀ _ q.ne',
      show (N + 6 : ℝ) ≤ 7 * N by linarith, Real.mul_rpow (by simp) p, Real.sqrt_mul (by simp)]
    apply le_of_eq; field_simp
  pair_nonneg {α k N n x} r h := by
    obtain ⟨S, s⟩ := r.1.pair h.2
    rw [pair_smul_left _ _ (by positivity)]
    exact mul_nonneg (by positivity) <| ge_of_tendsto ((converges R h.isVariable).pair (.const _)) <|
      (avoids S).mono fun _ D => pair_cut_nonneg R h.isVariable (dependsOn_map s Prod.snd) D r (dependsOn_map s Prod.fst) h
  carry {α k N n x U γ} f t r h s d H le := by
    obtain ⟨⟨S, a, s⟩, T, b, d⟩ := And.intro (h.2.exists_subset s) (r.1.exists_subset d)
    obtain ⟨⟨V, g⟩, m, M⟩ := And.intro (Gate.exists_finset γ) (exists_torsion r h.2 H)
    have D := disjoint_compl_right.mono a b
    have C := (converges R h).add (.const (R.flag k))
    have e : R.gate γ • (limit R N x + R.flag k) = limit R N x + R.flag k := Converges.unique (Tendsto.congr' (by
      filter_upwards [avoids S, avoids T, avoids V, tendsto_card.eventually_ge_atTop m] with K u v w l
      rw [carry_cut R h s u r d (mod_cast D) v g w H (M _ l)]) (C.aut (R.gate γ))) C
    obtain ⟨t, p, rfl⟩ := exists_nonneg_add_of_le le
    have o := (R.on_flag r d).smul (isLat_class _)
    rw [Flag.add_smul _ (by positivity) p, ← (R.factors D).add_assoc
      (limit_in R (isLat_class _) (On.closed _ _) fun _ => (avoids S).mono fun _ => on_cut R h s) (o _) (o _), ← Flag.smul_add _ _ (by positivity),
      aut_add, aut_smul, e, aut_smul, R.gate_smul_flag_of_reads r]
    congr; exact funext (γ.1.surjective.forall.2 (by simp [H]))

end Projection

theorem Digits.nonempty_lead [Fact (1 < ℓ)] (R : Digits L ℓ) : Nonempty (Lead R) := ⟨Projection.printed R⟩

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/EllipticCurves/Haar.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Matrix MeasureTheory
open Complex (I exp)

local instance instIsTopologicalGroupSubtypeMatrixFinOfNatNatComplexMemSubmonoidSpecialUnitaryGroup : IsTopologicalGroup (specialUnitaryGroup (Fin 2) ℂ) where
  continuous_inv := continuous_subtype_val.star.subtype_mk _

local instance instCompactSpaceSubtypeMatrixFinOfNatNatComplexMemSubmonoidSpecialUnitaryGroup : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) := by
  have : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A.det = 1} := isClosed_eq (by fun_prop) continuous_const
  have : IsClosed ((specialUnitaryGroup (Fin 2) ℂ) : Set (Matrix (Fin 2) (Fin 2) ℂ)) := isClosed_unitary.inter this
  exact isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset this
    fun _ m _ _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary m.1 ..)

theorem period_unitary : HasPeriod ((specialUnitaryGroup (Fin 2) ℂ)).subtype 0 := by
  have mem {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) : !![a, b; -star b, star a] ∈ (specialUnitaryGroup (Fin 2) ℂ) := by
    replace h := congrArg Complex.ofReal h
    simp only [Complex.ofReal_add, ← Complex.mul_conj, Complex.ofReal_one] at h
    refine ⟨mem_unitaryGroup_iff.2 ?_, by simpa⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, -cons_mul] <;> grind
  obtain ⟨d, -, P⟩ := exists_period (ρ := ((specialUnitaryGroup (Fin 2) ℂ)).subtype) (g := ⟨_, mem (a := exp I) (b := 0) (by simp [Complex.normSq_eq_norm_sq, Complex.norm_exp])⟩)
    (α := exp I) (β := exp (-I)) (by simp [← Complex.exp_conj]) (by simp [← Complex.exp_conj]) fun j l e => by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at e
      obtain ⟨n, e⟩ := e
      replace e : n * Real.pi = j := by have := congrArg Complex.im e; simp at this; linarith
      exact (irrational_pi.intCast_mul (m := n) (by rintro rfl; simp [eq_comm, l.ne'] at e)).ne_nat j e
  obtain rfl : d = 0 := by_contra fun n => by
    have := P.linked (σ := ⟨_, mem (a := ⟨3 / 5, 4 / 5⟩) (b := 0) (by norm_num)⟩) (τ := ⟨_, mem (a := ⟨3 / 5, 0⟩) (b := ⟨4 / 5, 0⟩) (by norm_num)⟩) n
    norm_num [Linked, Complex.ext_iff, sq] at this
  exact P

def unitaryAngle (g : (specialUnitaryGroup (Fin 2) ℂ)) : ℝ := .arccos (g.1.trace.re / 2)

theorem character_unitary (n) (g : (specialUnitaryGroup (Fin 2) ℂ)) : character n (unitaryAngle g) = (sym n g.1).trace.re := by
  have real : star (g.1 0 0) = g.1 1 1 := by
    simpa [adjugate_fin_two] using congrFun₂ (left_inv_eq_right_inv g.2.1.1 (c := g.1.adjugate) (by rw [mul_adjugate, show g.1.det = 1 from g.2.2, one_smul])) 0 0
  have le := abs_le.1 ((Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary g.2.1 0 0))
  have cos : (unitaryAngle g).cos = (g.1 0 0).re := by simpa [unitaryAngle, trace_fin_two, ← real] using Real.cos_arccos le.1 le.2
  rw [trace_sym (α := exp (unitaryAngle g * I)) (β := exp (-unitaryAngle g * I))
    (by rw [← Complex.two_cos, ← Complex.ofReal_cos, cos]; simp [trace_fin_two, ← real, Complex.add_conj]) (g.2.2.trans (by simp [← Complex.exp_add])),
    character, Finset.sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub i.is_le, ← Complex.exp_ofReal_mul_I_re]
  push_cast; ring_nf

theorem exists_haar [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] : ∃ ν : Measure (specialUnitaryGroup (Fin 2) ℂ), ν.IsHaarMeasure ∧ HasMoments (ν.map fun g => .arccos (g.1.trace.re / 2)) 0 := by
  let ν : Measure (specialUnitaryGroup (Fin 2) ℂ) := .haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have m : AEMeasurable unitaryAngle ν := Continuous.aemeasurable (by unfold unitaryAngle; fun_prop)
  refine ⟨ν, inferInstance, (ae_map_iff m measurableSet_Icc).2 (.of_forall fun _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩), fun n =>
    (integral_map m (by (have fRule := @continuous_character; fun_prop))).trans ?_⟩
  let T : C((specialUnitaryGroup (Fin 2) ℂ), ℂ) := ⟨fun g => (sym n g.1).trace, (continuous_sym.comp continuous_subtype_val).matrix_trace⟩
  have int (f : C((specialUnitaryGroup (Fin 2) ℂ), ℂ)) : Integrable f ν := f.2.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [character_unitary]
  suffices ∫ g, T g ∂ν = if 0 ∣ n then 1 else 0 from (integral_re (int T)).trans (by rw [this]; split_ifs <;> rfl)
  obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
  · obtain ⟨J, hJ⟩ := (ContinuousMap.coeFnLinearMap (α := (specialUnitaryGroup (Fin 2) ℂ)) (M := ℂ) ℂ).dualMap_surjective_of_injective DFunLike.coe_injective
      ⟨⟨fun f => ∫ g, f g ∂ν, fun _ _ => integral_add (int _) (int _)⟩, fun c f => integral_const_mul c f⟩
    replace hJ (f : C((specialUnitaryGroup (Fin 2) ℂ), ℂ)) : J f = ∫ g, f g ∂ν := LinearMap.congr_fun hJ f
    have det (g) : (((specialUnitaryGroup (Fin 2) ℂ)).subtype g).det = 1 := g.2.2
    refine (period_unitary.mult (n := j) ⟨J, ?_, fun σ => ?_⟩).trans (by simp) <;> simp only [det, one_pow, mul_one]
    · exact (hJ 1).trans (by simp)
    rw [← integral_mul_left_eq_self _ σ]
    refine .trans (congrArg J (funext fun g => ?_)) (hJ (T.comp (.mulLeft σ)))
    change (symHom (2 * j) (g.1 * σ.1)).trace = (symHom (2 * j) (σ.1 * g.1)).trace
    rw [map_mul, map_mul, trace_mul_comm]
  · rw [ite_eq_right (by simp), ← CharZero.neg_eq_self_iff, ← integral_neg]
    refine .trans (congrArg _ (funext fun g => ?_)) (integral_mul_left_eq_self T ⟨-1, by simp [mem_unitaryGroup_iff], by simp [det_neg]⟩)
    have : symHom (2 * j + 1) (-1 : Matrix _ _ ℂ) = -1 := by
      rw [← diagonal_one, ← diagonal_one, diagonal_neg, diagonal_neg]
      exact (sym_diagonal _).trans (congrArg _ (funext fun i => (pow_sub_mul_pow _ i.is_le).trans (Odd.neg_one_pow ⟨j, rfl⟩)))
    change -(symHom (2 * j + 1) g.1).trace = (symHom (2 * j + 1) (-1 * g.1)).trace
    rw [map_mul, this, neg_one_mul, trace_neg]

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- Laurent/OperatorCorrespondence/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function
open Galois (SubField SitedFieldEmbedding turn mem_turn)
variable {L L' : Lin} {ι : Type} [Finite ι] {S : Set Site}

theorem exists_unit_fun {M : Type} {p : (Unit → M) → Prop} : (∃ v, p v) ↔ ∃ a, p fun _ => a := ⟨fun ⟨v, h⟩ => ⟨v (), h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩
theorem unit_fun_eq {M : Type} {v w : Unit → M} : v = w ↔ v () = w () := funext_iff.trans Unique.forall_iff

namespace Op
variable {x y e f θ : Op L} {a b : L.M} {v : Unit → L.M} {X Y : L.Sub Unit}

instance : AddMonoidHomClass (Op L) L.M L.M := { map_add := fun x => map_add x.1, map_zero := fun x => map_zero x.1 }

theorem ext (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h
@[simp] theorem zero_apply : (0 : Op L) a = 0 := rfl
@[simp] theorem one_apply : (1 : Op L) a = a := rfl
@[simp] theorem add_apply : (x + y) a = x a + y a := rfl
@[simp] theorem neg_apply : (-x) a = -x a := rfl
@[simp] theorem sub_apply : (x - y) a = x a - y a := rfl
@[simp] theorem mul_apply : (x * y) a = x (y a) := rfl
@[simp] theorem intCast_apply (n : ℤ) : (n : Op L) a = n • a := rfl
@[simp] theorem sum_apply {α : Type*} (s : Finset α) (x : α → Op L) : (∑ i ∈ s, x i) a = ∑ i ∈ s, x i a :=
  map_sum (AddMonoidHom.mk' (fun x : Op L => x a) fun _ _ => rfl) ..

theorem eq_of_graph_le (h : x.graph ≤ y.graph) : x = y := ext fun a => (rel_graph.1 (rel_le_iff.1 h (fun _ => a) (fun _ => x a) (by simp))).symm
@[simp] theorem graph_inj : x.graph = y.graph ↔ x = y := ⟨fun h => eq_of_graph_le h.le, congrArg _⟩
@[simp] theorem graph_fst : x.graph.map .fst = ⊤ := (exists_graph.1 ⟨x, rfl⟩).1
@[simp] theorem graph_inr : x.graph.comap .inr = ⊥ := (exists_graph.1 ⟨x, rfl⟩).2
theorem graph_one : (1 : Op L).graph = relOfMat 1 := rel_ext (by simp [unit_fun_eq])
theorem graph_mul : (x * y).graph = x.graph.relComp y.graph := rel_ext (by simp [exists_unit_fun])

theorem graph_add : (x + y).graph = (relOfMat (.fst + .snd)).relComp ((x.graph.relProd y.graph).relComp (relOfMat (.pair 1 1))) :=
  rel_ext fun v w => by
    simp only [rel_relComp, rel_relOfMat, exists_eq_left']; simp [unit_fun_eq]
    exact ⟨fun h => ⟨Sum.elim (x ∘ v) (y ∘ v), by simpa⟩, by grind⟩

def ker (x : Op L) : L.Sub Unit := x.graph.comap .inl

@[simp] theorem mem_range : v ∈ x.range ↔ ∃ a, x a = v () := mem_map_snd.trans (by simp [exists_unit_fun])
@[simp] theorem mem_ker : v ∈ x.ker ↔ x (v ()) = 0 := by simp [ker, ← relPreimage_bot]
@[simp] theorem range_map (φ : Hom L L') : (x.map φ).range = φ x.range := by simp [range]
@[simp] theorem ker_map (φ : Hom L L') : (x.map φ).ker = φ x.ker := by simp [ker]
@[simp] theorem range_one : (1 : Op L).range = ⊤ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
@[simp] theorem range_zero : (0 : Op L).range = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [unit_fun_eq, eq_comm]
theorem range_mul_le : (x * y).range ≤ x.range := fun _ h => let ⟨_, e⟩ := mem_range.1 h; mem_range.2 ⟨_, e⟩

theorem range_add_le : (x + y).range ≤ x.range ⊔ y.range := fun _ h =>
  let ⟨a, e⟩ := mem_range.1 h; mem_sup.2 ⟨fun _ => x a, by simp, fun _ => y a, by simp, unit_fun_eq.2 e⟩

theorem range_eq_top : x.range = ⊤ ↔ Surjective x :=
  ⟨fun h b => mem_range (v := fun _ => b).1 (by simp [h]), fun h => top_unique fun _ _ => mem_range.2 (h _)⟩

theorem ker_eq_bot : x.ker = ⊥ ↔ Injective x := by
  simp only [injective_iff_map_eq_zero', SetLike.ext_iff, mem_ker, mem_bot, unit_fun_eq]; exact ⟨fun h a => h fun _ => a, fun h _ => h _⟩

def mapHom (φ : Hom L L') : Op L →+* Op L' :=
  .mk' ⟨⟨map φ, graph_inj.1 (by simp [graph_one])⟩, fun _ _ => graph_inj.1 (by simp [graph_mul])⟩ fun _ _ => graph_inj.1 (by simp [graph_add])

@[simp] theorem mapHom_apply (φ : Hom L L') : mapHom φ x = x.map φ := rfl

theorem idem_apply (i : e * e = e) : e (e a) = e a := DFunLike.congr_fun i a
theorem mem_range_idem (i : e * e = e) : v ∈ e.range ↔ e (v ()) = v () := mem_range.trans ⟨fun ⟨_, h⟩ => h ▸ idem_apply i, fun h => ⟨_, h⟩⟩
theorem range_one_sub (i : e * e = e) : (1 - e).range = e.ker := by apply GaussianFoundations.Lin.Sub.ext; intro; rw [mem_range_idem (IsIdempotentElem.one_sub i)]; simp

theorem idem_ext (i : e * e = e) (j : f * f = f) (r : e.range ≤ f.range) (k : e.ker ≤ f.ker) : e = f := ext fun a => by
  have p := (mem_range_idem j).1 (@r (fun _ => e a) (by simp))
  simpa [p, sub_eq_zero] using @k (fun _ => e a - a) (by simp [idem_apply i])

theorem exists_proj (h : IsCompl X Y) : ∃ e : Op L, e * e = e ∧ e.range = X ∧ e.ker = Y := by
  obtain ⟨e, g⟩ := (exists_graph (Γ := X.comap .snd ⊓ Y.comap (.fst - .snd))).2
    ⟨top_unique fun v _ => mem_map_fst.2 (by simpa [Lin.Sub.Rel, Pi.sub_def] using mem_sup_iff_sub.1 (h.sup_eq_top.ge (mem_top (x := v)))),
      by rw [← h.inf_eq_bot]; apply GaussianFoundations.Lin.Sub.ext; intro; simp [Pi.sub_def]⟩
  have k (v w : Unit → L.M) : e (v ()) = w () ↔ w ∈ X ∧ v - w ∈ Y := by rw [← rel_graph, g]; simp [Lin.Sub.Rel]
  have i : e * e = e := ext fun a => (k (fun _ => e a) fun _ => e a).2 ⟨((k (fun _ => a) _).1 rfl).1, by simp⟩
  exact ⟨e, i, by apply GaussianFoundations.Lin.Sub.ext; intro v; rw [mem_range_idem i]; simp [k], by apply GaussianFoundations.Lin.Sub.ext; intro v; simpa using k v 0⟩

theorem range_add (i : e * e = e) (j : f * f = f) (p : e * f = 0) (q : f * e = 0) : (e + f).range = e.range ⊔ f.range :=
  range_add_le.antisymm (sup_le (by simpa [add_mul, *] using range_mul_le (x := e + f) (y := e)) (by simpa [add_mul, *] using range_mul_le (x := e + f) (y := f)))

theorem isUnit_iff_bijective : IsUnit x ↔ Bijective x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, p, q⟩ := isUnit_iff_exists.1 h
    exact bijective_iff_has_inverse.2 ⟨y, DFunLike.congr_fun q, DFunLike.congr_fun p⟩
  obtain ⟨y, g⟩ := (exists_graph (Γ := x.graph.relSymm)).2
    ⟨by rw [← relPreimage_top, relPreimage_relSymm, relImage_top]; exact range_eq_top.2 h.2,
      by rw [← relImage_bot, relImage_relSymm, relPreimage_bot]; exact ker_eq_bot.2 h.1⟩
  have k a b : y a = b ↔ x b = a := by simpa using congrArg (·.Rel (fun _ => a) fun _ => b) g
  exact ⟨⟨x, y, ext fun a => (k ..).1 rfl, ext fun a => (k ..).2 rfl⟩, rfl⟩

theorem isPacking_iff {Θ : L.Sub (Unit ⊕ Unit)} :
    IsPacking Θ ↔ (∃ Q : L.Sub Unit, Θ.map .fst = Q.pow Unit) ∧ Θ.map .snd = ⊤ ∧ Θ.comap .inr = ⊥ ∧ Θ.comap .inl = ⊥ := by
  have a : Θ ⊓ .ker .fst = (Θ.comap .inr).map .inr := by rw [map_comap_eq, map_inr, Lin.Sub.ker, comap_fst, inf_comm]
  have b : Θ ⊓ .ker .snd = (Θ.comap .inl).map .inl := by rw [map_comap_eq, map_inl, Lin.Sub.ker, comap_snd, inf_comm]
  refine Iff.trans (b := _ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩ ?_
  simp only [a, b, map_inl, map_inr, ← prod_bot, Lin.Sub.prod_inj, true_and, and_true]

@[simp] theorem isPacking_graph : IsPacking x.graph ↔ IsUnit x := by
  simp [isUnit_iff_bijective, Bijective, ← ker_eq_bot, ← range_eq_top, isPacking_iff, range, ker, and_comm]

theorem exists_unit [Ranked L] {Θ : L.Sub (Unit ⊕ Unit)} (h : IsPacking Θ) : ∃ θ : Op L, IsUnit θ ∧ θ.graph = Θ := by
  obtain ⟨θ, rfl⟩ := exists_graph.2 ⟨h.packs.map_fst.trans (rk_eq_card.1 (by simp [h.rk_base])), (isPacking_iff.1 h).2.2.1⟩
  exact ⟨θ, isPacking_graph.1 h, rfl⟩

theorem mem_turn_graph {X : L.Sub ι} {w} : w ∈ turn θ.graph X ↔ ∃ v ∈ X, (fun i => θ (v i)) = w := by
  simp only [mem_turn, funext_iff]; congr! 4; exact rel_graph

theorem turn_eq_iff (u : IsUnit θ) {X Y : L.Sub ι} : turn θ.graph X = Y ↔ ∀ v, (fun i => θ (v i)) ∈ Y ↔ v ∈ X := by
  have b : Bijective fun (v : ι → L.M) i => θ (v i) := (isUnit_iff_bijective.1 u).comp_left
  rw [eq_comm, SetLike.ext_iff, b.2.forall]; simp [mem_turn_graph, b.1.eq_iff]

theorem apply_mem_turn (u : IsUnit θ) {X : L.Sub ι} {v : ι → L.M} : (fun i => θ (v i)) ∈ turn θ.graph X ↔ v ∈ X := (turn_eq_iff u).1 rfl v

theorem turn_graph (u : IsUnit θ) : turn θ.graph x.graph = y.graph ↔ θ * x = y * θ := by
  simp only [turn_eq_iff u, mem_iff_rel, rel_graph, DFunLike.ext_iff, mul_apply]
  exact ⟨fun h a => ((h (Sum.elim (fun _ => a) fun _ => x a)).2 rfl).symm, fun h v => by rw [← h, (isUnit_iff_bijective.1 u).1.eq_iff]⟩

def turnEmb [Tensor L] (u : IsUnit θ) : Emb L L :=
  have n {ι κ} (f : Mat ι κ) (v : ι → L.M) : f.app (fun i => θ (v i)) = fun k => θ (f.app v k) := funext (f.app_natural (θ : L.M →+ L.M) v)
  ⟨.mk' (turn θ.graph) (by simp [turn_eq_iff u, apply_mem_turn u]) (fun f X => by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_turn_graph, n])
    (by simp [turn_eq_iff u, apply_mem_turn u, n]), Galois.rk_turn (isPacking_graph.2 u)⟩

@[simp] theorem turnEmb_apply [Tensor L] (u : IsUnit θ) (X : L.Sub ι) : turnEmb u X = turn θ.graph X := rfl

section
variable [Ranked L]

@[simp] theorem rk_range : rk x.range = ‖x‖ := rfl
@[simp] theorem rk_graph : rk x.graph = 1 := by simp [← rk_map_fst_add x.graph]
@[simp] theorem rk_ker : rk x.ker = 1 - ‖x‖ := eq_sub_of_add_eq' ((rk_map_snd_add _).trans rk_graph)

theorem dist_graph : dist x.graph y.graph = 2 * ‖x - y‖ := by
  have := rk_map_fst_add (x.graph ⊓ y.graph)
  rw [show (x.graph ⊓ y.graph).map .fst = (x - y).ker by apply GaussianFoundations.Lin.Sub.ext; intro; rw [mem_map_fst]; simpa [exists_unit_fun, sub_eq_zero] using eq_comm,
    comap_inf, rk_inf_eq_dist x.graph] at this
  simp at this; linarith

end

section
variable [Sited L]

@[simp] theorem graph_smul (g : Sym) : (g • x).graph = perm g x.graph := graph_map ..
@[simp] theorem range_smul (g : Sym) : (g • x).range = perm g x.range := range_map _
@[simp] theorem ker_smul (g : Sym) : (g • x).ker = perm g x.ker := ker_map _

instance : MulSemiringAction Sym (Op L) where
  one_smul _ := graph_inj.1 (by simp)
  mul_smul _ _ _ := graph_inj.1 (by simp [perm_mul])
  smul_zero _ := map_zero (mapHom _)
  smul_add _ := map_add (mapHom _)
  smul_one _ := map_one (mapHom _)
  smul_mul _ := map_mul (mapHom _)

theorem lies_iff : Lies S x ↔ On S x.graph := by simp only [Lies, ← graph_inj, graph_smul]; rfl
theorem apart_iff : Apart x y ↔ Indep x.graph y.graph := by simp only [Laurent.Apart, lies_iff, Indep]
instance : Nominal (Op L) := ⟨fun _ => lies_iff.2 (on_univ _)⟩

end

variable [Tensor L]

theorem apply_mem {X : L.Sub ι} (i : Indep X x.graph) {v} (h : v ∈ X) : (fun i => x (v i)) ∈ X := by
  obtain ⟨w, m, e⟩ := mem_map.1 ((tens_map i .fst).le (show (fun p => v p.1) ∈ _ by simpa))
  convert (mem_tens.1 m).1 (.inr ()) with i
  rw [← rel_graph.1 (mem_iff_rel.1 ((mem_tens.1 m).2 i)), ← congrFun e (i, ())]; simp

theorem tensor (h : Apart x y) : x * y = y * x ∧ ‖x * y‖ = ‖x‖ * ‖y‖ := by
  rw [apart_iff] at h
  refine ⟨ext fun a => ?_, ?_⟩
  · simpa [mem_iff_rel] using apply_mem h (v := Sum.elim (fun _ => a) fun _ => x a) (by simp [mem_iff_rel])
  rw [← rk_range, show (x * y).range = x.graph.relImage y.range by simp [range, ← relImage_top, graph_mul], rk_relImage,
    Indep.rk_inf (R := y.range) (Q := x.graph.comap .inl) (by unfold range; (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), ← ker]
  simp; ring

end Op
end GaussianFoundations.Laurent
end
end

-- Laurent/OperatorCorrespondence/OperatorField.lean
section
noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function Filter Topology
open Galois (SubField SitedFieldEmbedding turn)

theorem exists_isCompl_of_near {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α]
    (h : ∀ (a : α), ∀ ε > 0, ∃ c, rk (a ⊓ c) ≤ ε ∧ exc ⊤ (a ⊔ c) ≤ ε) (a : α) : ∃ c, IsCompl a c := by
  let D (c : α) := rk (a ⊓ c) + exc ⊤ (a ⊔ c)
  have step (n : ℕ) (c : α) : ∃ c', D c' ≤ 2⁻¹ ^ n ∧ dist c c' ≤ D c + 2⁻¹ ^ n := by
    obtain ⟨b, b1, b2⟩ := h (a ⊓ c) (2⁻¹ ^ n / 4) (by positivity)
    obtain ⟨d, d1, d2⟩ := h (a ⊔ c ⊓ b) (2⁻¹ ^ n / 4) (by positivity)
    have t := dist_triangle_left c (c ⊓ b ⊔ d) (c ⊓ b)
    rw [dist_of_le (inf_le_left : c ⊓ b ≤ c), dist_of_le (le_sup_left : c ⊓ b ≤ c ⊓ b ⊔ d)] at t
    have p := rk_sup_add_inf (a ⊔ c ⊓ b) d
    have top (x : α) := rk_mono (le_top (a := x))
    refine ⟨c ⊓ b ⊔ d, ?_⟩
    simp only [D, exc, top_sup_eq, sup_assoc, inf_assoc] at b1 b2 d2 p ⊢
    constructor <;> linarith [rk_sup_le (a ⊓ c) b, rk_sup_add_inf c b, top (c ⊔ b), rk_sup_add_inf a c, rk_sup_add_inf a (c ⊓ b),
      rk_sup_add_inf a (c ⊓ b ⊔ d), rk_sup_le (c ⊓ b) d, top (a ⊔ (c ⊓ b ⊔ d))]
  choose f small near using step
  let c (n : ℕ) : α := n.rec (f 0 a) fun n => f (n + 1)
  have s n : D (c n) ≤ 2⁻¹ ^ n := by cases n <;> apply small
  obtain ⟨x, l⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := c) 2⁻¹ (3 / 2) (by norm_num) fun n =>
    (near (n + 1) (c n)).trans (by linear_combination s n)
  have z : D x ≤ 0 := le_of_tendsto_of_tendsto' ((((continuous_rk.comp (continuous_const.inf continuous_id)).add (continuous_excess₃ continuous_const (continuous_const.sup continuous_id)) : Continuous D).tendsto x).comp l)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) s
  have := (add_eq_zero_iff_of_nonneg (rk_nonneg _) (exc_nonneg ..)).1 (z.antisymm (add_nonneg (by simp) (by simp)))
  exact ⟨x, .of_eq (by simpa using this.1) (by simpa using this.2)⟩

variable {L : Lin} {ι : Type} [Finite ι]

theorem HasProducts.rich [Sited L] {F : SubField L} (h : HasProducts F) : F.Rich :=
  ⟨h.packings, fun g R c f _ _ X x _ p => (h.swaps g R (fun _ => X) c f fun _ => x).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, by simpa [d 0]⟩⟩

variable [Tensor L] [Complete L]

theorem exists_isCompl_of_richOperatorField (r : (⊤ : SubField L).Rich) (X : L.Sub ι) : ∃ Y, IsCompl X Y :=
  exists_isCompl_of_near (fun X _ p => (SubField.complement (X := X) le_rfl r.1 r.2 trivial p).imp fun _ h => h.2) X

instance [Products L] : ComplementedLattice (L.Sub ι) := ⟨exists_isCompl_of_richOperatorField Products.out.rich⟩

namespace Op
variable {x y : Op L}

theorem regular [Products L] (x : Op L) : ∃ y, x * y * x = x := by
  obtain ⟨e, i, r, -⟩ := exists_proj (exists_isCompl x.range).choose_spec
  obtain ⟨f, j, -, k⟩ := exists_proj (exists_isCompl x.ker).choose_spec.symm
  replace k a : f a = 0 ↔ x a = 0 := by simpa using SetLike.ext_iff.1 k fun _ => a
  have R v w : (f.graph.relComp (x.graph.relSymm.relComp e.graph)).Rel v w ↔ ∃ a, e (v ()) = x a ∧ f a = w () := by
    simp [exists_unit_fun, eq_comm]
  obtain ⟨y, g⟩ := exists_graph.2 ⟨top_unique fun v _ => mem_map_fst.2 <|
      let ⟨a, h⟩ := mem_range.1 (r.le (x := e ∘ v) (by simp)); ⟨fun _ => f a, (R ..).2 ⟨a, h.symm, rfl⟩⟩,
    bot_unique fun w h => by
      obtain ⟨a, p, q⟩ := (R 0 w).1 (by simpa only [← relImage_bot, mem_relImage, Lin.Sub.mem_bot, exists_eq_left] using h)
      exact unit_fun_eq.2 (q ▸ (k a).2 (by simp [← p]))⟩
  refine ⟨y, ext fun a => ?_⟩
  have p := (R (fun _ => x a) fun _ => f a).2 ⟨a, (mem_range_idem (v := fun _ => x a) i).1 (by simp [r]), rfl⟩
  rw [← g, rel_graph] at p
  simpa [p, idem_apply j, sub_eq_zero] using k (f a - a)

abbrev normed : NormedAddCommGroup (Op L) := AddGroupNorm.toNormedAddCommGroup {
  toFun x := ‖x‖
  map_zero' := by simp [← rk_range], add_le' _ _ := (rk_mono range_add_le).trans (rk_sup_le ..)
  neg' x := congrArg rk (le_antisymm (by simpa using range_mul_le (x := x) (y := -1)) (by simpa using range_mul_le (x := -x) (y := -1)))
  eq_zero_of_map_eq_zero' x h := ext fun a => congrFun ((rk_eq_zero.1 h).le (x := fun _ => x a) (by simp)) () }

instance instMetricSpace : MetricSpace (Op L) := normed.toMetricSpace

omit [Complete L] in
theorem dist_graph_eq : dist x.graph y.graph = 2 * dist x y := by let _ := normed (L := L); rw [dist_graph, dist_eq_norm]

omit [Complete L] in
theorem isUniformEmbedding_graph : IsUniformEmbedding (graph (L := L)) :=
  (AntilipschitzWith.of_le_mul_dist (K := 2⁻¹) (by simp [dist_graph_eq])).isUniformEmbedding
    (LipschitzWith.of_dist_le_mul (K := 2) (by simp [dist_graph_eq])).uniformContinuous

omit [Complete L] in
theorem continuous_graph : Continuous (graph (L := L)) := isUniformEmbedding_graph.uniformContinuous.continuous

instance [Products L] : OpField (Op L) where
  dist_eq _ _ := rfl
  norm_one := by simp [← rk_range]
  rank_mul_le_left _ _ := rk_mono range_mul_le
  rank_mul_le_right x y := by simpa only [rk_ker, sub_le_sub_iff_left] using rk_mono (show y.ker ≤ (x * y).ker from fun _ => by simp +contextual)
  rank_add {e f} i j p q := by
    have : e.range ⊓ f.range = ⊥ := bot_unique fun v ⟨a, b⟩ => unit_fun_eq.2 <| by
      rw [← (mem_range_idem i).1 a, ← (mem_range_idem j).1 b, ← mul_apply, p]; rfl
    simpa [this, ← range_add i j p q] using rk_sup_add_inf e.range f.range
  regular := regular
  complete := isUniformEmbedding_graph.completeSpace <| IsClosed.isComplete <| by
    simp only [Set.range, exists_graph]
    exact (isClosed_eq (Lin.Sub.continuous_map .fst) continuous_const).inter (isClosed_eq (Lin.Sub.continuous_comap .inr) continuous_const)
  lies := Nominal.lies
  tensor := tensor
  exists_fraction := by
    obtain ⟨Φ, p, -⟩ := (Products.out (L := L)).packings Bool
    obtain ⟨e, -, r, -⟩ := exists_proj (exists_isCompl (packBase Φ)).choose_spec
    exact ⟨e, by rw [← rk_range, r, p.rk_base]; norm_num⟩
  swaps g T x c f := by
    obtain ⟨_, -, o, p, e⟩ := Products.out.swaps g T (fun n => (x n).graph) c f fun _ => trivial
    obtain ⟨θ, u, rfl⟩ := exists_unit p
    exact ⟨θ, u, lies_iff.2 o, fun n => (turn_graph u).1 (by simp [e])⟩

end Op
end GaussianFoundations.Laurent
end
end

-- Motives/FlagCodes/Corrections.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set GaussianFoundations.Flag Real
open Integers (PrimePlace placesOver window most primesIn window_apply weight_pos most_iff)
variable {L : Lin} [World L] {y z R : L.SubspaceFlag} {ε h : ℝ} {I : Type*}

structure Ladder (L : Lin) [World L] (S : Set Site) where
  (R R' : ℕ → L.SubspaceFlag)
  neutral (a) : (R a).In (Neutral ·) ∧ (R' a).In (Neutral ·)
  on (a) : (R a).In (On S ·) ∧ (R' a).In (On S ·)

theorem height_add_neutral (n : R.In (Neutral ·)) : (y + R).height ≤ y.height := by simpa [height_eq_zero.2 n] using height_add_le y R

namespace Ladder
variable {S : Set Site} (K : Ladder L S) (s : List ℕ)

def descend (y : L.SubspaceFlag) : L.SubspaceFlag := s.foldr (fun a y => y + K.R a + K.R' a) y

@[simp] theorem descend_nil : K.descend [] y = y := rfl
@[simp] theorem descend_cons (a) : K.descend (a :: s) y = K.descend s y + K.R a + K.R' a := rfl

theorem d2_descend (y z) : d2 (K.descend s y) (K.descend s z) ≤ d2 y z := by
  induction s with
  | nil => rfl
  | cons a s h => simp only [descend_cons]; grw [d2_add_add_le, d2_add_add_le]; simpa

theorem height_descend (y) : (K.descend s y).height ≤ y.height := by
  induction s with
  | nil => rfl
  | cons a s h => exact (height_add_neutral (K.neutral a).2).trans ((height_add_neutral (K.neutral a).1).trans h)

theorem on_descend (o : y.In (On S ·)) : (K.descend s y).In (On S ·) := by
  induction s with
  | nil => exact o
  | cons a s h => exact (h.add (K.on a).1 (isLat_class _) (On.closed S _)).add (K.on a).2 (isLat_class _) (On.closed S _)

def Corrects (A C : ℕ → I → L.SubspaceFlag) : Prop := ∀ ε > 0, ∀ᶠ l in atTop, ∀ a ≤ l, ∀ i, d2 (K.descend (List.Ico a l) (A l i)) (C a i) ≤ ε

theorem exists_corrected {A : ℕ → L.SubspaceFlag} {e : ℕ → ℝ} (t : Tendsto e atTop (𝓝 0)) {n : ℕ}
    (h : ∀ a ≥ n, d2 (A (a + 1) + K.R a + K.R' a) (A a) + e (a + 1) ≤ e a) (a) :
    ∃ C, ∀ l ≥ n, a ≤ l → d2 (K.descend (List.Ico a l) (A l)) C ≤ e l := by
  have key l (p : n ≤ l) (q : a ≤ l) : ∀ m ≥ l, d2 (K.descend (List.Ico a m) (A m)) (K.descend (List.Ico a l) (A l)) ≤ e l - e m := by
    refine Nat.le_induction (by simp) fun m k i => ?_
    rw [List.Ico.succ_top (q.trans k), descend, List.foldr_append]
    exact (d2_triangle _ _ _).trans ((add_le_add (K.d2_descend _ (A (m + 1) + K.R m + K.R' m) _) i).trans (by linarith [h m (p.trans k)]))
  obtain ⟨C, c⟩ := exists_converges (y := fun l => K.descend (List.Ico a l) (A l)) fun ε p => by
    obtain ⟨N, c⟩ := Metric.cauchySeq_iff.1 t.cauchySeq ε p
    exact ⟨N + n + a, fun m k => (key _ (by omega) (by omega) m k).trans_lt (lt_of_abs_lt (c _ (by omega) m (by omega)))⟩
  refine ⟨C, fun l p q => ?_⟩
  simpa [d2_comm] using le_of_tendsto_of_tendsto (c.d2 (.const _)) (t.const_sub (e l)) (eventually_atTop.2 ⟨l, key l p q⟩)

namespace Corrects
variable {K} {A C : ℕ → I → L.SubspaceFlag} (c : K.Corrects A C) (a : ℕ) {i : I}
include c

theorem uniformly : TendstoUniformly (fun l i => Sq.mk (K.descend (List.Ico a l) (A l i))) (fun i => ⟨C a i⟩) atTop :=
  Metric.tendstoUniformly_iff.2 fun ε e => ((c _ (half_pos e)).and (eventually_ge_atTop a)).mono fun _ h i =>
    (d2_comm ..).trans_lt ((h.1 a h.2 i).trans_lt (half_lt_self e))

theorem converges (i) : Converges (fun l => K.descend (List.Ico a l) (A l i)) atTop (C a i) := converges_iff.2 ((c.uniformly a).tendsto_at i)

theorem height_le {H} (h : ∀ l, (A l i).height ≤ H) : (C a i).height ≤ H :=
  height_le_of_tendsto (c.converges a i).tendsto (.of_forall fun l => (K.height_descend ..).trans (h l))

theorem on (h : ∀ l, (A l i).In (On S ·)) : (C a i).In (On S ·) := (c.converges a i).isIn (On.closed S _) (.of_forall fun l => K.on_descend _ (h l))

theorem uniformContinuous {f : ℝ → I} (h : ∀ l, UniformContinuous fun x => Sq.mk (A l (f x))) : UniformContinuous fun x => Sq.mk (C a (f x)) :=
  ((c.uniformly a).comp f).uniformContinuous (.of_forall fun l =>
    (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (K.descend (List.Ico a l) y.1)) fun _ _ => K.d2_descend ..).uniformContinuous.comp (h l))

theorem continuous {f : ℝ → I} (h : ∀ l, Continuous fun x => Sq.mk (A l (f x))) : Continuous fun x => Sq.mk (C a (f x)) :=
  ((c.uniformly a).comp f).continuous (.of_forall fun l =>
    (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (K.descend (List.Ico a l) y.1)) fun _ _ => K.d2_descend ..).continuous.comp (h l))

end Corrects
end Ladder

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes}

theorem exists_atypical (D : PrimeDivisors L Nat.Primes) (n : R.In (Neutral ·)) (e : 0 < ε) : ∃ C ≥ 0, ∀ y : L.SubspaceFlag, y.height ≠ ⊤ → ∀ Δ : Nat.Primes → ℝ, (∀ p, 0 < Δ p) →
    ∀ s : Finset _, ∑ p ∈ s, Δ p * (placesOver D p).real {v | ¬response v (Δ p * D.ord p v) y R - pair y R ≤ ε} ≤ C * y.height.toReal := by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt e (‖R‖ ^ 2)
  refine ⟨2 / (ε * η), by positivity, fun y f Δ d s => ?_⟩
  let w : Nat.Primes →₀ ℝ := .indicator s fun p _ => Δ p
  have a : Avg D w η fun _ => R := ⟨fun p => by classical simp only [w, Finsupp.indicator_apply]; split_ifs <;> simp [(d p).le], q, .const _⟩
  have le := a.integral_neutral_le n f
  have i := (a.integrable y).sub (integrable_const (pair y R))
  have sum := integral_loads a.nonneg (Finsupp.support_indicator_subset ..) i
  rw [integral_sub' (a.integrable y) (integrable_const _), integral_const, loads_real_univ a.nonneg, smul_eq_mul] at sum
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sum.ge.trans (by rw [Flag.pair_comm]; linarith : _ ≤ y.height.toReal / η)) (by positivity : 0 ≤ 2 / ε)).trans_eq (by field_simp))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p m => ?_
  have hw : w p = Δ p := Finsupp.indicator_of_mem m _
  have nn v := sub_nonneg.2 ((Flag.pair_comm ..).trans_le (pair_le_rampPairing v (markOrder D w η (p, v)) R y))
  rw [mul_left_comm]
  refine mul_le_mul hw.ge (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (integral_nonneg nn)) ?_) measureReal_nonneg (a.nonneg p)
  refine markov (integrable_loads.1 i p (hw ▸ d p)) (half_pos e) (by field_simp; rfl) ((ae_ord_pos D p).mono fun v o => ⟨nn v, fun l => ?_⟩)
  simp only [Pi.sub_apply, markOrder, hw, mul_assoc] at l
  linarith [rampPairing_exchange v y R (mul_pos (d p) o) q]

variable (D) in
abbrev lowOrder (h : ℝ) (ω : PrimePlace L) : ℝ := h * (log ω.1 / ω.1) * D.ord ω.1 ω.2

theorem most_upper (n : R.In (Neutral ·)) (e : 0 < ε) (p : 0 < h) (f : y.height ≠ ⊤) : ∀ᶠ ω in most D, response ω.2 (lowOrder D h ω) y R - pair y R ≤ ε := by
  obtain ⟨C, -, l⟩ := exists_atypical D n e
  have d q := mul_pos p (weight_pos q)
  have s := summable_of_sum_le (fun q => mul_nonneg (d q).le measureReal_nonneg) (l y f _ d)
  refine most_iff.1 fun ι => ?_
  have t {g : Nat.Primes → ℝ} (s : Summable g) : Tendsto (fun P => ∑ q ∈ primesIn ι P, g q) atTop (𝓝 0) := fun U u => by
    obtain ⟨T, k⟩ := s.vanishing u
    exact (Integers.eventually_primesIn T.eventually_cofinite_notMem ι).mono fun P h => k _ (Finset.disjoint_left.2 h)
  refine ENNReal.ofReal_zero ▸ (ENNReal.tendsto_ofReal (t (s.mul_left h⁻¹))).congr fun P => ?_
  rw [window_apply, ENNReal.ofReal_sum_of_nonneg fun q _ => by have := d q; positivity]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, inv_mul_cancel_left₀ p.ne', ENNReal.ofReal_mul (weight_pos q).le, ofReal_measureReal]; rfl

theorem most_lower (n : R.In (Neutral ·)) (e : 0 < ε) (p : 0 < h) {Y : ℝ → L.SubspaceFlag} (f : ∀ ξ, (Y ξ).height ≤ .ofReal (exp ξ)) (ξ : ℝ) :
    ∀ᶠ ω in most D, response ω.2 (lowOrder D h ω) (Y (ξ - log ω.1)) R - pair (Y (ξ - log ω.1)) R ≤ ε := by
  obtain ⟨C, c, l⟩ := exists_atypical D n e
  refine Integers.most_le_likely (Integers.likely_iff.2 (tendsto_nhds_bot_mono' (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
    (tendsto_const_nhds (x := C * exp ξ).div_atTop (Integers.tendsto_log_prime.const_mul_atTop p)) :) fun q => ?_))
  have l := l _ (ne_top_of_le_ne_top (by simp) (f (ξ - log q))) _ (fun q => mul_pos p (weight_pos q)) {q}
  have a := Integers.prime_pos q; have b := Integers.log_prime_pos q
  grw [Finset.sum_singleton, ENNReal.toReal_le_of_le_ofReal (exp_pos _).le (f _), exp_sub, exp_log a, ← le_div_iff₀' (by positivity)] at l
  exact (ofReal_measureReal (by finiteness)).ge.trans (ENNReal.ofReal_le_ofReal (l.trans_eq (by field_simp)))

theorem Ladder.most_descend {S} (K : Ladder L S) (s) (e : 0 < ε) (p : 0 < h) {Y : ℝ → L.SubspaceFlag} (f : ∀ ξ, (Y ξ).height ≤ .ofReal (exp ξ)) (ξ : ℝ) : ∀ᶠ ω in most D,
    rampDist ω.2 (lowOrder D h ω) (K.descend s (Y ξ)) (K.descend s (Y (ξ - log ω.1))) ≤ rampDist ω.2 (lowOrder D h ω) (Y ξ) (Y (ξ - log ω.1)) + ε := by
  induction s generalizing ε with
  | nil => simp [e.le]
  | cons a s i =>
    have add {R : L.SubspaceFlag} (n : R.In (Neutral ·)) (Y : ℝ → L.SubspaceFlag) (f : ∀ ξ, (Y ξ).height ≤ .ofReal (exp ξ)) : ∀ᶠ ω in most D,
        rampDist ω.2 (lowOrder D h ω) (Y ξ + R) (Y (ξ - log ω.1) + R) ≤ rampDist ω.2 (lowOrder D h ω) (Y ξ) (Y (ξ - log ω.1)) + ε / 5 + ε / 5 := by
      have q : 0 < (ε / 5) ^ 2 / 2 := by positivity
      filter_upwards [most_upper n q p (ne_top_of_le_ne_top (by simp) (f ξ)), most_lower n q p f ξ] with ω u l
      grw [rampDist_add_le, u, l, mul_div_cancel₀ _ two_ne_zero, sqrt_sq (by positivity)]
    have g ξ := (K.height_descend s _).trans (f ξ)
    filter_upwards [i (ε := ε / 5) (by positivity), add (K.neutral a).1 _ g,
      add (K.neutral a).2 _ fun ξ => (height_add_neutral (K.neutral a).1).trans (g ξ)] with ω a b c
    simp only [Ladder.descend_cons]; linarith

end GaussianFoundations.Motives.Arms
end
end

-- SlidingFunctions/Box/MainMarking.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
variable {ℓ : ℕ} [Fact ℓ.Prime] {Z : Flow} {M : Coefs ℓ} (γ : Z →ₜ* GalQ)

namespace Box

theorem s_pos (M : Coefs ℓ) : 0 < M.s := by
  have := M.independent.fintype_card_le_finrank
  simp at this; omega

theorem dvd_of_mem_level {n g} (h : g ∈ M.level n) (i j) : (ℓ : ℤ_[ℓ]) ^ n ∣ (M.act g - 1) i j := by
  have : (PadicInt.toZModPow n).mapMatrix (M.act g - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact h
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  exact congrFun₂ this i j

theorem map_real (t) : γ (Z.real t) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous _ ((map_continuous γ).comp Z.continuous_real) t 0

theorem isClopen_coset (M : Coefs ℓ) (n σ) : IsClopen {ζ | σ * γ ζ ∈ M.level n} :=
  IsClopen.preimage (s := (M.level n : Set GalQ)) ⟨Subgroup.isClosed_of_isOpen _ (M.isOpen_level n), M.isOpen_level n⟩ (by fun_prop)

theorem index_pos (M : Coefs ℓ) (n) : 0 < (M.level n).index :=
  have := Subgroup.quotient_finite_of_isOpen _ (M.isOpen_level n)
  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

variable {γ} in
theorem volume_coset (h : Function.Surjective γ) (M : Coefs ℓ) (n σ) {I : Set ℝ} (m : MeasurableSet I) :
    volume.real {ζ | Z.pos ζ ∈ I ∧ σ⁻¹ * γ ζ ∈ M.level n} = volume.real I / (M.level n).index := by
  have := Subgroup.quotient_finite_of_isOpen _ (M.isOpen_level n)
  have := Fintype.ofFinite (GalQ ⧸ M.level n)
  let S (σ) := {ζ | Z.pos ζ ∈ I ∧ σ⁻¹ * γ ζ ∈ M.level n}
  have e (τ) : volume (S τ) = volume (S σ) := by
    obtain ⟨u, e⟩ := h (τ * σ⁻¹)
    have : γ (Z.phase u) = τ * σ⁻¹ := by simp [Z.phase_apply, map_real, e]
    rw [← measure_preimage_mul _ (Z.phase u)]; simp [S, Z.pos_mul, this, mul_assoc]
  have u : Z.pos ⁻¹' I = ⋃ q : GalQ ⧸ M.level n, S q.out := by ext; simp [S, ← QuotientGroup.eq]
  have := Z.volume_preimage_pos m
  rw [u, measure_iUnion (f := fun q : GalQ ⧸ M.level n => S q.out) (fun q q' d => disjoint_left.2 (by simp only [S, ← QuotientGroup.eq, QuotientGroup.out_eq']; grind))
    fun _ => (Z.measurable_pos m).inter (isClopen_coset γ M n _).2.measurableSet] at this
  have p := index_pos M n
  rw [eq_div_iff (by positivity)]
  simp [Measure.real, ← this, e, Subgroup.index, mul_comm]; rfl

end Box

instance Frame.nonempty (M : Coefs ℓ) : Nonempty (Frame M) := by
  let f (σ) (j) : ℚ_[ℓ] := M.form 0 σ j
  have sp : ⊤ ≤ Submodule.span ℚ_[ℓ] (range f) := by
    by_contra h
    obtain ⟨φ, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_of_le_not_ge le_top h)
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ]) fun i => φ fun j => if i = j then 1 else 0
    choose x hx using hd
    replace hx (i) : (x i : ℚ_[ℓ]) = d.1 * φ fun j => if i = j then 1 else 0 := hx i
    have := M.faithful x fun σ => PadicInt.ext <| by
      have : φ (f σ) = 0 := k (Submodule.subset_span ⟨σ, rfl⟩)
      rw [φ.pi_apply_eq_sum_univ] at this
      simpa [dotProduct, PadicInt.coe_sum, hx, mul_left_comm _ (d.1 : ℚ_[ℓ]), ← Finset.mul_sum, f, Coefs.form] using this
    refine n (LinearMap.ext fun y => (φ.pi_apply_eq_sum_univ y).trans (Finset.sum_eq_zero fun i _ => ?_))
    simp [show (φ fun j => if i = j then 1 else 0) = 0 by simpa [this] using hx i]
  let b := Module.Basis.ofSpan sp
  let b' := b.reindex (b.indexEquiv (Pi.basisFun _ _))
  choose σ hσ using show ∀ i, b' i ∈ range f from fun i => Module.Basis.ofSpan_subset sp ⟨_, (b.reindex_apply _ i).symm⟩
  let A : Matrix (Fin M.s) (Fin M.s) ℤ_[ℓ] := .of fun i => M.form 0 (σ i)
  have d : A.det ≠ 0 := fun e => by
    have : IsUnit (PadicInt.Coe.ringHom.mapMatrix A) := linearIndependent_rows_iff_isUnit.1 (by
      convert b'.linearIndependent; exact funext hσ)
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det, e] at this; simp at this
  refine ⟨σ, A.det.valuation + 1, linearIndependent_rows_of_det_ne_zero d, fun i g h => ?_⟩
  have k : ℓ * A.det ∣ (ℓ : ℤ_[ℓ]) ^ (A.det.valuation + 1) := by
    rw [pow_succ']; gcongr; nth_rw 1 [PadicInt.unitCoeff_spec d]; simp
  choose E hE using fun i j => k.trans (Box.dvd_of_mem_level h i j)
  have : M.act g = 1 + (ℓ : ℤ_[ℓ]) • (of E * A.adjugate) * A := by
    rw [← sub_eq_iff_eq_add', smul_mul, mul_assoc, adjugate_mul]; ext1 i j; rw [hE]; simp [mul_assoc]
  refine ⟨M.form 0 (σ i) ᵥ* (of E * A.adjugate), ?_⟩
  rw [Coefs.form, map_mul, ← vecMul_vecMul, this, vecMul_add, vecMul_one, ← vecMul_vecMul _ _ A, vecMul_eq_sum _ A, vecMul_smul]; rfl

namespace Frame
open Box
variable (B : Frame M)

def cell (i : Fin M.s) : Set Z := {ζ | Z.pos ζ ∈ Ioo 0 (1 / 2) ∧ (B.σ i)⁻¹ * γ ζ ∈ M.level B.a}

def top : ℝ := 2 * (M.level B.a).index

theorem one_le_top : 1 ≤ B.top := by unfold top; have := index_pos M B.a; norm_cast; omega

theorem top_pos : 0 < B.top := one_pos.trans_le B.one_le_top

theorem measurableSet_cell (i) : MeasurableSet (B.cell γ i) :=
  (Z.measurable_pos measurableSet_Ioo).inter (isClopen_coset γ M _ _).2.measurableSet

theorem eq_of_mem {i j g} (h : (B.σ i)⁻¹ * g ∈ M.level B.a) (k : (B.σ j)⁻¹ * g ∈ M.level B.a) : i = j := by
  obtain ⟨e, h⟩ := B.near i _ (mul_mem h (inv_mem k))
  by_contra n
  have := Fintype.linearIndependent_iffₛ.1 B.independent (Pi.single j 1) (fun a => Pi.single (M := fun _ => ℤ_[ℓ]) i 1 a + ℓ * e a)
    (by simpa [add_smul, Finset.sum_add_distrib, mul_assoc, Pi.single_apply] using h) j
  exact PadicInt.irreducible_p.not_isUnit (.of_mul_eq_one (e j) (by simpa [n] using this.symm))

theorem strength_eq : B.strength γ = (⋃ i, B.cell γ i).indicator fun _ => B.top := by
  classical
  ext; simp [strength, indicator_apply, cell, top]

theorem indicator_strength (i) : (B.cell γ i).indicator (B.strength γ) = (B.cell γ i).indicator fun _ => B.top := by
  rw [strength_eq, indicator_indicator, inter_eq_left.2 (subset_iUnion ..)]

theorem measurable_strength : Measurable (B.strength γ) :=
  B.strength_eq γ ▸ measurable_const.indicator (.iUnion (B.measurableSet_cell γ))

theorem strength_nonneg (γ : Z → GalQ) (ζ) : 0 ≤ B.strength γ ζ := by unfold strength; positivity

theorem strength_le (γ : Z → GalQ) (ζ) : B.strength γ ζ ≤ B.top := by unfold strength; split_ifs; exacts [le_rfl, B.top_pos.le]

variable {B γ} in
theorem mem_cell {ζ} (h : B.strength γ ζ ≠ 0) : ∃ i, ζ ∈ B.cell γ i := by
  rw [strength_eq] at h; exact mem_iUnion.1 (mem_of_indicator_ne_zero h)

variable {B γ} in
theorem pos_mem {ζ} (h : B.strength γ ζ ≠ 0) : Z.pos ζ ∈ Ioo 0 (1 / 2) := (mem_cell h).elim fun _ => And.left

theorem strength_mul {ζ u} (h : γ u ∈ M.level B.a) (p : Z.pos (ζ * u) ∈ Ioo 0 (1 / 2) ↔ Z.pos ζ ∈ Ioo 0 (1 / 2)) :
    B.strength γ (ζ * u) = B.strength γ ζ := by
  unfold strength; congr 1; rw [p, map_mul]; simp only [← mul_assoc, mul_mem_cancel_right h]

set_option maxHeartbeats 600000 in
theorem ae_cell : ∀ᵐ ζ, ∀ᶠ ζ' in 𝓝 ζ, ∀ i, ζ' ∈ B.cell γ i ↔ ζ ∈ B.cell γ i := by
  filter_upwards [Z.measurePreserving_pos.quasiMeasurePreserving.ae ((volume.ae_ne 0).and (volume.ae_ne (1 / 2)))] with ζ h
  have (x) (h : Z.pos ζ ≠ x) : ∀ᶠ ζ' in 𝓝 ζ, |Z.pos ζ' - Z.pos ζ| < |Z.pos ζ - x| :=
    ContinuousAt.eventually_lt (Z.continuous_pos.sub continuous_const).abs.continuousAt continuousAt_const (by simpa [sub_eq_zero])
  refine eventually_all.2 fun i => ?_
  have o := isClopen_coset γ M B.a (B.σ i)⁻¹
  filter_upwards [this _ h.1, this _ h.2, eventually_imp_distrib_left.2 (o.2.eventually_mem (x := ζ)),
    eventually_imp_distrib_left.2 (o.compl.2.eventually_mem (x := ζ))] with ζ' a b c d
  refine and_congr ?_ ⟨not_imp_not.1 d, c⟩
  simp only [mem_Ioo, lt_abs, abs_lt] at a b ⊢; clear * - a b; grind

theorem ae_continuousAt_cell (i) : ∀ᵐ ζ, ContinuousAt ((B.cell γ i).indicator (B.strength γ)) ζ := by
  classical
  exact (B.ae_cell γ).mono fun ζ h => tendsto_nhds_of_eventually_eq (h.mono fun _ h => by rw [indicator_strength]; simp [indicator_apply, h])

theorem ae_strength : ∀ᵐ ζ, ∀ᶠ ζ' in 𝓝 ζ, B.strength γ ζ' = B.strength γ ζ := by
  classical
  exact (B.ae_cell γ).mono fun ζ h => h.mono fun _ h => by simp [strength_eq, indicator_apply, h]

theorem ae_continuousAt_strength : ∀ᵐ ζ, ContinuousAt (B.strength γ) ζ := (B.ae_strength γ).mono fun _ => tendsto_nhds_of_eventually_eq

variable {γ} in
theorem integral_cell (h : Function.Surjective γ) (i) : ∫ ζ, (B.cell γ i).indicator (B.strength γ) ζ = 1 := by
  have := index_pos M B.a
  rw [indicator_strength, integral_indicator_const _ (B.measurableSet_cell γ i), cell, volume_coset h _ _ _ measurableSet_Ioo]
  simp [top]; field_simp

theorem sum_cell (ζ) : ∑ i, (B.cell γ i).indicator (B.strength γ) ζ = B.strength γ ζ := by
  by_cases h : B.strength γ ζ = 0
  · exact h ▸ Finset.sum_eq_zero fun _ _ => by simp [h]
  obtain ⟨i, m⟩ := mem_cell h
  rw [Fintype.sum_eq_single i fun j n => indicator_of_notMem (fun k : ζ ∈ B.cell γ j => n (B.eq_of_mem k.2 m.2)) _, indicator_of_mem m]

variable {γ} in
theorem integral_strength (h : Function.Surjective γ) : ∫ ζ, B.strength γ ζ = M.s := by
  rw [← funext (B.sum_cell γ), integral_finsetSum _ fun i _ => integrable_of_integral_eq_one (B.integral_cell h i)]
  simp [B.integral_cell h]

def style : Style M Z := .ofStrength (B.strength γ) 0 (B.measurable_strength γ) (B.strength_nonneg γ)
  ⟨B.top, fun ζ => ⟨B.strength_le γ ζ, fun h => by grind [pos_mem h, B.one_le_top]⟩⟩

variable {B γ} in
theorem fits {A : Style M Z} {n} (e : A.strength = B.strength γ) (p : 0 < n) : A.Fits B.top n := by
  have : 1 ≤ (n : ℝ) ^ (1 / 20 : ℝ) := one_le_rpow (mod_cast p) (by norm_num)
  refine ⟨e ▸ B.strength_le γ, fun h => ?_, {0}, by simpa using B.one_le_top, fun ζ h => ⟨0, by simp, ?_⟩⟩ <;>
    grind [pos_mem (e ▸ h), unitBand]

theorem fits_style {n} (p : 0 < n) : (B.style γ).Fits B.top n := fits rfl p

end GaussianFoundations.SlidingFunctions.Frame
end
end

-- SlidingFunctions/IntegerTraces/Ideals.lean
section
namespace GaussianFoundations.SlidingFunctions.Traces
open GaussianFoundations.Motives Systems Filter Polynomial
open Integers (HoldsForMostPlaces most_iff most_le_likely likely_of_ae)
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {σ τ : GalQ} {β : ℝ}

theorem f_coe (σ : k.fixingSubgroup) : S.f σ = (S.ρ σ).trace := dite_eq_left σ.2

theorem f_eq_zero (h : σ ∉ k.fixingSubgroup) : S.f σ = 0 := dite_eq_right h

theorem trace_pow (σ : k.fixingSubgroup) (j : ℕ) : (S.ρ σ ^ j).trace = S.f (σ ^ j) := by rw [← map_pow, ← f_coe]; rfl

theorem map_inertia (g : S.Good p) (m : σ ∈ inertia p) : ∃ τ, S.ρ τ = 1 ∧ τ.1 = σ :=
  (inertia_le (H := S.ρ.toMonoidHom.ker.map (Subgroup.subtype _)) (k.fixingSubgroup_isClosed.isClosedMap_subtype_val _
    (isClosed_singleton.preimage (map_continuous S.ρ)))).2 (fun _ i => let ⟨_, e⟩ := g.unramified i; ⟨_, e, rfl⟩) m

theorem inertia_le (g : S.Good p) : inertia p ≤ k.fixingSubgroup := fun _ m => let ⟨τ, _, e⟩ := map_inertia g m; e ▸ τ.2

theorem f_congr (g : S.Good p) (h : σ⁻¹ * τ ∈ inertia p) (j : ℕ) : S.f (τ ^ j) = S.f (σ ^ j) := by
  obtain ⟨i, o, e⟩ := map_inertia g (QuotientGroup.eq.1 (show (↑(σ ^ j) : GalQ ⧸ inertia p) = ↑(τ ^ j) by simp [QuotientGroup.eq.2 h]))
  rw [← eq_inv_mul_iff_mul_eq.1 e]
  by_cases m : σ ^ j ∈ k.fixingSubgroup
  · exact (f_coe (⟨_, m⟩ * i)).trans (by rw [map_mul, o, mul_one, ← f_coe])
  · rw [f_eq_zero m, f_eq_zero (mt (mul_mem_cancel_right i.2).1 m)]

theorem ConjMod.f_eq (g : S.Good p) (h : ConjMod p k.fixingSubgroup σ τ) (j : ℕ) : S.f (τ ^ j) = S.f (σ ^ j) := by
  obtain ⟨a, m, i⟩ := h
  rw [f_congr g i, conj_pow]
  by_cases n : σ ^ j ∈ k.fixingSubgroup
  · generalize σ ^ j = b at n
    lift a to k.fixingSubgroup using m
    lift b to k.fixingSubgroup using n
    rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul, f_coe, map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left, f_coe]
  · rw [f_eq_zero n, f_eq_zero (by rwa [mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m])]

theorem exists_poly {χ : ℚ_[ℓ][X]} {P : ℝ → ℤ[X] → Prop} (h : ∀ β, SmallTraces S.ρ β → ∃ Q, χ = Q.map (Int.castRingHom _) ∧ P β Q) :
    ∃ Q, χ = Q.map (Int.castRingHom _) ∧ ∀ β, SmallTraces S.ρ β → P β Q := by
  obtain ⟨Q, e, -⟩ := h _ S.small.choose_spec
  exact ⟨Q, e, fun β s => let ⟨_, f, h⟩ := h β s; map_injective (Int.castRingHom ℚ_[ℓ]) Int.cast_injective (e.symm.trans f) ▸ h⟩

def Congruences : Prop := ∀ {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {p σ β}, 0 < S.r → S.Good p →
  IsFrobMod p σ → SmallTraces S.ρ β → Approximable (fun j => S.f (σ ^ j)) (p ^ β)

class Inputs : Prop where
  [ideals (k : IntermediateField ℚ Qbar) [NumberField k] : Ideals k]
  [densities : Densities]
  [links {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData k ℓ) : Links S]

scoped instance fgx1403_1 : FoundationFieldType (@Inputs.ideals) := @Inputs.ideals
scoped instance fgx1403_2 : FoundationFieldType (@Inputs.densities) := @Inputs.densities
scoped instance fgx1403_3 : FoundationFieldType (@Inputs.links) := @Inputs.links

instance [Calculus] : Inputs := {}

variable [Inputs]

theorem most_small {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)
    (h : SmallTraces S.ρ β) : ∃ C > 0, HoldsForMostPlaces D fun ω => ∃ a : ℤ, S.f (T.galois (T.θ ω)) = a ∧ |(a : ℝ)| ≤ C * (ω.1 : ℝ) ^ β := by
  obtain ⟨C, h⟩ := h
  refine ⟨max C 1, by positivity, most_iff.2 ?_⟩
  filter_upwards [most_iff.1 ((Densities.most_iff (D := D)).2 (Densities.densityOne_iff.1 h)),
    most_le_likely (likely_of_ae (D := D) (Q := fun ω => S.Good ω.1 ∧ IsFrobMod ω.1 (T.galois (T.θ ω)))
      ((eventually_primes_iff.2 (Links.eventually_good (S := S))).mono fun p g => (T.isFrobenius p).mono fun _ f => ⟨g, f⟩))] with ω h ⟨g, τ, f, i⟩
  rw [← pow_one (T.galois _), f_congr g i, pow_one]
  by_cases m : τ ∈ k.fixingSubgroup
  swap; · exact ⟨0, by simp [f_eq_zero m], by simp only [Int.cast_zero, abs_zero]; positivity⟩
  obtain ⟨𝔭, o, s, -⟩ := Ideals.exists_selects g.prime f (inertia_le g)
  have s : Selects τ (𝔭 1) := by simpa using s 1
  have d := Nat.dvd_one.1 (s.pow_mem.1 (by rwa [pow_one]))
  have n : normOf (𝔭 1) = ω.1 := by rw [Ideals.normOf_eq, d, (o _).2 ⟨1, rfl⟩, pow_one]
  obtain ⟨a, e, l⟩ := h _ n _ s.isFrobAt
  exact ⟨a, by simpa [← f_coe, d] using e, by grw [l, n, ← le_max_left]⟩

theorem Congruences.integerTraces (h : Congruences) : IntegerTraces := by
  rintro k _ ℓ _ S 𝔭 ⟨p, g, m⟩
  obtain rfl : primeOf 𝔭 = p := (Ideals.natCast_mem g.prime).1 m
  rcases S.r.eq_zero_or_pos with r | r
  · have : IsEmpty (Fin S.r) := by rw [r]; infer_instance
    exact ⟨1, by simp, by simp⟩
  obtain ⟨τ, s, i⟩ := Ideals.isFrobAt_exists_pow (Ideals.isFrobAt_frobAt 𝔭) (inertia_le g)
  have := g.prime.pos
  obtain ⟨Q, e, b⟩ := exists_poly (S := S) fun β t => Fractions.charpoly (A := S.ρ (frobAt 𝔭)) (B := (primeOf 𝔭 ^ β) ^ degOf 𝔭) (by positivity) <|
    Approximable.fractions (by positivity) <| by
      simpa only [trace_pow, f_congr g i, pow_mul] using (h r g s.isFrobenius.mod t).comp_mul (degOf 𝔭)
  refine ⟨Q, fun σ f => ?_, fun β => by simpa only [Ideals.normOf_eq, Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg _)] using b β⟩
  obtain ⟨a, i⟩ := Ideals.isFrobAt_exists_conj (Ideals.isFrobAt_frobAt 𝔭) f
  rw [← mul_inv_cancel_left (a * frobAt 𝔭 * a⁻¹) σ, map_mul, show S.ρ (_ * σ) = 1 from (g.unramified (Ideals.inInertiaAt_inInertia i)).2, mul_one,
    map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left, e]

end GaussianFoundations.SlidingFunctions.Traces
end

-- SlidingFunctions/IntegerTraces/Consequences.lean
section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Polynomial Matrix
namespace Traces
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {σ : GalQ} {M : Coefs ℓ}

theorem norm_det (σ : k.fixingSubgroup) : ‖(S.ρ σ).det‖ = 1 := by
  have : CompactSpace k.fixingSubgroup := isCompact_iff_compactSpace.1 k.fixingSubgroup_isClosed.isCompact
  obtain ⟨C, c⟩ := (isCompact_range (map_continuous S.ρ).matrix_det.norm).bddAbove
  have l (σ) : ‖(S.ρ σ).det‖ ≤ 1 := not_lt.1 fun l => let ⟨n, h⟩ := pow_unbounded_of_one_lt C l; h.not_ge (c ⟨σ ^ n, by simp⟩)
  have e : ‖(S.ρ σ).det‖ * ‖(S.ρ σ⁻¹).det‖ = 1 := by rw [← norm_mul, ← det_mul, ← map_mul]; simp
  nlinarith [l σ, l σ⁻¹, norm_nonneg (S.ρ σ).det]

theorem aeval_eq_zero (o : M.IsModuleOfSystem S) {P : ℤ[X]}
    (h : ∀ x : GalQ ⧸ k.fixingSubgroup, ∃ m, aeval (S.ρ ⟨x.out⁻¹ * σ * x.out⁻¹⁻¹, m⟩) P = 0) : aeval (M.act σ) P = 0 := by
  refine toLin'.map_eq_zero_iff.1 (LinearMap.ext_on_range M.span_f fun g => M.faithful _ fun τ => PadicInt.coe_eq_zero.1 ?_)
  have e (j : ℕ) : (M.type 0 ᵥ* M.act τ ⬝ᵥ (M.act σ ^ j) *ᵥ M.act g *ᵥ M.f : ℤ_[ℓ]) = S.f (τ * σ ^ j * g) := by
    rw [← o]; simp [Coefs.form, dotProduct_mulVec, mul_assoc]
  simp only [toLin'_apply, aeval_eq_sum_range, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [zsmul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast, e]
  obtain ⟨m, z⟩ := h g
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul k.fixingSubgroup g
  generalize Quotient.out (g : GalQ ⧸ k.fixingSubgroup) = y at m z e
  set b : k.fixingSubgroup := ⟨_, m⟩
  have e (j : ℕ) : τ * σ ^ j * g = τ * y * ↑(b ^ j * a⁻¹) := by
    rw [Subgroup.coe_mul, Subgroup.coe_pow, conj_pow]; simp [e, mul_assoc]
  simp only [e]
  by_cases n : τ * y ∈ k.fixingSubgroup
  · have := congrArg (fun A => (S.ρ ⟨_, n⟩ * (A * S.ρ a⁻¹)).trace) z
    simp only [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, ← map_pow, ← map_mul,
      ← f_coe] at this
    simpa using this
  · exact Finset.sum_eq_zero fun j _ => by rw [f_eq_zero (mt (mul_mem_cancel_right (SetLike.coe_mem _)).1 n), mul_zero]

theorem exists_le_pow (C β : ℝ) : ∃ n : ℕ, ∀ p : ℕ, p.Prime → C * (p : ℝ) ^ β ≤ p ^ n := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt C one_lt_two
  refine ⟨n + ⌈β⌉₊, fun p hp => ?_⟩
  have l : (2 : ℝ) ≤ p := mod_cast hp.two_le
  rw [pow_add, ← Real.rpow_natCast _ ⌈β⌉₊]
  gcongr; exacts [by grw [h, l], by linarith, Nat.le_ceil β]

variable [Traces.Inputs] (h : IntegerTraces)
include h

theorem f_pow (g : S.Good p) (f : IsFrobMod p σ) (j : ℕ) :
    ∃ a : ℤ, S.f (σ ^ j) = a ∧ ∀ β, SmallTraces S.ρ β → |(a : ℝ)| ≤ S.r * ((p : ℝ) ^ β) ^ j := by
  obtain ⟨τ, f, i⟩ := f
  rw [f_congr g i]
  by_cases m : τ ^ j ∈ k.fixingSubgroup
  swap; · exact ⟨0, by simp [f_eq_zero m], fun _ _ => by simp only [Int.cast_zero, abs_zero]; positivity⟩
  obtain ⟨𝔭, o, s, -⟩ := Ideals.exists_selects g.prime f (inertia_le g)
  have s : Selects τ (𝔭 1) := by simpa using s 1
  have o := (o _).2 ⟨1, rfl⟩
  obtain ⟨j, rfl⟩ := s.pow_mem.1 m
  obtain ⟨Q, e, b⟩ := h k ℓ S (𝔭 1) ⟨p, g, (Ideals.natCast_mem g.prime).2 o⟩
  have e := e _ s.isFrobAt
  have q : Q.Monic := monic_of_injective (f := Int.castRingHom ℚ_[ℓ]) Int.cast_injective (e ▸ charpoly_monic _)
  have d : Q.natDegree = S.r := by rw [← q.natDegree_map (Int.castRingHom ℚ_[ℓ]), ← e]; simp
  refine ⟨_, .trans (by rw [trace_pow, pow_mul]) (Arithmetic.trace_eq_powerSum q e j), fun β t => ?_⟩
  rw [← Complex.norm_intCast, Arithmetic.cast_powerSum ℂ q]
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (((p : ℝ) ^ β) ^ (degOf (𝔭 1) * j)) ?_).trans_eq ?_)
  · simp only [Multiset.forall_mem_map_iff]
    intro z r
    grw [norm_pow, b β t z r, Ideals.normOf_eq, o, pow_mul, Real.rpow_pow_comm p.cast_nonneg, Nat.cast_pow]
  · simp [IsAlgClosed.card_aroots_eq_natDegree, d]

theorem charpoly_pow {j : ℕ} (g : S.Good p) (f : IsFrobMod p σ) (m : σ ^ j ∈ k.fixingSubgroup) : ∃ Q : ℤ[X],
    (S.ρ ⟨_, m⟩).charpoly = Q.map (Int.castRingHom _) ∧ ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ ((p : ℝ) ^ β) ^ j :=
  have := g.prime.pos
  exists_poly fun β t => Fractions.charpoly (by positivity) <| .of_int (C := S.r) (by positivity) fun i =>
    (f_pow h g f (j * i)).imp fun a h => by simpa only [trace_pow, pow_mul] using And.intro h.1 (h.2 β t)

theorem induced {I n : Type} [Fintype I] [Fintype n] [DecidableEq n] (γ : I → GalQ) {A : Matrix n n ℚ_[ℓ]} (g : S.Good p) (f : IsFrobMod p σ)
    (t : ∀ j : ℕ, (A ^ j).trace = ∑ i, S.f (γ i * σ ^ j * (γ i)⁻¹)) :
    ∃ Q : ℤ[X], A.charpoly = Q.map (Int.castRingHom _) ∧ ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ (p : ℝ) ^ β := by
  have := g.prime.pos
  refine exists_poly fun β s => Fractions.charpoly (by positivity) <| .of_int (C := ∑ _ : I, S.r) (by positivity) fun j => ?_
  choose a e l using fun i => f_pow h g (f.conj (γ i)) j
  refine ⟨∑ i, a i, by simp only [t, Int.cast_sum, ← e, conj_pow], ?_⟩
  rw [Int.cast_sum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => l i β s)

theorem integral_of (o : M.IsModuleOfSystem S) (i : M.IsIntegral M.f) : M.Integral := by
  refine ⟨i, ?_⟩
  have := Subgroup.quotient_finite_of_isOpen _ k.fixingSubgroup_isOpen
  have := Fintype.ofFinite (GalQ ⧸ k.fixingSubgroup)
  have := k.fixingSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨d, d0, m⟩ : ∃ d > 0, ∀ σ : GalQ, σ ^ d ∈ k.fixingSubgroup := ⟨k.fixingSubgroup.normalCore.index,
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun σ => Subgroup.normalCore_le _ (Subgroup.pow_index_mem _ σ)⟩
  obtain ⟨β, s⟩ := S.small
  obtain ⟨b, hb⟩ := exists_le_pow 1 β
  let n := Fintype.card (GalQ ⧸ k.fixingSubgroup) * S.r
  refine ⟨max (n * d) (b * d * n + n), fun p g' => ?_⟩
  have g := (Links.coefs_good o).1 g'
  obtain ⟨σ, f⟩ := exists_isFrobenius g.prime
  choose Q e r using fun x : GalQ ⧸ k.fixingSubgroup => charpoly_pow h g (f.mod.conj x.out⁻¹) (m _)
  have q (x) : (Q x).Monic := monic_of_injective (f := Int.castRingHom ℚ_[ℓ]) Int.cast_injective (e x ▸ charpoly_monic _)
  have mo := monic_prod_of_monic .univ Q fun x _ => q x
  have dg : (∏ x, Q x).natDegree = n := by
    simp [natDegree_prod_of_monic _ _ fun x _ => q x, ← (q _).natDegree_map (Int.castRingHom ℚ_[ℓ]), ← e, n]
  refine ⟨expand ℤ d (∏ x, Q x), by rw [natDegree_expand, dg]; exact le_max_left .., fun j => ?_, ?_, fun τ t => ?_⟩
  · rw [coeff_expand d0]
    split_ifs; swap; · simp
    have := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := (p ^ b) ^ d) (j / d) mo (IsAlgClosed.splits _) fun z hz => by
      obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 ((map_prod ..).symm.trans (mem_aroots.1 hz).2)
      grw [r x β s z (mem_aroots.2 ⟨(q x).ne_zero, hx⟩), ← hb p g.prime, one_mul]
    rw [coeff_map, eq_intCast, Complex.norm_intCast, dg] at this
    have l : ((p ^ b) ^ d) ^ (n - j / d) * n.choose (j / d) ≤ p ^ max (n * d) (b * d * n + n) := by
      refine le_trans ?_ (Nat.pow_le_pow_right g.prime.pos (le_max_right ..))
      rw [pow_add, ← pow_mul, ← pow_mul, ← mul_assoc]
      gcongr; exacts [g.prime.pos, Nat.sub_le .., (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_left g.prime.two_le _)]
    exact Int.cast_le.1 (by simpa using this.trans (by exact_mod_cast l : _ ≤ (p : ℝ) ^ max (n * d) (b * d * n + n)) : ((_ : ℤ) : ℝ) ≤ _)
  · rw [← Padic.norm_intCast_lt_one_iff, coeff_expand d0, ite_eq_left (dvd_zero d), Nat.zero_div, coeff_zero_prod, Int.cast_prod, norm_prod]
    exact (Finset.prod_eq_one fun x _ => by
      have := norm_det (S := S) ⟨_, m (x.out⁻¹ * σ * x.out⁻¹⁻¹)⟩
      rw [det_eq_sign_charpoly_coeff, e] at this; simpa using this).not_lt
  · have z : aeval (M.act σ) (expand ℤ d (∏ x, Q x)) = 0 := by
      rw [expand_aeval, ← map_pow]
      refine aeval_eq_zero o fun x => ?_
      rw [← conj_pow]
      exact ⟨m _, aeval_eq_zero_of_dvd_aeval_eq_zero (Finset.dvd_prod_of_mem Q (Finset.mem_univ x))
        (by rw [← aeval_map_algebraMap ℚ_[ℓ], algebraMap_int_eq, ← e, aeval_self_charpoly])⟩
    obtain ⟨c, e⟩ := f.mod.isConj M.act.toMonoidHom g'.unramified g.prime t.mod
    have e (j : ℕ) : M.act τ ^ j * c = c * M.act σ ^ j := (e.pow_right j).eq.symm
    rw [← c.mul_right_eq_zero] at z
    rw [← c.mul_left_eq_zero]
    simpa only [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, e] using z

theorem isIntegral (o : M.IsModuleOfSystem S) (t : M.t = 0) : M.IsIntegral M.f := by
  obtain ⟨β, s⟩ := S.small
  refine (exists_le_pow S.r β).imp fun C c p σ g f i => ?_
  obtain rfl : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
  obtain ⟨a, e, l⟩ := f_pow h ((Links.coefs_good o).1 g) f.mod 1
  rw [pow_one, ← o] at e
  have e : M.form 0 σ ⬝ᵥ M.f = a := Subtype.ext (by simpa using e)
  simpa [Coefs.int, e] using (l β s).trans (by simpa using c p g.prime)

end Traces

theorem IntegerTraces.facts [Traces.Inputs] (h : IntegerTraces) : IntegerFacts := ⟨h, Traces.charpoly_pow h, Traces.f_pow h, Traces.induced h,
  Traces.integral_of h, fun o t => Traces.integral_of h o (Traces.isIntegral h o t)⟩

end GaussianFoundations.SlidingFunctions
end

