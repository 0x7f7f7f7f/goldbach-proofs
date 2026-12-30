import Conjectures.Bsd.PortErStripZeroFree.L036
import Conjectures.Bsd.PortErStripZeroFree.L054
import Conjectures.Bsd.PortErStripZeroFree.L058
import Conjectures.Bsd.PortErStripZeroFree.L060
import Conjectures.Bsd.PortErStripZeroFree.L061

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Hecke/Equidistribution.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Ideles Filter Topology MeasureTheory Set

variable {K : Type} [Field K] [NumberField K]

theorem tendsto_primeMass {ι Y : Type} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.Regular]
    {l : Filter ι} {x : ι → DegOne K → Y} (fin : ∀ i S, IsCompact S → (x i ⁻¹' S).Finite)
    (h : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * f (x i v)) l (𝓝 (∫ u, f u ∂μ)))
    {O : Set Y} (b : Bornology.IsBounded O) (null : μ (frontier O) = 0) : Tendsto (fun i => primeMass (x i ⁻¹' O)) l (𝓝 (μ.real O)) := by
  have sum (i) {f : Y → ℝ} (k : HasCompactSupport f) : Summable fun v : DegOne K => Real.log (pnorm v.1) / pnorm v.1 * f (x i v) :=
    summable_of_hasFiniteSupport ((fin i _ k).subset fun _ n => subset_tsupport f (right_ne_zero_of_mul n))
  have supp : HasCompactSupport (O.indicator (1 : Y → ℝ)) := .intro b.isCompact_closure fun _ n => indicator_of_notMem (mt (subset_closure ·) n) _
  have eq (i) : primeMass (x i ⁻¹' O) = ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * O.indicator 1 (x i v) := by
    rw [primeMass, finsum_mem_def, ← tsum_eq_finsum (L := .unconditional _)
      ((fin i _ b.isCompact_closure).subset (support_indicator_subset.trans (preimage_mono subset_closure)))]
    exact tsum_congr fun v => by by_cases m : x i v ∈ O <;> simp [m]
  have between {S U : Set Y} (k : IsCompact S) (o : IsOpen U) (sub : S ⊆ U) (fin : μ U ≠ ⊤) : ∃ f : Y → ℝ, Continuous f ∧ HasCompactSupport f ∧
      S.indicator 1 ≤ f ∧ f ≤ U.indicator 1 ∧ μ.real S ≤ ∫ u, f u ∂μ ∧ ∫ u, f u ∂μ ≤ μ.real U := by
    obtain ⟨f, one, zero, supp, m⟩ := exists_continuous_one_zero_of_isCompact k o.isClosed_compl (disjoint_compl_right_iff_subset.2 sub)
    have a : S.indicator 1 ≤ ⇑f := indicator_le' (fun _ k => (one k).ge) fun u _ => (m u).1
    have b : ⇑f ≤ U.indicator 1 := le_indicator (fun u _ => (m u).2) fun _ k => (zero k).le
    have i : Integrable f μ := f.2.integrable_of_hasCompactSupport supp
    rw [← integral_indicator_one k.measurableSet, ← integral_indicator_one o.measurableSet]
    exact ⟨f, f.2, supp, a, b, integral_mono ((integrableOn_const k.measure_ne_top).integrable_indicator k.measurableSet) i a,
      integral_mono i ((integrableOn_const fin).integrable_indicator o.measurableSet) b⟩
  refine tendsto_order.2 ⟨fun a lt => ?_, fun a lt => ?_⟩
  · obtain neg | pos := lt_or_ge a 0
    · exact .of_forall fun _ => neg.trans_le (primeMass_nonneg _)
    obtain ⟨S, sub, k, lt⟩ := isOpen_interior.exists_lt_isCompact
      (((ENNReal.ofReal_lt_iff_lt_toReal pos b.measure_lt_top.ne).2 lt).trans_eq (measure_interior_of_null_frontier null).symm)
    obtain ⟨f, c, s, -, le, i, -⟩ := between k isOpen_interior sub (b.subset interior_subset).measure_lt_top.ne
    filter_upwards [(h f c s).eventually_const_lt (((ENNReal.ofReal_lt_iff_lt_toReal pos k.measure_ne_top).1 lt).trans_le i)] with i lt
    refine lt.trans_le (eq i ▸ (sum i s).tsum_le_tsum (fun v => ?_) (sum i supp))
    gcongr; exact (le _).trans (indicator_le_indicator_of_subset interior_subset zero_le_one _)
  · obtain ⟨U, sub, o, lt⟩ := (closure O).exists_isOpen_lt_of_lt _
      ((measure_closure_of_null_frontier null).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt b.measure_lt_top.ne).2 lt))
    obtain ⟨f, c, s, le, -, -, i⟩ := between b.isCompact_closure o sub lt.ne_top
    filter_upwards [(h f c s).eventually_lt_const (i.trans_lt (ENNReal.toReal_lt_of_lt_ofReal lt))] with i lt
    refine lt.trans_le' (eq i ▸ (sum i supp).tsum_le_tsum (fun v => ?_) (sum i s))
    gcongr; exact (indicator_le_indicator_of_subset subset_closure zero_le_one _).trans (le _)

variable [Facts K]

theorem exists_char_class (a : Ideles.Class K) (n : a ≠ 1) : ∃ χ : Ideles.Class K →ₜ* Circle, χ a ≠ 1 := by
  by_cases z : pos a = 0
  swap; exact ⟨normChar K (Real.pi / pos a), fun e => Circle.exp_pi_ne_one (div_mul_cancel₀ Real.pi z ▸ e)⟩
  let G : Subgroup (Ideles.Class K) := ⟨⟨⟨pos ⁻¹' {0}, by simp +contextual⟩, by simp⟩, by simp⟩
  have : CompactSpace G := isCompact_iff_compactSpace.1 (Facts.isCompact_preimage_pos isCompact_singleton)
  let f : Ideles.Class K →ₜ* G := ⟨.mk' (fun z => ⟨z / real K (pos z), by simp [G]⟩) fun x y => by simp [real_add, mul_div_mul_comm],
    continuous_induced_rng.2 (by (have mathRule0 := @GaussianFoundations.Ideles.continuous_real; (have mathRule0 := @GaussianFoundations.Ideles.continuous_pos; fun_prop)) : Continuous fun z => z / real K (pos z))⟩
  exact (exists_char (a := f a) fun e => (by simpa [z] : a / real K (pos a) ≠ 1) congr($e.1)).elim fun χ h => ⟨χ.comp f, h⟩

variable (K) in
theorem equidistribution : HeckeEquidistribution K := fun f c k => by
  have t := weyl (f := (f ·)) exists_char_class continuous_pos (fun _ _ => Facts.isCompact_preimage_pos isCompact_Icc)
    (by simp [sub_eq_add_neg]) (tame_primes K) (tame_half K) (fun χ => ?_) (by fun_prop) (k.comp_left Complex.ofReal_zero)
  · simp only [integral_complex_ofReal, ← Complex.ofReal_sub] at t
    obtain ⟨y, b⟩ := k.bddBelow_image continuous_pos.continuousOn
    refine tendsto_sub_nhds_zero_iff.1 ((tendsto_ofReal_iff.1 t).congr' (((eventually_gt_atTop (-y)).comap pos).mono fun z l => ?_))
    dsimp only
    rw [integral_primes, half, setIntegral_eq_integral_of_forall_compl_eq_zero fun u n => ?_, integral_mul_right_eq_self]; rfl
    exact image_eq_zero_of_notMem_tsupport fun m => by have := b ⟨_, m, rfl⟩; simp at this n; linarith
  have an {μ} (h : Tame μ pos) (s : ℂ) (l : 1 < s.re) : ContinuousAt (fun s => laplace μ pos (χ ·) (s - 1)) s :=
    ((h.converges_char χ).analyticAt h.measurable (s - 1) (by simpa)).continuousAt.comp (f := (· - 1)) (by fun_prop)
  obtain ⟨G, e, a⟩ := ((residues_primes χ).sub (residues_half χ (c := 1) le_rfl)).exists_analytic fun s l =>
    (an (tame_primes K) s l).sub (an (tame_half K) s l)
  refine ⟨fun s => G (s + 1), fun s l => ?_, fun s l => by simpa using e (s + 1) (by simpa)⟩
  have l : 1 ≤ (s + 1).re := by simpa
  exact ((a _ (by linarith) (sub_eq_zero.2 (res_eq_polar χ l))).continuousAt.comp (f := (· + 1)) (by fun_prop)).continuousWithinAt

theorem hasCompactSupport_comp {Y : Type} [TopologicalSpace Y] {q : Ideles.Class K → Y} {X : Y → ℝ} (c : Continuous X) (e : ∀ z, X (q z) = pos z)
    {f : Y → ℝ} (k : HasCompactSupport f) : HasCompactSupport fun z => f (q z) :=
  .intro (Facts.isCompact_preimage_pos (k.image c)) fun z n => image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, e z⟩

theorem tendsto_flow {Z : Flow} (q : Onto K Z) (f : Z → ℝ) (c : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun z => ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * f (q.map (primeClass v.1) * z⁻¹))
      (comap Z.pos atTop) (𝓝 (∫ u, f u)) := by
  have p := Facts.measurePreserving q
  rw [← map_comap_of_surjective q.surjective (comap _ _), tendsto_map'_iff, comap_comap, ← p.map_eq,
    integral_map p.aemeasurable c.aestronglyMeasurable]
  simpa [Function.comp_def] using equidistribution K _ (c.comp q.map.continuous) (hasCompactSupport_comp Z.continuous_pos q.pos_map k)

variable (K)

theorem tendsto_window {h : ℝ} (p : 0 ≤ h) :
    Tendsto (fun a => primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Ioc a (a + h)}) atTop (𝓝 h) := by
  have := tendsto_primeMass (x := fun a (v : DegOne K) => Real.log (pnorm v.1) - a) (l := atTop) (μ := volume)
    (fun a S k => k.bddAbove.elim fun y b => (finite_log_le K (y + a)).subset fun _ m => sub_le_iff_le_add.1 (b m))
    (fun f c k => ?_) (Metric.isBounded_Ioc 0 h) ((convex_Ioc 0 h).addHaar_frontier _)
  · simpa [p, preimage, add_comm h] using this
  have p := Facts.measurePreserving_pos (K := K)
  rw [← p.map_eq, integral_map p.aemeasurable c.aestronglyMeasurable]
  simpa [Function.comp_def, sub_eq_add_neg] using (equidistribution K _ (c.comp continuous_pos)
    (hasCompactSupport_comp continuous_id (fun _ => rfl) k)).comp (f := real K) (x := atTop) (by simp [Function.comp_def, Tendsto, ← map_le_iff_le_comap])

theorem mertens (ε : ℝ) (p : 0 < ε) : ∀ᶠ a : ℝ in atTop, ∀ b, a ≤ b →
    |primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Ioc a b} - (b - a)| ≤ ε * (b - a + 1) := by
  let M (a b : ℝ) := primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Ioc a b}
  have add {a b c} (x : a ≤ b) (y : b ≤ c) : M a c = M a b + M b c := by
    simp only [M, ← Ioc_union_Ioc_eq_Ioc x y]
    exact finsum_mem_union ((Ioc_disjoint_Ioc_of_le le_rfl).preimage _) ((finite_log_le K b).subset fun _ m => m.2)
      ((finite_log_le K c).subset fun _ m => m.2)
  have M₀ (a b) : 0 ≤ M a b := primeMass_nonneg _
  obtain ⟨h, h₀, lt⟩ := exists_pos_mul_lt p (1 + ε)
  obtain ⟨y, near⟩ : ∃ y, ∀ a ≥ y, |M a (a + h) - h| < ε * h := Metric.tendsto_atTop.1 (tendsto_window K h₀.le) _ (mul_pos p h₀)
  refine eventually_atTop.2 ⟨y, fun a ge b le => show |M a b - _| ≤ _ from ?_⟩
  obtain ⟨n, u⟩ := exists_lt_nsmul h₀ (b - a)
  induction n generalizing a with
  | zero => rw [zero_smul] at u; linarith
  | succ n ih =>
    obtain ⟨_, _⟩ := abs_lt.1 (near a ge)
    obtain c | c := le_total b (a + h)
    · refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [add le c, M₀ a b, M₀ b (a + h)]
    obtain ⟨_, _⟩ := abs_le.1 (ih (a + h) (by linarith) c (by rw [succ_nsmul] at u; linarith))
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [add (by linarith : a ≤ a + h) c]

theorem chebyshev : ∃ C > 0, ∀ a b : ℝ, a ≤ b → primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Icc a b} ≤ C * (b - a + 1) := by
  obtain ⟨C, fin, le⟩ := (tame_primes K).window
  refine ⟨C.toReal + 1, by positivity, fun a b l => ?_⟩
  have p := sub_nonneg.2 l
  have : primes K (pos ⁻¹' Icc a b) ≤ primes K (⋃ n ∈ Finset.range (⌊b - a⌋₊ + 1), pos ⁻¹' Icc (a + n) (a + n + 1)) := measure_mono fun z m =>
    mem_iUnion₂.2 ⟨⌊pos z - a⌋₊, Finset.mem_range_succ_iff.2 (Nat.floor_mono (by linarith [m.2])),
      by linarith [Nat.floor_le (sub_nonneg.2 m.1)], by linarith [Nat.lt_floor_add_one (pos z - a)]⟩
  grw [measure_biUnion_finset_le, Finset.sum_le_card_nsmul _ _ _ fun _ _ => le _, primes_apply (S := pos ⁻¹' Icc a b) (y := b) (fun _ m => m.2), nsmul_eq_mul,
    ENNReal.ofReal_le_iff_le_toReal (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_natCast, Finset.card_range, Nat.cast_succ,
    Nat.floor_le p] at this
  simp only [mem_preimage, pos_primeClass] at this
  linarith

instance instPrimeFacts : PrimeFacts K where
  equidistribution := equidistribution K
  tendsto_flow := tendsto_flow
  tendsto_set {Z} q _ := tendsto_primeMass (fun z S k => (k.bddAbove_image Z.continuous_pos.continuousOn).elim fun y b =>
    (finite_log_le K (y + Z.pos z)).subset fun v m => by simpa using b ⟨_, m, rfl⟩) (tendsto_flow q)
  mertens := mertens K
  chebyshev := chebyshev K
  exists_prime c l := by
    have p := Real.log_pos l
    filter_upwards [Real.tendsto_log_atTop.eventually ((tendsto_window K p.le).eventually_ne p.ne'), eventually_gt_atTop 0] with x n x₀
    obtain ⟨v, ⟨a, b⟩, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero n
    have : (0 : ℝ) < pnorm v.1 := mod_cast v.2.pos
    rw [add_comm, ← Real.log_mul (by positivity) x₀.ne'] at b
    exact ⟨v, (Real.log_lt_log_iff x₀ this).1 a, (Real.log_le_log_iff this (by positivity)).1 b⟩

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/WeilInequality.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
end GaussianFoundations.HeckeCharacters₂
section
open GaussianFoundations GaussianFoundations.HeckeCharacters₂
open Ideles Statement Filter Topology MeasureTheory Set Complex

variable {K : Type} [Field K] [NumberField K] (f : Ideles.Class K → ℝ) (C : ℝ) (χ : Ideles.Class K →ₜ* Circle) {s : ℂ} {β : ℝ}

def GaussianFoundations.HeckeCharacters₂.primeSum (z : Ideles.Class K) : ℝ := ∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹)

def GaussianFoundations.HeckeCharacters₂.slack (z : Ideles.Class K) : ℝ := Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2) - primeSum f z

def GaussianFoundations.HeckeCharacters₂.characterMellinTransform (s : ℂ) : ℂ := ∫ u, exp (s * pos u) * (χ u : ℂ)⁻¹ * f u

structure GaussianFoundations.HeckeCharacters₂.Bounds : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f
  nonneg : 0 ≤ f
  ne_zero : f ≠ 0
  small (u) : f u ≠ 0 → pos u < Real.log 2
  slack (z) : 0 ≤ slack f C z

variable {f C}

theorem GaussianFoundations.HeckeCharacters₂.hasSum_primeSum (k : HasCompactSupport f) (z) :
    HasSum (fun v : DegOne K => Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹)) (primeSum f z) :=
  (summable_of_hasFiniteSupport ((finite_support k z).subset fun _ h => by exact right_ne_zero_of_mul h)).hasSum

theorem GaussianFoundations.WeilBound.exists_bounds (W : WeilBound K) {P : ℂ × ℝ → Prop} (near : ∀ᶠ x in 𝓝 (1, 0), P x) :
    ∃ f C, Bounds f C ∧ ∀ u, f u ≠ 0 → P (χ u, pos u) := by
  obtain ⟨ε, p, near⟩ := Metric.eventually_nhds_iff.1 (near.and ((eventually_lt_nhds (Real.log_pos one_lt_two)).prod_inr_nhds _))
  obtain ⟨f, c, k, f₀, n, small, C, y, le⟩ := W χ ε p
  have near (u h) := @near (χ u, pos u) (by simpa [dist_eq_norm] using small u h)
  obtain ⟨B, b⟩ := c.bddAbove_range_of_hasCompactSupport k
  have B₀ : 0 ≤ B := (f₀ 1).trans (b ⟨1, rfl⟩)
  let T := (finite_log_le K (y + ε)).toFinset
  let A := ∑ v ∈ T, Real.log (pnorm v.1) * B
  refine ⟨f, max C A, ⟨c, k, f₀, n, fun u h => (near u h).2, fun z => sub_nonneg.2 ?_⟩, fun u h => (near u h).1⟩
  obtain l | l := le_total y (pos z)
  · grw [← le_max_left]; exact le z l
  refine le_add_of_nonneg_of_le (mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun u => mul_nonneg (Real.exp_nonneg _) (f₀ u))) ?_
  grw [← le_max_right, primeSum, tsum_eq_sum' (s := T) fun v n => ?_, Finset.sum_mul]
  · refine Finset.sum_le_sum fun v _ => ?_
    by_cases e : f (primeClass v.1 * z⁻¹) = 0
    · rw [e, mul_zero]; positivity
    have : Real.log 2 ≤ Real.log (pnorm v.1) := by gcongr; exact mod_cast v.2.two_le
    have lt := (near _ e).2
    simp only [pos_mul, pos_primeClass, pos_inv] at lt
    grw [b ⟨_, rfl⟩, ← Real.one_le_exp (by linarith), mul_one]
  have := (abs_lt.1 (small _ (right_ne_zero_of_mul n)).2).2
  simp [T] at this ⊢; linarith

theorem GaussianFoundations.HeckeCharacters₂.mellin_trivialChar (σ : ℝ) : characterMellinTransform f 1 σ = (∫ u, Real.exp (σ * pos u) * f u : ℝ) := by simp [characterMellinTransform, ← integral_complex_ofReal]

variable [Facts K]

namespace GaussianFoundations.HeckeCharacters₂.Bounds
end GaussianFoundations.HeckeCharacters₂.Bounds
section
open GaussianFoundations GaussianFoundations.HeckeCharacters₂ GaussianFoundations.HeckeCharacters₂.Bounds
variable (h : Bounds f C)
include h

theorem GaussianFoundations.HeckeCharacters₂.Bounds.integrable {w : Ideles.Class K → ℂ} (c : Continuous w) : Integrable fun u => w u * f u :=
  (c.mul (continuous_ofReal.comp h.continuous)).integrable_of_hasCompactSupport (h.compact.comp_left ofReal_zero).mul_left

theorem GaussianFoundations.HeckeCharacters₂.Bounds.analyticAt_mellin_char (s) : AnalyticAt ℂ (characterMellinTransform f χ) s := by
  have : Converges volume (-pos ·) (fun u => (χ u : ℂ)⁻¹ * f u) (s.re - 1) := fun s _ => by
    simp only [← mul_assoc]; exact h.integrable (by (have mathRule0 := @GaussianFoundations.Ideles.continuous_pos; fun_prop (disch := simp)))
  exact (this.analyticAt (by (have mathRule0 := @GaussianFoundations.Ideles.continuous_pos; fun_prop)) s (by simp)).congr (.of_forall fun s => by simp [characterMellinTransform, laplace, mul_assoc])

theorem GaussianFoundations.HeckeCharacters₂.Bounds.re_mellin_pos (p : ∀ u, f u ≠ 0 → 0 < (exp (s * pos u) * (χ u : ℂ)⁻¹).re) : 0 < (characterMellinTransform f χ s).re :=
  re_integral_pos h.continuous h.compact h.nonneg h.ne_zero (by (have mathRule0 := @GaussianFoundations.Ideles.continuous_pos; fun_prop (disch := simp))) p

theorem GaussianFoundations.HeckeCharacters₂.Bounds.laplace_primeSum (l : 1 < s.re) : Integrable (fun z => exp (-s * pos z) * (χ z * primeSum f z)) (half K) ∧
    laplace (half K) pos (fun z => χ z * primeSum f z) s = characterMellinTransform f χ s * laplace (primes K) pos (χ ·) (s - 1) := by
  let g (u) : ℂ := exp (s * pos u) * (χ u : ℂ)⁻¹ * f u
  let c (v : DegOne K) : ℂ := Real.log (pnorm v.1) * exp (-s * Real.log (pnorm v.1)) * χ (primeClass v.1)
  have i : Integrable g := h.integrable (by (have mathRule0 := @GaussianFoundations.Ideles.continuous_pos; fun_prop (disch := simp)))
  have i (v : DegOne K) := (i.comp_div_left (primeClass v.1)).const_mul (c v)
  have sum : Summable fun v => ∫ z, ‖c v * g (primeClass v.1 / z)‖ := by
    simp only [norm_mul (c _), integral_const_mul, integral_div_left_eq_self (‖g ·‖)]
    exact (hasSum_laplace χ l).summable.norm.mul_right _
  have H (z) : HasSum (fun v => c v * g (primeClass v.1 / z)) (exp (-s * pos z) * (χ z * primeSum f z)) :=
    (((hasSum_ofReal.2 (hasSum_primeSum h.compact z)).mul_left (χ z : ℂ)).mul_left (exp (-s * pos z))).congr_fun fun v => by
      simp only [c, g, ← div_eq_mul_inv, pos_div, pos_primeClass, map_div, Circle.coe_div, ofReal_sub, ofReal_mul, mul_sub, exp_sub, neg_mul, exp_neg]
      field_simp [Circle.coe_ne_zero]
  refine ⟨(integrable_of_hasSum i sum H).restrict, ?_⟩
  have := hasSum_integral_of_summable_integral_norm i sum
  simp only [(H _).tsum_eq, integral_const_mul, integral_div_left_eq_self g] at this
  rw [laplace, half, setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => ?_, mul_comm]
  · exact this.unique ((hasSum_laplace χ l).mul_right _)
  suffices ∀ v : DegOne K, f (primeClass v.1 * z⁻¹) = 0 by simp [primeSum, this]
  refine fun v => by_contra fun e => ?_
  have : Real.log 2 ≤ Real.log (pnorm v.1) := by gcongr; exact mod_cast v.2.two_le
  have lt := h.small _ e
  simp at lt n; linarith

theorem GaussianFoundations.HeckeCharacters₂.Bounds.residues : Converges (half K) pos (fun z => χ z * HeckeCharacters₂.slack f C z) 1 ∧
    Residues (laplace (half K) pos fun z => χ z * HeckeCharacters₂.slack f C z) fun s => characterMellinTransform f 1 1 * polar χ (s - 1) - characterMellinTransform f χ s * res χ s := by
  have e (s : ℂ) (z) : exp (-s * pos z) * (χ z * HeckeCharacters₂.slack f C z) = characterMellinTransform f 1 1 * (exp (-(s - 1) * pos z) * χ z) +
      C * (exp (-(s - 1 / 2) * pos z) * χ z) - exp (-s * pos z) * (χ z * primeSum f z) := by
    have := mellin_trivialChar (f := f) 1
    simp only [ofReal_one, one_mul] at this
    simp only [this, HeckeCharacters₂.slack, neg_sub', sub_neg_eq_add, add_mul, exp_add]; push_cast; ring_nf
  have a (s : ℂ) (l : 1 < s.re) := ((tame_half K).converges_char χ (s - 1) (by simpa)).const_mul (characterMellinTransform f 1 1)
  have b (s : ℂ) (l : 1 < s.re) := ((tame_half K).converges_char χ (s - 1 / 2) (by simp; linarith)).const_mul (C : ℂ)
  refine ⟨fun s l => by simp only [e]; exact ((a s l).add (b s l)).sub (h.laplace_primeSum χ l).1,
    ((((residues_half χ (c := 1) le_rfl).const_mul (characterMellinTransform f 1 1)).add ((residues_half χ (c := 1 / 2) (by norm_num)).const_mul C)).sub
      ((residues_primes χ).mul (h.analyticAt_mellin_char χ))).congr (fun s l => ?_) fun s l => ?_⟩
  · rw [← (h.laplace_primeSum χ l).2]
    simp only [laplace, e]
    rw [integral_sub ((a s l).fun_add (b s l)) (h.laplace_primeSum χ l).1, integral_add (a s l) (b s l), integral_const_mul, integral_const_mul]
  rw [polar_eq_zero χ (s := s - 1 / 2) (by simp; linarith), mul_zero, add_zero]

theorem GaussianFoundations.HeckeCharacters₂.Bounds.converges (le : 1 / 2 ≤ β) (z : ∀ σ ∈ Ioo β 1, (1 : Hecke K).residue σ = 0) : Converges (half K) pos (HeckeCharacters₂.slack f C ·) β := by
  obtain ⟨c, r⟩ := h.residues 1
  simp only [ContinuousMonoidHom.coe_one, Pi.one_apply, Circle.coe_one, one_mul] at c r
  refine r.converges continuous_pos.measurable (tame_half K).nonneg h.slack c le fun σ l => ?_
  obtain rfl | n := eq_or_ne σ 1
  · simp [res_eq_polar]
  have p := polar_eq_zero (K := K) 1 (s := σ - 1) (sub_ne_zero.2 n)
  obtain u | u := lt_or_ge σ 1
  · simp [p, Matches.res_eq (χ := 1) (ψ := (1 : Hecke K)) (s := σ) (fun v _ _ _ => (Hecke.one_χ v.ne_bot).symm) (le.trans_lt l), z σ ⟨l, u⟩]
  · simp [res_eq_polar, u, p]

end

variable (W : WeilBound K) (z : ∀ σ ∈ Ioo β 1, (1 : Hecke K).residue σ = 0) (ψ : Hecke K)
include W z

theorem GaussianFoundations.WeilBound.residue_eq_zero (le : 1 / 2 ≤ β) (l : β < s.re) (u : s.re < 1) : ψ.residue s = 0 := by
  obtain ⟨χ, m⟩ := exists_matches' ψ
  have c : ContinuousAt (fun x : ℂ × ℝ => (exp (s * x.2) * x.1⁻¹).re) (1, 0) := by fun_prop (disch := simp)
  obtain ⟨f, C, h, p⟩ := W.exists_bounds χ (c.eventually_const_lt (u := 0) (by simp))
  have := (h.residues χ).2.eq_zero le (((h.converges le z).mul (w := (χ ·)) (Continuous.measurable (by fun_prop))
    fun _ => (Circle.norm_coe _).le).analyticAt continuous_pos.measurable) l
  simpa [polar_eq_zero χ (s := s - 1) (sub_ne_zero.2 u.ne), ne_zero_of_re_pos (h.re_mellin_pos χ p), m.res_eq (le.trans_lt l)] using this

theorem GaussianFoundations.WeilBound.residue_nonpos (l : 1 / 2 < β) (u : β < 1) {n : ℕ} (n₀ : 0 < n)
    (order : ∀ v : Place K, IsCoprime v.asIdeal ψ.𝔪 → ψ.χ v.asIdeal ^ n = 1) {ω : ℂ} (root : ω ^ n = 1) {r : ℂ → ℂ}
    (P : Poles (fun p => ∑ 𝔞 ∈ Hecke.ofNorm K p, if ψ.χ 𝔞 = ω then n else 0) r) : (r β).re ≤ 0 := by
  obtain ⟨χ, one, sum, Q⟩ := poles_value ψ n₀ order root
  obtain ⟨f, C, h, p⟩ := W.exists_bounds χ (Eventually.prod_inl_nhds
    (((Polynomial.nthRootsFinset n (1 : ℂ)).erase 1).finite_toSet.isClosed.isOpen_compl.eventually_mem (by simp)) _)
  have e (k : ℕ) : characterMellinTransform f (χ ^ k) β = characterMellinTransform f 1 β := integral_congr_ae (.of_forall fun u => by
    by_cases z : f u = 0
    · simp [z]
    have : χ u = 1 := Circle.ext <| by simpa [Polynomial.mem_nthRootsFinset n₀, one] using p u z
    simp [this])
  let w (z) : ℝ := if χ z = ω then n else 0
  have sum (z) : (w z : ℂ) = _ := .trans (by simp only [w]; split_ifs <;> simp) (sum z).symm
  have R : Residues (laplace (half K) pos fun z => w z * slack f C z) _ :=
    (Residues.sum (fun k => (h.residues (χ ^ k)).2.const_mul (ω⁻¹ ^ k)) (.range n)).congr (fun s l => by
      simp only [laplace, ← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ => ((h.residues (χ ^ k)).1 s l).const_mul _]
      simp only [sum, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (exp _)]) fun _ _ => rfl
  have := R.nonneg l (((h.converges l.le z).mul (w := (w ·)) (C := n) (by simp only [sum]; exact Continuous.measurable (by fun_prop))
    fun _ => by simp only [w]; split_ifs <;> simp).analyticAt continuous_pos.measurable) fun σ => by
      simp only [← ofReal_mul, laplace_ofReal, ofReal_re]
      exact integral_nonneg fun z => by have := h.slack z; simp only [w, Pi.zero_apply]; positivity
  have p := h.re_mellin_pos 1 (s := β) fun u _ => by simp [exp_re, Real.exp_pos]
  simp only [polar_eq_zero _ (s := β - 1) (sub_ne_zero.2 u.ne), e, mul_zero, zero_sub, ← neg_mul, mul_left_comm _ (-characterMellinTransform f 1 β),
    ← Finset.mul_sum] at this
  rw [mellin_trivialChar] at p this
  rw [← P.2.unique Q.2 (ρ := β) l, ← ofReal_neg, re_ofReal_mul] at this
  exact nonpos_of_mul_nonneg_right this (neg_neg_of_pos p)

end
end
end

-- Hecke/RealZeros.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Statement Filter Topology Set Complex Module

variable [Artin.Reciprocity] [∀ (K : Type) [Field K] [NumberField K], Ideles.Facts K]
  (W : ∀ (K : Type) [Field K] [NumberField K], WeilBound K)
  {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
include W

theorem exists_poles_cyclic [IsGalois F K] [IsCyclic Gal(K/F)] (g : Gal(K/F)) : ∃ r, Poles (frobWeight (K := K) (g • ·)) r ∧
    ∀ β ∈ Ioo (1 / 2 : ℝ) 1, (∀ σ ∈ Ioo β 1, (1 : Hecke F).residue σ = 0) → (r β).re ≤ 0 := by
  classical
  have n₀ : 0 < finrank F K := finrank_pos
  have := NeZero.of_pos n₀
  obtain ⟨χ, inj⟩ : ∃ χ : Gal(K/F) →* ℂ, Function.Injective χ :=
    let e := mulEquivOfCyclicCardEq ((IsGalois.card_aut_eq_finrank F K).trans (Complex.card_rootsOfUnity _).symm)
    ⟨(Units.coeHom ℂ).comp ((Subgroup.subtype _).comp e.toMonoidHom), Units.val_injective.comp (Subtype.val_injective.comp e.injective)⟩
  have root (g) : χ g ^ finrank F K = 1 := by rw [← map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one', map_one]
  obtain ⟨ψ, -, -, art⟩ := Artin.Reciprocity.exists_hecke F K χ
  have order (v : Ideles.Place F) (c : IsCoprime v.asIdeal ψ.𝔪) : ψ.χ v.asIdeal ^ finrank F K = 1 := by
    obtain ⟨P, m, ⟨e⟩⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    obtain ⟨g, h⟩ := exists_frob F P
    rw [e, art P g m (e ▸ c) h, root]
  obtain ⟨_, -, -, P⟩ := poles_value ψ n₀ order (root g)
  refine ⟨_, P.congr (ψ.eventually_coprime.mono fun p c hp => ?_), fun β m z => (W F).residue_nonpos z ψ m.1 m.2 n₀ order (root g) P⟩
  simpa only [Finset.mul_sum, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Fintype.sum_ite_eq'] using
    (sum_frobWeight hp (fun 𝔞 => if ψ.χ 𝔞 = χ g then 1 else 0) (fun h => if h = g then 1 else 0) fun P h m e f => by
      simp [art P h m (c hp _ e) f, inj.eq_iff]).symm

variable (F K) in
theorem residue_subfield [IsGalois ℚ K] (σ : ℝ) (mem : σ ∈ Ioo (1 / 2) 1) : (1 : Hecke F).residue σ = 0 := by
  have (g : Gal(K/ℚ)) : ∃ r, Poles (frobWeight (K := K) (g • ·)) r ∧ ∀ β ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ σ ∈ Ioo β 1, (1 : Hecke (IntermediateField.fixedField (.zpowers g))).residue σ = 0) → (r β).re ≤ 0 :=
    let e := IntermediateField.subgroupEquivAlgEquiv (.zpowers g)
    have := e.isCyclic.1 inferInstance
    exists_poles_cyclic W (e ⟨g, Subgroup.mem_zpowers g⟩)
  choose r P neg using this
  have sum (F : Type) [Field F] [NumberField F] [Algebra F K] {σ : ℝ} (l : 1 / 2 < σ) :
      ∑ g : Gal(K/F), (r (g.restrictScalars ℚ) σ).re = finrank F K * ((1 : Hecke F).residue σ).re := by
    have := IsGalois.tower_top_of_isGalois ℚ F K
    simpa using congrArg re ((Poles.sum (fun g : Gal(K/F) => P (g.restrictScalars ℚ)) .univ).unique
      ((1 : Hecke F).poles.const_mul (finrank F K)) (.of_forall fun _ => sum_frobWeight_one F K) (s := σ) l)
  let S := {σ : ℝ | ∃ g, (r g σ).re ≠ 0}
  have zero (F : Type) [Field F] [NumberField F] [Algebra F K] {σ : ℝ} (l : 1 / 2 < σ) (n : σ ∉ S) : (1 : Hecke F).residue σ = 0 :=
    Complex.ext (by simpa [not_exists_not.1 n, finrank_pos.ne'] using sum F l) (Hecke.residue_im _ l)
  refine zero F mem.1 fun m => ?_
  obtain ⟨T, -, cover⟩ := isCompact_Icc.elim_nhds_subcover (fun x => {y | y ∈ S → y = x}) fun x (k : x ∈ Icc σ 1) =>
    (continuous_ofReal.continuousAt.eventually (eventually_all.2 fun g => (P g).2.eventually_zero (ρ := x) (mem.1.trans_le k.1))).mono
      fun y z ⟨g, n⟩ => by_contra fun e => n (congrArg re (z g (mod_cast e)))
  obtain ⟨β, ⟨⟨g, n⟩, l, u⟩, max⟩ := exists_max_image (S ∩ Ico σ 1) id (T.finite_toSet.subset fun y k => by
    obtain ⟨x, a, b⟩ := mem_iUnion₂.1 (cover (Ico_subset_Icc_self k.2))
    exact b k.1 ▸ a) ⟨σ, m, le_rfl, mem.2⟩
  have half := mem.1.trans_le l
  have total := sum ℚ half
  rw [residue_rat β ⟨half, u⟩, zero_re, mul_zero] at total
  exact n ((Finset.sum_eq_zero_iff_of_nonpos fun g _ => neg _ β ⟨half, u⟩ fun x k =>
    zero _ (half.trans k.1) fun m => k.1.not_ge (max x ⟨m, l.trans k.1.le, k.2⟩)).1 total g (Finset.mem_univ g))

theorem riemannHypothesis : Statement.RiemannHypothesis := fun F _ _ ψ => by
  let K := IntermediateField.normalClosure ℚ F (AlgebraicClosure F)
  have : NumberField K := .of_module_finite ℚ K
  have : IsAlgClosure ℚ (AlgebraicClosure F) := .ofAlgebraic ℚ F _
  have : IsGalois ℚ K := .normalClosure ℚ F (AlgebraicClosure F)
  exact ψ.riemannHypothesis_of_residue_eq_zero fun _ => (W F).residue_eq_zero (@residue_subfield _ _ W F K _ _ _ _ _ this) ψ le_rfl

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/AverageLowerBound.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set MeasureTheory Statement Ideles
open scoped Real FourierTransform SchwartzMap

theorem exists_fejer {δ : ℝ} (p : 0 < δ) : ∃ ψ : 𝓢(ℝ, ℂ), (∀ t, ψ t ≠ 0 → |t| < δ) ∧ (∀ x, (‖𝓕 ψ x‖ : ℂ) = 𝓕 ψ x) ∧
    ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1, c ≤ ‖𝓕 ψ x‖ := by
  obtain ⟨b, -, supp, im, ne⟩ := exists_kernel (R := 1 + δ⁻¹) (by positivity)
  refine ⟨SchwartzMap.convolution (.mul ℂ ℂ) b b, fun t n => ?_, ?_⟩
  · rw [SchwartzMap.convolution_apply] at n
    obtain ⟨x, hx, y, hy, rfl⟩ := support_convolution_subset _ n
    refine (abs_add_le ..).trans_lt ((add_lt_add (mem_ball_zero_iff.1 (supp hx)) (mem_ball_zero_iff.1 (supp hy))).trans ?_)
    field_simp; linarith
  simp only [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
  refine ⟨fun x => by rw [← (𝓕 b x).re_add_im, im]; simp, isCompact_Icc.exists_forall_le' (by fun_prop) fun x m => ?_⟩
  exact norm_pos_iff.2 (mul_self_ne_zero.2 (ne x (by rw [abs_of_nonneg m.1]; linarith [m.2, inv_pos.2 p])))

theorem laplace_exp {s c : ℂ} (r : ℂ) (l : c.re < s.re) : IntegrableOn (fun t : ℝ => exp (-s * t) * (r * exp (c * t))) (Ioi 0) ∧
    ∫ t : ℝ in Ioi 0, exp (-s * t) * (r * exp (c * t)) = r / (s - c) := by
  have l : (-s + c).re < 0 := by simpa
  simp only [mul_left_comm _ r, ← exp_add, ← add_mul, integral_const_mul, integral_exp_mul_complex_Ioi l]
  exact ⟨(integrableOn_exp_mul_complex_Ioi l 0).const_mul r, by rw [neg_div, ← div_neg]; simp; ring⟩

theorem local_mean {S : ℝ → ℝ} {β : ℝ} (β₀ : 0 ≤ β) (S₀ : ∀ t, 0 ≤ S t) (conv : Converges (volume.restrict (Ioi 0)) (·) (S ·) β) {B : ℂ → ℂ}
    (an : AnalyticAt ℂ B β) (e : ∀ᶠ s in 𝓝 (β : ℂ), β < s.re → laplace (volume.restrict (Ioi 0)) (·) (S ·) s = B s / (s - β)) :
    ∃ C, ∀ᶠ T in atTop, IntegrableOn S (Ioc T (T + 1)) ∧ ∫ t in Ioc T (T + 1), S t ≤ C * Real.exp (β * T) := by
  let F (t : ℝ) : ℂ := S t - B β * exp (β * t)
  obtain ⟨A, lt⟩ := exists_gt ‖dslope B β β‖
  obtain ⟨δ, δ₀, near⟩ := Metric.eventually_nhds_iff.1 (e.and ((analyticAt_dslope an).continuousAt.norm.eventually_lt_const lt))
  obtain ⟨ψ, supp, real, c, c₀, low⟩ := exists_fejer (δ := δ / 2 / (2 * π)) (by positivity)
  refine ⟨Real.exp (β + 2) / c * ((∫ t, ‖ψ t‖ * A) + ∫ t, ‖B β‖ * ‖𝓕 ψ t‖), ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_inv_atTop_zero.eventually_lt_const (half_pos δ₀)] with T T₁ small
  have T₀ : 0 < T := by linarith
  obtain ⟨σ, eσ⟩ : ∃ σ, σ = β + T⁻¹ := ⟨_, rfl⟩
  have l : β < σ := by simpa [eσ]
  have a : ‖laplace (volume.restrict (Ioi 0)) (·) (fun t => F t * 𝓕 ψ (t - T)) σ‖ ≤ ∫ t, ‖ψ t‖ * A := by
    rw [← (laplace_fourier measurable_id' ψ T (by simp only [F, mul_sub]; exact (conv σ l).sub (laplace_exp (s := σ) (c := β) _ l).1)).2]
    refine norm_integral_le_of_norm_le (ψ.integrable.norm.mul_const _) (.of_forall fun t => ?_)
    by_cases z : ψ t = 0
    · simp [z]
    have l : β < (σ + 2 * π * t * I).re := by simpa
    obtain ⟨e, lt⟩ := @near (σ + 2 * π * t * I) (by
      have := (lt_div_iff₀' (by positivity)).1 (supp t z)
      grw [eσ, ofReal_add, add_assoc, dist_self_add_left, norm_add_le]
      simp [abs_of_pos T₀, abs_of_pos Real.pi_pos]; linarith)
    refine norm_mul_le_of_le (by simp [norm_exp]) (le_of_eq_of_le (congrArg _ ?_) lt.le)
    have k := laplace_exp (c := β) (B β) l
    rw [dslope_of_ne _ fun e => l.ne' (congrArg re e), slope_def_field, sub_div, ← e l, ← k.2]
    simp only [laplace, F, mul_sub]; exact integral_sub (conv _ l) k.1
  have mul {f : ℝ → ℂ} (i : IntegrableOn f (Ioi 0) volume) : IntegrableOn (fun t => f t * 𝓕 ψ (t - T)) (Ioi 0) :=
    Integrable.mul_bdd i (by fun_prop) (.of_forall fun t => (𝓕 ψ).norm_le_seminorm ℝ _)
  have b : ‖∫ t : ℝ in Ioi 0, exp (-σ * t) * (B β * exp (β * t)) * 𝓕 ψ (t - T)‖ ≤ ∫ t, ‖B β‖ * ‖𝓕 ψ t‖ := by
    have i := (((𝓕 ψ).integrable (μ := volume)).norm.const_mul ‖B β‖).comp_sub_right T
    refine (norm_integral_le_of_norm_le i.restrict (ae_restrict_of_forall_mem (measurableSet_Ioi (a := (0 : ℝ))) fun t (p : 0 < t) => ?_)).trans
      ((setIntegral_le_integral i (.of_forall fun t => by positivity)).trans (integral_sub_right_eq_self (‖B β‖ * ‖𝓕 ψ ·‖) T).le)
    rw [mul_left_comm, ← exp_add, norm_mul, norm_mul]; gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (by simp [norm_exp, p, l.le])
  have E (t : ℝ) : exp (-σ * t) * S t * 𝓕 ψ (t - T) = (Real.exp (-σ * t) * S t * ‖𝓕 ψ (t - T)‖ : ℝ) := by simp [real]
  simp only [laplace, F, ← mul_assoc, mul_sub, sub_mul] at a
  have i := mul (conv σ l)
  have j := mul (laplace_exp (s := σ) (c := β) (B β) l).1
  simp only [← mul_assoc] at j b
  have le := norm_add_le_of_le a b
  rw [integral_sub i j, sub_add_cancel] at le
  simp only [E, integral_complex_ofReal, norm_real] at le i
  have i : IntegrableOn (fun t => Real.exp (-σ * t) * S t * ‖𝓕 ψ (t - T)‖) (Ioi 0) := i.re
  have sub : Ioc T (T + 1) ⊆ Ioi 0 := fun t m => T₀.trans m.1
  have iS : IntegrableOn S (Ioc T (T + 1)) := (IntegrableOn.continuousOn_mul_of_subset (g := fun t : ℝ => exp (σ * t)) (by fun_prop)
    (IntegrableOn.mono_set (conv σ l) sub) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).re.congr (.of_forall (by simp [exp_neg]))
  refine ⟨iS, (setIntegral_mono_on iS ((i.mono_set sub).const_mul (Real.exp (β + 2 + β * T) / c)) measurableSet_Ioc fun t m => ?_).trans ?_⟩
  · have := S₀ t
    have u : -(β + 2 + β * T) ≤ -σ * t := by
      have : T⁻¹ * t ≤ 2 := (inv_mul_le_iff₀ T₀).2 (by linarith [m.2])
      rw [eσ]; nlinarith [m.2]
    grw [← low (t - T) ⟨by linarith [m.1], by linarith [m.2]⟩, ← u, Real.exp_neg]
    exact le_of_eq (by field_simp)
  grw [integral_const_mul, setIntegral_mono_set (s := Ioc T (T + 1)) i (.of_forall fun t => by have := S₀ t; positivity) (.of_forall fun _ h => sub h), (le_abs_self _).trans le,
    Real.exp_add]
  exact le_of_eq (by ring)

variable {g : ℝ → ℝ} {a : ℕ → ℝ} (c : Continuous g) (k : HasCompactSupport g) (neg : ∀ u, g u ≠ 0 → u < 0)

include c k in
theorem entire_lap : Differentiable ℂ (lap (g ·)) := fun s => by
  have : Converges volume (-·) (g ·) (s.re - 1) := fun s _ =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (k.comp_left ofReal_zero).mul_left
  exact ((this.analyticAt (by fun_prop) s (by simp)).congr (.of_forall fun s => by simp [lap, laplace])).differentiableAt

def windowSum (g : ℝ → ℝ) (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊t.exp⌋₊, a n * g (Real.log n - t)

include neg

theorem hasSum_windowSum (z : a 0 = 0) (t) : HasSum (fun n : ℕ => a n * g (Real.log n - t)) (windowSum g a t) :=
  hasSum_sum_of_ne_finset_zero fun n => not_imp_comm.1 fun h => Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e => h (by simp [e, z]),
    Nat.le_floor (Real.le_exp_of_log_le (sub_neg.1 (neg _ (right_ne_zero_of_mul h))).le)⟩

include c k

theorem laplace_windowSum (z : a 0 = 0) {s : ℂ} (sum : LSeriesSummable (a ·) s) : IntegrableOn (fun t : ℝ => exp (-s * t) * windowSum g a t) (Ioi 0) ∧
    ∫ t : ℝ in Ioi 0, exp (-s * t) * windowSum g a t = LSeries (a ·) s * lap (g ·) s := by
  let G (u : ℝ) : ℂ := exp (s * u) * g u
  have i : Integrable G := Continuous.integrable_of_hasCompactSupport (by fun_prop) (k.comp_left ofReal_zero).mul_left
  have i (n : ℕ) := (i.comp_sub_left (Real.log n)).const_mul (LSeries.term (a ·) s n)
  have S : Summable fun n => ∫ t, ‖LSeries.term (a ·) s n * G (Real.log n - t)‖ := by
    simp only [norm_mul (LSeries.term ..), integral_const_mul, integral_sub_left_eq_self (‖G ·‖)]
    exact sum.norm.mul_right _
  have H (t : ℝ) : HasSum (fun n => LSeries.term (a ·) s n * G (Real.log n - t)) (exp (-s * t) * windowSum g a t) :=
    ((hasSum_ofReal.2 (hasSum_windowSum neg z t)).mul_left (exp (-s * t))).congr_fun fun n => by
      obtain rfl | h := eq_or_ne n 0
      · simp [z]
      simp only [G, LSeries.term_of_ne_zero h, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 h), ofReal_sub, ofReal_mul, mul_sub, exp_sub, neg_mul,
        exp_neg, natCast_log, mul_comm _ s]
      field_simp
  refine ⟨(integrable_of_hasSum i S H).restrict, ?_⟩
  have := hasSum_integral_of_summable_integral_norm i S
  simp only [(H _).tsum_eq, integral_const_mul, integral_sub_left_eq_self G] at this
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t n => ?_).trans (this.unique (sum.hasSum.mul_right _))
  have (m : ℕ) : g (Real.log m - t) = 0 := by_contra fun e => n ((Real.log_natCast_nonneg m).trans_lt (sub_neg.1 (neg _ e)))
  simp [windowSum, this]

variable {K : Type} [Field K] [NumberField K] (rh : (1 : Hecke K).RiemannHypothesisForCharacter)
include rh

theorem mean_mangoldt (ea : (fun n => (a n : ℂ)) = (1 : Hecke K).mangoldt) {C : ℝ} {S : ℝ → ℝ} (S₀ : ∀ t, 0 ≤ S t)
    (eS : ∀ t, S t = t.exp * (∫ u, u.exp * g u) + C * (t / 2).exp - windowSum g a t) :
    ∃ C, ∀ᶠ T in atTop, IntegrableOn S (Ioc T (T + 1)) ∧ ∫ t in Ioc T (T + 1), S t ≤ C * Real.exp (1 / 2 * T) := by
  obtain ⟨m, τ, E, h⟩ := (1 : Hecke K).exists_E
  obtain ⟨rfl, τ₀⟩ := h.isPower_iff.1 Hecke.isPower_one
  have dg := entire_lap c k
  have ds := (entire_dslope dg 1).analyticAt
  let G (s) := C / (s - (1 / 2 : ℝ)) - dslope (lap (g ·)) 1 s + lap (g ·) s * logDeriv E s
  have an (s : ℂ) (l : 1 / 2 < s.re) : AnalyticAt ℂ G s :=
    have a : AnalyticAt ℂ (logDeriv E) s := (h.mild.1.analyticAt s).deriv.div (h.mild.1.analyticAt s) (h.riemannHypothesis_iff_ne_zero.1 rh s l)
    have n : s - (1 / 2 : ℝ) ≠ 0 := ne_zero_of_re_pos (by simpa using l)
    ((analyticAt_const.fun_div (g := fun s : ℂ => s - (1 / 2 : ℝ)) (analyticAt_id.sub analyticAt_const) n).fun_sub (ds s)).fun_add ((dg.analyticAt s).fun_mul a)
  have eq (s : ℂ) (l : 1 < s.re) : IntegrableOn (fun t : ℝ => exp (-s * t) * S t) (Ioi 0) ∧ G s = laplace (volume.restrict (Ioi 0)) (·) (S ·) s := by
    have x := laplace_exp (s := s) (c := 1) (lap (g ·) 1) l
    have y := laplace_exp (s := s) (c := (1 / 2 : ℝ)) C (by rw [ofReal_re]; linarith)
    have z := laplace_windowSum c k neg (a := a) (s := s) (by simpa [Hecke.mangoldt, LSeries.logMul] using congrFun ea 0)
      (by rw [ea]; exact Hecke.summable_mangoldt _ l)
    have e (t) : (S t : ℂ) = lap (g ·) 1 * exp (1 * t) + C * exp ((1 / 2 : ℝ) * t) - windowSum g a t := by
      simp [eS, lap, ← integral_complex_ofReal, mul_comm, div_eq_mul_inv]
    simp only [laplace, e, mul_add, mul_sub, G]
    refine ⟨(Integrable.fun_add x.1 y.1).sub' z.1, ?_⟩
    rw [integral_sub (Integrable.fun_add x.1 y.1) z.1, integral_add x.1 y.1, x.2, y.2, z.2, ea, h.logDeriv_eq l, ← τ₀,
      dslope_of_ne _ fun e => l.ne' (congrArg re e), slope_def_field]
    simp; ring
  have R : Residues (laplace (volume.restrict (Ioi 0)) (·) (S ·)) fun _ => 0 :=
    (Residues.of_analytic an).congr (fun s l => (eq s l).2) fun _ _ => rfl
  have conv := R.converges (R := S) measurable_id'
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ m => (mem_Ioi.1 m).le) S₀ (fun s l => (eq s l).1) le_rfl fun _ _ => rfl
  have e := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (f := G) (U := {s : ℂ | 1 / 2 < s.re}) (z₀ := 2) an (conv.analyticAt measurable_id')
    (convex_halfSpace_re_gt _).isPreconnected (by norm_num) ((eventually_re (β := 1) (by simp)).mono fun s l => (eq s l).2)
  obtain ⟨B, aB, -, eB⟩ := logDeriv_local (h.mild.1.analyticAt (1 / 2 : ℝ)) (h.order_ne_top _)
  refine local_mean one_half_pos.le S₀ conv (B := fun s => C - (s - (1 / 2 : ℝ)) * dslope (lap (g ·)) 1 s + lap (g ·) s * B s)
    ((analyticAt_const.sub (.mul (by fun_prop) (ds _))).add ((dg.analyticAt _).mul aB)) ((eventually_nhdsWithin_iff.1 eB).mono fun s x l => ?_)
  have n : s - (1 / 2 : ℝ) ≠ 0 := sub_ne_zero.2 fun e => l.ne' (congrArg re e)
  rw [← e l, add_div, sub_div, mul_div_cancel_left₀ _ n, mul_div_assoc]
  simp only [G, x (sub_ne_zero.1 n)]

theorem mean_error_of_neg {E : ℝ → ℝ}
    (eE : ∀ t, E t = ∑' v : DegOne K, Real.log (pnorm v.1) * g (Real.log (pnorm v.1) - t) - t.exp * ∫ u, u.exp * g u)
    {C : ℝ} (up : ∀ᶠ t in atTop, E t ≤ C * (t / 2).exp) : ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, -(C * (T / 2).exp) ≤ ∫ t in T..T + 1, E t := by
  let a (n : ℕ) : ℝ := Real.log n * ∑ x ∈ powers K n, 1 / ((x.2 : ℕ) : ℝ)
  let b (n : ℕ) : ℝ := if n.Prime then Real.log n * (Hecke.ofNorm K n).card else 0
  have ea : (fun n => (a n : ℂ)) = (1 : Hecke K).mangoldt := by
    ext; simp [a, Hecke.mangoldt, Hecke.logCoeff, Hecke.one_χ (IsDedekindDomain.HeightOneSpectrum.ne_bot _)]
  have ab {p : ℕ} (hp : p.Prime) : a p = b p := ofReal_injective <| by
    rw [congrFun ea, Hecke.mangoldt_prime _ hp, Hecke.coeff,
      Finset.sum_congr rfl fun 𝔞 m => Hecke.one_χ (mt Ideal.absNorm_eq_zero_iff.2 (Hecke.mem_ofNorm.1 m ▸ hp.ne_zero))]
    simp [b, hp]
  have eE (t) : E t = windowSum g b t - t.exp * ∫ u, u.exp * g u := by
    have S : Summable fun v : DegOne K => Real.log (pnorm v.1) * g (Real.log (pnorm v.1) - t) :=
      summable_of_hasFiniteSupport ((finite_log_le K t).subset fun _ h => (sub_neg.1 (neg _ (right_ne_zero_of_mul h))).le)
    rw [eE, (S.hasSum.tsum_fiberwise (pnorm ·.1)).unique ((hasSum_windowSum neg (a := b) (by simp [b]) t).congr_fun fun p => ?_)]
    rw [tsum_congr (g := fun _ => Real.log p * g (Real.log p - t)) (by rintro ⟨v, rfl⟩; rfl), tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
    simp only [b]; split_ifs with hp
    · rw [← ncard_coe_finset, BijOn.ncard_eq (f := fun v : DegOne K => v.1.asIdeal) (s := (fun v : DegOne K => pnorm v.1) ⁻¹' {p}) (t := Hecke.ofNorm K p)
        ⟨fun _ e => Hecke.mem_ofNorm.2 e, fun v _ w _ e => by ext1; ext1; exact e, fun 𝔞 m => ?_⟩]; ring
      obtain rfl := Hecke.mem_ofNorm.1 m
      exact ⟨⟨⟨𝔞, Ideal.isPrime_of_irreducible_absNorm hp, mt Ideal.absNorm_eq_zero_iff.2 hp.ne_zero⟩, hp⟩, rfl, rfl⟩
    · rw [preimage_singleton_eq_empty.2 fun ⟨v, e⟩ => hp (e ▸ v.2)]; simp
  obtain ⟨B, hB⟩ := k.exists_bound_of_continuous c
  have B₀ := (norm_nonneg _).trans (hB 0)
  obtain ⟨D, rest⟩ : ∃ D, ∀ t, |windowSum g a t - windowSum g b t| ≤ D * (t / 2).exp := by
    obtain ⟨D, le⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    refine ⟨Module.finrank ℚ K * B * D, fun t => ?_⟩
    grw [Real.exp_half, mul_assoc, ← le, Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum, Finset.sum_filter, windowSum, windowSum,
      ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le (E := ℝ) _ fun n _ => ?_
    split_ifs with hp
    · simp [ab hp]
    have := (1 : Hecke K).norm_mangoldt n
    rw [← ea, norm_real] at this
    simp only [b, hp, ite_false, zero_mul, sub_zero]
    exact (norm_mul_le_of_le this (hB _)).trans_eq (by ring)
  obtain ⟨y, up⟩ := eventually_atTop.1 up
  let C' := max (C + D) (∑ n ∈ Finset.Icc 1 ⌊y.exp⌋₊, ‖a n‖ * B)
  have C₀ : 0 ≤ C' := by positivity
  let M := ∫ u, u.exp * g u
  let S (t : ℝ) := t.exp * M + (C' + |M| * (y / 2).exp) * (t / 2).exp - windowSum g a t
  obtain ⟨A, mean⟩ := mean_mangoldt c k neg rh ea (S := S) (fun t => sub_nonneg.2 (by
    obtain l | l := le_total y t
    · have : (C + D) * (t / 2).exp ≤ (C' + |M| * (y / 2).exp) * (t / 2).exp := by
        gcongr ?_ * _; exact le_add_of_le_of_nonneg (le_max_left ..) (by positivity)
      linarith [up t l, eE t, (abs_le.1 (rest t)).2]
    have x : -M * t.exp ≤ |M| * (y / 2).exp * (t / 2).exp := by rw [mul_assoc, ← Real.exp_add]; gcongr; exacts [neg_le_abs M, by linarith]
    suffices windowSum g a t ≤ C' * (t / 2).exp by linarith
    obtain n | p := lt_or_ge t 0
    · rw [windowSum, Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 n)]; exact (by positivity : 0 ≤ C' * (t / 2).exp)
    refine (le_abs_self _).trans ((norm_sum_le_of_le _ fun n _ => norm_mul_le_of_le le_rfl (hB _)).trans
      (le_trans (le_max_of_le_right ?_) (le_mul_of_one_le_right C₀ (Real.one_le_exp (by positivity)))))
    gcongr)) fun _ => rfl
  refine ⟨|A| + |D| * Real.exp (1 / 2), mean.mono fun T ⟨i, le⟩ => ?_⟩
  rw [intervalIntegral.integral_of_le (by simp)]
  by_cases iE : IntegrableOn E (Ioc T (T + 1))
  swap; rw [integral_undef iE, neg_nonpos]; positivity
  have := setIntegral_ge_of_const_le_real (c := -(|D| * Real.exp (1 / 2 + T / 2))) measurableSet_Ioc (by simp) (fun t m => ?_) (iE.add i)
  · rw [integral_add' iE i, Real.exp_add] at this
    grw [one_div_mul_eq_div, le_abs_self A] at le
    simp at this; linarith
  have x : D * (t / 2).exp ≤ |D| * Real.exp (1 / 2 + T / 2) := by gcongr; exacts [le_abs_self D, by linarith [m.2]]
  have y : 0 ≤ (C' + |M| * (y / 2).exp) * (t / 2).exp := by positivity
  simp only [Pi.add_apply, S]; linarith [eE t, (abs_le.1 (rest t)).2]

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations
open Ideles Filter Real MeasureTheory

theorem mean_error (K : Type) [Field K] [NumberField K] (rh : Statement.RiemannHypothesis) {g : ℝ → ℝ} (c : Continuous g) (k : HasCompactSupport g) :
    let E (t : ℝ) := ∑' v : DegOne K, log (pnorm v.1) * g (log (pnorm v.1) - t) - exp t * ∫ u, exp u * g u
    (∃ C, ∀ᶠ t in atTop, E t ≤ C * exp (t / 2)) → ∃ C, ∀ᶠ T in atTop, -(C * exp (T / 2)) ≤ ∫ t in T..T + 1, E t := by
  intro E ⟨C, up⟩
  obtain ⟨a, lt⟩ := k.isBounded.subset_ball 0
  obtain ⟨D, low⟩ := HeckeCharacters₂.mean_error_of_neg (g := fun u => g (u + a)) (by fun_prop) (k.comp_homeomorph (.addRight a))
    (fun u n => by simpa using lt_of_abs_lt (mem_ball_zero_iff.1 (lt (subset_tsupport g n)))) (rh K 1) (E := fun t => E (t - a))
    (fun t => by
      simp only [E, sub_add]
      rw [← integral_add_right_eq_self (fun u => exp u * g u) a]
      simp only [exp_add, mul_right_comm _ (exp a), integral_mul_const, exp_sub]; field_simp)
    (C := C / exp (a / 2)) (((tendsto_atTop_add_const_right _ (-a) tendsto_id).eventually up).mono fun t h => h.trans_eq (by
      simp only [id, add_div, neg_div, exp_add, exp_neg]; ring))
  refine ⟨D * exp (a / 2), ((tendsto_atTop_add_const_left _ a tendsto_id).eventually low).mono fun T h => ?_⟩
  simpa [intervalIntegral.integral_comp_sub_right E, add_div, exp_add, mul_assoc, add_assoc] using h

end GaussianFoundations
end
end

-- Hecke/Main.lean
section
namespace GaussianFoundations

theorem equidistribution (K : Type) [Field K] [NumberField K] : HeckeEquidistribution K := PrimeFacts.equidistribution

theorem sameCharacters : Statement.SameCharacters := HeckeCharacters₂.sameCharacters

namespace WeilBound

theorem dirichlet (W : WeilBound ℚ) (ψ : Statement.Hecke ℚ) : ψ.RiemannHypothesisForCharacter := ψ.riemannHypothesis_of_residue_eq_zero fun _ => W.residue_eq_zero HeckeCharacters₂.residue_rat ψ le_rfl

theorem zeta (W : WeilBound ℚ) : RiemannHypothesis := HeckeCharacters₂.zeta (W.dirichlet 1)

variable (W : ∀ (K : Type) [Field K] [NumberField K], WeilBound K)
include W

theorem riemannHypothesis : Statement.RiemannHypothesis := HeckeCharacters₂.riemannHypothesis W

theorem idelic : Statement.IdelicRiemannHypothesis := HeckeCharacters₂.idelic (riemannHypothesis W)

theorem primeSums : Statement.PrimeSums := Statement.Hecke.primeSums (riemannHypothesis W)

end WeilBound
end GaussianFoundations
end

-- Assembly/HypothesisComparison.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Ideles
variable {Z : Flow}

def AnyPrimes.ofField {K : Type} [Field K] [NumberField K] {P : Set (DegOne K)} (most : P ∈ cofinite) (cls : DegOne K → Z)
    (pos : ∀ p : P, Z.pos (cls p) = Real.log (pnorm p.1.1)) : AnyPrimes Z where
  P := P
  cls p := cls p
  pos_pos p := pos p ▸ Real.log_pos (mod_cast p.1.2.one_lt)
  mertens := by
    classical
    refine ⟨1 / 2, by simp, Eventually.frequently ?_⟩
    filter_upwards [PrimeFacts.mertens (K := K) (1 / 4) (by simp), (mem_cofinite.1 most).eventually_all.2 fun p _ =>
      eventually_ge_atTop (Real.log (pnorm p.1))] with t h far
    have fin : {p : DegOne K | Real.log (pnorm p.1) ∈ Set.Ioc t (t + 1)}.Finite := (finite_log_le K (t + 1)).subset fun _ m => m.2
    refine ⟨fin.toFinset.subtype (· ∈ P), fun p m => ?_, ?_⟩
    · have m := fin.mem_toFinset.1 (Finset.mem_subtype.1 m)
      rw [pos, abs_le]; constructor <;> linarith [m.1, m.2]
    have h := (abs_le.1 (h (t + 1) (by simp))).1
    rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ fin,
      ← Finset.sum_subtype_of_mem (p := (· ∈ P)) _ fun p m => by_contra fun n => (far p n).not_gt (fin.mem_toFinset.1 m).1] at h
    simp only [Flow.exp, pos, fun p : DegOne K => Real.exp_log (Nat.cast_pos.2 p.2.pos)]; linarith

variable {L : Lin} [World L] {ι : Type} [Finite ι] {S : Set Site}

theorem exists_on_cheaper {A X : L.Sub ι} (o : On S A) (b : Bdl X) {a : ℝ} (p : 0 ≤ a) :
    ∃ Y, On S Y ∧ Bdl Y ∧ ht Y + a * dist Y A ≤ ht X + a * dist X A := by
  let H : HarderNarasimhanLattice (Bdl (L := L)).Mem rk fun X => -(ht X + a * dist X A) := .ofRank (fun {X Y} x y => ⟨Bdl.sup x y, Bdl.inf x y, by
    have : dist (X ⊔ Y) A + dist (X ⊓ Y) A ≤ dist X A + dist Y A := by
      have e (X : L.Sub ι) : dist X A = 2 * rk (X ⊔ A) - rk X - rk A := by linarith [rk_sup_add_inf X A, dist_eq_rk X A]
      simp only [e]
      linarith [rk_sup_add_inf X Y, sup_sup_distrib_right X Y A ▸ rk_sup_add_inf (X ⊔ A) (Y ⊔ A), rk_mono (show X ⊓ Y ⊔ A ≤ (X ⊔ A) ⊓ (Y ⊔ A) by order)]
    nlinarith [ht_sup_add_inf x y]⟩) ⟨0, fun X x => neg_nonpos.2 (by have := ht_nonneg x; positivity)⟩
  have : H.IsComplete := H.isComplete_of_closed fun c => isClosed_of_closure_subset fun X m => by
    have {ε : ℝ} (e : 0 < ε) : X ∈ {Y | Bdl Y ∧ ht Y ≤ -c - a * dist X A + ε} := (Degrees.closed _).mem_of_frequently_of_tendsto (f := id)
      (((mem_closure_iff_frequently.1 m).and_eventually (ContinuousAt.eventually_lt (f := fun _ => a * dist X A - ε) (g := (a * dist · A))
        (by fun_prop) (by fun_prop) (by simpa))).mono fun Y ⟨⟨y, l⟩, k⟩ => ⟨y, by dsimp; linarith⟩) tendsto_id
    exact ⟨(this one_pos).1, by linarith [le_of_forall_pos_le_add fun _ e => (this e).2]⟩
  have q : IsSubbundlePair (⊥ : L.Sub ι) ⊤ := isSubbundlePair_bot Bdl.top
  have e := H.h0_step q 0
  have y := H.step_mem q 0
  obtain ⟨T, l, c, fix⟩ := o
  refine ⟨H.step ⊥ ⊤ 0, ⟨T, l, c, fun g h => eq_of_le_of_rk_le (H.le_step_of_max q (Invariant.bdl_perm g y) bot_le le_top ?_) (by simp)⟩, y, ?_⟩
  · have := (perm g).dist_eq (H.step ⊥ ⊤ 0) A
    rw [fix g h] at this
    rw [e, this, ht_perm g y, Emb.rk_eq]
  · linarith [H.le_h0 q b bot_le le_top (-0)]

theorem le_ht_of_on {A : Z → L.Sub ι} (o : ∀ z, On S (A z)) (h : ∃ a > 0, ∀ z X, On S X → Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X) :
    ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X := by
  obtain ⟨a, p, h⟩ := h
  refine ⟨a / 2, half_pos p, fun z X b l => ?_⟩
  have z0 := Z.exp_pos z
  obtain ⟨Y, o, y, k⟩ := exists_on_cheaper (o z) b z0.le
  rcases lt_or_ge (dist Y (A z)) a with d | d
  · nlinarith [h z Y o y d, dist_nonneg (x := Y) (y := A z)]
  · nlinarith [ht_nonneg y]

end GaussianFoundations
end
end

-- Assembly/CriticalLine.lean
section
noncomputable section
namespace GaussianFoundations.Statement
open NumberField Complex ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

namespace Hecke

theorem completed_eq (ψ : Hecke K) (s : ℂ) : ψ.completed s = ψ.factor s * ψ.series s := by
  have : ψ.level ≠ 0 := mul_ne_zero (by simp [discr_ne_zero]) ψ.absNorm_pos.ne'
  refine (let hCongr1 := ?_; let hCongr2 := Finset.prod_congr rfl fun v _ => ?_; congr(($hCongr1) * ($hCongr2) * _))
  · rw [← level, cpow_def_of_ne_zero (by simpa), natCast_log]; ring_nf
  · by_cases r : v.IsReal
    · simp [gammaAt, shift, order, InfinitePlace.mult, r, add_sub_assoc]
    · simp [gammaAt, shift, order, InfinitePlace.mult, r, Finset.prod_range_succ, ← add_assoc, Gammaℝ_mul_Gammaℝ_add_one]

theorem IsXi.re_eq {ψ : Hecke K} {m τ ξ} (h : ψ.IsXi m τ ξ) (rh : ψ.RiemannHypothesisForCharacter) {s} (z : ξ s = 0) : s.re = 1 / 2 := by
  obtain ⟨E, e, k⟩ := h.exists_E
  have le {s} (z : ξ s = 0) : s.re ≤ 1 / 2 := not_lt.1 fun l =>
    mul_ne_zero (pow_ne_zero m (ne_zero_of_re_pos (s := s - τ * I) (by simp; linarith))) (e.riemannHypothesis_iff_ne_zero.1 rh s l) (by rw [k, z, zero_div])
  obtain ⟨ε, symm⟩ := h.symm
  have := le (s := 1 - conj s) (by rw [symm]; simp [z])
  rw [sub_re, one_re, conj_re] at this
  linarith [le z]

end Hecke

theorem RiemannHypothesis.criticalLine (rh : RiemannHypothesis) : CriticalLine K where
  primitive ψ := by
    obtain ⟨_, ⟨φ, c, rfl⟩, m⟩ := wellFounded_gt.has_min (Hecke.𝔪 '' {φ | ψ.ComesFrom φ}) ⟨_, ψ, ⟨le_rfl, fun _ _ => rfl⟩, rfl⟩
    exact ⟨φ, c, fun θ d => (d.1.eq_of_not_lt (m _ ⟨θ, ⟨c.1.trans d.1, fun 𝔞 h =>
      (d.2 𝔞 (h.of_isCoprime_of_dvd_right (Ideal.dvd_iff_le.2 c.1))).trans (c.2 𝔞 h)⟩, rfl⟩)).symm⟩
  completed ψ p := by
    obtain ⟨m, τ, ξ, h⟩ := ψ.exists_xi fun 𝔫 l H => by
      obtain ⟨φ, rfl, -, -, e⟩ := ψ.exists_extension l H
      exact (p φ ⟨l, e⟩).le
    obtain ⟨ε, symm⟩ := h.symm
    refine ⟨ξ, ε, h.entire, ?_, symm, fun _ => h.re_eq (rh K ψ)⟩
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    exacts [.inl fun s l => by simp [h.eq l, ψ.completed_eq], .inr ⟨_, (h.power one_ne_zero).1, fun s l => by simp [h.eq l, ψ.completed_eq]⟩]
  strip ψ := by
    obtain ⟨φ, p, le, -, -, same⟩ := ψ.exists_primitive
    obtain ⟨m, τ, ξ, h⟩ := φ.exists_xi p
    obtain ⟨E, e, k⟩ := h.exists_E
    have e' := e.induces ⟨le, same⟩
    refine ⟨_, e'.isL, fun s l n z => h.re_eq (rh K φ) ?_⟩
    have z : E s = 0 := (mul_eq_zero.1 ((div_eq_zero_iff.1 z).resolve_right (e'.den_ne n))).resolve_left <|
      Finset.prod_ne_zero_iff.2 fun v _ z => (φ.norm_term_lt l v).ne (by simp [← sub_eq_zero.1 z])
    simpa [z, φ.factor_ne_zero l] using (k s).symm

end GaussianFoundations.Statement
end
end

-- Motives/NumberFields/Cover/Kronecker.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open NumberField Filter Topology Finset
open Ideles (Place pnorm DegOne)
open scoped Classical
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {p : ℕ}

theorem pnorm_eq_iff (hp : p.Prime) {v : Place K} : pnorm v = p ↔ (p : 𝓞 K) ∈ v.asIdeal ∧ ∀ x, x - x ^ p ∈ v.asIdeal := by
  let _ := Ideal.Quotient.field v.asIdeal
  have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have e : pnorm v = Fintype.card (𝓞 K ⧸ v.asIdeal) := by rw [pnorm, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
  constructor
  · rintro rfl
    exact ⟨Ideal.absNorm_mem _, fun x => Ideal.Quotient.eq.1 (by rw [e, map_pow, FiniteField.pow_card])⟩
  rintro ⟨m, h⟩
  have : CharP (𝓞 K ⧸ v.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  have a := Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) p _).1 (FiniteField.cast_card_eq_zero _))
  have b := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) ((FiniteField.forall_pow_eq_one_iff (𝓞 K ⧸ v.asIdeal) _).1 fun u => by
    obtain ⟨x, e⟩ := Ideal.Quotient.mk_surjective u.1
    refine mul_eq_right.1 ((pow_sub_one_mul hp.ne_zero u).trans (Units.ext ?_))
    simpa [e] using (Ideal.Quotient.eq.2 (h x)).symm)
  have := hp.one_lt
  omega

variable (K p) in
def ones : Set (Ideal (𝓞 K)) := {P | P.IsPrime ∧ (p : 𝓞 K) ∈ P ∧ ∀ x, x - x ^ p ∈ P}

theorem ones_eq (hp : p.Prime) : ones K p = (·.1.asIdeal) '' {v : DegOne K | pnorm v.1 = p} := by
  refine subset_antisymm (fun P h => ?_) (Set.image_subset_iff.2 fun v e => ⟨v.1.isPrime, (pnorm_eq_iff hp).1 e⟩)
  have e := (pnorm_eq_iff (v := ⟨P, h.1, by rintro rfl; exact hp.ne_zero (by simpa using h.2.1)⟩) hp).2 h.2
  exact ⟨⟨_, e.symm ▸ hp⟩, e, rfl⟩

theorem finite_ones (hp : p.Prime) : (ones K p).Finite :=
  ones_eq (K := K) hp ▸ ((finite_pnorm_le K p).subset (show {v : DegOne K | pnorm v.1 = p} ⊆ _ from fun v e => (Nat.cast_le (α := ℝ)).2 e.le)).image _

theorem ncard_ones_le (hp : p.Prime) : (ones K p).ncard ≤ Module.finrank ℚ K := by
  have := Fact.mk hp
  have := Fintype.ofFinite ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
  rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank (.span {(p : ℤ)})]
  refine (Set.ncard_le_ncard (s := ones K p) (t := (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) fun P ⟨i, m, _⟩ => ⟨i, Arithmetic.liesOver hp m⟩).trans ?_
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  exact sum_le_sum fun P _ => Nat.mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)

omit [NumberField K] [NumberField F] in
theorem comap_ones (f : 𝓞 F →+* 𝓞 K) {P} (h : P ∈ ones K p) : P.comap f ∈ ones F p :=
  ⟨h.1.comap f, by simpa using h.2.1, fun x => by simpa using h.2.2 (f x)⟩

theorem eventually_two {f g : 𝓞 F →+* 𝓞 K} (ne : f ≠ g) : ∀ᶠ p : ℕ in atTop, p.Prime → (ones K p).Nonempty → 2 ≤ (ones F p).ncard := by
  obtain ⟨x, ne⟩ := DFunLike.ne_iff.1 ne
  refine (eventually_gt_atTop (Ideal.span {f x - g x}).absNorm).mono fun p l hp ⟨P, h⟩ =>
    (Set.one_lt_ncard (finite_ones hp)).2 ⟨_, comap_ones f h, _, comap_ones g h, fun e => l.not_ge ?_⟩
  obtain ⟨v, rfl, rfl⟩ := (ones_eq hp).le h
  obtain ⟨w, c, (k : w.1.asIdeal = _)⟩ := (ones_eq hp).le (comap_ones f h)
  have := Fact.mk hp
  have hc : Nat.card (𝓞 F ⧸ w.1.asIdeal) = pnorm v.1 := by rw [← Ideal.absNorm_eq_natCard]; exact c
  obtain ⟨n, (d : n • _ = _)⟩ := mem_zmultiples_of_prime_card (G := 𝓞 F ⧸ w.1.asIdeal) (g' := Ideal.Quotient.mk _ x) hc one_ne_zero
  have m : x - n ∈ v.1.asIdeal.comap f := k ▸ Ideal.Quotient.eq.1 (by simpa using d.symm)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa [sub_eq_zero] using ne))
    (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using sub_mem (Ideal.mem_comap.1 m) (Ideal.mem_comap.1 (e.le m)))))

def stretch (a : ℝ) : Finset ℕ := {p ∈ Iic ⌊Real.exp (a + 1)⌋₊ | p.Prime ∧ Real.log p ∈ Set.Ioc a (a + 1)}

theorem mem_stretch {a} : p ∈ stretch a ↔ p.Prime ∧ Real.log p ∈ Set.Ioc a (a + 1) :=
  mem_filter.trans (and_iff_right_of_imp fun h => mem_Iic.2 (Nat.le_floor (Real.le_exp_of_log_le h.2.2)))

variable (K) in
theorem tendsto_ones : Tendsto (fun a => ∑ p ∈ stretch a, (ones K p).ncard * (Real.log p / p)) atTop (𝓝 1) := by
  refine (HeckeCharacters₂.tendsto_window K zero_le_one).congr fun a => ?_
  have fin := (finite_log_le K (a + 1)).subset (t := {v | Real.log (pnorm v.1) ∈ Set.Ioc a (a + 1)}) fun _ h => h.2
  rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ fin, ← sum_fiberwise_of_maps_to' (t := stretch a) (g := fun v : DegOne K => pnorm v.1)
    (fun v m => mem_stretch.2 ⟨v.2, fin.mem_toFinset.1 m⟩) fun p => Real.log p / p]
  refine sum_congr rfl fun p m => ?_
  obtain ⟨hp, m⟩ := mem_stretch.1 m
  rw [sum_const, nsmul_eq_mul, ones_eq hp, Set.ncard_image_of_injective _ fun _ _ e => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext e),
    ← Set.ncard_coe_finset]
  congr 3; ext v
  exact mem_filter.trans (and_iff_right_of_imp (by rintro rfl; exact fin.mem_toFinset.2 m))

theorem hom_eq_of_ones (h : ∀ᶠ p : ℕ in atTop, p.Prime → (ones F p).Nonempty) (f g : 𝓞 F →+* 𝓞 K) : f = g := by
  by_contra ne
  obtain ⟨n, h⟩ := eventually_atTop.1 (h.and (eventually_two ne))
  refine absurd (le_of_tendsto_of_tendsto (((tendsto_ones ℚ).const_mul (Module.finrank ℚ K : ℝ)).add (tendsto_ones K))
    ((tendsto_ones F).const_mul (Module.finrank ℚ K : ℝ)) ?_) (by simp)
  filter_upwards [eventually_ge_atTop (n : ℝ)] with a l
  simp only [mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul]
  refine sum_le_sum fun p m => mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨hp, m⟩ := mem_stretch.1 m
  obtain ⟨one, two⟩ := h p ((Nat.cast_le (α := ℝ)).1 (by linarith [m.1, Real.log_le_self p.cast_nonneg]))
  norm_cast
  grw [ncard_ones_le (K := ℚ) hp, Module.finrank_self]
  obtain e | e := (ones K p).eq_empty_or_nonempty
  · grw [← Nat.succ_le_of_lt ((Set.ncard_pos (finite_ones hp)).2 (one hp))]; simp [e]
  · grw [ncard_ones_le (K := K) hp, ← two hp e]; omega

theorem eq_top_of_frobenius {H : Subgroup GalQ} (o : (H : Set GalQ) ∈ 𝓝 1) (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ σ ∈ H, IsFrobenius p σ) : H = ⊤ := by
  obtain ⟨E, _, _, s⟩ := GalQ.exists_field o
  let F := IntermediateField.fixedField H
  have le : F ≤ E := (IntermediateField.fixedField_le s).trans (InfiniteGalois.fixedField_fixingSubgroup E).le
  let i := IntermediateField.inclusion le
  have : NumberField F := { to_finiteDimensional := .of_injective i.toLinearMap i.injective }
  have ones p : (∃ σ ∈ H, IsFrobenius p σ) → (ones F p).Nonempty := fun ⟨σ, m, 𝔭, _, a, b⟩ => ⟨𝔭.under _, inferInstance, by simpa, fun x => by
    have e : σ • algebraMap _ (𝓞 Qbar) x = algebraMap _ _ x := RingOfIntegers.ext (x.1.2 ⟨σ, m⟩)
    simpa [e] using b (algebraMap _ _ x)⟩
  refine top_unique fun g _ => (InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen (H.isOpen_of_mem_nhds o)⟩).le fun x => ?_
  have e : (GalQ.res E g : E →+* E).comp i.toRingHom = i.toRingHom := IsFractionRing.ringHom_ext (A := 𝓞 F) fun x =>
    (let hCongr1 := hom_eq_of_ones (h.mono fun p k => ones p ∘ k)
      (RingOfIntegers.mapRingHom ((GalQ.res E g : E →+* E).comp i.toRingHom)) (RingOfIntegers.mapRingHom i.toRingHom); congr((($hCongr1) x).1))
  exact (AlgEquiv.restrictNormalHom_apply E g (i x)).symm.trans congr(($e x).1)

end GaussianFoundations.Motives.Fields
end
end

-- Motives/Reductions/Curve.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set
open Integers (placesOver locDist)
open Rules (IsOpenProfile mass comass mass_mono mass_shift comass_shift)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {φ ψ α : Z → ℝ} {w : ℕ} {h : ℝ}

theorem Local.isOpenProfile_constIndicatorProfile_Icc {U : Set Z} {a b : ℝ} (p : 0 ≤ h) (o : IsOpen U) (s : U ⊆ Z.pos ⁻¹' Icc a b) : IsOpenProfile (constIndicatorProfile h U) where
  nonneg := indicator_nonneg fun _ _ => p
  lsc := o.lowerSemicontinuous_indicator p
  bdd := ⟨h, forall_mem_range.2 fun _ => indicator_apply_le' (fun _ => le_rfl) fun _ => p⟩
  compact := .intro (Z.isCompact_preimage_pos isCompact_Icc) fun _ n => indicator_of_notMem (fun m => n (s m)) _

theorem IsShort.mono (s : IsShort ψ) (l : ∀ z, 0 < φ z → 0 < ψ z) : IsShort φ := s.imp fun _ h z p => h z (l z p)

theorem IsShort.shift (s : IsShort ψ) (u : Z) : IsShort (Z.shift u ψ) := s.elim fun ξ h => ⟨ξ + Z.pos u, fun z p => by
  have := h _ p; rw [Z.pos_mul, Z.pos_inv] at this; constructor <;> linarith [this.1, this.2]⟩

namespace Curve
variable (C : Curve D Z)

theorem one_class [C.OneClass] : ∀ p ∈ C.good, ∃ g, ∀ᵐ v ∂placesOver D p, IsConj g (C.frob (p, v)) := OneClass.out

theorem K_zero (p : 0 < w) : C.K w 0 = ⊤ := eq_of_le_of_rk_le le_top (by simp [C.rk_K .zero (by simpa using p)])

theorem K_anti (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass ψ < w) (l : φ ≤ ψ) : C.K w ψ ≤ C.K w φ := by
  rw [← sup_eq_right.2 l] at m ⊢; exact (C.K_sup o o' m).trans_le inf_le_left

theorem K_inf (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass (φ ⊔ ψ) < w) : C.K w (φ ⊓ ψ) = C.K w φ ⊔ C.K w ψ := by
  have M {χ} (k : IsOpenProfile χ) (l : χ ≤ φ ⊔ ψ) : mass χ < w := (mass_mono k.profile (o.sup o').profile l).trans_lt m
  have a := M o le_sup_left; have b := M o' le_sup_right
  refine (eq_of_le_of_rk_le (sup_le (C.K_anti (o.inf o') o a inf_le_left) (C.K_anti (o.inf o') o' b inf_le_right)) ?_).symm
  have := rk_sup_add_inf (C.K w φ) (C.K w ψ)
  rw [← C.K_sup o o' m, C.rk_K (o.sup o') m, C.rk_K o a, C.rk_K o' b] at this
  rw [C.rk_K (o.inf o') (M (o.inf o') inf_le_sup)]
  linear_combination -this - Rules.mass_sup_add_inf o.profile o'.profile / w

theorem isOpenProfile_sup {β : Type*} {s : Finset β} {ψ : β → Z → ℝ} (o : ∀ i ∈ s, IsOpenProfile (ψ i)) (n : s.Nonempty) :
    IsOpenProfile (s.sup' n ψ) := Finset.sup'_induction n ψ (fun _ a _ b => a.sup b) o

theorem K_sup' {β : Type*} {s : Finset β} {ψ : β → Z → ℝ} (o : ∀ i ∈ s, IsOpenProfile (ψ i)) (n : s.Nonempty) (m : mass (s.sup' n ψ) < w) :
    C.K w (s.sup' n ψ) = s.inf fun i => C.K w (ψ i) := by
  induction n using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s _ n ih =>
    rw [Finset.forall_mem_cons] at o; rw [Finset.sup'_cons n] at m ⊢
    have k := isOpenProfile_sup o.2 n
    rw [C.K_sup o.1 k m, ih o.2 ((mass_mono k.profile (o.1.sup k).profile le_sup_right).trans_lt m), Finset.inf_cons]

theorem dist_K_of_le (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass ψ < w) (l : φ ≤ ψ) :
    dist (C.K w ψ) (C.K w φ) = (mass ψ - mass φ) / w := by
  rw [dist_of_le (C.K_anti o o' m l), C.rk_K o' m, C.rk_K o ((mass_mono o.profile o'.profile l).trans_lt m)]; ring

theorem dist_K_le (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass φ < w) (m' : mass ψ < w) : dist (C.K w φ) (C.K w ψ) ≤ Z.dist₁ φ ψ / w := by
  have e : Z.dist₁ φ ψ = mass (φ ⊔ ψ) - mass (φ ⊓ ψ) := Flow.dist₁_eq o.profile.integrable o'.profile.integrable
  grw [dist_triangle_right _ _ (C.K w (φ ⊓ ψ)), C.dist_K_of_le (o.inf o') o m inf_le_left, C.dist_K_of_le (o.inf o') o' m' inf_le_right, e]
  linear_combination -Rules.mass_sup_add_inf o.profile o'.profile / w

theorem uniformContinuous_K (o : IsOpenProfile ψ) (m : mass ψ < w) : UniformContinuous fun u => C.K w (Z.shift u ψ) := by
  refine Metric.uniformContinuous_iff.2 fun ε p => ?_
  obtain ⟨δ, d, h⟩ := Metric.eventually_nhds_iff.1 (((Rules.Convex.tendsto_shift o.profile 1).div_const w).eventually_lt_const (by simpa using p))
  refine ⟨δ, d, fun a b l => (C.dist_K_le (o.shift a) (o.shift b) (by simpa) (by simpa)).trans_lt ?_⟩
  rw [← Flow.dist₁_shift b⁻¹, Flow.shift_shift, Flow.shift_shift, mul_inv_cancel]
  exact h (by rwa [← mul_inv_cancel b, dist_mul_right])

theorem energy_shift (o : IsOpenProfile ψ) (u : Z) : C.energy (Z.shift u ψ) = .ofReal (Z.exp u) * C.energy ψ := by
  simpa using! C.energy_smul u o one_pos

theorem energy_const_smul (o : IsOpenProfile ψ) (p : 0 < h) : C.energy (h • ψ) = .ofReal (h ^ 2) * C.energy ψ := by
  simpa using! C.energy_smul 1 o p

theorem ht_K_le (o : IsOpenProfile ψ) (m : mass ψ < w) (e : C.energy ψ ≠ ∞) : ht (C.K w ψ) ≤ comass ψ + (C.energy ψ).toReal / w := by
  have n := Rules.mass_nonneg o.profile
  rw [← sub_le_iff_le_add', le_div_iff₀ (n.trans_lt m)]
  linarith [C.ht_K o m e, mul_nonneg n (Rules.comass_nonneg o.profile)]

theorem ht_K_shift (o : IsOpenProfile ψ) (m : mass ψ < w) (e : C.energy ψ ≠ ∞) (u : Z) :
    Bdl (C.K w (Z.shift u ψ)) ∧ ht (C.K w (Z.shift u ψ)) = Z.exp u * ht (C.K w ψ) := by
  have f : C.energy (Z.shift u ψ) ≠ ∞ := by rw [C.energy_shift o]; finiteness
  refine ⟨(C.bdl_K (o.shift u) (by simpa)).2 f, mul_left_cancel₀ ((Rules.mass_nonneg o.profile).trans_lt m).ne' ?_⟩
  rw [C.ht_K (o.shift u) (by simpa) f, mul_left_comm, C.ht_K o m e, C.energy_shift o]; simp [(Z.exp_pos u).le]; ring

def copy (g : Equiv.Perm Site) : Curve D Z :=
  { C with
    sites := g '' C.sites
    countable := C.countable.image g
    K w ψ := perm g (C.K w ψ)
    on_K w ψ := On.image (C.on_K w ψ) g
    rk_K o m := by simp [C.rk_K o m]
    K_sup o o' m := by simp [C.K_sup o o' m]
    bdl_K o m := by simp [C.bdl_K o m]
    ht_K o m e := by rw [ht_perm g ((C.bdl_K o m).2 e), C.ht_K o m e]
    slopes_K {_ _ X} o m b l := by simpa [ht_perm _ b] using C.slopes_K (X := perm g⁻¹ X) o m (by simpa) (by simpa using (perm g⁻¹).mono l)
    crossing := by simpa [ReductionLE] using C.crossing
    chain p k w n := by
      obtain ⟨T, a, b, c, d⟩ := C.chain p k w n
      exact ⟨fun a => perm g (T a), fun _ _ l => (perm g).mono (a l), by simpa using b, by simpa using c, by simpa [ReductionLE] using d⟩
    apart p k := (C.apart p k).mono fun v H w n h ξ ι a b c d => by
      rw [← H w n h ξ ι a b c d]; simp only [val_perm, ← Hom.map_inter, Emb.rk_eq, Spec.rk_eq] }

theorem exists_copy {A : Set Site} (c : A.Countable) : ∃ g, Disjoint A (C.copy g).sites := Site.exists_disjoint C.countable c

section
variable {v : L.Place} {a : ℝ} {X Y B : L.Sub Unit}

private theorem reductionLE_of_locDist_le (l : locDist v a X Y ≤ rk Y - rk X) : ReductionLE v a X Y :=
  l.antisymm (.trans (by simpa using (abs_sub_le_iff.1 (abs_rk_sub_le (val v X) (val v Y))).2) (Integers.le_locDist v a X Y))

private theorem reductionLE_of_le (l : X ≤ Y) : ReductionLE v a X Y := reductionLE_of_locDist_le (dist_of_le l ▸ Integers.locDist_le v a X Y)

private theorem reductionLE_trans (p : 0 < a) (h : ReductionLE v a X Y) (k : ReductionLE v a Y B) : ReductionLE v a X B :=
  reductionLE_of_locDist_le (by rw [ReductionLE] at h k; linarith [Integers.locDist_triangle v X Y B p])

end

private def thick (φ : Z → ℝ) (c : ℝ) : Z → ℝ := φ + fun z => (Z.exp z)⁻¹ * constIndicatorProfile c {z | 0 < φ z} z

private theorem thick_apply (o : IsOpenProfile φ) (c z) : thick φ c z = if 0 < φ z then φ z + c / Z.exp z else 0 := by
  split_ifs with h <;> simp [thick, constIndicatorProfile, h, div_eq_inv_mul]; exact le_antisymm (not_lt.1 h) (o.nonneg z)

private theorem isOpen_thick (o : IsOpenProfile φ) {c} (p : 0 ≤ c) : IsOpenProfile (thick φ c) := by
  obtain ⟨a, b, s⟩ := bddBelow_bddAbove_iff_subset_Icc.1 (isBounded_iff_bddBelow_bddAbove.1 (o.compact.image Z.continuous_pos).isBounded)
  exact o.add ((Local.isOpenProfile_constIndicatorProfile_Icc p (o.lsc.isOpen_preimage 0) fun z m => s ⟨z, subset_tsupport _ (ne_of_gt m), rfl⟩).mul
    (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne') fun z => inv_pos.2 (Z.exp_pos z))

theorem crossing_shift {p} (good : p ∈ C.good) : ∀ᵐ v ∂placesOver D p, ∀ (k w : ℕ) (ψ φ : Z → ℝ), IsOpenProfile ψ → IsOpenProfile φ → IsShort φ → mass ψ < w →
    ∀ h > 0, (∀ z, 0 < φ z → φ z + 2 * h / Z.exp z ≤ ψ z) →
      ReductionLE v (h * Real.log p * D.ord p v) (C.K w ψ) (C.K w (Z.shift (C.frob (p, v) ^ k) φ)) := by
  filter_upwards [C.crossing p good, Integers.ae_order_pos D p] with v cross ord k w ψ φ o o' short m h pos le
  set θ := C.frob (p, v)
  have two : (2 : ℝ) ≤ p := mod_cast p.2.two_le
  have e : Z.exp θ = p := by rw [Flow.exp, C.pos_frob, Real.exp_log (by linarith)]
  have a : 0 < h * Real.log p * D.ord p v := mul_pos (mul_pos pos (Real.log_pos (by linarith))) ord
  let γ (j : ℕ) := thick φ (2 * h / 2 ^ j)
  have O j : IsOpenProfile (γ j) := isOpen_thick o' (by positivity)
  have l j : γ j ≤ ψ := fun z => by
    have := Z.exp_pos z
    simp only [γ, thick_apply o']; split_ifs with q
    · grw [← le z q, div_le_self (a := 2 * h) (b := 2 ^ j) (by positivity) (one_le_pow₀ one_le_two)]
    · exact o.nonneg z
  have S j : IsShort (γ j) := short.mono fun z p => by_contra fun n => by simp [γ, thick_apply o', n] at p
  have M j u : mass (Z.shift u (γ j)) < w := by simpa using (mass_mono (O j).profile o.profile (l j)).trans_lt m
  refine reductionLE_trans (Y := C.K w (Z.shift (θ ^ k) (γ k))) a ?_ (reductionLE_of_le (C.K_anti (o'.shift _) ((O k).shift _) (M ..) fun z => ?_))
  · induction k with
    | zero => simpa using reductionLE_of_le (C.K_anti (O 0) o m (l 0))
    | succ j ih =>
      refine reductionLE_trans a ih ?_
      convert cross w _ _ ((O j).shift (θ ^ j)) ((O (j + 1)).shift (θ ^ (j + 1))) ((S _).shift _) (M ..) (h * p) (by positivity) fun z => ?_ using 2
      · field_simp
      obtain ⟨y, rfl⟩ := mul_right_surjective (θ ^ (j + 1)) z
      have := Z.exp_pos y
      simp only [Flow.shift, mul_inv_cancel_right, show y * θ ^ (j + 1) * θ⁻¹ * (θ ^ j)⁻¹ = y by group, γ, thick_apply o']
      split_ifs <;> intro q
      · rw [Z.exp_mul, show Z.exp (θ ^ (j + 1)) = p ^ (j + 1) by rw [← e, Flow.exp, Z.pos_pow, Real.exp_nat_mul]; rfl]
        calc _ = φ y + (h / 2 ^ j + h / p ^ j) / Z.exp y := by field_simp; ring
          _ ≤ φ y + (h / 2 ^ j + h / 2 ^ j) / Z.exp y := by gcongr
          _ = _ := by ring
      · simp at q
  · simp only [Flow.shift, γ, thick_apply o']; split_ifs with q
    exacts [le_add_of_nonneg_right (div_nonneg (by positivity) (Z.exp_pos _).le), not_lt.1 q]

theorem crossing_pow {p} (good : p ∈ C.good) : ∀ᵐ v ∂placesOver D p, ∀ (k w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → IsShort α → mass ψ < w →
    ∀ h > 0, (∀ z, 0 < α (z * C.frob (p, v) ^ k) → α (z * C.frob (p, v) ^ k) + 2 * h / Z.exp z ≤ ψ z) →
      ReductionLE v (h * Real.log p * D.ord p v) (C.K w ψ) (C.K w α) :=
  (C.crossing_shift good).mono fun v H k w ψ α o o' s m h pos l => by
    simpa [Flow.shift_shift] using H k w ψ _ o (o'.shift (C.frob (p, v) ^ k)⁻¹) (s.shift _) m h pos (by simpa [Flow.shift] using l)

end Curve
end GaussianFoundations.Motives
end
end

-- Motives/GaloisCurves/Periods.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Places Rules MeasureTheory Filter Topology Set Metric
open Integers (locDist le_locDist log_prime_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (D : PrimeDivisors L Nat.Primes) (K : ℕ → (Z → ℝ) → L.Sub Unit) (p : Nat.Primes) (v : L.Place)

def Crosses (θ : Z) : Prop := ∀ (w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → mass ψ < w → ∀ h > 0,
  (∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * θ⁻¹)) → ReductionLE v (h * Real.log p / p * D.ord p v) (K w ψ) (K w α)

def Separates : Prop := ∀ (w : ℕ) (ξ : ℝ) (φ ψ : Z → ℝ), IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w →
  φ ⊓ ψ = 0 → (∀ z, 0 < (φ ⊔ ψ) z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) → val v (K w φ) ⊔ val v (K w ψ) = ⊤

def IsPeriod (u : Z) : Prop := ∀ (w : ℕ) ψ, IsOpenProfile ψ → mass ψ < w → val v (K w (Z.shift u ψ)) = val v (K w ψ)

variable {D K p v} {u θ : Z} (s : Separates K p v) (rank : ∀ {w : ℕ} {ψ}, IsOpenProfile ψ → mass ψ < w → rk (K w ψ) = 1 - mass ψ / w)
include s rank

theorem Separates.eq_one_of_le (l : |Z.pos u| < Real.log p) {c : ℝ} (c0 : 0 < c) (h : ∀ α, IsOpenProfile α → (∀ z, 0 < α z → -1 ≤ Z.pos z ∧ α z = 1) →
    ∀ w : ℕ, c * mass α < w → val v (K w (c • Z.shift u α)) ≤ val v (K w α)) : u = 1 := by
  by_contra n
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r > 0, r < 1 ∧ r < dist u 1 / 2 ∧ r < (Real.log p - |Z.pos u|) / 2 := by
    simpa using exists_between (lt_min one_pos (lt_min (half_pos (dist_pos.2 n)) (half_pos (sub_pos.2 l))))
  have near {z y : Z} (m : dist z y < r) := abs_lt.1 ((Z.abs_pos_sub_le z y).trans_lt m)
  let α := constIndicatorProfile 1 (ball (1 : Z) r)
  have a z : α z = if dist z 1 < r then 1 else 0 := by simp [α, constIndicatorProfile, indicator]
  have b z : (c • Z.shift u α) z = if dist z u < r then c else 0 := by simp [Flow.shift, a, ← dist_mul_right (z * u⁻¹) 1 u]
  have o : IsOpenProfile α := Local.isOpenProfile_constIndicatorProfile_Icc (a := -r) (b := r) zero_le_one isOpen_ball fun z m => by simpa using (near m).imp le_of_lt le_of_lt
  have m : 0 < mass α := by
    simpa [mass, α, constIndicatorProfile, integral_indicator measurableSet_ball, Measure.real, ENNReal.toReal_pos_iff] using ⟨measure_ball_pos volume (1 : Z) r0, measure_ball_lt_top⟩
  obtain ⟨w, k⟩ := exists_nat_gt (max (mass α) (max (c * mass α) (mass (c • Z.shift u α ⊔ α))))
  simp only [max_lt_iff] at k
  have := s w (min (Z.pos u) 0 - r) _ _ ((o.shift u).smul c0.le) o k.2.2 (funext fun z => ?_) fun z q => ?_
  · rw [sup_eq_right.2 (h α o (fun z q => ?_) w k.2.1)] at this
    · simpa [rank o k.1, m.ne', (m.trans k.1).ne'] using congrArg rk this
    · have := @near z 1; grind [Z.pos_one]
  · rw [Pi.inf_apply, Pi.zero_apply, a, b]; grind [dist_triangle_left u 1 z]
  · rw [Pi.sup_apply, a, b] at q
    have := @near z 1; have := @near z u; grind [Z.pos_one]

theorem Separates.eq_one (l : |Z.pos u| < Real.log p) (h : IsPeriod K v u) : u = 1 :=
  s.eq_one_of_le rank l one_pos fun α o _ w m => by rw [one_smul, h w α o (by simpa using m)]

theorem Separates.eq_frob (c : Crosses D K p v θ) (e : Z.pos u = Z.pos θ) (h : IsPeriod K v u) : θ = u := by
  refine inv_mul_eq_one.1 (s.eq_one_of_le rank (by simpa [e] using log_prime_pos p) two_pos fun α o k w m => ?_)
  have o' := (o.shift θ⁻¹).smul zero_le_two
  have := (le_locDist ..).trans_eq (c w _ α o' o (by simpa using m) _ (Real.exp_pos (-1)) fun z q => ?_)
  · rw [← h w _ o' (by simpa using m), dist_eq_two_mul_excess, Spec.rk_eq, ← (val v).rk_eq (K w (_ • _)), ← h w _ o' (by simpa using m)] at this
    convert excess_eq_zero₂.1 ((exc_nonneg (val v (K w (Z.shift u ((2 : ℝ) • Z.shift θ⁻¹ α)))) (val v (K w α))).antisymm' (by linarith)) using 3
    ext; simp [Flow.shift, mul_assoc]
  have := div_le_one_of_le₀ (Real.exp_le_exp.2 (k z q).1) (Real.exp_pos _).le
  simp [Flow.shift, (k z q).2, Flow.exp]; linarith

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- SlidingFunctions/Curves/Energy.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules
open Zeros (Energy Spectrum normSq)
open scoped ENNReal
variable {Z : Flow} (𝓔 : Energy Z) {S : Spectrum Z} {A B ψ : Z → ℝ}

open Classical in
def energy (A : Z → ℝ) : ℝ≥0∞ := if 𝓔.Fin A then .ofReal (𝓔.E A) else ∞

variable {𝓔}

theorem energy_eq (h : 𝓔.Fin A) : energy 𝓔 A = .ofReal (𝓔.E A) := ite_eq_left h
theorem energy_ne_top : energy 𝓔 A ≠ ∞ ↔ 𝓔.Fin A := by simp [energy]
theorem isOpen_of_fin (h : 𝓔.Fin A) : IsOpenProfile A := let ⟨a, b, c, d⟩ := 𝓔.profile h; ⟨a, b, c, d⟩
theorem toZeros : IsOpenProfile A → Zeros.IsOpenProfile A := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩

theorem sum_inf_le {ι : Type} [Fintype ι] {β : ι → Z → ℝ} {K : ℝ} (f : 𝓔.Fin ψ) (b : IsProfile B) (l : ψ ≤ B) (n : 0 ≤ K)
    (h : ∀ i, 𝓔.Fin (β i) ∧ 𝓔.E (β i) ≤ K * comass (β i)) (le : ∀ i, β i ≤ B) (d : ∀ z i j, β i z ≠ 0 → β j z ≠ 0 → i = j) :
    ∑ i, 𝓔.E (ψ ⊓ β i) ≤ 𝓔.E ψ + (K + mass B) * comass B := by
  have pr {φ} (h : 𝓔.Fin φ) := (isOpen_of_fin h).profile
  have mono {φ ψ : Z → ℝ} (a : IsProfile φ) (b : IsProfile ψ) (l : φ ≤ ψ) : mass φ * comass φ ≤ mass ψ * comass ψ :=
    mul_le_mul (mass_mono a b l) (comass_mono a b l) (comass_nonneg a) (mass_nonneg b)
  have key (s : Finset ι) : ∃ φ, 𝓔.Fin φ ∧ φ ≤ B ∧ (∀ i ∉ s, φ ⊓ β i = ψ ⊓ β i) ∧
      𝓔.E φ - mass φ * comass φ + ∑ i ∈ s, 𝓔.E (ψ ⊓ β i) ≤ 𝓔.E ψ + K * comass (∑ i ∈ s, β i) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨ψ, f, l, by simp, by simpa using mul_nonneg (mass_nonneg (pr f)) (comass_nonneg (pr f))⟩
    | cons i s new ih =>
      obtain ⟨φ, a, l, same, ih⟩ := ih
      obtain ⟨sup, inf, (k : _ - mass _ * comass _ + (_ - mass _ * comass _) ≤ _ - mass _ * comass _ + (_ - mass _ * comass _))⟩ := 𝓔.lattice a (h i).1
      refine ⟨_, sup, sup_le l (le i), fun j m => ?_, ?_⟩
      · rw [Finset.mem_cons, not_or] at m
        rw [← same j m.2]; ext z
        have := d z j i; have := (pr a).nonneg z; simp only [Pi.inf_apply, Pi.sup_apply]; grind
      rw [Finset.sum_cons, Finset.sum_cons, comass_add (pr (h i).1) (.sum fun i _ => pr (h i).1), ← same i new]
      linarith [mono (pr inf) (pr (h i).1) inf_le_right, (h i).2]
  obtain ⟨φ, a, l, -, k⟩ := key .univ
  have := comass_mono (.sum (s := .univ) fun i _ => pr (h i).1) b fun z => by
    rw [Finset.sum_apply]
    by_cases! e : ∀ i, β i z = 0
    · simpa [e] using b.nonneg z
    exact e.elim fun i e => (Fintype.sum_eq_single i fun j => not_imp_comm.1 (d z j i · e)).trans_le (le i z)
  linarith [mono (pr a) b l, 𝓔.nonneg a, mul_le_mul_of_nonneg_left this n]

theorem tsum_lintegral_le {ι X : Type*} [MeasurableSpace X] (μ : Measure X) (f : ι → X → ℝ≥0∞) : ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ :=
  ENNReal.summable.tsum_le_of_sum_le fun s => le_trans (by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s n ih => simp only [Finset.sum_cons]; grw [ih, le_lintegral_add]) (lintegral_mono fun x => ENNReal.sum_le_tsum s)

variable (G : S.Gives 𝓔)
include G

theorem two_mul_energy (o : IsOpenProfile A) : 2 * energy 𝓔 A = ∑' π : (Z → ℂ) × ℝ, ENNReal.ofReal (S.m π.1 π.2 * normSq π.1 π.2 A) := by
  have n π : 0 ≤ S.terms (normSq · · A) π := by simpa [Spectrum.terms] using S.terms_mono (fun χ i t => Zeros.Irr.normSq_nonneg i t (toZeros o).isBdd) π
  by_cases f : 𝓔.Fin A
  · rw [← ENNReal.ofReal_tsum_of_nonneg (by exact n) (G.hasSum f).summable, (G.hasSum f).tsum_eq, energy_eq f]; simp
  rw [energy, ite_eq_right f, ENNReal.mul_top two_ne_zero]
  exact by_contra fun h => f (G.fin (toZeros o) ((ENNReal.summable_toReal (Ne.symm h)).congr fun π => ENNReal.toReal_ofReal (n π)))

theorem fin_of_add (o : IsOpenProfile A) (b : 𝓔.Fin B) (s : 𝓔.Fin (A + B)) : 𝓔.Fin A :=
  G.fin (toZeros o) <| (((G.hasSum s).summable.add (G.hasSum b).summable).mul_left 2).of_norm_bounded fun π =>
    (S.norm_terms_le (f := (normSq · · A)) (g := fun χ t => 2 * (normSq χ t (A + B) + normSq χ t B)) (fun χ i t => by
      have b := (𝓔.profile b).isBdd; have s := (𝓔.profile s).isBdd
      have n := Zeros.Irr.normSq_nonneg i t (toZeros o).isBdd
      have := (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Zeros.Irr.sqrt_normSq_add_le i t s b.neg) 2).trans add_sq_le
      simpa [abs_of_nonneg n, n, Zeros.Irr.normSq_nonneg i t s, Zeros.Irr.normSq_nonneg i t b] using this) π).trans_eq (by rw [Spectrum.terms]; ring)

open scoped Matrix.Norms.Frobenius in
theorem energy_mean_le {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Z → ℝ} (o : IsOpenProfile A) (b : IsOpenProfile B)
    (m : Measurable f.uncurry) (h : ∀ᵐ x ∂μ, IsOpenProfile (f x) ∧ f x ≤ B) (e : ∀ z, A z = ∫ x, f x z ∂μ) : energy 𝓔 A ≤ ∫⁻ x, energy 𝓔 (f x) ∂μ := by
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, two_mul_energy G o,
    lintegral_congr_ae (h.mono fun _ h => two_mul_energy G h.1)]
  refine le_trans (ENNReal.tsum_le_tsum fun ⟨χ, t⟩ => ?_) (tsum_lintegral_le ..)
  by_cases z : S.m χ t = 0; · simp [z]
  obtain ⟨σ, -, rfl⟩ := S.irr z
  simp only [ENNReal.ofReal_mul (S.zero_le_m ..), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr 1
  obtain ⟨E, _, _, _, k, c, sq⟩ : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E) (k : Z → E), Continuous k ∧
      ∀ {A}, IsOpenProfile A → ENNReal.ofReal (normSq σ.char t A) = ‖∫ z, A z • k z‖ₑ ^ 2 :=
    ⟨Matrix σ.ι σ.ι ℂ, inferInstance, inferInstance, inferInstance, fun z => Complex.exp ((1 / 2 + t * Complex.I) * Z.pos z) • σ.hom z, by have := σ.continuous; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop),
      fun o => by rw [σ.normSq_eq t (toZeros o).isBdd, σ.hat_eq_integral _ (toZeros o).isBdd, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]⟩
  have i : Integrable (Function.uncurry fun x z => f x z • k z) (μ.prod volume) :=
    ((b.profile.integrable_mul c.norm).comp_snd μ).mono' (m.aestronglyMeasurable.smul c.aestronglyMeasurable.comp_snd)
      ((Measure.quasiMeasurePreserving_fst.ae h).mono fun x h => by
        rw [Function.uncurry, norm_smul, Real.norm_of_nonneg (h.1.nonneg _), mul_comm]; gcongr; exact h.2 _)
  rw [sq o, lintegral_congr_ae (h.mono fun _ h => sq h.1)]
  simp only [e, ← integral_smul_const, ← integral_integral_swap i]
  have := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos one_le_two μ i.integral_prod_left.1
  grw [enorm_integral_le_lintegral_enorm]
  simpa [eLpNorm', ENNReal.le_rpow_inv_iff] using this

end GaussianFoundations.SlidingFunctions.Curves
end
end

-- SlidingFunctions/Curves/SmoothCutoffs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules Motives
open Zeros (Energy Spectrum)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {χ : Z → ℝ} {C : Motives.Curve D Z}

variable (C) in
def Spectral : Prop := ∃ (𝓔 : Energy Z) (S : Spectrum Z), S.Gives 𝓔 ∧ ∀ ψ, IsOpenProfile ψ → C.energy ψ = energy 𝓔 ψ

theorem isOpen_strip (c : Continuous χ) (n : 0 ≤ χ) (a b) : IsOpenProfile ((Z.pos ⁻¹' Ioo a b).indicator χ) := by
  obtain ⟨f, one, -, k, m⟩ := exists_continuous_one_zero_of_isCompact (Z.isCompact_setOf_pos_mem_Icc a b) isClosed_empty (disjoint_empty _)
  convert Trace.isOpenProfile_indicator (.of_continuous (.of_continuous (f.2.mul c) k.mul_right fun z => mul_nonneg (m z).1 (n z)) (f.2.mul c))
    ((isOpen_Ioo (a := a) (b := b)).preimage Z.continuous_pos) using 1
  exact indicator_congr fun z i => by simp [one ⟨i.1.le, i.2.le⟩]

theorem Spectral.exists_auxiliaryFunction (s : Spectral C) {A U : Set Z} (a : IsClosed A) (u : IsOpen U) (l : A ⊆ U) :
    ∃ χ, C.IsFiniteEnergyCutoff χ ∧ χ ≤ 1 ∧ ∀ z, (Z.phase z ∈ A → χ z = 1) ∧ (Z.phase z ∉ U → χ z = 0) := by
  obtain ⟨𝓔, S, G, e⟩ := s
  have band {h : ℝ} (p : 0 < h) : 𝓔.Fin (constIndicatorProfile h (Z.pos ⁻¹' Ioo 0 1)) :=
    energy_ne_top.1 ((e _ (isOpen_strip continuous_const (fun _ => p.le) 0 1)).symm.trans_ne (C.energy_band 0 1 p))
  obtain ⟨f, zero, one, m⟩ := exists_continuous_zero_one_of_isClosed u.isClosed_compl a (disjoint_compl_left_iff.2 l)
  obtain ⟨p, poly, near⟩ := Zeros.polys.dense (f := fun g : Z.ker => ((3 * f g + 1 : ℝ) : ℂ)) (by fun_prop) one_pos
  have c := Zeros.polys.continuous poly
  have real t z := Zeros.polys.real_mul poly t z
  replace near z : |3 * f (Z.phase z) + 1 - (p z).re| ≤ 1 := by
    simpa [Z.phase_apply, real] using (Complex.abs_re_le_norm _).trans (near ⟨_, Z.pos_phase z⟩)
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have test := (G.of_test (Zeros.flowTestFunctions.mem b.contDiff b.hasCompactSupport poly) fun z =>
    mul_nonneg b.nonneg (by linarith [(abs_le.1 (near z)).2, (m (Z.phase z)).1])).1
  let χ z := min (max (p z).re 2) 3 - 2
  have cχ : Continuous χ := by fun_prop
  have n : 0 ≤ χ := fun z => by norm_num [χ]
  refine ⟨χ, ⟨cχ, n, fun z t => by simp only [χ, ← Z.real_comm, real], ?_⟩, fun z => by simp only [χ, Pi.one_apply]; grind, fun z => ⟨fun i => ?_, fun i => ?_⟩⟩
  · rw [e _ (isOpen_strip cχ n 0 1), energy_ne_top]
    refine fin_of_add G (isOpen_strip cχ n 0 1) (band two_pos) ?_
    convert (𝓔.lattice (𝓔.lattice test (band two_pos)).1 (band three_pos)).2.1 using 1; ext z
    by_cases i : z ∈ Z.pos ⁻¹' Ioo 0 1
    · simp [constIndicatorProfile, indicator_of_mem i, χ, b.one_of_mem_closedBall (x := Z.pos z) (by simpa [abs_of_pos i.1] using i.2.le)]
    · simp [constIndicatorProfile, indicator_of_notMem i]
  · have := near z; rw [one i, Pi.one_apply] at this; grind
  · have := near z; rw [zero i, Pi.zero_apply] at this; grind

end GaussianFoundations.SlidingFunctions.Curves
end
end

-- SlidingFunctions/Curves/BumpProfiles.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
end GaussianFoundations.SlidingFunctions.Curves
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules Motives
open Zeros (Energy Spectrum)
open scoped ENNReal
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {χ : Z → ℝ} {h ι : ℝ} {φ : ℝ → ℝ}

def GaussianFoundations.SlidingFunctions.Curves.cell {Γ : Type} (s : Z → Γ) (ξ ι : ℝ) (g : Γ) : Set Z := {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ s z = g}

theorem GaussianFoundations.SlidingFunctions.IsShortUnimodal.level (H : IsShortUnimodal φ) {a t : ℝ} (s : φ.support ⊆ Ioo a (a + 1 / 2)) (n : 0 ≤ t) (ne : {x | t < φ x}.Nonempty) :
    ∃ ξ ≤ a + 1 / 2, ∃ ι ∈ Ioc (0 : ℝ) (1 / 2), {x | t < φ x} = Ioo ξ (ξ + ι) := by
  have sub : {x | t < φ x} ⊆ Ioo a (a + 1 / 2) := fun x m => s (n.trans_lt m).ne'
  have c : IsConnected {x | t < φ x} := Convex.isConnected (by simpa using H.once.convex_gt t) ne
  have o : IsOpen {x | t < φ x} := H.lsc.isOpen_preimage t
  have e := (c.Ioo_csInf_csSup_subset (bddBelow_Ioo.mono sub) (bddAbove_Ioo.mono sub)).antisymm'
    ((interior_maximal (subset_Icc_csInf_csSup (bddBelow_Ioo.mono sub) (bddAbove_Ioo.mono sub)) o).trans interior_Icc.subset)
  have := nonempty_Ioo.1 (ne.mono e.subset)
  have := le_csInf ne fun _ m => (sub m).1.le; have := csSup_le ne fun _ m => (sub m).2.le
  exact ⟨sInf {x | t < φ x}, by linarith, sSup {x | t < φ x} - sInf {x | t < φ x}, ⟨by linarith, by linarith⟩, by rwa [add_sub_cancel]⟩

theorem GaussianFoundations.SlidingFunctions.IsShortUnimodal.isOpen (H : IsShortUnimodal φ) (c : Continuous χ) (b : ∀ z, χ z ∈ Icc 0 h) : IsOpenProfile fun z => χ z * φ (Z.pos z) := by
  obtain ⟨a, s⟩ := H.short
  refine ⟨fun z => mul_nonneg (b z).1 (H.mem _).1, fun z y l => ?_, ⟨h, forall_mem_range.2 fun z => (mul_le_of_le_one_right (b z).1 (H.mem _).2).trans (b z).2⟩,
    (Zeros.hasCompactSupport_comp_pos (.of_support_subset_isCompact isCompact_Icc (s.trans Ioo_subset_Icc_self))).mul_left⟩
  obtain ⟨t, lt, k⟩ := (((continuous_const_mul (χ z)).tendsto _).eventually_const_lt l).exists_lt
  filter_upwards [H.lsc.comp Z.continuous_pos z t lt, ((c.tendsto z).mul_const t).eventually_const_lt k] with x u v
  exact v.trans_le (mul_le_mul_of_nonneg_left u.le (b x).1)

variable (f : 𝓔.Fin ((Z.pos ⁻¹' Ioo 0 1).indicator χ)) (b : ∀ z, χ z ∈ Icc 0 h) (inv : ∀ t, ∃ u, Z.pos u = t ∧ ∀ z, χ (z * u⁻¹) = χ z)
include f b inv

theorem GaussianFoundations.SlidingFunctions.Curves.sum_cell_le : ∃ C ≥ (0 : ℝ), ∀ {Γ : Type} [Group Γ] [Fintype Γ] (s : Z →* Γ), ∀ K ≥ 1, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
    (∀ ξ g, 𝓔.Fin (constIndicatorProfile h (cell s ξ ι g)) ∧ 𝓔.E (constIndicatorProfile h (cell s ξ ι g)) ≤ K * comass (constIndicatorProfile h (cell s ξ ι g))) →
      ∀ ξ, ∑ g, energy 𝓔 ((cell s ξ ι g).indicator χ) ≤ .ofReal (C * K * ι * Real.exp ξ) := by
  have h0 := (b 1).1.trans (b 1).2
  have B := (Local.isOpenProfile_constIndicatorProfile_Icc h0 ((isOpen_Ioo (a := 0) (b := 1)).preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)).profile
  have m := mass_nonneg B; have c := comass_nonneg B; have e := 𝓔.nonneg f
  set μ := mass (constIndicatorProfile h (Z.pos ⁻¹' Ioo 0 1)); set ν := comass (constIndicatorProfile h (Z.pos ⁻¹' Ioo 0 1)); set E := 𝓔.E ((Z.pos ⁻¹' Ioo 0 1).indicator χ)
  refine ⟨2 * (E + (1 + μ) * ν), by positivity, fun {Γ} _ _ s K k ι i H ξ => ?_⟩
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 1 < (n + 1) * ι ∧ n * ι ≤ 1 :=
    ⟨⌊1 / ι⌋₊, (div_lt_iff₀ i.1).1 (Nat.lt_floor_add_one _), (le_div_iff₀ i.1).1 (Nat.floor_le (by simpa using i.1.le))⟩
  have step {a b : ℕ} (l : a < b) : a * ι + ι ≤ b * ι := by rw [← add_one_mul]; exact mul_le_mul_of_nonneg_right (mod_cast l) i.1.le
  have sub (j : Fin n) (g) : cell s (j * ι) ι g ⊆ Z.pos ⁻¹' Ioo 0 1 := fun z m =>
    Ioo_subset_Ioo (mul_nonneg j.1.cast_nonneg i.1.le) ((step j.2).trans hi) m.1
  have cut (j : Fin n) (g) : (Z.pos ⁻¹' Ioo 0 1).indicator χ ⊓ constIndicatorProfile h (cell s (j * ι) ι g) = (cell s (j * ι) ι g).indicator χ := funext fun z => by
    by_cases m : z ∈ cell s (j * ι) ι g
    · simp [constIndicatorProfile, m, indicator_of_mem (sub j g m), (b z).2]
    · simpa [constIndicatorProfile, m] using (𝓔.profile f).nonneg z
  have total : _ ≤ E + (K + μ) * ν := sum_inf_le (β := fun x : Fin n × Γ => constIndicatorProfile h (cell s (x.1 * ι) ι x.2)) f B (fun z => indicator_le_indicator (b z).2)
    (zero_le_one.trans k) (fun _ => H ..) (fun x => indicator_le_indicator_of_subset (sub _ _) fun _ => h0) fun z x y p q => by
      have p := mem_of_indicator_ne_zero p; have q := mem_of_indicator_ne_zero q
      exact Prod.ext (le_antisymm (not_lt.1 fun l => (q.1.2.trans_le (step l)).asymm p.1.1) (not_lt.1 fun l => (p.1.2.trans_le (step l)).asymm q.1.1)) (p.2.symm.trans q.2)
  simp only [cut, Fintype.sum_prod_type] at total
  have : NeZero n := ⟨by rintro rfl; simp at lo; linarith [i.2]⟩
  obtain ⟨j, -, small⟩ := Finset.exists_le_of_sum_le (g := fun _ => 2 * (E + (1 + μ) * ν) * K * ι) Finset.univ_nonempty <| total.trans <| by
    have : 0 ≤ (E + (1 + μ) * ν) * K * (2 * n * ι - 1) := mul_nonneg (by positivity) (by linarith [i.2])
    simp; nlinarith [mul_nonneg m c]
  obtain ⟨u, pos, same⟩ := inv (ξ - j * ι)
  have fin g := cut j g ▸ (𝓔.lattice f (H (j * ι) g).1).2.1
  have move g : (cell s ξ ι (g * s u)).indicator χ = Zeros.shift u ((cell s (j * ι) ι g).indicator χ) := funext fun z => by
    classical
    simp only [Zeros.shift, indicator_apply, same]
    exact if_congr (and_congr (by simp [pos]; grind) (by simp [mul_inv_eq_iff_eq_mul])) rfl rfl
  rw [← Equiv.sum_comp (Equiv.mulRight (s u))]
  simp only [Equiv.coe_mulRight, move, energy_eq (𝓔.shift u (fin _)).1, (𝓔.shift u (fin _)).2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => mul_nonneg (Z.exp_pos u).le (𝓔.nonneg (fin g)), ← Finset.mul_sum, mul_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul small (Real.exp_le_exp.2 (by simp [pos, i.1])) (Z.exp_pos u).le (by have := i.1; positivity))

theorem GaussianFoundations.SlidingFunctions.Curves.tsum_energy_part_le_of_hump (G : S.Gives 𝓔) (c : Continuous χ) (C₀ : ℝ) : ∃ C : ℝ, ∀ {Γ : Type} [Group Γ] [Finite Γ] (s : Z →* Γ), IsLocallyConstant s → ∀ K ≥ 1,
    (∀ ι ∈ Ioc (0 : ℝ) (1 / 2), ∀ ξ g, 𝓔.Fin (constIndicatorProfile h (cell s ξ ι g)) ∧ 𝓔.E (constIndicatorProfile h (cell s ξ ι g)) ≤ C₀ * comass (constIndicatorProfile h (cell s ξ ι g)) * (K + Real.log ι⁻¹)) →
    ∀ φ, IsShortUnimodal φ → ∑' g, energy 𝓔 (Trace.part s g fun z => χ z * φ (Z.pos z)) ≤ .ofReal (C * (K + Real.log (∫ ξ, φ ξ)⁻¹) * ∫ ξ, Real.exp ξ * φ ξ) := by
  classical
  obtain ⟨C, n, cells⟩ := sum_cell_le f b inv
  refine ⟨C * max C₀ 1 * Real.exp (1 / 2) * 2, fun {Γ} _ _ s loc K k H φ hump => ?_⟩
  have := Fintype.ofFinite Γ
  obtain ⟨a, supp⟩ := hump.short
  have meas := hump.lsc.measurable
  have le x : φ x ≤ (Ioo a (a + 1 / 2)).indicator 1 x := le_indicator_apply (fun _ => (hump.mem x).2) fun m => (not_not.1 (mt (@supp x) m)).le
  have one : Integrable ((Ioo a (a + 1 / 2)).indicator (1 : ℝ → ℝ)) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  have int : Integrable φ := one.mono_nonneg meas.aestronglyMeasurable (.of_forall (hump.mem · |>.1)) (.of_forall le)
  set I := ∫ ξ, φ ξ
  have I0 : 0 ≤ I := integral_nonneg (hump.mem · |>.1)
  have log {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1 / 2) : 0 ≤ Real.log x⁻¹ := by simpa using Real.log_nonpos p (by linarith)
  have L0 := log I0 ((integral_mono int one le).trans (by simp))
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  let F g (t : ℝ) := {z | t < φ (Z.pos z) ∧ s z = g}.indicator χ
  set M := C * max C₀ 1 * Real.exp (a + 1 / 2) with eM
  have M0 : 0 ≤ M := by positivity
  have jensen g : energy 𝓔 (Trace.part s g fun z => χ z * φ (Z.pos z)) ≤ ∫⁻ t in Ioc 0 1, energy 𝓔 (F g t) := by
    have B := Local.isOpenProfile_constIndicatorProfile_Icc ((b 1).1.trans (b 1).2) ((isOpen_Ioo (a := a) (b := a + 1 / 2)).preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
    refine energy_mean_le G (Trace.isOpenProfile_part loc (hump.isOpen c b) g) B
      (c.snd'.measurable.indicator ((measurableSet_lt measurable_fst (meas.comp (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)))).inter ((loc {g}).measurableSet.preimage measurable_snd)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t m => ?_) fun z => ?_
    · have up {z} (i : t < φ (Z.pos z)) : χ z ≤ constIndicatorProfile h (Z.pos ⁻¹' Ioo a (a + 1 / 2)) z := (b z).2.trans (indicator_of_mem (by exact supp (m.1.trans i).ne') fun _ => h).ge
      refine ⟨?_, indicator_le' (fun z i => up i.1) fun z _ => B.nonneg z⟩
      convert Trace.isOpenProfile_indicator (ψ := χ ⊓ constIndicatorProfile h (Z.pos ⁻¹' Ioo a (a + 1 / 2))) ⟨le_inf (b · |>.1) B.nonneg, c.lowerSemicontinuous.inf B.lsc,
        ⟨h, forall_mem_range.2 fun z => inf_le_left.trans (b z).2⟩, B.compact.mono fun z => mt fun e => by simpa only [Pi.inf_apply, e, inf_eq_right] using (b z).1⟩
        (((hump.lsc.isOpen_preimage t).preimage Z.continuous_pos).inter (loc {g})) using 1
      exact indicator_congr fun z i => (inf_of_le_left (up i.1)).symm
    obtain rfl | ne := eq_or_ne (s z) g; swap; simp [F, Trace.part_apply, ne]
    have e : Ioc 0 1 ∩ Iio (φ (Z.pos z)) = Ioo 0 (φ (Z.pos z)) := by have := (hump.mem (Z.pos z)).2; grind
    have := setIntegral_indicator (μ := volume) (s := Ioc 0 1) (f := fun _ => χ z) (measurableSet_Iio (a := φ (Z.pos z)))
    simpa [e, (hump.mem _).1, F, Trace.part_apply, indicator_apply, mul_comm] using this.symm
  have level t (m : t ∈ Ioc (0 : ℝ) 1) : ∑' g, energy 𝓔 (F g t) ≤ .ofReal (M * (K + Real.log I⁻¹)) * volume {x | t < φ x} + .ofReal (M * I) := by
    by_cases! ne : ∀ x, ¬t < φ x
    · simp [F, ne, ← Pi.zero_def, energy_eq (Zeros.Energy.Tame.zero (𝓔 := 𝓔)).1]
    obtain ⟨ξ, l, ι, i, e⟩ := hump.level supp m.1.le ne
    have p := i.1; have l0 := log p.le i.2
    have pos : 0 < I := (integral_pos_iff_support_of_nonneg (hump.mem · |>.1) int).2
      (lt_of_lt_of_le (by simpa [e]) (measure_mono (s := {x | t < φ x}) fun x j => (m.1.trans j).ne'))
    have := cells s (max C₀ 1 * (K + Real.log ι⁻¹)) (one_le_mul_of_one_le_of_one_le (le_max_right ..) (by linarith)) ι i (fun ξ g => ⟨(H ι i ξ g).1, by
      have := comass_nonneg (isOpen_of_fin (H ι i ξ g).1).profile
      grw [(H ι i ξ g).2, mul_right_comm, ← le_max_left C₀ 1]⟩) ξ
    simp only [cell, ← e] at this
    rw [tsum_fintype, e, Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul' p.le]
    refine this.trans ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
    have := (le_div_iff₀ p).1 (Real.log_le_self (div_pos pos p).le)
    rw [Real.log_div pos.ne' p.ne'] at this
    grw [l]; simp only [Real.log_inv]; linear_combination M * this
  refine (ENNReal.tsum_le_tsum jensen).trans ((tsum_lintegral_le ..).trans ((setLIntegral_mono' measurableSet_Ioc level).trans ?_))
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  grw [lintegral_mono_set Ioc_subset_Ioi_self]
  rw [← lintegral_eq_lintegral_meas_lt _ (.of_forall (hump.mem · |>.1)) meas.aemeasurable, ← ofReal_integral_eq_lintegral_ofReal int (.of_forall (hump.mem · |>.1)),
    ← ENNReal.ofReal_mul' I0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have low : Real.exp a * I ≤ ∫ ξ, Real.exp ξ * φ ξ := by
    have x x : Real.exp x * φ x ∈ Icc (Real.exp a * φ x) (Real.exp (a + 1 / 2) * φ x) := by
      obtain z | z := (hump.mem x).1.eq_or_lt
      exacts [by simp [← z], by simpa [z] using Ioo_subset_Icc_self (supp z.ne')]
    rw [← integral_const_mul]
    exact integral_mono (int.const_mul _) (integrable_of_le_of_le (by fun_prop) (.of_forall (x · |>.1)) (.of_forall (x · |>.2)) (int.const_mul _) (int.const_mul _)) (x · |>.1)
  refine ENNReal.ofReal_le_ofReal ?_
  grw [← low]
  have : 0 ≤ M * I * (K + Real.log I⁻¹ - 1) := mul_nonneg (by positivity) (by linarith)
  rw [eM, Real.exp_add] at this ⊢; linarith

end
end
end

-- SlidingFunctions/Curves/SmoothProfiles.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules Motives
open Zeros (Energy Spectrum normSq flowTestFunctions)
open scoped ContDiff RealInnerProductSpace
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {A ψ : Z → ℝ}

def IsSmooth (ψ : Z → ℝ) : Prop := ∃ (σ : Zeros.URep Z) (f : ℝ × (σ.ι → σ.ι → ℂ) → ℝ), ContDiff ℝ ∞ f ∧ ∀ z, ψ z = f (Z.pos z, fun i j => σ.hom z i j)

theorem IsSmooth.continuous : IsSmooth ψ → Continuous ψ := fun ⟨σ, _, d, e⟩ =>
  (d.continuous.comp (Z.continuous_pos.prodMk σ.continuous)).congr fun z => (e z).symm

variable (𝓔) in
def Dual (k : Z → ℝ) : Prop := Continuous k ∧ ∀ B, 𝓔.Fin B → |∫ z, k z * B z| ≤ 1 + 𝓔.E B

variable (A) in
private inductive Tangent (q : (Z → ℝ) → ℝ) : Prop
  | intro (k) : Continuous k → ∫ z, k z * A z = q A → (∀ B, IsOpenProfile B → ∀ a : ℝ, 2 * a * ∫ z, k z * B z ≤ a ^ 2 * q A + q B) → Tangent q

theorem fin_of_dual (G : S.Gives 𝓔) (o : IsOpenProfile A) {r : ℝ} (h : ∀ k, Dual 𝓔 k → |∫ z, k z * A z| ≤ r) : 𝓔.Fin A ∧ 2 * 𝓔.E A ≤ r ^ 2 := by
  have sum {ι : Type} (s : Finset ι) {q : ι → (Z → ℝ) → ℝ} (h : ∀ i, Tangent A (q i)) : Tangent A (∑ i ∈ s, q i) := by
    refine s.sum_induction q (Tangent A) (fun _ _ ⟨k, c, e, l⟩ ⟨k', c', e', l'⟩ => ?_) ⟨0, continuous_const, by simp, by simp⟩ fun i _ => h i
    have add {B} (b : IsOpenProfile B) := integral_add (b.profile.integrable_mul c) (b.profile.integrable_mul c')
    exact ⟨_, c.add c', by simp [add_mul, add o, e, e'], fun B b a => by simp only [Pi.add_apply, add_mul, add b]; linarith [l B b a, l' B b a]⟩
  have one {m : ℝ} (n : 0 ≤ m) {e : Z → ℂ} (c : Continuous e) : Tangent A fun B => m * ‖∫ z, B z • e z‖ ^ 2 := by
    have eq {B} (b : IsOpenProfile B) (x : ℂ) : ∫ z, m * ⟪x, e z⟫ * B z = m * ⟪x, ∫ z, B z • e z⟫ := by
      rw [← integral_inner (by simpa using (toZeros b).isBdd.integrable_exp_mul 0 c), ← integral_const_mul]
      simp only [real_inner_smul_right, mul_assoc, mul_comm (B _)]
    refine ⟨fun z => m * ⟪∫ z, A z • e z, e z⟫, by fun_prop, by rw [eq o, real_inner_self_eq_norm_sq], fun B b a => ?_⟩
    have := (sq_nonneg _).trans_eq (norm_sub_sq_real (a • ∫ z, A z • e z) (∫ z, B z • e z))
    rw [real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
    rw [eq b]; linear_combination m * this
  have term (π : (Z → ℂ) × ℝ) : Tangent A fun B => S.m π.1 π.2 * normSq π.1 π.2 B := by
    by_cases z : S.m π.1 π.2 = 0; · exact ⟨0, continuous_const, by simp [z], by simp [z]⟩
    obtain ⟨σ, -, e⟩ := S.irr z
    obtain ⟨k, c, a, b⟩ := sum .univ fun i => sum .univ fun j => one (S.zero_le_m π.1 π.2)
      (e := fun z => Complex.exp ((1 / 2 + π.2 * Complex.I) * Z.pos z) * σ.hom z i j) (.mul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) (σ.continuous.matrix_elem i j))
    have eq {B} (b : IsOpenProfile B) := e ▸ σ.normSq_eq_sum π.2 (toZeros b).isBdd
    exact ⟨k, c, a.trans (by simp [eq o, σ.hat_apply, Finset.mul_sum, mul_assoc]), fun B p a => (b B p a).trans_eq (by simp [eq o, eq p, σ.hat_apply, Finset.mul_sum, mul_assoc])⟩
  have n {A} (o : IsOpenProfile A) (π : (Z → ℂ) × ℝ) : 0 ≤ S.m π.1 π.2 * normSq π.1 π.2 A := by obtain ⟨_, -, -, h⟩ := term π; simpa using h A o 0
  have le (s : Finset ((Z → ℂ) × ℝ)) : ∑ π ∈ s, S.m π.1 π.2 * normSq π.1 π.2 A ≤ r ^ 2 := by
    obtain ⟨k, c, e, l⟩ := sum s term
    simp only [Finset.sum_apply] at e l
    have p := Finset.sum_nonneg (s := s) fun π _ => n o π
    generalize ∑ π ∈ s, S.m π.1 π.2 * normSq π.1 π.2 A = T at *
    refine (Real.sqrt_le_iff.1 ((le_abs_self _).trans (le_of_eq_of_le ?_ (h (fun z => (√T)⁻¹ * k z) ⟨by fun_prop, fun B b => ?_⟩)))).2 <;>
      simp only [mul_assoc, integral_const_mul]
    · rw [e, inv_mul_eq_div, Real.div_sqrt]
    have o := isOpen_of_fin b
    have : (√T)⁻¹ ^ 2 * T ≤ 1 := by simpa [p] using inv_mul_le_one
    rw [abs_le]; constructor <;> linarith [l B o (√T)⁻¹, l B o (-(√T)⁻¹), sum_le_hasSum s (fun π _ => n o π) (G.hasSum b)]
  have f := G.fin (toZeros o) (summable_of_sum_le (n o) le)
  exact ⟨f, hasSum_le_of_sum_le (G.hasSum f) le⟩

theorem energy_sup_le {B W : Z → ℝ} (a : 𝓔.Fin A) (b : 𝓔.Fin B) (w : IsProfile W) (top : A ⊔ B ≤ W) : 𝓔.E (A ⊔ B) ≤ 𝓔.E A + 𝓔.E B + 2 * (mass W * comass W) := by
  obtain ⟨sup, inf, (sub : _ - mass _ * comass _ + (_ - mass _ * comass _) ≤ _ - mass _ * comass _ + (_ - mass _ * comass _))⟩ := 𝓔.lattice a b
  have mono {φ} (f : 𝓔.Fin φ) (l : φ ≤ W) := have a := (isOpen_of_fin f).profile
    And.intro (mul_nonneg (mass_nonneg a) (comass_nonneg a)) (mul_le_mul (mass_mono a w l) (comass_mono a w l) (comass_nonneg a) (mass_nonneg w))
  linarith [mono sup top, mono inf (inf_le_sup.trans top), mono a (le_sup_left.trans top), mono b (le_sup_right.trans top), 𝓔.nonneg inf]

theorem fin_indicator_comp_of_contDiff (G : S.Gives 𝓔) {a b : ℝ} (band : 𝓔.Fin (constIndicatorProfile 1 (Z.pos ⁻¹' Ioo a b))) {ι : Type} [Fintype ι] {u : Z → EuclideanSpace ℝ ι}
    (t : ∀ i, (u · i) ∈ flowTestFunctions Z) {f : EuclideanSpace ℝ ι → ℝ} (d : ContDiff ℝ ∞ f) (o : IsOpenProfile ((Z.pos ⁻¹' Ioo a b).indicator (f ∘ u))) :
    𝓔.Fin ((Z.pos ⁻¹' Ioo a b).indicator (f ∘ u)) := by
  set I := Z.pos ⁻¹' Ioo a b
  have cu : Continuous u := (PiLp.continuous_toLp ..).comp (continuous_pi fun i => flowTestFunctions.continuous (t i))
  have ku : HasCompactSupport u := .intro (isCompact_iUnion fun i => flowTestFunctions.compact (t i)) fun z m => by
    ext i; exact image_eq_zero_of_notMem_tsupport (f := (u · i)) fun h => m (mem_iUnion_of_mem i h)
  obtain ⟨R, p, le⟩ := (ku.isCompact_range cu).isBounded.exists_pos_norm_le
  rw [forall_mem_range] at le
  have eq (k g : Z → ℝ) : ∫ z, k z * I.indicator g z = ∫ z in I, g z * k z := by
    rw [← integral_indicator (Z.measurable_pos measurableSet_Ioo)]; simp only [indicator_mul_left, mul_comm (k _), I]
  have int {g : Z → ℝ} (c : Continuous g) : IntegrableOn g I := (c.continuousOn.integrableOn_compact (Z.isCompact_setOf_pos_mem_Icc a b)).mono_set (preimage_mono Ioo_subset_Icc_self)
  have up {k g} (h : Dual 𝓔 k) (f : 𝓔.Fin (I.indicator g)) := eq k g ▸ h.2 _ f
  let c := 1 + 𝓔.E (constIndicatorProfile 1 I)
  have one {k} (h : Dual 𝓔 k) : |∫ z in I, k z| ≤ c := by simpa only [one_mul] using! up h band
  have move {k g : Z → ℝ} {s r : ℝ} (h : Dual 𝓔 k) (cg : Continuous g) (l : |s| ≤ 2 * R) (m : |∫ z in I, (g z + s) * k z| ≤ r) : |∫ z in I, g z * k z| ≤ r + 2 * R * c := by
    have := h.1
    simp only [add_mul] at m; rw [integral_add (int (by fun_prop)) (int (by fun_prop)), integral_const_mul] at m
    grw [← m, ← one h, ← l, ← abs_mul, ← abs_sub, add_sub_cancel_right]
  have coord i : ∃ r, ∀ k, Dual 𝓔 k → |∫ z in I, u z i * k z| ≤ r := by
    obtain ⟨r, q, l⟩ := (((Z.isCompact_setOf_pos_mem_Icc a b).union ku).image Z.continuous_pos).isBounded.exists_pos_norm_le
    let β : ContDiffBump (0 : ℝ) := ⟨r, r + 1, q, lt_add_one r⟩
    have e {z} (m : z ∈ _) : β (Z.pos z) = 1 := β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (l _ (mem_image_of_mem _ m)))
    have m z := abs_le.1 ((PiLp.norm_apply_le (u z) i).trans (le z))
    have n z : 0 ≤ u z i + R * β (Z.pos z) := by
      by_cases j : z ∈ tsupport u
      exacts [by rw [e (.inr j)]; linarith [m z], by simpa [image_eq_zero_of_notMem_tsupport j, p] using β.nonneg]
    refine ⟨_, fun k h => move (s := R) h (flowTestFunctions.continuous (t i)) (by rw [abs_of_pos p]; linarith) (up h ?_)⟩
    convert (𝓔.lattice (G.of_test (add_mem (t i) ((flowTestFunctions Z).smul_mem R (flowTestFunctions.comp_pos β.contDiff β.hasCompactSupport))) n).1
      (𝓔.smul band (add_pos p p).le).1).2.1 using 1; ext z
    by_cases j : z ∈ I
    exacts [by simp [constIndicatorProfile, j, e (.inl ⟨j.1.le, j.2.le⟩), (m z).2], by simp [constIndicatorProfile, j, n]]
  choose r coord using coord
  have W := ((isOpen_of_fin band).smul (t := 2 * R) (by positivity)).profile
  let M := (∑ i, r i + 2 * R * c) ^ 2 + (2 * R) ^ 2 * 𝓔.E (constIndicatorProfile 1 I) + 2 * (mass ((2 * R) • constIndicatorProfile 1 I) * comass ((2 * R) • constIndicatorProfile 1 I))
  obtain ⟨C, H⟩ := exists_le_of_ridges (volume.restrict I) d cu.measurable p le (max c (1 + M + 2 * R * c))
  refine (fin_of_dual G o fun k h => (eq ..).symm ▸ H k (int h.1) (le_max_of_le_left (one h)) fun y l s m => le_max_of_le_right ?_).1
  have cv : Continuous fun z => ⟪y, u z⟫ := continuous_const.inner cu
  have v z := abs_le.1 ((abs_real_inner_le_norm y (u z)).trans ((mul_le_of_le_one_left (norm_nonneg _) l).trans (le z)))
  obtain ⟨A, e⟩ := fin_of_dual (A := I.indicator fun z => ⟪y, u z⟫ + R) (r := ∑ i, r i + 2 * R * c) G (isOpen_strip (cv.add_const R) (fun z => neg_le_iff_add_nonneg.1 (v z).1) a b)
      fun k h => by
    refine (eq ..).symm ▸ move (s := -R) h (cv.add_const R) (by rw [abs_neg, abs_of_pos p]; linarith) ?_
    simp only [add_neg_cancel_right, PiLp.inner_apply, Real.inner_apply, Finset.sum_mul, mul_assoc]
    grw [integral_finsetSum _ fun i _ => int (by have := h.1; fun_prop), Finset.abs_sum_le_sum_abs]
    gcongr with i
    rw [integral_const_mul, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ((PiLp.norm_apply_le y i).trans l)).trans (coord i k h)
  obtain ⟨B, e'⟩ := 𝓔.smul (t := s + R) band (by linarith [m.1])
  have same : (I.indicator fun z => ⟪y, u z⟫ + R) ⊔ (s + R) • constIndicatorProfile 1 I = I.indicator fun z => max (⟪y, u z⟫ - s) 0 + (s + R) :=
    funext fun z => by by_cases j : z ∈ I <;> simp [constIndicatorProfile, j, max_add, ← add_assoc]
  have top := energy_sup_le A B W fun z => by by_cases j : z ∈ I <;> simp [constIndicatorProfile, j, two_mul, m.2, (v z).2]
  have small : |s + R| ≤ 2 * R := abs_le.2 ⟨by linarith only [m.1, p], by linarith only [m.2]⟩
  refine move h ((cv.sub continuous_const).max continuous_const) small ((up h (same ▸ (𝓔.lattice A B).1)).trans ?_)
  have := mul_le_mul_of_nonneg_right (sq_le_sq.2 (small.trans (le_abs_self _))) (𝓔.nonneg band)
  rw [same] at top
  exact add_le_add_right (top.trans (by unfold M; linarith only [this, e, e', 𝓔.nonneg A])) 1

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {C : Motives.Curve D Z} (s : Spectral C)
include s

theorem Spectral.finite_strip (h : IsSmooth ψ) (n : 0 ≤ ψ) (a b : ℝ) : C.energy ((Z.pos ⁻¹' Ioo a b).indicator ψ) ≠ ⊤ := by
  obtain ⟨𝓔, S, G, e⟩ := s
  have o := isOpen_strip h.continuous n a b
  obtain ⟨σ, f, d, eq⟩ := h
  obtain ⟨r, q, l⟩ := (Metric.isBounded_Ioo a b).exists_pos_norm_le
  let β : ContDiffBump (0 : ℝ) := ⟨r, r + 1, q, lt_add_one r⟩
  let u z : EuclideanSpace ℝ (Option (σ.ι × σ.ι × Bool)) := .toLp 2 fun
    | none => β (Z.pos z) * Z.pos z
    | some (i, j, b) => β (Z.pos z) * (Matrix.single j i (if b then -Complex.I else 1) * σ.hom z).trace.re
  let g (x : EuclideanSpace ℝ (Option (σ.ι × σ.ι × Bool))) := f (x none, fun i j => x (some (i, j, false)) • 1 + x (some (i, j, true)) • Complex.I)
  have same : (Z.pos ⁻¹' Ioo a b).indicator ψ = (Z.pos ⁻¹' Ioo a b).indicator (g ∘ u) := indicator_congr fun z m => by
    simp [eq, g, u, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (l _ m)), Matrix.trace_single_mul]
  rw [e _ o, energy_ne_top, same]
  refine fin_indicator_comp_of_contDiff G (energy_ne_top.1 ((e _ (isOpen_strip continuous_const (fun _ => zero_le_one) a b)).symm.trans_ne (C.energy_band a b one_pos))) ?_
    (d.comp (by fun_prop)) (same ▸ o)
  rintro (_ | ⟨i, j, b⟩)
  exacts [flowTestFunctions.comp_pos (β.contDiff.mul contDiff_id) β.hasCompactSupport.mul_right, Submodule.subset_span ⟨β, σ, _, β.contDiff, β.hasCompactSupport, rfl⟩]

theorem Spectral.finite (h : IsSmooth ψ) (o : IsOpenProfile ψ) : C.energy ψ ≠ ⊤ := by
  obtain ⟨r, -, l⟩ := (o.compact.image Z.continuous_pos).isBounded.exists_pos_norm_lt
  exact (indicator_eq_self (s := Z.pos ⁻¹' Ioo (-r) r)).2 (fun z m => abs_lt.1 (l _ ⟨z, subset_tsupport ψ m, rfl⟩)) ▸ s.finite_strip h o.nonneg (-r) r

theorem Spectral.isTint (h : IsSmooth ψ) (n : 0 ≤ ψ) (e : ∀ z t, ψ (z * Z.real t) = ψ z) : C.IsFiniteEnergyCutoff ψ := ⟨h.continuous, n, e, s.finite_strip h n 0 1⟩

theorem Spectral.quadratic {χ φ α} (a : IsOpenProfile χ) (b : IsOpenProfile φ) (c : IsOpenProfile α) :
    C.energy (χ + φ + α) + C.energy χ + C.energy φ + C.energy α = C.energy (χ + φ) + C.energy (χ + α) + C.energy (φ + α) := by
  obtain ⟨𝓔, S, G, e⟩ := s
  have eq {A} (o : IsOpenProfile A) := e A o ▸ two_mul_energy G o
  rw [← ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top]
  simp only [mul_add, eq, a, b, c, IsOpenProfile.add, (a.add b).add c, ← ENNReal.tsum_add]
  refine tsum_congr fun ⟨k, t⟩ => ?_
  by_cases z : S.m k t = 0; · simp [z]
  have n {A} (o : IsOpenProfile A) := mul_nonneg (S.zero_le_m k t) (Zeros.Irr.normSq_nonneg (S.irr z) t (toZeros o).isBdd)
  simp (disch := repeat' first | apply add_nonneg | apply n | assumption | apply IsOpenProfile.add) only [← ENNReal.ofReal_add]
  obtain ⟨σ, -, rfl⟩ := S.irr z
  have sq {A} (o : IsOpenProfile A) := σ.normSq_eq_sum t (toZeros o).isBdd
  have add {A B} (o : IsOpenProfile A) (o' : IsOpenProfile B) s := σ.hat_add s (toZeros o).isBdd (toZeros o').isBdd
  simp only [sq, add, a, b, c, IsOpenProfile.add, (a.add b).add c, ← mul_add, ← Finset.sum_add_distrib, Matrix.add_apply, Complex.sq_norm, Complex.normSq_apply]
  congr! 4; simp; ring

end GaussianFoundations.SlidingFunctions.Curves
end
end

-- Motives/Boxes/Registers.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Boxes
open Set Function Arithmetic
variable {I A V α β : Type}

structure Register (I A V : Type) where
  digits : Finset I
  read : (I → A) → V
  read_eq (x y) : read x = read y ↔ EqOn x y digits
  surjective : Surjective read

namespace Register
variable (K : Register I A V) {x y : I → A} {f : (I → A) → α} {i : I}

theorem dependsOn : DependsOn K.read K.digits := fun x y h => (K.read_eq x y).2 h

open Classical in
def write (v : V) (x : I → A) : I → A := K.digits.piecewise (surjInv K.surjective v) x

@[simp] theorem read_write (v x) : K.read (K.write v x) = v :=
  (K.dependsOn fun i m => by simp_all [write]).trans (surjInv_eq K.surjective v)

theorem write_apply (v x) (h : i ∉ K.digits) : K.write v x i = x i := by simp [write, h]

theorem ext (h : K.read x = K.read y) (k : ∀ i ∉ K.digits, x i = y i) : x = y := funext fun i => by
  by_cases m : i ∈ K.digits; exacts [(K.read_eq x y).1 h m, k i m]

def Off (f : (I → A) → α) : Prop := ∃ T : Finset I, (∀ i ∈ T, i ∉ K.digits) ∧ DependsOn f T

variable {K}

theorem Off.const (a : α) : K.Off fun _ => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
theorem Off.comp (h : K.Off f) (g : α → β) : K.Off fun x => g (f x) := h.imp fun _ h => ⟨h.1, fun _ _ e => congrArg g (h.2 e)⟩
theorem Off.eq (h : K.Off f) (e : ∀ i ∉ K.digits, x i = y i) : f x = f y := let ⟨_, d, h⟩ := h; h fun i m => e i (d i m)
theorem Off.write (h : K.Off f) (v x) : f (K.write v x) = f x := h.eq fun _ => K.write_apply v x

variable (K) (φ : (I → A) → Equiv.Perm V) (h : K.Off φ)

def gate : Gate I A := by
  classical
  refine ⟨⟨fun x => K.write (φ x (K.read x)) x, fun x => K.write ((φ x).symm (K.read x)) x, fun x => ?_, fun x => ?_⟩, ?_⟩
  iterate 2 exact K.ext (by simp [h.write]) (by simp +contextual [write_apply])
  obtain ⟨T, -, d⟩ := h
  refine ⟨T ∪ K.digits, by simp, fun x i m => K.write_apply _ _ fun n => m (.inr n), fun {x y} e i m => ?_⟩
  simp [write, Finset.piecewise, e m, d fun _ m => e (.inl m), K.dependsOn fun _ m => e (.inr m)]

@[simp] theorem read_gate_apply (x) : K.read ((K.gate φ h).1 x) = φ x (K.read x) := K.read_write ..
theorem gate_apply_of_notMem_digits (x) (m : i ∉ K.digits) : (K.gate φ h).1 x i = x i := K.write_apply _ _ m
theorem Off.gate {K : Register I A V} (k : K.Off f) (φ h x) : f ((K.gate φ h).1 x) = f x := k.write ..

variable (G : Type) [Group G]

def act [MulAction G V] : G →* Gate I A := .mk' (fun g => K.gate (fun _ => MulAction.toPerm g) (.const _)) fun g g' =>
  Subtype.ext <| Equiv.ext fun x => K.ext (by simp [mul_smul]) (by simp +contextual [gate_apply_of_notMem_digits])

variable {G}

@[simp] theorem read_act [MulAction G V] (g : G) (x) : K.read ((K.act G g).1 x) = g • K.read x := K.read_write ..
theorem act_apply [MulAction G V] (g : G) (x) (m : i ∉ K.digits) : (K.act G g).1 x i = x i := K.write_apply _ _ m
theorem Off.act {K : Register I A V} [MulAction G V] (k : K.Off f) (g : G) (x) : f ((K.act G g).1 x) = f x := k.write ..

theorem act_on [MulAction G V] (g : G) : GateOn K.digits (K.act G g).1 := ⟨fun x _ => K.act_apply g x, by simp [← K.read_eq]⟩

theorem act_eq_one [MulAction G V] {g : G} (h : ∀ v : V, g • v = v) : K.act G g = 1 :=
  Subtype.ext <| Equiv.ext fun x => K.ext (by simp [h]) fun _ => K.act_apply g x

variable [AddCommGroup V] (e : (I → A) → V) (h : K.Off e)

def add : Gate I A := K.gate _ (h.comp Equiv.addRight)

@[simp] theorem read_add (x) : K.read ((K.add e h).1 x) = K.read x + e x := K.read_write ..
theorem add_apply (x) (m : i ∉ K.digits) : (K.add e h).1 x i = x i := K.write_apply _ _ m
theorem Off.add {K : Register I A V} (k : K.Off f) (e h x) : f ((K.add e h).1 x) = f x := k.write ..

variable {u : (I → A) → ℕ} (h : K.Off u)

def push : AddChar V (Gate I A) where
  toFun e := K.add _ (h.comp (· • -e))
  map_zero_eq_one' := Subtype.ext <| Equiv.ext fun x => K.ext (by simp) fun _ => K.add_apply _ _ x
  map_add_eq_mul' e e' := Subtype.ext <| Equiv.ext fun x => K.ext (by simp [add_assoc, h.add]) (by simp +contextual [add_apply])

theorem read_push (e x) : K.read ((K.push h e).1 x) = K.read x - u x • e := by simp [push, sub_eq_add_neg]
theorem Off.push {K : Register I A V} (k : K.Off f) (h : K.Off u) (e x) : f ((K.push h e).1 x) = f x := k.write ..

theorem push_inv (e : V) : (K.push h e)⁻¹ = K.add _ (h.comp (· • e)) := by rw [← AddChar.map_neg_eq_inv]; simp [push]

theorem act_mul_push [DistribMulAction G V] (g : G) (e : V) : K.act G g * K.push h e = K.push h (g • e) * K.act G g :=
  Subtype.ext <| Equiv.ext fun x => K.ext (by simp [push, h.act, smul_comm g]) (by simp +contextual [push, add_apply, act_apply])

end Register

inductive Digit | u (k : ℕ) | spare (k : ℕ) | v (wide : Bool) (a k : ℕ)
deriving DecidableEq, Countable

instance : Infinite Digit := .of_injective .u fun _ _ => Digit.u.inj

def block (s : ℕ) (b : Bool) (j n : ℕ) : Finset Digit := (Finset.range s ×ˢ Finset.Ico j n).image fun p => .v b p.1 p.2

theorem mem_block {s b j n i} : i ∈ block s b j n ↔ ∃ a < s, ∃ k, j ≤ k ∧ k < n ∧ i = .v b a k := by simp [block]; grind
@[simp] theorem v_mem_block {s b c j n a k} : .v c a k ∈ block s b j n ↔ c = b ∧ a < s ∧ j ≤ k ∧ k < n := by simp [mem_block]; grind
@[simp] theorem u_mem_block {s b j n k} : .u k ∉ block s b j n := by simp [mem_block]
@[simp] theorem spare_mem_block {s b j n k} : .spare k ∉ block s b j n := by simp [mem_block]

@[simp] theorem card_block (s b j n) : (block s b j n).card = s * (n - j) := by
  rw [block, Finset.card_image_of_injective _ fun _ _ _ => by grind]; simp

theorem eqOn_block {s b j n} {x y : Digit → A} : EqOn x y (block s b j n) ↔ ∀ (a : Fin s) k, j ≤ k → k < n → x (.v b a k) = y (.v b a k) := by
  simp [EqOn, mem_block, Fin.forall_iff]; grind

variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

theorem numeral_lt (d : ℕ → Fin ℓ) (j) : numeral d j < ℓ ^ j := by
  induction j with
  | zero => simp [numeral]
  | succ j ih => rw [numeral, pow_succ']; nlinarith [(d j).2]

theorem numeral_inj {d e : ℕ → Fin ℓ} {j} : numeral d j = numeral e j ↔ ∀ k < j, d k = e k := by
  simpa [Nat.ModEq, Nat.mod_eq_of_lt, numeral_lt] using numeral_modEq d e 0 j

theorem exists_numeral {j n : ℕ} (h : n < ℓ ^ j) : ∃ d : ℕ → Fin ℓ, numeral d j = n := by
  induction j generalizing n with
  | zero => simp_all [numeral]
  | succ j ih =>
    obtain ⟨d, e⟩ := ih (Nat.div_lt_of_lt_mul (pow_succ' ℓ j ▸ h))
    refine ⟨update d j (.ofNat ℓ n), ?_⟩
    rw [numeral, (numeral_inj (e := d)).2 fun k l => by simp [l.ne], e]; simp [Nat.div_add_mod]

variable (ℓ) in
def control (κ : ℕ) : Control ℓ Digit where
  digits := (Finset.range κ).image .u
  u x := numeral (fun k => x (.u k)) κ
  u_lt x := by simpa [Finset.card_image_of_injective _ fun _ _ => Digit.u.inj] using numeral_lt _ κ
  u_eq x y := by simp [numeral_inj, EqOn]

@[simp] theorem mem_control {κ i} : i ∈ (control ℓ κ).digits ↔ ∃ k < κ, .u k = i := by simp [control]
@[simp] theorem card_control (κ) : (control ℓ κ).digits.card = κ := by simp [control, Finset.card_image_of_injective _ fun _ _ => Digit.u.inj]

def coefs (S : GaloisData ℓ r) (N : ℕ) (b : Bool) (j : ℕ) : Register Digit (Fin ℓ) (S.V N j) where
  digits := block (S.rank N) b 0 j
  read x := ⟨S.ofDigits N j fun a k => x (.v b a k), S.ofDigits_mem ..⟩
  read_eq x y := by simp [S.ofDigits_inj, eqOn_block]
  surjective v := by
    obtain ⟨d, e⟩ := S.exists_ofDigits v.2
    exact ⟨fun | .v _ a k => if h : a < S.rank N then d ⟨a, h⟩ k else 0 | _ => 0, Subtype.ext (by simpa using e)⟩

variable {S : GaloisData ℓ r} {N j n κ : ℕ} {b : Bool}

@[simp] theorem coefs_digits : (coefs S N b j).digits = block (S.rank N) b 0 j := rfl
theorem coefs_read (x) : ((coefs S N b j).read x).1 = S.ofDigits N j fun a k => x (.v b a k) := rfl

theorem read_sub_mem {x y} : ((coefs S N b n).read x).1 - ((coefs S N b n).read y).1 ∈ S.V N j ↔ EqOn x y (block (S.rank N) b j n) := by
  simp [coefs_read, S.ofDigits_sub_mem, eqOn_block]

theorem off_control : (coefs S N b j).Off (control ℓ κ).u := ⟨(control ℓ κ).digits, by simp, fun x y => ((control ℓ κ).u_eq x y).2⟩

variable (S N j) in
def level (c : ℤ) : S.V N j := ⟨_, S.term_mem N.zero_le c j⟩

@[simp] theorem value_level (σ) (c : ℤ) : value σ (level S N j c).1 = (c / ℓ ^ j : ℝ) := S.value_term_zero ..

end GaussianFoundations.Motives.Boxes
end
end

-- Motives/PolynomialValues/BoundedFlagSubspace.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Values
open Set GaussianFoundations.Flag RampLaws
variable {L : Lin} [World L] [Sheaves L] [Places L]

structure IsRampSubspaceMap (v : L.Place) (a B : ℝ) (ρ : L.SubspaceFlag → (Loc v (2 * B * a)).Sub Unit) : Prop where
  le {y : L.SubspaceFlag} {N} : y.LawSupportedIn (Icc (-B) B) → (∀ τ ∈ Icc (-B) B, N ≤ redAt v _ (y τ) ⊔ twistAt v _ ((B - τ) * a)) → N ≤ ρ y
  on {y : L.SubspaceFlag} {A} : y.In (On A ·) → On A (ρ y)
  response {y : L.SubspaceFlag} (V) : y.LawSupportedIn (Icc (-B) B) → response v a y (ind V) = B * (2 * rk (ρ y ⊓ redAt v _ V) - rk V)
  dist_le {y z : L.SubspaceFlag} : y.LawSupportedIn (Icc (-B) B) → z.LawSupportedIn (Icc (-B) B) → 2 * B * dist (ρ y) (ρ z) ≤ rampDist₁ v a y z

theorem exists_ramps (v : L.Place) {a B : ℝ} (p : 0 < a) (q : 0 < B) : ∃ ρ, IsRampSubspaceMap v a B ρ := by
  have n : 0 < 2 * B * a := by positivity
  refine ⟨fun y => RampLaws.rampFlag v _ a y 0, fun {y N} s l => (le_ramp_iff_forall_le_sup v).2 fun τ => ?_, fun o => RampLaws.ramp_in_on_of_in_on n p o 0, fun V s => ?_, fun s t => ?_⟩
  · rw [RampLaws.base_apply n p, show a * (0 - τ) + 2 * B * a / 2 = (B - τ) * a by ring]
    rcases le_total τ (-B) with h | h
    · simp [lawSupportedIn_Ici_iff.1 (s.mono fun _ k => h.trans k.1)]
    rcases le_total τ B with k | k
    exacts [l τ ⟨h, k⟩, by simp [twistAt_eq_top n (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 k) p.le)]]
  · rw [mul_right_comm 2 B a]; exact response_ind_eq_lenIn_ramp v p q s V
  · rw [mul_right_comm 2 B a]; exact (rampDist₁_eq v p q s t).ge

end GaussianFoundations.Motives.Values
end
end

