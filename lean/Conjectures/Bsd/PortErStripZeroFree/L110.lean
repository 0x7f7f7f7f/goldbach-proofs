import Conjectures.Bsd.PortErStripZeroFree.L095
import Conjectures.Bsd.PortErStripZeroFree.L102
import Conjectures.Bsd.PortErStripZeroFree.L105
import Conjectures.Bsd.PortErStripZeroFree.L106

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/MaximumPrinciple/Fubini.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Motives.Marks (MeanLE)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ξ P a ε : ℝ} {f : Z × PrimePlace L → ℝ}

variable (D Z) in
abbrev both (ξ P : ℝ) : Measure (Z × PrimePlace L) := (volume.restrict (unitBand Z ξ)).prod (window D 1 P)

theorem meanLE_of (b : BddReal f) (h : ∫ z in unitBand Z ξ, ∫ ω, f (z, ω) ∂window D 1 P ≤ a) : MeanLE (both D Z ξ P) a f :=
  (MeanLE.of b.integrable).le ((integral_prod _ b.integrable).trans_le h)

theorem markov_half {f : PrimePlace L → ℝ} (b : BddReal f) (n : ∀ ω, 0 ≤ f ω) (p : 0 < a) (h : ∫ ω, f ω ∂window D 1 P ≤ a / 2) : window D 1 P {ω | a < f ω} ≤ 2⁻¹ := by
  refine (measure_mono (s := {ω | a < f ω}) (t := {ω | a ≤ f ω}) fun ⦃ω⦄ l => le_of_lt (show a < f ω from l)).trans (?_ : window D 1 P {ω | a ≤ f ω} ≤ _)
  rw [← ofReal_measureReal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]; gcongr
  nlinarith [mul_meas_ge_le_integral_of_nonneg (μ := window D 1 P) (.of_forall n) b.integrable a]

theorem markov (h : MeanLE (both D Z ξ P) (a * ε / 2) f) (n : ∀ y, 0 ≤ f y) (p : 0 < a) :
    volume {z ∈ unitBand Z ξ | ¬window D 1 P {ω | a < f (z, ω)} ≤ 2⁻¹} ≤ .ofReal ε := by
  obtain ⟨η, i, le, ge⟩ := h
  have : both D Z ξ P {y | a < f y} ≤ .ofReal (2⁻¹ * ε) := by
    refine (measure_mono_ae (t := {y | a ≤ η y}) (ge.mono fun y l (k : a < f y) => k.le.trans l)).trans ?_
    rw [← ofReal_measureReal]; gcongr
    nlinarith [mul_meas_ge_le_integral_of_nonneg (ge.mono fun y => (n y).trans) i a]
  have m := measurableSet_toMeasurable (both D Z ξ P) {y | a < f y}
  rw [← measure_toMeasurable, Measure.prod_apply m, ENNReal.ofReal_mul (by simp), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at this
  have := (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left m) 2⁻¹).trans this
  rw [ENNReal.mul_le_mul_iff_right (by simp) (by simp), Measure.restrict_apply' (band_measurableSet _ _)] at this
  refine le_trans (measure_mono fun z k => ?_) this
  exact ⟨(not_le.1 k.2).le.trans (measure_mono fun ω l => subset_toMeasurable _ {y | a < f y} l), k.1⟩

theorem integral_band_mul_le_sum {f : Z → ℝ} (b : BddReal f) (n : ∀ z, 0 ≤ f z) {u : Z} {i : ℕ} (m : ξ + Z.pos u ∈ Icc a (a + i)) :
    ∫ z in unitBand Z ξ, f (z * u) ≤ ∑ l ∈ .range (i + 1), ∫ z in unitBand Z (a + l), f z := by
  have int (ξ) : Integrable ((unitBand Z ξ).indicator f) := (integrable_indicator_iff (band_measurableSet _ _)).2 b.integrable
  simp only [← integral_indicator (band_measurableSet _ _)]
  rw [← integral_finsetSum _ fun _ _ => int _, ← integral_mul_right_eq_self (fun z => ∑ l ∈ .range (i + 1), (unitBand Z (a + l)).indicator f z) u]
  have pos (ξ z) : 0 ≤ (unitBand Z ξ).indicator f z := indicator_nonneg (fun _ _ => n _) _
  refine integral_mono_of_nonneg (.of_forall (indicator_nonneg fun _ _ => n _)) (integrable_finsetSum _ fun _ _ => (int _).comp_mul_right u)
    (.of_forall fun z => indicator_apply_le' (fun ⟨k, k'⟩ => ?_) fun _ => Finset.sum_nonneg fun _ _ => pos _ _)
  have p : 0 ≤ Z.pos (z * u) - a := by linarith [Z.pos_mul z u, m.1]
  refine le_trans (indicator_of_mem ?_ f).ge (Finset.single_le_sum (fun _ _ => pos _ _) (a := ⌊Z.pos (z * u) - a⌋₊) ?_)
  · exact ⟨by linarith [Nat.floor_le p], by linarith [Nat.lt_floor_add_one (Z.pos (z * u) - a)]⟩
  · rw [Finset.mem_range, Nat.floor_lt p]; push_cast; linarith [Z.pos_mul z u, m.2]

theorem meanLE_translate (b : BddReal f) (n : ∀ y, 0 ≤ f y) (p : 0 ≤ P) {g : Z} (h : ∀ ξ' ≥ ξ + Z.pos g, ∫ z in unitBand Z ξ', ∫ ω, f (z, ω) ∂window D 1 P ≤ ε) (i : ℕ) :
    MeanLE (both D Z ξ P) ((i + 1) * ε) fun y => f (y.1 * g * T.θ y.2 ^ i, y.2) := by
  have d : BddReal fun y : Z × PrimePlace L => f (y.1 * g * T.θ y.2 ^ i, y.2) :=
    b.comp (((measurable_fst.mul_const g).mul ((T.measurable_θ.comp measurable_snd).pow_const i)).prodMk measurable_snd)
  refine meanLE_of d ?_
  have int (ξ) : Integrable (fun ω => ∫ z in unitBand Z ξ, f (z, ω)) (window D 1 P) := (BddReal.integral (f := fun ω z => f (z,ω)) (b.comp measurable_swap)).integrable
  calc _ = ∫ ω, (∫ z in unitBand Z ξ, f (z * g * T.θ ω ^ i, ω)) ∂window D 1 P := integral_integral_swap d.integrable
    _ ≤ ∫ ω, (∑ l ∈ .range (i + 1), ∫ z in unitBand Z (ξ + Z.pos g + i * P + l), f (z, ω)) ∂window D 1 P := by
      refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => n _) (integrable_finsetSum _ fun _ _ => int _)
        (Marks.ae_window fun q m => .of_forall fun v => ?_)
      simp only [mul_assoc]
      refine integral_band_mul_le_sum (f := fun z => f (z, q, v)) (b.comp measurable_prodMk_right) (fun _ => n _) ?_
      simp only [Z.pos_mul, Z.pos_pow, T.pos_θ]
      constructor <;> nlinarith [m.1, m.2, i.cast_nonneg (α := ℝ)]
    _ ≤ ∑ _ ∈ .range (i + 1), ε := by
      rw [integral_finsetSum _ fun _ _ => int _]
      exact Finset.sum_le_sum fun l _ => (integral_integral_swap (f := fun z ω => f (z, ω)) b.integrable).ge.trans (h _ (by rw [add_assoc]; simp; positivity))
    _ = _ := by simp

theorem meanLE_chain {Y : Z → L.SubspaceFlag} {h h₀ : ℝ} {g : Z} (b : BddFlags Y) (p : 0 ≤ P) (e : 0 ≤ ε) (pos : 0 < h) (le : h ≤ h₀ * exp P)
    (thin : ∀ ξ' ≥ ξ + Z.pos g, ∫ z in unitBand Z ξ', ∫ ω, rampDist ω.2 (D.thick h₀ (Z.pos z) ω) (Y z) (Y (z * T.θ ω)) ∂window D 1 P ≤ ε) (i : ℕ) :
    MeanLE (both D Z ξ P) ((i + 1) ^ 2 * ε) fun y =>
      rampDist y.2.2 (D.thick h (Z.pos (y.1 * g)) y.2) (Y (y.1 * g * T.θ y.2 ^ (i + 1))) (Y (y.1 * g * T.θ y.2)) := by
  induction i with
  | zero => exact (MeanLE.const _ 0).mono (by simpa) (by simp)
  | succ i ih =>
    refine (ih.add (meanLE_translate T (f := fun y => rampDist y.2.2 (D.thick h₀ (Z.pos y.1) y.2) (Y y.1) (Y (y.1 * T.θ y.2)))
      ((b.comp measurable_fst).rampDist (b.comp (measurable_fst.mul (T.measurable_θ.comp measurable_snd))) (measurable_snd.comp measurable_snd)
        (measurable_thick_comp (D := D) measurable_const (Z.measurable_pos.comp measurable_fst) measurable_snd)) (by simp) p thin (i + 1))).mono
      (by push_cast; nlinarith [i.cast_nonneg (α := ℝ)]) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Marks.ae_lies.and (Marks.ae_window (Q := fun ω => P ≤ log ω.1) fun q m => .of_forall fun _ => m.1))] with ⟨z, ω⟩ ⟨o, l⟩
    dsimp only at o l ⊢
    grw [rampDist_triangle _ _ _ (Y (z * g * T.θ ω ^ (i + 1))), add_comm, mul_assoc _ (_ ^ _), ← pow_succ, rampDist_comm _ _ (Y (_ * _ ^ (i + 1 + 1)))]
    refine add_le_add le_rfl (rampDist_mono _ _ _ (Marks.thick_pos o pos _) ((Marks.thick_le o pos.le le le_rfl).trans ?_))
    refine le_trans (le_of_eq ?_) (Marks.thick_le (ξ := Z.pos (z * g) + P) o (nonneg_of_mul_nonneg_left (pos.le.trans le) (exp_pos _)) le_rfl ?_)
    · simp only [PrimeDivisors.thick, exp_add]; ring
    · rw [Z.pos_mul (z * g), Z.pos_pow, T.pos_θ]; push_cast; nlinarith [i.cast_nonneg (α := ℝ)]

end GaussianFoundations.SlidingFunctions.Max
end
end

-- SlidingFunctions/ConditionalMeans/Variation.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open Filter Topology MeasureTheory Set
variable {X Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

theorem exists_argmin {G : Finset ℝ} (n : G.Nonempty) {r : ℝ → S → ℝ} (m : ∀ s, Measurable (r s)) :
    ∃ σ : S → ℝ, Measurable σ ∧ Measurable (fun z => r (σ z) z) ∧ ∀ z, σ z ∈ G ∧ ∀ s ∈ G, r (σ z) z ≤ r s z := by
  induction n using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, measurable_const, m a, by simp⟩
  | cons a G _ _ ih =>
    obtain ⟨σ, h, k, l⟩ := ih
    refine ⟨fun z => if r a z ≤ r (σ z) z then a else σ z, .ite (measurableSet_le (m a) k) measurable_const h, ?_, fun z => ?_⟩
    · convert (m a).min k using 2; grind
    · have := l z; grind

variable (l : Filter X) (μ : X → Measure Ω) (ζ : X → Ω → S) (ν : Measure S)

def DependsAsymptoticallyOnParameter (f : X → Ω → ℝ) : Prop := ∀ δ > 0, ∃ r, BddReal r ∧ ∀ᶠ x in l, ∫ ω, |f x ω - r (ζ x ω)| ∂μ x ≤ δ

structure Spreads : Prop where
  measurable (x) : Measurable (ζ x)
  tendsto (g : S → ℝ) (h : BddReal g := by fun_prop) : Tendsto (fun x => ∫ ω, g (ζ x ω) ∂μ x) l (𝓝 (∫ s, g s ∂ν))
  cut : ∀ δ > 0, ∃ (k : S → ℤ) (I : Finset ℤ), Measurable k ∧ (∀ s, k s ∈ I) ∧ ∀ j, ν.real (k ⁻¹' {j}) ≤ δ

structure Energy (Λ : ℝ → ℝ) where
  spreads : Spreads l μ ζ ν
  val : (S → ℝ) → X → ℝ
  lim : (S → ℝ) → ℝ
  resp : (S → ℝ) → X → Ω → ℝ → ℝ
  tendsto {τ} : Measurable τ → Tendsto (val τ) l (𝓝 (lim τ))
  bdd (τ x) (σ : S → ℝ) (h : Measurable σ := by fun_prop) : BddReal fun ω => resp τ x ω (σ (ζ x ω))
  nonneg (η) : 0 ≤ Λ η
  modulus {τ η} : Measurable τ → 0 < η → ∀ᶠ x in l, ∀ ω s t, resp τ x ω s - resp τ x ω t ≤ η + Λ η * (s - t) ^ 2
  C : ℝ
  rise {τ σ U} (x) : Measurable τ → Measurable σ → MeasurableSet U → σ.support ⊆ U →
    val (τ + σ) x - val τ x - ∫ ω, resp τ x ω (τ (ζ x ω) + σ (ζ x ω)) - resp τ x ω (τ (ζ x ω)) ∂μ x ∈
      Icc 0 ((C * ∫ ω, U.indicator 1 (ζ x ω) ∂μ x) ^ 2)
  settles {τ σ : S → ℝ} : Measurable τ → Measurable σ → DependsAsymptoticallyOnParameter l μ ζ fun x ω => resp τ x ω (σ (ζ x ω))

variable {l μ ζ ν} [∀ x, IsFiniteMeasure (μ x)] [IsFiniteMeasure ν] {Λ : ℝ → ℝ} {τ σ φ : S → ℝ} {δ η K e : ℝ}

namespace Energy
variable (E : Energy l μ ζ ν Λ)

def change (a : ℝ) (τ σ : S → ℝ) (x : X) (ω : Ω) (s : ℝ) : ℝ :=
  E.resp τ x ω (τ (ζ x ω) + s) - E.resp τ x ω (τ (ζ x ω)) + a * (2 * σ (ζ x ω) * s + s ^ 2)

omit [∀ x, IsFiniteMeasure (μ x)] [IsFiniteMeasure ν] in
theorem bdd_change (a) (h : Measurable τ) (k : BddReal σ) (x) {s : S → ℝ} (b : BddReal s) : BddReal fun ω => E.change a τ σ x ω (s (ζ x ω)) := by
  have := E.spreads.1 x
  exact ((E.bdd τ x _ (h.add b.1)).sub (E.bdd τ x τ)).add ((BddReal.const a).mul (((((BddReal.const 2).mul k).mul b).add (b.pow 2)).comp (E.spreads.1 x)))

omit [IsFiniteMeasure ν] in
theorem integral_change (a) (h : Measurable τ) (k : BddReal σ) (x) {s : S → ℝ} (b : BddReal s) : ∫ ω, E.change a τ σ x ω (s (ζ x ω)) ∂μ x =
    (∫ ω, E.resp τ x ω (τ (ζ x ω) + s (ζ x ω)) - E.resp τ x ω (τ (ζ x ω)) ∂μ x) + a * ∫ ω, 2 * σ (ζ x ω) * s (ζ x ω) + s (ζ x ω) ^ 2 ∂μ x := by
  have := E.spreads.1 x
  rw [← integral_const_mul]
  exact integral_add ((E.bdd τ x _ (h.add b.1)).sub (E.bdd τ x τ)).integrable (BddReal.integrable ((BddReal.const a).mul (((((BddReal.const 2).mul k).mul b).add (b.pow 2)).comp (E.spreads.1 x))))

theorem near_minimum_variation_ge (a) (d : 0 < δ) : ∃ δ' > 0, ∀ τ σ, Measurable τ → BddReal σ →
    (∀ s, BddReal s → -δ' < E.lim (τ + s) - E.lim τ + a * ∫ z, 2 * σ z * s z + s z ^ 2 ∂ν) →
      ∀ s, BddReal s → ∀ᶠ x in l, -(2 * δ) ≤ ∫ ω, E.change a τ σ x ω (s (ζ x ω)) ∂μ x := by
  obtain ⟨ρ, p, hρ⟩ := exists_pos_mul_lt d (E.C ^ 2 * ν.real univ)
  obtain ⟨k, I, mk, mem, small⟩ := E.spreads.cut ρ p
  obtain ⟨δ', p', hδ⟩ := exists_pos_mul_lt d I.card
  refine ⟨δ', p', fun τ σ h b min s bs => ?_⟩
  have u (j) : MeasurableSet (k ⁻¹' {j}) := mk (.singleton j)
  have bj (j) := bs.indicator (u j)
  have t (j) := (((E.tendsto (h.add (bj j).1)).sub (E.tendsto h)).add ((E.spreads.tendsto _
    ((((BddReal.const 2).mul b).mul (bj j)).add ((bj j).pow 2))).const_mul a)).eventually_const_lt (min _ (bj j))
  have sq : ∑ j ∈ I, (E.C * ∫ z, (k ⁻¹' {j}).indicator 1 z ∂ν) ^ 2 < δ := by
    refine lt_of_le_of_lt ?_ hρ
    rw [show univ = k ⁻¹' I from (eq_univ_of_forall mem).symm, ← sum_measureReal_preimage_singleton I fun j _ => u j, Finset.mul_sum, Finset.sum_mul]
    gcongr 1 with j
    grw [integral_indicator_one (u j), ← small j]
    linarith
  filter_upwards [I.eventually_all.2 fun j _ => t j, (tendsto_finsetSum I fun j _ =>
    ((E.spreads.tendsto ((k ⁻¹' {j}).indicator 1) ((BddReal.const 1).indicator (u j))).const_mul E.C).pow 2).eventually_lt_const sq] with x t sq
  have : ∫ ω, E.change a τ σ x ω (s (ζ x ω)) ∂μ x = ∑ j ∈ I, ∫ ω, E.change a τ σ x ω ((k ⁻¹' {j}).indicator s (ζ x ω)) ∂μ x := by
    rw [← integral_finsetSum _ fun j _ => (E.bdd_change a h b x (bj j)).integrable]
    congr with ω
    rw [Finset.sum_eq_single_of_mem _ (mem (ζ x ω)) fun j _ n => by simp [n.symm, change]]
    simp
  have le (j) (m : j ∈ I) : -δ' - (E.C * ∫ ω, (k ⁻¹' {j}).indicator 1 (ζ x ω) ∂μ x) ^ 2 ≤
      ∫ ω, E.change a τ σ x ω ((k ⁻¹' {j}).indicator s (ζ x ω)) ∂μ x := by
    linarith! [E.integral_change a h b x (bj j), t j m, (E.rise x h (bj j).1 (u j) support_indicator_subset).2]
  replace le := Finset.sum_le_sum le
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at le
  linarith

omit [IsFiniteMeasure ν] in
theorem exists_best (a) (h : Measurable τ) (b : BddReal σ) (K₀ : 0 ≤ K) (d : 0 < δ) : ∃ s, BddReal s ∧ ∀ᶠ x in l, ∀ ψ : S → ℝ, Measurable ψ →
    (∀ z, |ψ z| ≤ K) → ∫ ω, E.change a τ σ x ω (s (ζ x ω)) ∂μ x ≤ (∫ ω, E.change a τ σ x ω (ψ (ζ x ω)) ∂μ x) + δ := by
  obtain ⟨η, p, hη⟩ := exists_pos_mul_lt d (2 * ν.real univ + 2)
  obtain ⟨B, hB⟩ := b.2
  obtain ⟨ρ, pρ, hρ⟩ := Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := fun t : ℝ => Λ η * t ^ 2 + |a| * (2 * B + K + K) * |t|)
    (by fun_prop) 0 0 (by simp)).eventually_lt_const p)
  obtain ⟨G, sub, cover⟩ := (isCompact_Icc (a := -K) (b := K)).elim_nhds_subcover _ fun s _ => Metric.ball_mem_nhds s pρ
  have net (t) (m : |t| ≤ K) : ∃ s ∈ G, dist t s < ρ := by simpa using cover (abs_le.1 m)
  obtain ⟨ε, pε, hε⟩ := exists_pos_mul_lt p G.card
  choose r br t using fun s => E.settles h (h.add_const s) ε pε
  have mσ := b.1
  obtain ⟨s, ms, -, best⟩ := exists_argmin (r := fun s z => r s z + a * (2 * σ z * s + s ^ 2)) ((net 0 (by simpa)).imp fun _ => And.left)
    fun s => (br s).1.add (by fun_prop)
  have bs : BddReal s := ⟨ms, K, fun z => abs_le.2 (sub _ (best z).1)⟩
  refine ⟨s, bs, ?_⟩
  filter_upwards [G.eventually_all.2 fun s _ => t s, E.modulus h p,
    (E.spreads.tendsto _ (BddReal.const (2 * η))).eventually_lt_const (u := δ - 2 * η) (by simp; linarith)] with x t mod mass ψ mψ le
  let err (s ω) := |E.resp τ x ω (τ (ζ x ω) + s) - r s (ζ x ω)|
  have ie (s) : Integrable (err s) (μ x) := ((E.bdd τ x (τ · + s)).sub ((br s).comp (E.spreads.1 x))).abs.integrable
  have i := (E.bdd_change a h b x bs).integrable (μ := μ x)
  have i' := (E.bdd_change a h b x ⟨mψ, K, le⟩).integrable (μ := μ x)
  have is := (integrable_finsetSum G fun s _ => ie s).const_mul 2
  have : ∫ ω, E.change a τ σ x ω (s (ζ x ω)) - E.change a τ σ x ω (ψ (ζ x ω)) ∂μ x ≤ ∫ ω, 2 * ∑ s ∈ G, err s ω + 2 * η ∂μ x := by
    refine integral_mono (i.sub i') (is.add (integrable_const _)) fun ω => ?_
    obtain ⟨q, m, close⟩ := net _ (le (ζ x ω))
    have one (s) (m : s ∈ G) := abs_le.1 (Finset.single_le_sum (f := (err · ω)) (fun _ _ => abs_nonneg _) m)
    have : |a * (2 * σ (ζ x ω) + q + ψ (ζ x ω)) * (ψ (ζ x ω) - q)| ≤ |a| * (2 * B + K + K) * |ψ (ζ x ω) - q| := by
      grw [abs_mul, abs_mul, abs_add_three, abs_mul, abs_two, hB, le, abs_le.2 (sub q m)]
    simp only [change]
    linarith [one q m, one _ (best (ζ x ω)).1, (best (ζ x ω)).2 q m, mod ω (τ (ζ x ω) + q) (τ (ζ x ω) + ψ (ζ x ω)), abs_le.1 this,
      @hρ (ψ (ζ x ω) - q) (by simpa [Real.dist_eq] using close)]
  rw [integral_sub i i', integral_add is (integrable_const _), integral_const_mul, integral_finsetSum G fun s _ => ie s] at this
  linarith [(G.sum_le_card_nsmul (fun s => ∫ ω, err s ω ∂μ x) ε t).trans_eq (nsmul_eq_mul ..)]

def least (η : ℝ) (τ : S → ℝ) : ℝ := ⨅ σ : {σ : S → ℝ // BddReal σ}, E.lim (τ + σ) + Λ η * ∫ z, σ.1 z ^ 2 ∂ν

instance : Nonempty {σ : S → ℝ // BddReal σ} := ⟨0, .const 0⟩

variable [l.NeBot] (p : 0 < η)
include p

theorem lim_le (h : Measurable τ) (b : BddReal σ) : E.lim τ - ν.real univ * η ≤ E.lim (τ + σ) + Λ η * ∫ z, σ z ^ 2 ∂ν := by
  have : ∫ z, -(η + Λ η * σ z ^ 2) ∂ν ≤ E.lim (τ + σ) - E.lim τ := by
    refine le_of_tendsto_of_tendsto (E.spreads.tendsto _ (((BddReal.const η).add ((BddReal.const (Λ η)).mul (b.pow 2))).neg)) ((E.tendsto (h.add b.1)).sub (E.tendsto h)) ((E.modulus h p).mono fun x m => ?_)
    have := E.spreads.1 x
    refine le_trans (integral_mono (BddReal.integrable ((((BddReal.const η).add ((BddReal.const (Λ η)).mul (b.pow 2))).neg).comp (E.spreads.1 x))) ((E.bdd τ x _ (h.add b.1)).sub (E.bdd τ x τ)).integrable fun ω => ?_)
      (sub_nonneg.1 (E.rise x h b.1 .univ (subset_univ _)).1)
    linarith! [m ω (τ (ζ x ω)) (τ (ζ x ω) + σ (ζ x ω))]
  rw [integral_neg, integral_add (integrable_const _) ((b.pow 2).integrable.const_mul _), integral_const_mul, integral_const, smul_eq_mul] at this
  linarith

theorem least_le (h : Measurable τ) (b : BddReal σ) : E.least η τ ≤ E.lim (τ + σ) + Λ η * ∫ z, σ z ^ 2 ∂ν :=
  ciInf_le ⟨_, forall_mem_range.2 fun σ => E.lim_le p h σ.2⟩ (⟨σ, b⟩ : {σ : S → ℝ // BddReal σ})

theorem least_add_le {ψ : X → S → ℝ} (h : Measurable τ) (K₀ : 0 ≤ K) (mψ : ∀ x, Measurable (ψ x)) (bψ : ∀ x z, |ψ x z| ≤ K) (bφ : BddReal φ)
    (mean : ∀ g, BddReal g → Tendsto (fun x => ∫ ω, g (ζ x ω) * ψ x (ζ x ω) ∂μ x) l (𝓝 (∫ z, g z * φ z ∂ν)))
    (push : ∀ τ, Measurable τ → ∀ᶠ x in l, ∫ ω, E.resp τ x ω (τ (ζ x ω) + ψ x (ζ x ω)) - E.resp τ x ω (τ (ζ x ω)) ∂μ x ≤ e) :
    E.least η (τ + φ) ≤ E.least η τ + e + Λ η * (ν.real univ * K ^ 2 + ∫ z, φ z ^ 2 ∂ν) := by
  refine le_of_forall_pos_le_add fun δ d => ?_
  have d : 0 < δ / 4 := by positivity
  obtain ⟨δ', d', H⟩ := E.near_minimum_variation_ge (Λ η) d
  obtain ⟨⟨σ, b⟩, min⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (E.least η τ) (lt_min d d'))
  have h' : Measurable (τ + σ) := h.add b.1
  have sq {s} (bs : BddReal s) : ∫ z, (σ + s) z ^ 2 ∂ν = ∫ z, σ z ^ 2 ∂ν + ∫ z, 2 * σ z * s z + s z ^ 2 ∂ν := by
    simp only [Pi.add_apply, add_sq, add_assoc]
    exact integral_add (b.pow 2).integrable (BddReal.integrable ((((BddReal.const 2).mul b).mul bs).add (bs.pow 2)))
  obtain ⟨s, bs, best⟩ := E.exists_best (Λ η) h' b K₀ d
  replace H := H _ σ h' b (fun s bs => by
    have := E.least_le p (σ := σ + s) h (b.add bs)
    rw [sq bs, ← add_assoc] at this
    linarith [min_le_right (δ / 4) δ']) s bs
  have key : -(3 * (δ / 4)) - e ≤ Λ η * (∫ z, 2 * σ z * φ z ∂ν + ∫ _, K ^ 2 ∂ν) := by
    refine ge_of_tendsto (((mean (2 * σ ·) ((BddReal.const 2).mul b)).add (E.spreads.tendsto _ (BddReal.const (K ^ 2)))).const_mul _) ?_
    filter_upwards [H, best, push _ h'] with x H best push
    have := E.spreads.1 x
    have bx : BddReal (ψ x) := ⟨mψ x, K, bψ x⟩
    have le : ∫ ω, 2 * σ (ζ x ω) * ψ x (ζ x ω) + ψ x (ζ x ω) ^ 2 ∂μ x ≤ ∫ ω, 2 * σ (ζ x ω) * ψ x (ζ x ω) ∂μ x + ∫ _, K ^ 2 ∂μ x := by
      rw [integral_add ((((BddReal.const 2).mul b).mul bx).comp (E.spreads.1 x)).integrable ((bx.pow 2).comp (E.spreads.1 x)).integrable, add_le_add_iff_left]
      exact integral_mono ((bx.pow 2).comp (E.spreads.1 x)).integrable (integrable_const _) fun ω => sq_le_sq.2 ((bψ x _).trans (le_abs_self K))
    linarith [best _ (mψ x) (bψ x), E.integral_change (Λ η) h' b x bx, mul_le_mul_of_nonneg_left le (E.nonneg η)]
  have := E.least_le p (τ := τ + φ) (σ := σ + -φ) (h.add bφ.1) (b.add bφ.neg)
  rw [sq (s := -φ) bφ.neg, show τ + φ + (σ + -φ) = τ + σ by abel] at this
  simp only [Pi.neg_apply, neg_sq, mul_neg] at this
  rw [integral_add (((BddReal.const 2).mul b).mul bφ).neg.integrable (bφ.pow 2).integrable, integral_neg] at this
  rw [integral_const, smul_eq_mul] at key
  linarith [min_le_left (δ / 4) δ']

theorem lim_mean_le {ψ : X → S → ℝ} {J : ℕ} (J₀ : 0 < J) (K₀ : 0 ≤ K) (mψ : ∀ x, Measurable (ψ x))
    (bψ : ∀ᶠ x in l, ∀ᵐ ω ∂μ x, |ψ x (ζ x ω)| ≤ K) (bφ : BddReal φ)
    (mean : ∀ g, BddReal g → Tendsto (fun x => ∫ ω, g (ζ x ω) * ψ x (ζ x ω) ∂μ x) l (𝓝 (∫ z, g z * φ z ∂ν)))
    (push : ∀ τ, Measurable τ → ∀ᶠ x in l, E.val (τ + (ψ x · / J)) x - E.val τ x ≤ e) :
    E.lim φ ≤ E.lim 0 + ν.real univ * η + J * e + Λ η * (ν.real univ * K ^ 2 + ∫ z, φ z ^ 2 ∂ν) / J := by
  let ψ' (x z) := max (-K) (min K (ψ x z)) / J
  have eq : ∀ᶠ x in l, ∀ᵐ ω ∂μ x, ψ x (ζ x ω) / J = ψ' x (ζ x ω) := bψ.mono fun x h => h.mono fun ω h => by simp [ψ', abs_le.1 h]
  have m := bφ.1
  have step (j : ℕ) := E.least_add_le p (τ := fun z => j * (φ z / J)) (ψ := ψ') (K := K / J) (e := e) (by fun_prop) (by positivity) (by fun_prop)
    (fun x z => by simp only [ψ', abs_div, Nat.abs_cast]; gcongr; grind) (bφ.div_const J)
    (fun g b => by
      simp only [← mul_div_assoc, integral_div]
      refine ((mean g b).div_const J).congr' (eq.mono fun x h => (integral_div ..).symm.trans (integral_congr_ae (h.mono fun ω h => ?_)))
      simp only [mul_div_assoc, h])
    fun τ h => by
      filter_upwards [eq, push τ h] with x eq push
      refine le_of_eq_of_le (integral_congr_ae (eq.mono fun ω h => ?_)) ((sub_nonneg.1 (E.rise x h ((mψ x).div_const J) .univ (subset_univ _)).1).trans push)
      simp only [h]
  have sum := Finset.sum_le_sum (s := .range J) fun j _ => sub_le_iff_le_add'.2 ((step j).trans_eq (add_assoc ..))
  have tel := Finset.sum_range_sub (fun j : ℕ => E.least η fun z => j * (φ z / J)) J
  have n : (J : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_succ, add_one_mul, mul_div_cancel₀ _ n, Nat.cast_zero, zero_mul] at tel
  simp only [Pi.add_def, tel, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, integral_div] at sum
  have h₀ : E.least η (fun _ => 0) ≤ E.lim 0 := by simpa using! E.least_le p (τ := 0) (σ := 0) measurable_const (.const 0)
  have h₁ : _ ≤ E.least η φ := le_ciInf fun σ => E.lim_le p m σ.2
  refine le_of_sub_nonneg (le_trans ?_ (le_of_eq (?_ : E.lim 0 + ν.real univ * η - E.lim φ +
    J * (e + Λ η * (ν.real univ * (K ^ 2 / J ^ 2) + (∫ z, φ z ^ 2 ∂ν) / J ^ 2)) = _)))
  · linarith
  · field_simp; ring

end GaussianFoundations.SlidingFunctions.Means.Energy
end
end

-- SlidingFunctions/ConditionalMeans/GenericPoints.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open Filter Topology MeasureTheory Set
variable {Z : Flow} {ξ : ℕ → ℝ} {f g φ : Z → ℝ} {a B : ℝ} {X : Type*} {l : Filter X} {z : X → Z}

variable (Z) in
def generic : Filter Z := .comk (fun S => Tendsto (fun ξ => volume.restrict (unitBand Z ξ) S) atTop (𝓝 0)) (by simp)
  (fun _ t _ s => tendsto_nhds_bot_mono' t fun _ => measure_mono s)
  fun _ t _ t' => tendsto_nhds_bot_mono' (by simpa using t.add t') fun _ => measure_union_le ..

theorem generic_le : generic Z ≤ comap Z.pos atTop := tendsto_iff_comap.1 <| tendsto_atTop.2 fun a => mem_comk.2 <|
  tendsto_const_nhds.congr' <| (eventually_ge_atTop a).mono fun ξ l =>
    (ae_iff.1 (ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun _ m => l.trans m.1)).symm

theorem tendsto_generic (b : BddReal f) (t : Tendsto (fun ξ => ∫ z in unitBand Z ξ, |f z - a|) atTop (𝓝 0)) : Tendsto f (generic Z) (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun ε e => mem_comk.2 ?_
  rw [← ENNReal.tendsto_toReal_zero_iff]
  refine squeeze_zero (by simp) (fun ξ => ?_) (by simpa using t.div_const ε)
  simpa only [le_div_iff₀' e, compl_ofPred, not_lt] using! mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (unitBand Z ξ))
    (.of_forall fun _ => abs_nonneg _) (b.sub (.const a)).abs.integrable ε

def point (ξ : ℕ → ℝ) (x : ℕ × Z) : Z := x.2 * Z.real (ξ x.1)

variable (Z) in
def along (ξ : ℕ → ℝ) : Filter (ℕ × Z) := atTop ×ˢ 𝓝 1 ⊓ comap (point ξ) (generic Z)

theorem tendsto_point : Tendsto (point ξ) (along Z ξ) (generic Z) := tendsto_iff_comap.2 inf_le_right
theorem tendsto_index : Tendsto Prod.fst (along Z ξ) atTop := tendsto_fst.mono_left inf_le_left

theorem neBot_along (r : Tendsto ξ atTop atTop) : (along Z ξ).NeBot := by
  refine inf_neBot_iff.2 fun s h s' ⟨S, g, sub⟩ => ?_
  obtain ⟨I, i, U, u, sub'⟩ := mem_prod_iff.1 h
  have p : 0 < volume (interior U ∩ Z.pos ⁻¹' Ioo 0 1) := by
    obtain ⟨t, m, k⟩ := ((((Z.continuous_real.tendsto' 0 1 Z.real_zero).eventually_mem (interior_mem_nhds.2 u)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
    exact (isOpen_interior.inter (isOpen_Ioo.preimage Z.continuous_pos)).measure_pos _ ⟨_, m, by simpa using k⟩
  obtain ⟨n, l, m⟩ := ((r.eventually ((mem_comk.1 g).eventually_lt_const p)).and i).exists
  by_contra e
  rw [Measure.restrict_apply' (band_measurableSet ..), ← measure_preimage_mul_right _ (Z.real (ξ n))] at l
  exact l.not_ge (measure_mono fun w ⟨a, b, c⟩ => ⟨fun k => e ⟨(n, w), sub' ⟨m, interior_subset a⟩, sub k⟩,
    by simp only [unitBand, mem_preimage, Z.pos_mul, Z.pos_real]; constructor <;> linarith⟩)

variable (Z) in
def vol (B : ℝ) : Measure Z := volume.restrict {ζ | |Z.pos ζ| ≤ B}

instance : IsFiniteMeasure (vol Z B) := isFiniteMeasure_restrict.2 (isCompact_within Z B).measure_ne_top

def cut (B : ℝ) (g : Z → ℝ) : Z → ℝ := {ζ | |Z.pos ζ| ≤ B}.indicator g

theorem within_cut (m : Measurable g) (b : IsLocallyBounded g) (B) : Within B (cut B g) := ⟨m.indicator (isCompact_within Z B).measurableSet,
  fun B => (b B).imp fun _ h ζ l => (norm_indicator_le_norm_self ..).trans (h ζ l), fun l => by simp [cut, l.not_ge]⟩

theorem of_bddReal (b : BddReal g) : IsLocallyBounded g := fun _ => b.2.imp fun _ h ζ _ => h ζ

theorem Within.confined (h : Within B g) : Confined g := ⟨⟨h.1, h.exists_le⟩, B, fun _ n => not_lt.1 (mt h.zero n)⟩

theorem integral_vol (g : Z → ℝ) : ∫ ζ, g ζ ∂vol Z B = ∫ ζ, cut B g ζ := (integral_indicator (isCompact_within Z B).measurableSet).symm

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z)

theorem ae_cut (B z) : ∀ᵐ ω ∂near D B (Z.pos z), ∀ g, cut B g (T.θ ω * z⁻¹) = g (T.θ ω * z⁻¹) :=
  ae_near.2 (.of_forall fun ω m g => indicator_of_mem (by rwa [mem_ofPred, pos_div]) g)

theorem integral_near (g : Z → ℝ) (z) : ∫ ω, g (T.θ ω * z⁻¹) ∂near D B (Z.pos z) = T.total (cut B g) z := by
  rw [near, ← integral_indicator (measurableSet_le (((measurable_primeCast measurable_fst).log.sub_const (Z.pos z)).abs) (measurable_const (a := B)))]
  simp only [Frobenius.total, cut, indicator, mem_ofPred, pos_div]

variable [Averaging L]

theorem tendsto_total (h : Confined g) : Tendsto (T.total g) (generic Z) (𝓝 (∫ ζ, g ζ)) :=
  tendsto_generic (T.bddReal_total h measurable_id) (T.tendsto_mean_total h)

theorem spreads (t : Tendsto z l (generic Z)) (B) : Spreads l (fun x => near D B (Z.pos (z x))) (fun x ω => T.θ ω * (z x)⁻¹) (vol Z B) where
  measurable _ := T.measurable_θ.mul_const _
  tendsto g b := by simpa only [integral_near, integral_vol] using! (tendsto_total T (within_cut b.1 (of_bddReal b) B).confined).comp t
  cut δ d := by
    refine ⟨fun ζ => ⌊max (-|B|) (min |B| (Z.pos ζ)) / δ⌋, .Icc ⌊-|B| / δ⌋ ⌊|B| / δ⌋, Measurable.floor (by have := Z.measurable_pos; fun_prop),
      fun ζ => Finset.mem_Icc.2 ⟨Int.floor_mono (by gcongr; simp), Int.floor_mono (by gcongr; simp)⟩, fun j => ENNReal.toReal_le_of_le_ofReal d.le ?_⟩
    rw [vol, Measure.restrict_apply' (isCompact_within Z B).measurableSet]
    refine le_of_le_of_eq (measure_mono ?_) ((Z.volume_setOf_pos_mem_Ico (j * δ) ((j + 1) * δ)).trans (by congr 1; ring))
    rintro ζ ⟨e : _ = j, m : _ ≤ B⟩
    simpa [abs_le.1 (m.trans (le_abs_self B)), Int.floor_eq_iff, le_div_iff₀ d, div_lt_iff₀ d] using e

theorem eventually_close {δ} (d : 0 < δ) : ∀ᶠ x in along Z ξ, dist x.2 1 < δ := Metric.tendsto_nhds.1 (tendsto_snd.mono_left inf_le_left) δ d

theorem eventually_pos : ∀ᶠ x in along Z ξ, |Z.pos x.2| ≤ 1 :=
  (eventually_close one_pos).mono fun x l => by simpa using (Z.abs_pos_sub_le x.2 1).trans l.le

variable {T}

omit [Averaging L] in
theorem near_along {ψ} (h : T.HasMean ξ ψ φ) (B) : ∃ C, ∀ᶠ x in along Z ξ, ∀ᵐ ω ∂near D B (Z.pos (point ξ x)), |ψ x.1 (T.θ ω)| ≤ C :=
  (h.near (B + 1)).imp fun C b => by
    filter_upwards [tendsto_index.eventually b, eventually_pos] with x b one
    exact ae_near.2 ((ae_near.1 b).mono fun ω k m => k (by rw [point, Z.pos_mul] at m; grind))

theorem tendsto_along {ψ} (h : T.HasMean ξ ψ φ) (w : Within B g) :
    Tendsto (fun x => ∫ ω, ψ x.1 (T.θ ω) * g (T.θ ω * (point ξ x)⁻¹) ∂weights D) (along Z ξ) (𝓝 (∫ ζ, φ ζ * g ζ)) := by
  refine w.tendsto_mul T (ψ := fun x : ℕ × Z => ψ x.1) (fun _ => h.2 _) (near_along h _).choose_spec h.4 h.5 (fun f c w => ?_)
    fun _ _ w => (tendsto_total T w.confined).comp tendsto_point
  obtain ⟨C, b⟩ := h.near (B + 2)
  obtain ⟨K, mass⟩ := near_le T (B + 2)
  refine tendsto_of_abs (|C| * K + 1) fun ε e => ?_
  obtain ⟨δ, d, u⟩ := Metric.uniformContinuous_iff.1 (w.compact.uniformContinuous_of_continuous c) ε e
  filter_upwards [tendsto_index.eventually b, eventually_pos, eventually_close d, (h.1.comp tendsto_index).eventually mass,
    Metric.tendsto_nhds.1 ((h.6 f c w.compact).comp tendsto_index) ε e] with x b one close mass h₁
  have w₁ := w.mono (B' := B + 2) (by linarith)
  have w₂ : Within (B + 2) fun ζ => f (ζ * x.2⁻¹) := ⟨by fun_prop, locallyBounded (by fun_prop), fun m => w.zero (by rw [Z.pos_mul, Z.pos_inv]; grind)⟩
  have h₂ := norm_integral_le_of_norm_le_const (C := |C| * ε)
    (f := fun ω => ψ x.1 (T.θ ω) * (f (T.θ ω * (Z.real (ξ x.1))⁻¹ * x.2⁻¹) - f (T.θ ω * (Z.real (ξ x.1))⁻¹))) <| b.mono fun ω b =>
      norm_mul_le_of_le (b.trans (le_abs_self C)) (u (by rwa [← dist_inv_inv, inv_one, ← dist_mul_left (T.θ ω * (Z.real (ξ x.1))⁻¹), mul_one] at close)).le
  rw [← (w₂.sub w₁).integral_eq T] at h₂
  simp only [mul_sub, Function.comp, Real.dist_eq] at h₁ h₂ mass
  grw [integral_sub (w₂.integrable_mul T (h.2 _) b) (w₁.integrable_mul T (h.2 _) b), Z.pos_real, mass, Real.norm_eq_abs] at h₂
  simp only [point, mul_inv_rev, ← mul_assoc]
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith [abs_lt.1 h₁]

theorem tendsto_types {t : ℕ} {k : Z → Fin t} {ψ : Fin t → ℕ → Z → ℝ} {φ : Fin t → Z → ℝ} (m : Measurable k) (h : ∀ i, T.HasMean ξ (ψ i) (φ i))
    (b : BddReal g) : Tendsto (fun x => ∫ ω, g (T.θ ω * (point ξ x)⁻¹) * ψ (k (T.θ ω * (point ξ x)⁻¹)) x.1 (T.θ ω) ∂near D B (Z.pos (point ξ x)))
      (along Z ξ) (𝓝 (∫ ζ, g ζ * cut B (fun ζ => φ (k ζ) ζ) ζ ∂vol Z B)) := by
  have b' (i) := b.indicator (m (.singleton i))
  have w (i) := within_cut (b' i).1 (of_bddReal (b' i)) B
  have sum (a : Fin t → ℝ) (ζ) : ∑ i, a i * cut B ((k ⁻¹' {i}).indicator g) ζ = a (k ζ) * cut B g ζ := by
    by_cases n : |Z.pos ζ| ≤ B <;> simp [cut, indicator, n]
  have := tendsto_finsetSum .univ fun i _ => tendsto_along (h i) (w i)
  rw [← integral_finsetSum _ fun i _ => ((w i).mul (h i).4 (h i).5).integrable] at this
  convert this.congr' ?_ using 2
  · simp only [sum, integral_vol]
    congr with ζ
    by_cases n : |Z.pos ζ| ≤ B <;> simp [cut, n, mul_comm]
  filter_upwards [eventually_all.2 fun i => (near_along (h i) B).choose_spec] with x l
  rw [← integral_finsetSum _ fun i _ => (w i).integrable_mul T ((h i).2 _) (l i)]
  simp only [sum, (within_cut b.1 (of_bddReal b) B).integral_eq]
  exact integral_congr_ae ((ae_cut T B _).mono fun ω e => by simp only [e, mul_comm])

end GaussianFoundations.SlidingFunctions.Means
end
end

-- SlidingFunctions/ConditionalMeans/Responses.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {L : Lin} [World L] {Z : Flow} {m m' : Z → L.SubspaceFlag} {B C ε : ℝ}

theorem exists_simple (h : BddFlags m) (B) (e : 0 < ε) : ∃ (t : ℕ) (y : Fin t → Z) (k : Z → Fin t), Measurable k ∧ (∀ᵐ ζ, ContinuousAt k ζ) ∧
    ∫ ζ, d2 (m ζ) (m (y (k ζ))) ∂vol Z B < ε := by
  obtain ⟨C, b⟩ := h.2
  have lim {f : ℕ → Z → Z} {g : Z → Z} (k : ∀ i, Measurable (f i)) (t : ∀ᵐ ζ, Tendsto (fun i => Sq.mk (m (f i ζ))) atTop (𝓝 ⟨m (g ζ)⟩))
      (l : ∫ ζ, d2 (m ζ) (m (g ζ)) ∂vol Z B < ε) : ∃ i, ∫ ζ, d2 (m ζ) (m (f i ζ)) ∂vol Z B < ε :=
    ((tendsto_integral_of_dominated_convergence (μ := vol Z B) _ (fun i => (h.d2 (h.comp (k i))).1.aestronglyMeasurable) (integrable_const (C + C))
      (fun i => .of_forall fun ζ => by grw [Real.norm_of_nonneg (d2_nonneg ..), d2_le_norm_add, b, b])
      (ae_restrict_of_ae (t.mono fun ζ t => (tendsto_const_nhds (x := Sq.mk (m ζ))).dist t))).eventually_lt_const l).exists
  obtain ⟨S, sub, c, d⟩ := (StronglyMeasurable.isSeparable_range h.1).exists_countable_dense_subset
  obtain ⟨q, rfl⟩ := c.exists_eq_range (closure_nonempty_iff.1 ((range_nonempty _).mono d))
  choose y hy using fun n => sub (mem_range_self n)
  borelize (Sq (L.Sub Unit))
  let k (n ζ) := Fin.ofNat (n + 1) (SimpleFunc.nearestPtInd q n ⟨m ζ⟩)
  have mk (n) : Measurable (k n) := (measurable_from_top (f := Fin.ofNat (n + 1))).comp ((SimpleFunc.measurable _).comp (StronglyMeasurable.measurable h.1))
  obtain ⟨n, l⟩ := lim (f := fun n ζ => y (k n ζ)) (g := id) (fun n => (measurable_from_top (f := fun i : Fin _ => y i)).comp (mk n))
    (.of_forall fun ζ => (SimpleFunc.tendsto_nearestPt (d (mem_range_self ζ))).congr fun n => by
      simp [k, SimpleFunc.nearestPt, hy, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le ..))]) (by simpa)
  obtain ⟨k', c, t⟩ := exists_steps (mk n)
  obtain ⟨i, l⟩ := lim (f := fun i ζ => y (k' i ζ)) (fun i => (measurable_from_top (f := fun i : Fin _ => y i)).comp (c i).1)
    (t.mono fun ζ t => tendsto_const_nhds.congr' (t.mono fun i e => by simp only [e])) l
  exact ⟨n + 1, (y ·), k' i, (c i).1, (c i).2, l⟩

theorem exists_continuous (h : IsMarking C B m) (e : 0 < ε) :
    ∃ m', IsMarking C B m' ∧ (∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m' ζ)) ζ) ∧ ∫ ζ, d2 (m ζ) (m' ζ) < ε := by
  obtain ⟨t, y, k, mk, c, l⟩ := exists_simple h.marked.1 B e
  have zero {ζ} (n : ¬|Z.pos ζ| ≤ B) : m ζ = 0 := by_contra fun e => n (h.support e)
  have far : m (Z.real (B + 1)) = 0 := zero (by rw [Z.pos_real]; grind)
  refine ⟨fun ζ => m (if |Z.pos ζ| ≤ B then y (k ζ) else Z.real (B + 1)),
    ⟨h.1.comp_measurable (.ite (isCompact_within Z B).measurableSet (measurable_from_top.comp mk) measurable_const), fun _ => h.2 _,
      fun _ => h.3 _, fun _ => h.4 _, by grind⟩, ?_, lt_of_eq_of_lt ?_ l⟩
  · filter_upwards [c, ae_pos_ne Z B, ae_pos_ne Z (-B)] with ζ c a b
    have t := Z.continuous_pos.abs.tendsto ζ
    obtain l | l : |Z.pos ζ| < B ∨ B < |Z.pos ζ| := by grind
    · refine EventuallyEq.continuousAt (y := ⟨m (y (k ζ))⟩) ?_
      filter_upwards [t.eventually_le_const l, c ((isOpen_discrete {k ζ}).mem_nhds rfl)] with x l (e : k x = k ζ)
      simp [l, e]
    · exact EventuallyEq.continuousAt (y := ⟨0⟩) ((t.eventually_const_lt l).mono fun x l => by simp [l.not_ge, far])
  · rw [integral_vol]
    congr with ζ
    by_cases n : |Z.pos ζ| ≤ B
    exacts [by simp [cut, n], by simp [cut, n, far, zero n]]

variable [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) [Values T] {X : Type*} {l : Filter X} {z : X → Z}

theorem settles (t : Tendsto z l (generic Z)) (h : IsMarking C B m) (h' : IsMarking C B m') :
    DependsAsymptoticallyOnParameter l (fun x => near D B (Z.pos (z x))) (fun x ω => T.θ ω * (z x)⁻¹) fun x ω =>
      response ω.2 (D.thick 1 (Z.pos (z x) - Real.log ω.1) ω) (m' (T.θ ω * (z x)⁻¹)) (T.avg m 0 (z x)) := fun δ d => by
  have b := h'.marked.1
  obtain ⟨K, hK⟩ := (T.bddFlags_avg h.marked (measurable_const (a := 0)) measurable_id).2
  obtain ⟨K', hK'⟩ := b.2
  have K₀ := (Flag.norm_nonneg _).trans (hK 1)
  obtain ⟨ε, e, hε⟩ := exists_pos_mul_lt d (K + (vol Z B).real univ * K')
  obtain ⟨m₁, h₁, c, l₁⟩ := exists_continuous h e
  obtain ⟨n, y, k, mk, -, l₂⟩ := exists_simple b B e
  choose r lim using fun j => Values.responses (T := T) h₁ c (h'.neutral (y j)) one_pos
  have br (j) := (within_cut (r j).continuous.measurable (locallyBounded (r j).continuous) B).confined.1
  choose R hR using fun j => (br j).2
  refine ⟨fun ζ => cut B (r (k ζ)) ζ, ⟨(measurable_from_prod_countable_right (f := fun x : Fin n × Z => cut B (r x.1) x.2) fun j => (br j).1).comp
    (mk.prodMk measurable_id), (Finite.exists_le R).imp fun _ l ζ => (hR _ ζ).trans (l _)⟩, ?_⟩
  have bd := (b.d2 (b.comp ((measurable_from_top (f := y)).comp mk))).mul (.const K)
  have t₂ := ((spreads T t B).tendsto _ (bd.add (.const (K' * ε)))).add (tendsto_finsetSum .univ fun j _ => (lim j B).comp (t.mono_right generic_le))
  rw [integral_add bd.integrable (integrable_const _), integral_mul_const, integral_const, Finset.sum_const_zero, smul_eq_mul] at t₂
  filter_upwards [t₂.eventually_le_const (u := δ) (by linarith! [mul_le_mul_of_nonneg_right l₂.le K₀]),
    t.eventually ((tendsto_total T (h.marked.d2 h₁.marked)).eventually_le_const l₁)] with x le close
  let err (j) (ω : Integers.PrimePlace L) :=
    |response ω.2 (D.thick 1 (Z.pos (z x) - Real.log ω.1) ω) (m' (y j)) (T.avg m₁ 0 (z x)) - r j (T.θ ω * (z x)⁻¹)|
  have ie (j) : Integrable (err j) (near D B (Z.pos (z x))) := (Integrable.sub
    ((BddFlags.const (m' (y j))).response (.const (T.avg m₁ 0 (z x))) measurable_snd
      (measurable_thick_comp (D := D) (measurable_const (a := 1)) ((measurable_const (a := Z.pos (z x))).sub (measurable_primeCast measurable_fst).log) measurable_id)).integrable
    (((br j).comp (T.measurable_θ.mul_const (z x)⁻¹)).integrable.congr ((ae_cut T B _).mono fun _ e => e _))).abs
  have is := integrable_finsetSum .univ fun j _ => ie j
  have i := ((bd.add (.const (K' * ε))).comp (T.measurable_θ.mul_const (z x)⁻¹)).integrable (μ := near D B (Z.pos (z x)))
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.add is) ((ae_cut T B (z x)).mono fun ω e => ?_)).trans
    (by rw [integral_add' i is, integral_finsetSum _ fun j _ => ie j]; exact le)
  simp only [e, Pi.add_apply]
  refine (abs_sub_le ..).trans (add_le_add ((abs_sub_le ..).trans (add_le_add ((abs_rampPairing_sub_left _ _ _ (m' (y (k (T.θ ω * (z x)⁻¹)))) _).trans ?_)
    ((abs_rampPairing_sub_right ..).trans ?_))) (Finset.single_le_sum (f := (err · ω)) (fun _ _ => abs_nonneg _) (Finset.mem_univ (k (T.θ ω * (z x)⁻¹)))))
  · exact mul_le_mul (rampDist_le_l2Dist ..) (hK _) (Flag.norm_nonneg _) (d2_nonneg ..)
  · exact mul_le_mul (hK' _) ((T.d2_avg_le h.marked h₁.marked ..).trans close) (d2_nonneg ..) ((Flag.norm_nonneg _).trans (hK' 1))

end GaussianFoundations.SlidingFunctions.Means
end
end

-- SlidingFunctions/MaximumPrinciple/Principle.lean
section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M)

theorem eventually_of_high {Q : ℝ → Prop} (h : ∀ᶠ ξ in atTop, Q ξ) : ∀ᶠ n in atTop, ∀ ξ, High n ξ → Q ξ :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_forall_ge_atTop h

variable (M) in
theorem exists_index : ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, Tame (j n) (M.level n) ∧ ∀ {ξ}, High n ξ → log (j n) ^ 2 ≤ ξ := by
  obtain ⟨C, -, h⟩ := M.tame_level
  refine ⟨(· ^ 2), tendsto_pow_atTop two_ne_zero, ?_⟩
  filter_upwards [eventually_gt_atTop C, tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (s := 1 / 4) (by norm_num)).bound (c := 1 / 4) (by norm_num))] with n l k
  refine ⟨h n (by omega) _ (by rw [sq]; exact_mod_cast Nat.mul_le_mul_right n l.le), fun {ξ} => le_trans ?_⟩
  rw [rpow_two, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at k
  rw [Nat.cast_pow, log_pow]; push_cast; linarith

theorem isConstant_natural (N n δ ζ) : IsConstant (range R.site) (B.top ^ 4 * gauss4) (T.natural c M N n δ 0 ζ) :=
  ⟨c.neutral_mark _ _ _ _, fun t => On.mono (c.on_mark N n _ (dependsOn_univ _) t) (image_subset_range _ _), c.mean_mark ..,
    Boxes.momentLE_mono (c.momentLE_mark ..) (le_mul_of_one_le_left gauss4_nonneg (one_le_pow₀ B.one_le_top))⟩

theorem main_inertia {p : Nat.Primes} {δ} (good : M.Good p) (h : ∀ u ∈ T.inertia p, ∀ ζ, δ (ζ * u) = δ ζ) :
    ∀ u ∈ T.inertia p, ∀ ζ, T.main c B N n δ (ζ * u) = T.main c B N n δ ζ := fun u m ζ => by
  have k := T.galois_inertia p u m
  rw [Tower.main, B.strength_mul T.galois (good.inertia_le_level _ k) (by simp [Z.pos_mul, T.pos_inertia p u m])]
  simp only [Tower.main, Tower.natural, h u m, Coefs.form, map_mul, good.unramified _ k, mul_one]

variable [Averaging L] [Box T c B]

theorem exists_value_seven_eighths_sub_le_natural {h ε : ℝ} (h0 : 0 < h) (ε0 : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → ∀ {t C η P v g} {G : Set Z},
    (∀ᶠ P₀ in atTop, volume {z ∈ unitBand Z (-2) |
      ¬∃ Λ, T.IsValue (T.box c B N n δ t) (range R.site) (B.top ^ 4 * gauss4) C h η ε t P₀ P v z (z * g) Λ} ≤ .ofReal ε) →
    G ⊆ unitBand Z (-2) → .ofReal (2 * ε) < volume G → ∃ z ∈ G, ∃ Λ P₀,
      T.IsValue (T.box c B N n δ t) (range R.site) (B.top ^ 4 * gauss4) C h η ε t P₀ P v z (z * g) Λ ∧ 7 / 8 - ε ≤ Λ (T.natural c M N n δ 0 z⁻¹) := by
  filter_upwards [Box.responds (T := T) (c := c) (B := B) h h0 (1 / 8 * ε / 2) (by positivity), eventually_gt_atTop M.slack]
    with N resp slack n l δ sh t C η P v g G value sub big
  obtain ⟨P₀, value, resp⟩ := (value.and (resp n l δ sh t)).exists
  have a := T.marked_main c B (N := N) (n := n) (by omega) (by omega) sh.real
  have b := T.bddFlags_natural c (M := M) (N := N) (n := n) (by omega) (by omega) sh.real 0
  have few := markov (meanLE_of (f := fun y => max (1 - response y.2.2 (D.thick h (Z.pos y.1 - t) y.2) (T.natural c M N n δ 0 y.1⁻¹)
    (T.box c B N n δ t (y.1 * T.θ y.2))) 0)
      (((BddReal.const 1).sub ((b.comp measurable_fst.inv).response
        (T.bddFlags_avg a (measurable_const (a := t)) (measurable_fst.mul (T.measurable_θ.comp measurable_snd)))
        (measurable_snd.comp measurable_snd)
        (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const t) measurable_snd))).max (.const 0))
      resp) (by simp) (by simp)
  rw [two_mul, ENNReal.ofReal_add ε0.le ε0.le] at big
  obtain ⟨z, m, k⟩ := not_subset.1 fun s => big.not_ge ((measure_mono s).trans ((measure_union_le _ _).trans (add_le_add value few)))
  simp only [mem_union, mem_ofPred_eq, sub m, true_and, not_or, not_not] at k
  obtain ⟨⟨Λ, val⟩, k⟩ := k
  refine ⟨z, m, Λ, P₀, val, val.holds (isConstant_natural T c B ..) (le_trans (measure_mono fun ω l => ?_) k)⟩
  rw [mem_ofPred_eq] at l ⊢; exact lt_max_of_lt_left (by linarith)

theorem maximum [Thick T] : Maximum T c B := by
  obtain ⟨A, A0, lip⟩ := T.lipschitz_box c B
  obtain ⟨r, r0, r1, r2⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ 1 / 40 / A := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  have i0 := Box.index_pos M B.a
  have top := B.top_pos
  obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε > 0, ε ≤ 1 / 40 ∧ ε ≤ r / (M.level B.a).index / 3 := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C, thick⟩ := Thick.thick (T := T) (B.top ^ 4 * gauss4)
  obtain ⟨h, h0, δ, δ0, thick⟩ := thick ε ε0
  obtain ⟨j, tj, index⟩ := exists_index M
  replace thick := tj.eventually (thick {u | |Z.pos u| ≤ δ / B.top / 4}
    ((Z.continuous_pos.abs.tendsto 1).eventually_le_const (by rw [Z.pos_one, abs_zero]; positivity)))
  constructor
  filter_upwards [exists_value_seven_eighths_sub_le_natural T c B h0 ε0, Box.defect (T := T) (c := c) (B := B) h h0 (δ / 2) (by positivity), eventually_gt_atTop (M.slack + B.a),
    eventually_forall_ge_atTop.2 (thick.and (index.and (eventually_of_high
      ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const four_pos)).eventually_le_const r0))))]
    with N held defect slack all n l t p k good high
  obtain ⟨thick, ⟨tame, far⟩, tiny⟩ := all n (by omega)
  have N0 : 0 < N := by omega
  have l' : N + M.slack ≤ n := by omega
  have steady := T.steady_main c B N0 l' .zero (by omega) (U := {u | |Z.pos u| ≤ δ / B.top / 4}) (by positivity) le_rfl (fun _ => id) (by simp)
  rw [mul_zero, zero_rpow (by simp), mul_zero, add_zero, mul_div_cancel₀ _ four_ne_zero, mul_div_cancel₀ _ top.ne'] at steady
  filter_upwards [thick _ _ tame (T.isMarking_main c B N0 l' .zero) steady _ (countable_range R.site) t p (good.inertia_le_level n)
    (main_inertia T c B good fun _ _ _ => rfl)] with v value
  set g := T.θ (p, v) ^ k
  have pg : Z.pos g = k * log p := by rw [Z.pos_pow, T.pos_θ]
  obtain ⟨z, ⟨⟨z1, z2⟩, colour⟩, Λ, P₀, val, held⟩ := held n l 0 (T.isShift_zero c M)
    (G := {z | Z.pos z ∈ Ioo (-1 - r) (-1) ∧ (T.galois g)⁻¹⁻¹ * T.galois z ∈ M.level B.a})
    ((eventually_ge_atTop _).mono fun P₀ m => value k (by linarith [far high]) P₀ m _ (far high)) (fun z m => by grind [unitBand]) (by
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_) ENNReal.ofReal_toReal_le
      rw [← measureReal_def, Box.volume_coset T.surjective _ _ _ measurableSet_Ioo, volume_real_Ioo_of_le (by linarith), sub_sub_cancel]; linarith)
  have pz : Z.pos (z * g) = Z.pos z + k * log p := by rw [Z.pos_mul, pg]
  have high' : High n (Z.pos (z * g)) := le_trans high (by linarith)
  have mk := T.marked_main c B N0 l' .zero
  filter_upwards [val.le_rampPairing_of_small_defect (isConstant_natural T c B N n 0 z⁻¹) (markov_half
    ((BddFlags.const (T.box c B N n 0 t (z * g))).rampDist
      (T.bddFlags_avg mk (measurable_const (a := t)) ((measurable_const (a := z * g)).mul T.measurable_θ)) measurable_snd
      (measurable_thick_comp (D := D) (measurable_const (a := h)) (measurable_const (a := Z.pos (z * g) - t)) measurable_id'))
    (by simp) δ0 (defect n l t _ _ high' high))] with a le
  set u := Z.phase (z * g)
  have e1 : z * g = u * Z.real (Z.pos (z * g)) := by rw [← Z.real_comm, Z.real_mul_phase]
  have e2 : T.galois u = T.galois z * T.galois g := by simp only [u, Z.phase_apply, map_mul, Box.map_real, one_mul]
  have e3 : T.natural c M N n 0 0 z⁻¹ = R.gate (M.gate 0 n (T.galois u)) • T.natural c M N n 0 0 g := by
    simp only [Tower.natural, c.galois_mark, e2, map_inv, mul_inv_rev, mul_inv_cancel_left, Pi.zero_apply]
  rw [e3] at held
  rw [e3, e1, T.box_zero_mul c B N0 l' (Z.pos_phase _) (e2 ▸ (M.normal_level _).mem_comm (by simpa using colour)), rampPairing_aut] at le
  have move := lip N N0 n l' t (Z.real (Z.pos (z * g))) (-1 - Z.pos z) (by linarith)
  grw [← Z.real_add, Z.pos_real, show Z.pos (z * g) + (-1 - Z.pos z) = k * log p - 1 by linarith, show exp (-Z.pos (z * g) / 4) ≤ r from tiny _ high',
    show -1 - Z.pos z ≤ r by linarith] at move
  have := le_of_abs_le ((abs_rampPairing_sub_left v a _ _ _).trans
    (mul_le_mul ((rampDist_le_l2Dist ..).trans move) (T.norm_natural_le c (M := M) N n 0 0 g) (Flag.norm_nonneg _) (by positivity)))
  linarith [(le_div_iff₀ A0).1 r2]

end GaussianFoundations.SlidingFunctions.Max
end

-- SlidingFunctions/MaximumPrinciple/AllPlaces.lean
section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Motives.Marks (MeanLE)
variable {L : Lin} [World L] {ℓ r : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} (B : Frame M) {Φ f : Z → ℝ} {β : ℝ} {x : Fin M.s → ℤ_[ℓ]} {Q : ℕ → Polynomial ℤ} {p : Nat.Primes}

theorem invariant_of_mem {H : Subgroup Z} (n : H.Normal) (h : ∀ u ∈ H, ∀ ζ, Φ (ζ * u) = Φ ζ) (m : f ∈ translates Φ) {u} (k : u ∈ H) (ζ) : f (ζ * u) = f ζ := by
  induction m using Submodule.span_induction with
  | mem f m => obtain ⟨z, rfl⟩ := m; simpa [mul_assoc] using h _ (n.conj_mem' u k z) (ζ * z)
  | _ => simp [*]

variable [Space T c M] (con : Continuous Φ) (sl : T.Slide c M fun _ => Φ)
include con sl

theorem slide_of_mem (m : f ∈ translates Φ) : Continuous f ∧ T.Slide c M fun _ => f := by
  induction m using Submodule.span_induction with
  | mem f m => obtain ⟨z, rfl⟩ := m; exact ⟨con.comp (continuous_mul_const z), Space.translate z sl⟩
  | zero => exact ⟨continuous_zero, Space.zero⟩
  | add f g _ _ a b => exact ⟨a.1.add b.1, Space.add a.2 b.2⟩
  | smul t f _ a => exact ⟨a.1.const_smul t, Space.smul t a.2⟩

theorem finiteDimensional_translates : FiniteDimensional ℝ (translates Φ) := by
  obtain ⟨S, _, -, h⟩ := Space.finrank_le (T := T) (c := c) (M := M)
  exact Submodule.finiteDimensional_of_le (S₂ := S.map (ContinuousMap.coeFnLinearMap ℝ ∘ₗ LinearMap.proj 0)) fun f m =>
    have k := slide_of_mem con sl m
    ⟨fun _ => ⟨f, k.1⟩, (h _).2 k.2, rfl⟩

theorem isShift {E : Chart Φ} {K m N} (C : Cube ℓ E β K m N) : T.IsShift c M C.shift :=
  ⟨⟨_, C.dependsOn_shift⟩, fun u => (slide_of_mem con sl (C.shift_mem u)).1, fun u => (slide_of_mem con sl (C.shift_mem u)).2⟩

variable [Averaging L] [Box T c B] [Thick T] (pure : M.Pure r β Q) (ag : Agrees Φ β T x)
include pure ag

theorem step_two (E : Chart Φ) {h δ K₀ P : ℝ} (h0 : 0 < h) (δ0 : 0 < δ) (K0 : 0 ≤ K₀) (P0 : 0 < P) : ∀ᶠ N in atTop, ∃ K ≥ K₀, ∃ (m : ℕ) (C : Cube ℓ E β K m N),
    ∀ᶠ k : ℕ in atTop, ∀ g, Z.pos g = k * P → volume {z ∈ unitBand Z (-2) | ¬∀ a, C.reg.Off a → (∀ u, |a u| * exp (β * Z.pos (z * g)) ≤ K₀) →
      window D 1 k {ω | δ < moved ω.2 (D.thick h (Z.pos (z * g)) ω) (R.gate (C.γ T x (k ^ 2) a (z * g))) (T.box c B N (k ^ 2) C.shift 0 (z * g * T.θ ω))} ≤ 2⁻¹} ≤
        .ofReal (1 / 2) := by
  obtain ⟨m, K, K1, rel⟩ := E.exists_relation ag.grows r
  obtain ⟨j, tj, index⟩ := exists_index M
  obtain ⟨ε, ε0, ε1⟩ := exists_pos_mul_lt (a := δ / 16) (by positivity) (2 * ∑ i ∈ .range m, (i + 1 : ℝ) ^ 2)
  obtain ⟨δ', δ'0, thin⟩ := Thick.thin (T := T) (B.top ^ 4 * gauss4) ε ε0
  filter_upwards [Box.defect (T := T) (c := c) (B := B) h h0 (δ / 64) (by positivity), err_small c ((8 * m + 40) * B.top) (half_pos δ0), eventually_gt_atTop M.slack]
    with N defect small slack
  have N0 : 0 < N := by omega
  obtain ⟨C⟩ := nonempty_cube (ℓ := ℓ) E ag.grows (K * K₀) m N0
  have sh := isShift con sl C
  obtain ⟨η, η0, ξ, still⟩ := ag.still c C B N0 (by positivity) sh.real
  obtain ⟨U, hU, steady⟩ := T.exists_steady_main c B N0 sh δ'0
  refine ⟨_, le_mul_of_one_le_left K0 K1, m, C, ?_⟩
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually (index.and <| steady.and <| (tj.eventually (thin U hU)).and <| (eventually_ge_atTop (10 * N)).and <|
      eventually_of_high ((eventually_ge_atTop ξ).and (eventually_ge_atTop 0))), eventually_high P0 2, eventually_high one_pos 0, eventually_high one_pos (log h),
    tendsto_natCast_atTop_atTop.eventually ((eventually_good M).and (eventually_ge_atTop 1)), rounding_small ℓ (2 * K + |β| * (P + 2 * m)) (ε := η / 2 / K) (by positivity)]
    with k ⟨⟨tame, far⟩, steady, thin, l, beyond⟩ high high₁ high₂ ⟨good, k1⟩ round g pg
  rw [mul_one, sub_zero] at high₁
  have l' : N + M.slack ≤ k ^ 2 := by omega
  have mY := T.marked_main c B N0 l' sh.real
  have mX := T.marked_main c B N0 l' .zero
  have dY := meanLE_chain T (ξ := -2) (g := g) (Y := T.box c B N (k ^ 2) C.shift 0) (h₀ := exp (-log (j (k ^ 2)) ^ 2)) (T.bddFlags_avg mY (measurable_const (a := (0:ℝ))) measurable_id') k.cast_nonneg ε0.le h0
    (by rw [← exp_add, ← log_le_iff_le_exp h0]; linarith [far high₂]) fun ξ' le => by
      simpa only [sub_zero] using thin _ _ tame (T.isMarking_main c B N0 l' sh.real) steady 0 ξ' (by linarith [far high]) k (far high₁)
  have bx : BddReal fun y : Z × Integers.PrimePlace L => rampDist y.2.2 (D.thick h (Z.pos y.1) y.2) (T.box c B N (k ^ 2) 0 0 y.1)
      (T.box c B N (k ^ 2) 0 0 (y.1 * T.θ y.2)) :=
    (T.bddFlags_avg mX (measurable_const (a := (0 : ℝ))) measurable_fst).rampDist
      (T.bddFlags_avg mX (measurable_const (a := (0 : ℝ))) (measurable_fst.mul (T.measurable_θ.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)
      (measurable_thick_comp (D := D) (measurable_const (a := h)) (Z.measurable_pos.comp measurable_fst) measurable_snd)
  have dX := meanLE_translate T (ξ := -2) (g := g) (ε := δ / 64) (f := fun y => rampDist y.2.2 (D.thick h (Z.pos y.1) y.2) (T.box c B N (k ^ 2) 0 0 y.1)
    (T.box c B N (k ^ 2) 0 0 (y.1 * T.θ y.2))) bx (by simp) k.cast_nonneg (fun ξ' le =>
      (setIntegral_mono_on (BddReal.integrable (BddReal.integral (f := fun z ω => rampDist ω.2 (D.thick h (Z.pos z) ω) (T.box c B N (k ^ 2) 0 0 z) (T.box c B N (k ^ 2) 0 0 (z * T.θ ω))) bx)) (integrable_const (δ / 64)) (band_measurableSet _ _) fun z m => by
        simpa only [sub_zero] using defect _ l 0 z k (le_trans high (by linarith [m.1])) high₁).trans (by rw [integral_const, probReal_univ, one_smul])) 0
  have few := markov (a := δ / 2) (ε := 1 / 2) ((((MeanLE.sum (.range m) dY).mul zero_le_two).add (dX.mul zero_le_four)).le
    (by rw [← Finset.sum_mul]; push_cast; linarith)) (fun _ => add_nonneg (by simp [Finset.sum_nonneg]) (by simp)) (half_pos δ0)
  refine le_trans (measure_mono ?_) few
  refine fun z ⟨mz, bad⟩ => ⟨mz, fun few => bad fun a off le => le_trans (measure_mono_ae ?_) few⟩
  refine Marks.ae_window fun q ⟨q1, q2⟩ => (ae_frobenius T (good q q1)).mono fun v ⟨σ, fr, e⟩ (lt : δ < _) => ?_
  have pθ : Z.pos (T.θ (q, v)) = log q := T.pos_θ _
  obtain ⟨U, rel⟩ := rel (T.θ (q, v)) _ (pure.monic (good q q1)) (pure.natDegree (good q q1)) fun z m => by
    rw [pure.norm_root (good q q1) z m, rpow_def_of_pos (Integers.prime_pos _), pθ, mul_comm]
  have pz := Z.pos_mul z g
  obtain ⟨z1, z2⟩ := beyond (Z.pos (z * g)) (le_trans high (by linarith [mz.1]))
  have := (still _ l').moved_le rel (e ▸ pure.kills (good q q1) fr) sh.real N0 l' z1 (by linarith) K1 off (fun u => by grw [le]) (fun i le => by
    have q0 := Integers.log_prime_pos q
    have : K * log q + β * (Z.pos (z * g) + i * log q) ≤ (2 * K + |β| * (P + 2 * m)) * k := by
      refine le_trans (b := K * (2 * k) + |β| * (k * P + m * (2 * k))) ?_ (by linarith)
      gcongr <;> linarith [le_abs_self β, mz.2]
    grw [Z.pos_mul (z * g), Z.pos_pow, pθ, abs_of_pos q0, div_mul_eq_mul_div, mul_assoc, ← exp_add, this, mul_div_assoc, round, mul_div_cancel₀ _ (by positivity)])
    v (D.thick h (Z.pos (z * g)) (q, v))
  simp only [Set.mem_setOf_eq, pow_zero, mul_one] at this ⊢
  rw [add_assoc] at this
  by_contra! he
  exact lt.not_ge (this.trans ((add_le_add small he).trans_eq (add_halves δ)))

variable [Scrambling c]
include B

theorem step_three (good : M.Good p) (inv : ∀ u ∈ T.inertia p, ∀ ζ, Φ (ζ * u) = Φ ζ) {ε : ℝ} (ε0 : 0 < ε) (A : ℝ) : ∀ᶠ k : ℕ in atTop, ∀ᵐ v ∂placesOver D p,
    M.Small x (T.galois (T.θ (p, v) ^ k)) (exp (A * k)) → |M.int x 0 (T.galois (T.θ (p, v) ^ k)) - Φ (T.θ (p, v) ^ k)| < ε * exp (β * (k * log p)) := by
  have := finiteDimensional_translates con sl
  obtain ⟨E⟩ := nonempty_chart (Φ := Φ)
  have P0 := Integers.log_prime_pos p
  obtain ⟨j, tj, index⟩ := exists_index M
  obtain ⟨C₀, thick⟩ := Thick.thick (T := T) (B.top ^ 4 * gauss4)
  obtain ⟨h, h0, δ, δ0, thick⟩ := thick (1 / 8) (by simp)
  obtain ⟨N, ⟨K, K1, m, C, two⟩, held, escape, slack⟩ := ((step_two B con sl pure ag E h0 δ0 (K₀ := exp (|β| * 2) / ε) (by positivity) P0).and <|
    (exists_value_seven_eighths_sub_le_natural T c B h0 (ε := 1 / 8) (by simp)).and <| (exists_escape c C₀).and (eventually_gt_atTop M.slack)).exists
  have N0 : 0 < N := by omega
  have sh := isShift con sl C
  obtain ⟨U, hU, steady⟩ := T.exists_steady_main c B N0 sh δ0
  filter_upwards [two, (tendsto_pow_atTop two_ne_zero).eventually (index.and <| steady.and <| (tj.eventually (thick U hU)).and (eventually_ge_atTop (10 * N))),
    eventually_high P0 0, eventually_high one_pos 0, rounding_small ℓ A (half_pos (inv_pos.2 (pow_pos' ℓ N)))] with k two ⟨⟨tame, far⟩, steady, thick, l⟩ high high₁ round
  simp only [mul_one, sub_zero] at high high₁
  have l' : N + M.slack ≤ k ^ 2 := by omega
  filter_upwards [thick _ _ tame (T.isMarking_main c B N0 l' sh.real) steady _ (countable_range R.site) 0 p (good.inertia_le_level _)
    (main_inertia T c B good fun u m ζ => funext fun y => invariant_of_mem (T.normal p) inv (C.shift_mem y) m ζ)] with v value small
  replace value := (eventually_ge_atTop _).mono fun P₀ m => value k (far high) P₀ m k (far high₁)
  have pg : Z.pos (T.θ (p, v) ^ k) = k * log p := by rw [Z.pos_pow, T.pos_θ]
  obtain ⟨int, le⟩ := small 0
  generalize T.θ (p, v) ^ k = g at int le pg value ⊢
  generalize M.int x 0 (T.galois g) = F at int le ⊢
  by_contra! big
  have pos : 0 < |F - Φ g| := lt_of_lt_of_le (by positivity) big
  obtain ⟨z, ⟨mz, still⟩, Λ, P₀, val, held⟩ := held _ l _ sh value sdiff_subset <| lt_of_lt_of_le
    (by rw [volume_band_eq_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by simp), ENNReal.ofReal_lt_ofReal_iff] <;> norm_num)
    ((tsub_le_tsub_left (two g pg) _).trans le_measure_sdiff)
  have near : |Z.pos z| ≤ 2 := by grind [unitBand]
  obtain ⟨u, S, dis, du, u1, out⟩ := escape val.isPairing (M.ample N0 l' 0 (T.galois z⁻¹)) (C.dependsOn_shift z⁻¹)
  let a (y) := u y / (F - Φ g)
  have off : C.reg.Off a := .comp ⟨S, Finset.disjoint_left.1 dis, du⟩ (· / (F - Φ g))
  have la (y) : |a y| * exp (β * Z.pos (z * g)) ≤ exp (|β| * 2) / ε := by
    grw [abs_div, u1, ← big, Z.pos_mul, pg, mul_add, exp_add, le_abs_self (β * Z.pos z), abs_mul, near]; field_simp; rfl
  have fixed := val.fixed (γ := R.gate (C.γ T x (k ^ 2) a (z * g))) (isConstant_natural T c B N (k ^ 2) C.shift z⁻¹)
    (On.mono (R.on_gate (Gate.exists_finset _).choose_spec) (image_subset_range _ _)) (by rw [sub_zero]; exact not_not.1 (not_and.1 still mz) a off la)
  have hidden := out (R.gate (C.γ T x (k ^ 2) a (z * g)) • T.natural c M N (k ^ 2) C.shift 0 z⁻¹) ((in_neutral_aut _).2 (T.neutral_natural c _ _ _ _ _)) <|
    Cube.l2Dist_gate_le c (z := z * g) N0 l' (off.comp fun t => C.step T x (z * g) t ⌊ℓ ^ k ^ 2 * t⌋) ⟨S, du⟩ (by simpa) (by rwa [inv_mul_cancel_left])
      fun y => ⟨_, _, C.rounds_step T x ((la y).trans K1) _, by
        grw [← round, ← le, ← one_div_mul_eq_div _ |(F : ℝ)|, ← abs_floor_div_sub_le (pow_pos' ℓ _) (a y), ← abs_mul, inv_mul_cancel_left,
          show u y = a y * (F - Φ g) from (div_mul_cancel₀ _ (abs_pos.1 pos)).symm]
        exact le_of_eq (congrArg _ (by ring))⟩
  linarith [neg_le_of_abs_le fixed]

omit con sl pure ag in
variable (T c) in
theorem everyPrime : EveryPrime T c M := by
  refine ⟨fun {r β Q x Φ} pure int con sl grows most p good inv => ?_⟩
  choose k₀ h using fun i A : ℕ => eventually_atTop.1 (step_three B con sl pure ⟨int, grows, most⟩ good inv (ε := 1 / (i + 1)) (by positivity) A)
  simp only [← eventually_imp_distrib_left, ← ae_all_iff] at h
  filter_upwards [h] with v h ⟨C, small⟩
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_
  obtain ⟨i, lt⟩ := exists_nat_one_div_lt e
  obtain ⟨A, le⟩ := exists_nat_ge |C|
  filter_upwards [eventually_gt_atTop (k₀ i A)] with k l
  have := h i A k l.le fun t => (small k (by omega) t).imp_right fun m => by
    grw [m, le_abs_self (C ^ k), abs_pow, le, mul_comm, exp_nat_mul, ← add_one_le_exp]; gcongr; simp
  rw [rpow_def_of_pos (Integers.prime_pos p), norm_div, norm_of_nonneg (exp_pos _).le, div_lt_iff₀ (exp_pos _)]
  exact this.trans_le (by grw [lt]; ring_nf; rfl)

end GaussianFoundations.SlidingFunctions.Max
end

-- SlidingFunctions/MaximumPrinciple/Main.lean
section
namespace GaussianFoundations.SlidingFunctions
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) [Averaging L] [Thick T] [Box T c B]

instance Tower.maximum : Maximum T c B := Max.maximum T c B

include c B

theorem Tower.noSpikes (h : M.Integral) : TraceLocalUpperBound T M := Max.noSpikes T c B h.trace inferInstance

theorem Tower.everyPrime [Space T c M] : EveryPrime T c M := Max.everyPrime T c B

end GaussianFoundations.SlidingFunctions
end

-- SlidingFunctions/ConditionalMeans/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (A : Style M Z) {u : Controls ℓ → ℝ} {τ : Z → ℝ} {N n : ℕ} {B : ℝ} {Λ : ℝ → ℝ}

def moved (f : Finitary u) (m : Measurable τ) : Style M Z := A.addShift (fun _ ζ x => u x * τ ζ) fun _ => .mul f m

def mark (u : Controls ℓ → ℝ) (N n : ℕ) (ζ : Z) (t : ℝ) : L.SubspaceFlag :=
  A.strength ζ • c.mark N n (M.form (A.type ζ) (T.galois ζ)) fun x => A.shift ζ x + ↑(u x * t)

variable (f : Finitary u) (p : 0 < N) (b : ∀ ζ, A.strength ζ ≤ B ∧ (A.strength ζ ≠ 0 → |Z.pos ζ| ≤ B))

include f b in
theorem norm_mark_le (ζ t) : ‖mark T c A u N n ζ t‖ ≤ B :=
  ((moved A f (measurable_const (a := t))).norm_marks_le c N n T.galois ζ).trans (b ζ).1

set_option maxHeartbeats 900000 in
include f p b in
theorem exists_modulus {K : ℝ} (K₀ : 0 ≤ K) (η) : ∃ a ≥ 0, 0 < η → ∀ n ≥ N + M.slack, ∀ ζ s t,
    d2 (mark T c A u N n ζ s) (mark T c A u N n ζ t) * K ≤ η + a * (s - t) ^ 2 := by
  obtain e | e := le_or_gt η 0
  · exact ⟨0, le_rfl, fun h => (e.not_gt h).elim⟩
  have B₀ := (A.nonneg 1).trans (b 1).1
  obtain ⟨ε, pε, hε⟩ := exists_pos_mul_lt e (B * K)
  obtain ⟨δ, d, h⟩ := c.exists_d2_mark_le N pε
  obtain ⟨U, hU⟩ := f.finite_range.isBounded.exists_norm_le
  obtain ⟨ρ, r, hρ⟩ := exists_pos_mul_lt d U
  refine ⟨(B + B) * K / ρ ^ 2, by positivity, fun _ n l ζ s t => ?_⟩
  obtain k | k := le_total |s - t| ρ
  · have fin (t : ℝ) := (moved A f (measurable_const (a := t))).finitary_shift ζ
    have := h (M.ample p l (A.type ζ) (T.galois ζ)) (fin s) (fin t) fun x => by
      simp only [moved, Style.addShift, dist_eq_norm, add_sub_add_left_eq_sub, ← AddCircle.coe_sub, ← mul_sub]
      exact QuotientAddGroup.norm_mk_le_norm.trans ((norm_mul_le_of_le (hU _ (mem_range_self x)) k).trans hρ.le)
    rw [mark, mark, d2_smul _ _ (A.nonneg ζ)]
    exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_right (mul_le_mul (b ζ).1 this (d2_nonneg ..) B₀) K₀).trans (by linarith)) (by positivity)
  · grw [d2_le_norm_add, norm_mark_le T c A f b, norm_mark_le T c A f b, ← sq_abs (s - t), ← e, zero_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity), k]

variable [Averaging L] [Values T] {X : Type*} {l : Filter X} {z : X → Z}

private theorem rise_real {x y z d r s : ℝ}
    (h : x - y - 2 * z ∈ Icc (d^2) (r^2)) (e : r^2 ≤ s^2) :
    x / 2 - y / 2 - z ∈ Icc 0 (s^2) := by
  constructor <;> linarith only [h.1, h.2, e, sq_nonneg d, sq_nonneg s]

set_option maxHeartbeats 1800000 in
def energy (t : Tendsto z l (generic Z)) (slack : N + M.slack ≤ n) (Λ₀ : ∀ η, 0 ≤ Λ η)
    (mod : ∀ η > 0, ∀ ζ s t, d2 (mark T c A u N n ζ s) (mark T c A u N n ζ t) * (B * (8 * B + 4)) ≤ η + Λ η * (s - t) ^ 2) (a : (Z → ℝ) → ℝ)
    (lim : ∀ τ (m : Measurable τ), Tendsto (fun z => ‖T.narrow c N n (moved A f m) 0 z‖ ^ 2) (generic Z) (𝓝 (a τ))) :
    Energy l (fun x => near D B (Z.pos (z x))) (fun x ω => T.θ ω * (z x)⁻¹) (vol Z B) Λ :=
  have h {τ : Z → ℝ} (m : Measurable τ) : IsMarking _ B fun ζ => mark T c A u N n ζ (τ ζ) :=
    (moved A f m).isMarking c p slack T.galois.continuous (fun ζ => (b ζ).1) fun ζ => (b ζ).2
  { spreads := spreads T t B
    val τ x := ‖T.avg (fun ζ => mark T c A u N n ζ (τ ζ)) 0 (z x)‖ ^ 2 / 2
    lim τ := a τ / 2
    resp τ x ω s := response ω.2 (D.thick 1 (Z.pos (z x) - Real.log ω.1) ω) (mark T c A u N n (T.θ ω * (z x)⁻¹) s)
      (T.avg (fun ζ => mark T c A u N n ζ (τ ζ)) 0 (z x))
    tendsto m := ((lim _ m).comp t).div_const 2
    bdd τ x σ m := ((h m).marked.1.comp (T.measurable_θ.mul_const _)).response (.const _) measurable_snd
      (measurable_thick_comp (D := D) (measurable_const (a := 1)) ((measurable_const (a := Z.pos (z x))).sub (measurable_primeCast measurable_fst).log) measurable_id)
    nonneg := Λ₀
    modulus m e := .of_forall fun x ω s t => (le_of_abs_le (abs_rampPairing_sub_left ..)).trans <| le_trans (mul_le_mul (rampDist_le_l2Dist ..)
      ((T.norm_avg_le (h m).marked ..).trans (T.total_le (fun _ => (abs_of_nonneg (Flag.norm_nonneg _)).trans_le (norm_mark_le T c A f b ..))
        ((A.nonneg 1).trans (b 1).1)
        (fun ζ n => (b ζ).2 fun e => by simp [mark, e] at n) _)) (Flag.norm_nonneg _) (d2_nonneg ..)) (mod _ e ..)
    C := B + B
    rise {τ σ U} x m m' o sub := by
      have resp {m C} (h : IsMarking C B m) (y) : T.resp m 0 (z x) y =
          ∫ ω, response ω.2 (D.thick 1 (Z.pos (z x) - Real.log ω.1) ω) (m (T.θ ω * (z x)⁻¹)) y ∂near D B (Z.pos (z x)) := by
        rw [Frobenius.resp, sub_zero]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω n => by
          rw [not_not.1 (mt h.support (by rwa [pos_div])), rampPairing_zero_left]).symm
      have rise := T.avg_rise (h m).marked (h (m.add m')).marked 0 (z x)
      have le : T.total (fun ζ => d2 (mark T c A u N n ζ (τ ζ)) (mark T c A u N n ζ ((τ + σ) ζ))) (z x) ≤
          (B + B) * ∫ ω, U.indicator 1 (T.θ ω * (z x)⁻¹) ∂near D B (Z.pos (z x)) := by
        have i : BddReal (U.indicator 1) := (BddReal.const 1).indicator o
        rw [integral_near, ← T.total_const_mul]
        refine T.total_mono ((h m).marked.d2 (h (m.add m')).marked) ((within_cut i.1 (of_bddReal i) B).confined.mul_left (.const _)) (fun ζ => ?_) _
        by_cases k : |Z.pos ζ| ≤ B
        · by_cases j : ζ ∈ U
          · grw [d2_le_norm_add, norm_mark_le T c A f b, norm_mark_le T c A f b]; simp [cut, k, j]
          · simp [cut, k, j, Function.support_subset_iff'.1 sub ζ j]
        · simp [cut, k, mark, not_not.1 (mt (b ζ).2 k)]
      rw [resp (h m), resp (h (m.add m')), ← integral_sub (μ := near ..) (T.integrable_resp (h (m.add m')).marked ..).restrict
        (T.integrable_resp (h m).marked ..).restrict] at rise
      have sq := pow_le_pow_left₀ (T.total_nonneg (fun _ => d2_nonneg ..) _) le 2
      exact rise_real rise sq
    settles m m' := by
      have settled := settles T t (h m) (h m')
      exact settled }

set_option maxHeartbeats 1500000 in
include f p in
theorem coh_le [Space T c M] {x} {ξ a : ℕ → ℝ} {φ : M.TypeIndex → Z → ℝ} {A'} (int : M.IsIntegral x)
    (h : ∀ i, T.HasMean ξ (fun n θ => a n * M.int x i (T.galois θ)) (φ i)) (s : A.Shifted A' fun i ζ x => u x * φ i ζ) : T.coh c N A' ≤ T.coh c N A := by
  have := neBot_along (Z := Z) (h 0).1
  obtain ⟨B, b⟩ := A.narrow.bounded
  have B₀ := (A.nonneg 1).trans (b 1).1
  choose Λ Λ₀ mod using exists_modulus T c A f p b (K := B * (8 * B + 4)) (by positivity)
  obtain ⟨F, fits⟩ := A.exists_fits
  obtain ⟨ε, tε, close⟩ := Space.near (T := T) (c := c) (M := M) F
  obtain ⟨ε', tε', push⟩ := Space.push (T := T) (c := c) F int
  choose C bound using fun i => near_along (h i) B
  obtain ⟨K, hK⟩ := Finite.exists_le C
  have m := A.measurable_ofType fun i => (h i).4
  have w := within_cut m (fun B => by
    choose C k using fun i => (h i).5 B
    exact (Finite.exists_le C).imp fun _ l ζ m => (k _ ζ m).trans (l _)) B
  let V := (vol Z B).real univ
  let Q := V * |K| ^ 2 + ∫ ζ, cut B (fun ζ => φ (A.type ζ) ζ) ζ ^ 2 ∂vol Z B
  suffices ∀ η > 0, ∀ J : ℕ, 0 < J → (T.coh c N A' - T.coh c N A) / 2 - V * η ≤ Λ η * Q / J from le_of_forall_pos_le_add fun δ d => by
    obtain ⟨η, e, l⟩ := exists_pos_mul_lt d (2 * V)
    linarith [ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _) ((eventually_gt_atTop 0).mono (this η e))]
  intro η e J J₀
  refine sub_nonpos.1 (ge_of_tendsto (x := atTop) (f := fun n => ε n + J * (ε' n / 2))
    (by simpa using tε.tendsto.add ((tε'.tendsto.div_const 2).const_mul (J : ℝ))) ?_)
  filter_upwards [fits, close, push, eventually_ge_atTop (10 * N), eventually_ge_atTop (N + M.slack)] with n fits close push ten slack
  have (τ : Z → ℝ) (m : Measurable τ) : ∃ a, |a - T.coh c N (moved A f m)| ≤ ε n ∧
      Tendsto (fun z => ‖T.narrow c N n (moved A f m) 0 z‖ ^ 2) (generic Z) (𝓝 a) := by
    obtain ⟨a, l, t⟩ := close N p ten (moved A f m) (fits.congr rfl)
    obtain ⟨_, _, k⟩ := (moved A f m).exists_isMarking c p slack T.galois.continuous
    exact ⟨a, l, tendsto_generic ((T.bddFlags_avg k.marked measurable_const measurable_id).norm.pow 2) <| tendsto_of_abs 1 fun η e =>
      (t η e).mono fun _ k => by rw [sub_zero, abs_of_nonneg (by positivity), one_mul]; exact k 0⟩
  choose! lim hl t using this
  let E := energy T c A f p b (tendsto_point (ξ := ξ)) slack Λ₀ (fun η e => mod η e n slack) lim t
  have mψ (y : ℕ × Z) : Measurable fun ζ => a y.1 * M.int x (A.type ζ) (T.galois (ζ * point ξ y)) :=
    A.measurable_ofType fun i => ((h i).2 y.1).comp (measurable_mul_const _)
  have key : lim _ / 2 ≤ lim 0 / 2 + V * η + J * (ε' n / 2) + Λ η * Q / J := E.lim_mean_le e J₀ (abs_nonneg K) mψ
    ((eventually_all.2 bound).mono fun y k => (eventually_all.2 k).mono fun ω k => by
      rw [inv_mul_cancel_right]; exact (k _).trans ((hK _).trans (le_abs_self K)))
    w.confined.1 (fun g b => by simpa only [inv_mul_cancel_right] using tendsto_types A.measurable_type h b) fun τ m =>
      ((tendsto_point.mono_right generic_le).eventually (push N p ten)).mono fun y k => by
        refine (sub_div ..).ge.trans (div_le_div_of_nonneg_right (le_of_abs_le (k (moved A f m) (moved A f (m.add ((mψ y).div_const J)))
          (u · * (a y.1 / J)) 0 (fits.congr rfl) (f.imp fun _ d _ _ e => by simp only [d e]) ⟨rfl, rfl, fun ζ x => ?_⟩)) zero_le_two)
        simp only [moved, Style.addShift, add_assoc, ← AddCircle.coe_add, Pi.add_apply]
        congr 2; ring
  have same : lim (cut B fun ζ => φ (A.type ζ) ζ) / 2 = lim (fun ζ => φ (A.type ζ) ζ) / 2 :=
    tendsto_nhds_unique (E.tendsto w.1) <| (E.tendsto m).congr fun y => congrArg (‖T.avg · 0 _‖ ^ 2 / 2) <| funext fun ζ => by
      by_cases k : A.strength ζ = 0
      exacts [by simp [mark, k], by simp [cut, (b ζ).2 k]]
  have m0 : Measurable (0 : Z → ℝ) := measurable_const
  have h₀ := abs_le.1 (hl 0 m0)
  have h₁ := abs_le.1 (hl _ m)
  rw [← (Style.Shifted.refl A).unique (A'' := moved A f m0) ⟨rfl, rfl, by simp [moved, Style.addShift]⟩] at h₀
  rw [← s.unique (A'' := moved A f m) ⟨rfl, rfl, fun _ _ => rfl⟩] at h₁
  linarith

end Means

instance meansSlide {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
    (T : Tower D Z) (c : Lead R) (M : Coefs ℓ) [Averaging L] [Values T] [Space T c M] : MeansSlide T c M :=
  ⟨fun int h => ⟨fun i => (h i).4, fun i => (h i).5, fun {_ A A' u} p f s => (Means.coh_le T c A f p int h s).antisymm <|
    Means.coh_le T c A' (u := -u) (f.imp fun _ d _ _ e => by simp [d e]) p int h (s.symm.congr (by simp))⟩⟩

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Consequences/Group.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Systems Matrix MeasureTheory Function
variable {G G' : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group G'] [TopologicalSpace G'] [T2Space G'] {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {φ : G → ℂ} {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ}

theorem exists_descend {M : Type} [Group M] [TopologicalSpace M] (q : G →ₜ* G') (s : Surjective q) (f : G →ₜ* M) (h : ∀ g, q g = 1 → f g = 1) :
    ∃ f' : G' →ₜ* M, ∀ g, f' (q g) = f g :=
  let f' := q.toMonoidHom.liftOfSurjective s ⟨f.toMonoidHom, h⟩
  have e (g) : f' (q g) = f g := MonoidHom.liftOfRightInverse_comp_apply ..
  ⟨⟨f', (q.continuous.isClosedMap.isQuotientMap q.continuous s).continuous_iff.2 (f.continuous.congr fun g => (e g).symm)⟩, e⟩

variable [IsTopologicalGroup G] [IsTopologicalGroup G'] [Calculus]

theorem mem_of_separates {X : Set (G → ℂ)} (irr : ∀ ψ ∈ X, IsIrr ⊤ ψ ∧ Continuous ψ ∧ star ψ ∈ X) (one : 1 ∈ X)
    (mul : ∀ ψ ∈ X, ∀ χ ∈ X, ∀ u ∈ pieces ⊤ (ψ * χ), u ∈ X) (sep : ∀ g, (∀ ψ ∈ X, g ∈ kernel ψ) → g = 1) (i : IsIrr ⊤ φ) (c : Continuous φ) : φ ∈ X := by
  let 𝒞 : Subsemiring (G → ℂ) :=
    { carrier := {f | IsChar ⊤ f ∧ Continuous f ∧ ∀ u ∈ pieces ⊤ f, u ∈ X}
      zero_mem' := ⟨.zero, continuous_const, by simp⟩
      one_mem' := ⟨(irr 1 one).1.isChar, continuous_const, by simpa [(irr 1 one).1.pieces_eq]⟩, add_mem' a b := ⟨a.1.add b.1, a.2.1.add b.2.1, fun u m => (Multiset.mem_add.1 (a.1.pieces_add b.1 ▸ m)).elim (a.2.2 u) (b.2.2 u)⟩
      mul_mem' a b := ⟨a.1.mul b.1, a.2.1.mul b.2.1, fun u m => by
        simp only [a.1.pieces_mul b.1, Multiset.mem_bind] at m
        obtain ⟨x, i, y, j, m⟩ := m; exact mul x (a.2.2 x i) y (b.2.2 y j) u m⟩ }
  have mem {ψ} (m : ψ ∈ X) : ψ ∈ 𝒞 := ⟨(irr ψ m).1.isChar, (irr ψ m).2.1, by simpa [(irr ψ m).1.pieces_eq]⟩
  let A : StarSubalgebra ℂ C(G, ℂ) := ⟨(coefs 𝒞 fun _ h => h.1).comap (ContinuousMap.coeFnAlgHom ℂ), star_mem_coefs (𝒞 := 𝒞) (c := fun _ h => h.1) fun f h => by
    rw [← h.1.sum_pieces]; exact Multiset.sum_induction (star · ∈ coefs 𝒞 fun _ h => h.1) _ (fun _ _ a b => by rw [star_add]; exact add_mem a b) (by simp)
      fun u m => ⟨_, mem (irr u (h.2.2 u m)).2.2, self_mem_translates⟩⟩
  have dense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y ne => by
    obtain ⟨ψ, m, g, n⟩ : ∃ ψ ∈ X, ∃ g, ψ (g * (x⁻¹ * y)) ≠ ψ g := by contrapose! ne; exact inv_mul_eq_one.1 (sep _ ne)
    refine ⟨_, ⟨⟨fun z => ψ (z * (g * x⁻¹)), (irr ψ m).2.1.comp (by fun_prop)⟩, ⟨ψ, mem m, translate_mem ψ trivial⟩, rfl⟩, ?_⟩
    simp only [ContinuousMap.coe_mk, ← (irr ψ m).1.isChar.mem_classes.2 (g * x⁻¹) trivial]; simpa [mul_assoc] using n.symm
  borelize G
  let μ : Measure G := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have d : Continuous (dual φ) := c.comp continuous_inv
  by_contra n
  have closed : IsClosed {y : C(G, ℂ) | ∫ g, y g * dual φ g ∂μ = 0} := isClosed_eq (by
    simpa using continuousOn_integral_of_compact_support (μ := μ) (s := .univ) (f := fun (y : C(G, ℂ)) g => y g * dual φ g) isCompact_univ
      (Continuous.continuousOn (by fun_prop)) (by simp)) continuous_const
  suffices sub : (A : Set C(G, ℂ)) ⊆ {y | ∫ g, y g * dual φ g ∂μ = 0} by
    have := closure_minimal sub closed (show star ⟨_, d⟩ ∈ A.topologicalClosure from dense.ge trivial)
    simp only [Set.mem_ofPred_eq, ContinuousMap.star_apply, ContinuousMap.coe_mk, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, integral_complex_ofReal] at this
    exact ((Complex.continuous_normSq.comp d).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1) (.of_compactSpace _)
      (fun _ => Complex.normSq_nonneg _) (by simpa [dual] using i.one_ne_zero)).ne' (Complex.ofReal_eq_zero.1 this)
  rintro y ⟨f, h, t⟩
  have ch := h.1.mul i.isChar.dual
  have cont := h.2.1.mul d
  suffices ∀ x ∈ translates ⊤ (f * dual φ), ∫ g, x g ∂μ = 0 from this _ (Products.translates_mul h.1 i.isChar.dual ▸ Submodule.mul_mem_mul t self_mem_translates)
  have int {x} (m : x ∈ translates ⊤ _) : Integrable x μ := (continuous_of_mem_translates m cont).integrable_of_hasCompactSupport (.of_compactSpace x)
  intro x m
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨g, m, rfl⟩ := m
    simp only [← ch.mem_classes.2 g m]
    rw [integral_mul_left_eq_self, integral_char μ ch cont, ← unit_top, Products.mult_mul_dual h.1 i, mult_eq_zero.2 (mt (h.2.2 φ) n), Nat.cast_zero]
  | zero => simp
  | add _ _ a b c d => rw [integral_add' (int a) (int b), c, d, add_zero]
  | smul _ _ _ e => simp [integral_const_mul, e]

namespace Lift
variable [Weights] (𝒢 : Lift G) [𝒢.IsDense] [𝒢.Carries ι]

theorem exists_real (null : 𝒢.null ι = ⊥) (o : IsOpen (H : Set GalQ)) (i : IsIrr (𝒢.pre H) φ) (c : Continuous φ) : ∃ u, IsMotive ι H u ∧ 𝒢.real H u = φ := by
  have := finiteIndex_of_isOpen o
  have ch := i.isChar.induce le_top
  obtain ⟨ψ, m, n⟩ := Multiset.mem_bind.1 (ch.pieces_restrict le_top ▸ i.mem_restrict_induce le_top)
  obtain ⟨u, h, rfl⟩ : ψ ∈ 𝒢.real ⊤ '' {u | IsMotive ι ⊤ u} := by
    refine mem_of_separates (Set.forall_mem_image.2 fun u h => ⟨𝒢.isIrr_real h, 𝒢.continuous_real h, ?_⟩)
      ⟨_, .unit isOpen_univ, (Gives.unit 𝒢 isOpen_univ).real_eq.trans unit_top⟩ ?_ (fun g h => null.le (𝒢.mem_null.2 fun u m => h _ ⟨u, m, rfl⟩)) (isIrr_of_mem m)
      (continuous_of_mem_translates (ch.mem_translates m) ((continuous_finsetSum _ fun g _ => c.comp (by fun_prop)).congr fun _ => induce_apply.symm))
    · obtain ⟨w, -, p⟩ := PureMotives.exists_weight h
      exact ⟨_, isMotive_dual h p, (𝒢.real_dual h (isMotive_dual h p)).trans (𝒢.star_real h).symm⟩
    · rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩ ψ m
      exact (Multiset.mem_map.1 (𝒢.pieces_mul a b ▸ m)).imp fun _ => And.imp_left (a.of_mul b)
  exact (Multiset.mem_map.1 (𝒢.pieces_restrict h o ▸ n)).imp fun _ => And.imp_left (h.of_restrict le_top o)

theorem describes (null : 𝒢.null ι = ⊥) (k : IntermediateField ℚ Qbar) [NumberField k] : ∃ π, 𝒢.Describes k ι @π := by
  choose π m irr _ using fun {S : GaloisData k ℓ} (U : Motive S ι) => Carries.out (𝒢 := 𝒢) U
  have val {S} (U : Motive S ι) (g) : (π U g).1.trace = 𝒢.real k.fixingSubgroup U.char g := by rw [(m U).real_eq, char_coe]; rfl
  refine ⟨π, m, irr, fun U U' => ?_, fun ρ i => ?_, fun {S S'} U U' => ?_, fun {S} U => ?_⟩
  · obtain ⟨_, -, p⟩ := PureMotives.exists_weight U.isMotive
    obtain ⟨_, -, p'⟩ := PureMotives.exists_weight U'.isMotive
    rw [U.isTwist_iff, ← (𝒢.gives_real U.isMotive p).eq_iff (𝒢.gives_real U'.isMotive p') U.isMotive U'.isMotive]
    exact ⟨fun e => (m U).real_eq.trans (char_eq (fun _ => (𝒢.isIrr_real U'.isMotive).isChar.eq_zero) fun g => (e g).trans (val U' g)), fun e g => by rw [val, val, e]⟩
  · obtain ⟨u, ⟨f, s, m⟩, e⟩ := 𝒢.exists_real null k.fixingSubgroup_isOpen ⟨_, ρ.toMonoidHom, i, rfl⟩
      (continuous_extend (𝒢.isOpen_pre k.fixingSubgroup_isOpen) (fun _ => char_of_notMem _) (by simp only [char_coe]; exact ρ.continuous.matrix_trace))
    obtain ⟨S, rfl⟩ := s.exists_system rfl
    obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
    exact ⟨S, U, fun g => by rw [val, e, char_coe]; rfl⟩
  · obtain ⟨S'', e⟩ := ((S.isSystem ι).mul (S'.isSystem ι)).exists_system rfl
    obtain ⟨n, v, list⟩ : ∃ n, ∃ v : Fin n → _, pieces k.fixingSubgroup (U.char * U'.char) = Finset.univ.1.map v :=
      ⟨_, (pieces k.fixingSubgroup (U.char * U'.char)).toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
    choose V eq using fun i => (Links.mem_pieces (S := S'') (ι := ι) (u := v i)).1 (by
      simp only [e, (S.isChar ι).pieces_mul (S'.isChar ι), Multiset.mem_bind]; exact ⟨_, U.char_mem, _, U'.char_mem, by simp [list]⟩)
    refine ⟨S'', n, V, fun σ => ?_, fun g => ?_⟩
    · have := congrFun (U.isMotive.isChar.mul U'.isMotive.isChar).sum_pieces σ
      rw [list, Finset.sum_map_val] at this; simpa [← eq] using this.symm
    · have := congrFun ((𝒢.isIrr_real U.isMotive).isChar.mul (𝒢.isIrr_real U'.isMotive).isChar).sum_pieces g
      rw [𝒢.pieces_mul U.isMotive U'.isMotive, list, Multiset.map_map, Finset.sum_map_val] at this; simpa [val, eq] using this.symm
  · obtain ⟨w, -, p⟩ := PureMotives.exists_weight U.isMotive
    obtain ⟨f, s, m⟩ := isMotive_dual U.isMotive p
    obtain ⟨S, rfl⟩ := s.exists_system rfl
    obtain ⟨V, e⟩ := Links.mem_pieces.1 m
    exact ⟨S, V, w, fun σ => by rw [← char_coe, ← char_coe U.ρ]; exact congrFun e σ,
      fun g => by rw [val, val, e, 𝒢.real_dual U.isMotive (e ▸ V.isMotive)]; rfl⟩

theorem components [T2Space G] (null : 𝒢.null ι = ⊥) : {g | 𝒢.galois g = 1} = connectedComponent 1 := by
  refine subset_antisymm (fun g (e : _ = _) => ?_) fun g m => by
    simpa using (map_continuous 𝒢.galois).image_connectedComponent_subset 1 ⟨g, m, rfl⟩
  rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter]; intro C
  obtain ⟨⟨⟨O, o⟩, (_ : O.Normal)⟩, sub⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one C.2.1 C.2.2
  have := O.quotient_finite_of_isOpen o
  have := O.finiteIndex_of_finite_quotient
  have ch := (isChar_unit (K := ℂ) (H := O)).induce le_top
  rw [induce_unit] at ch
  have same (φ) (m : φ ∈ pieces ⊤ (O.relIndex ⊤ • unit O)) : φ g = φ 1 := by
    have le : O ≤ kernel φ := fun x i => ch.kernel_le_of_mem m fun y => by classical simp [unit_apply, O.mul_mem_cancel_right i]
    have fin : (Set.range φ).Finite := (Set.finite_range fun x : G ⧸ O => φ x.out).subset
      (Set.range_subset_iff.2 fun x => ⟨x, eq_of_mk_eq le (Quotient.out_eq _)⟩)
    obtain ⟨u, ⟨f, ⟨k, _, S, top, rfl⟩, i⟩, eq⟩ := 𝒢.exists_real null (H := ⊤) isOpen_univ (isIrr_of_mem m) (continuous_of_mem_translates (ch.mem_translates m)
      ((continuous_extend o (fun _ => unit_of_notMem) (by simpa using continuous_const)).const_smul _))
    obtain ⟨U, rfl⟩ := Links.mem_pieces.1 (top ▸ i :)
    obtain ⟨π, h, -, N, -, c⟩ := Carries.out (𝒢 := 𝒢) U
    rw [← h.real_eq, top, eq] at c
    exact Set.not_nontrivial_iff.1 (fun n => c.infinite_of_nontrivial n (fin.subset (Set.image_subset_range ..))) ⟨g, by simp [e], rfl⟩ ⟨1, one_mem _, rfl⟩
  have := congrArg Multiset.sum (Multiset.map_congr rfl same)
  simp only [← Pi.multiset_sum_apply, ch.sum_pieces] at this
  exact sub (by_contra fun n : g ∉ O => relIndex_ne_zero O ⊤ (by simpa [n] using this.symm))

variable {𝒢} in
theorem Matches.descend {𝒢' : Lift G'} {q : G →ₜ* G'} (s : Surjective q) (ker : ∀ g, q g = 1 → g ∈ 𝒢.null ι) (galois : ∀ g, 𝒢'.galois (q g) = 𝒢.galois g)
    (frob : ∀ p, 𝒢'.frob p = q (𝒢.frob p)) {U : Motive S ι} {π : 𝒢.above k →ₜ* unitaryGroup (Fin U.d) ℂ} (h : 𝒢.Matches U.ρ π) (i : IsIrreducible (matrices π)) :
    ∃ π' : 𝒢'.above k →ₜ* unitaryGroup (Fin U.d) ℂ, 𝒢'.Matches U.ρ π' ∧ IsIrreducible (matrices π') ∧ ∀ g, char (matrices π') (q g) = char (matrices π) g := by
  have mem (g) : q g ∈ 𝒢'.above k ↔ g ∈ 𝒢.above k := Iff.of_eq (congrArg (· ∈ k.fixingSubgroup) (galois g))
  let r : 𝒢.above k →ₜ* 𝒢'.above k :=
    ⟨(q.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun g => (mem g).2 g.2, (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have onto : Surjective r := fun ⟨g, m⟩ => by obtain ⟨g, rfl⟩ := s g; exact ⟨⟨g, (mem g).1 m⟩, rfl⟩
  have : CompactSpace (𝒢.above k) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (𝒢.isOpen_pre k.fixingSubgroup_isOpen)).isCompact
  obtain ⟨π', e⟩ := exists_descend r onto π fun g e => Subtype.ext <| (mem_kernel_char (isSemisimple_of_irreducible i)).1
    (h.real_eq ▸ 𝒢.null_le U.isMotive (ker g (congrArg Subtype.val e)))
  refine ⟨π', h.mono fun p h prime j g c => ?_, (isIrreducible_comp (ρ := matrices π') onto).1 (by simp only [comp_def, matrices_apply, e]; exact i), fun g => ?_⟩
  · obtain ⟨x, c⟩ := s.exists.1 (isConj_iff.1 c)
    replace c : q (x * 𝒢.frob p ^ j * x⁻¹) = g := by simpa [frob] using c
    obtain ⟨y, rfl, conj⟩ : ∃ y, r y = g ∧ IsConj (𝒢.frob p ^ j) y := ⟨⟨_, (mem _).1 (c ▸ g.2)⟩, Subtype.ext c, isConj_iff.2 ⟨x, rfl⟩⟩
    rw [e, h prime j y conj]; exact congrArg (angles <| U.ρ ·) (Subtype.ext (galois y).symm)
  by_cases m : g ∈ 𝒢.above k
  · rw [char_of_mem _ m, char_of_mem _ ((mem g).2 m)]; exact (let hCongr1 := e ⟨g, m⟩; congr(($hCongr1).1.trace))
  · rw [char_of_notMem _ m, char_of_notMem _ (mt (mem g).1 m)]

theorem exists_oneGroup (q : G →ₜ* G') (s : Surjective q) (ker : ∀ g, q g = 1 ↔ g ∈ 𝒢.null ι) : ∃ 𝒢' : Lift G', 𝒢'.IsOneGroup ι ∧
    (∀ g, 𝒢'.galois (q g) = 𝒢.galois g) ∧ (∀ p, 𝒢'.frob p = q (𝒢.frob p)) ∧ ∀ H u, IsMotive ι H u → ∀ g, 𝒢'.real H u (q g) = 𝒢.real H u g := by
  obtain ⟨γ, e⟩ := exists_descend q s 𝒢.galois fun g h => 𝒢.galois_null ((ker g).1 h)
  let 𝒢' : Lift G' := ⟨γ, 𝒢.surjective.forall.2 fun g => ⟨_, e g⟩, q ∘ 𝒢.frob, by simpa only [Function.comp, e] using @𝒢.isFrobenius⟩
  have dense : 𝒢'.IsDense := ⟨fun N => (s.denseRange.dense_image q.continuous (IsDense.out (𝒢 := 𝒢) N)).mono
    (by rintro _ ⟨g, ⟨p, l, prime, c⟩, rfl⟩; exact ⟨p, l, prime, q.toMonoidHom.map_isConj c⟩)⟩
  have : 𝒢'.Carries ι := ⟨fun U => by
    obtain ⟨π, h, i, N, le, c⟩ := Carries.out (𝒢 := 𝒢) U
    obtain ⟨π', h, i, eq⟩ := h.descend (𝒢' := 𝒢') s (ker · |>.1) e (fun _ => rfl) i
    refine ⟨π', h, i, N, le, ?_⟩
    rw [← s.image_preimage (𝒢'.pre N), Set.image_image]; simpa [eq, Set.preimage, 𝒢', e] using c⟩
  have real (H u) (m : IsMotive ι H u) (g) : 𝒢'.real H u (q g) = 𝒢.real H u g := by
    obtain ⟨f, ⟨k, _, S, rfl, rfl⟩, m⟩ := m
    obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
    obtain ⟨π, h, i, -⟩ := Carries.out (𝒢 := 𝒢) U
    obtain ⟨π', h', -, eq⟩ := h.descend (𝒢' := 𝒢') s (ker · |>.1) e (fun _ => rfl) i
    rw [h.real_eq, h'.real_eq, eq]
  have null : 𝒢'.null ι = ⊥ := (Subgroup.eq_bot_iff_forall _).2 <| s.forall.2 fun g h => (ker g).2 <| 𝒢.mem_null.2 fun u m x => by
    simpa only [← map_mul, real _ u m] using 𝒢'.mem_null.1 h u m (q x)
  have := s.compactSpace q.continuous
  exact ⟨𝒢', ⟨dense.out, 𝒢'.components null, 𝒢'.describes null⟩, e, fun _ => rfl, real⟩

end GaussianFoundations.SlidingFunctions.Consequences.Lift
end
end

-- SlidingFunctions/FunctionSpace/Coherence.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {N n : ℕ} (A : Style M Z)

namespace Tower

def atLevel (N n : ℕ) : ℝ := limUnder atTop fun ξ => ∫ z in unitBand Z ξ, ‖T.narrow c N n A 0 z‖ ^ 2

theorem coh_eq_limUnder : T.coh c N A = limUnder atTop (T.atLevel c A N) := rfl

theorem marked_marks (p : 0 < N) (l : N + M.slack ≤ n) : Marked (A.marks c N n T.galois) :=
  let ⟨_, _, h⟩ := A.exists_isMarking c p l (map_continuous T.galois); h.marked

variable [Averaging L] [Values T]

section
variable (p : 0 < N) (l : N + M.slack ≤ n)
include p l

theorem atLevel_spec : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.narrow c N n A 0 z‖ ^ 2) atTop (𝓝 (T.atLevel c A N n)) ∧
    ∀ ε > 0, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.narrow c N n A t z‖ ^ 2 - T.atLevel c A N n| ≤ ε := by
  obtain ⟨_, _, m⟩ := A.exists_isMarking c p l (map_continuous T.galois)
  obtain ⟨a, h⟩ := Values.limit (T := T) m
  have := m.marked
  have t : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.narrow c N n A 0 z‖ ^ 2) atTop (𝓝 a) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (h ε p).mono fun ξ h => by
      have := abs_integral_le_integral_abs.trans (h 0)
      rw [integral_sub ((T.bddFlags_avg m.marked (measurable_const (a := (0:ℝ))) measurable_id').norm.pow 2).integrable (integrable_const _)] at this
      simpa [dist_eq] using this
  rw [show T.atLevel c A N n = a from t.limUnder_eq]
  exact ⟨t, h⟩

theorem tendsto_integral_band_narrow (t) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, |‖T.narrow c N n A t z‖ ^ 2 - T.atLevel c A N n|) atTop (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ((T.atLevel_spec c A p l).2 ε e).mono fun ξ h => by
    rw [mem_closedBall_zero_iff, norm_of_nonneg (by positivity)]; exact h t

theorem sq_narrow_remote (t) : Tendsto (‖T.narrow c N n A t ·‖ ^ 2) (remote Z) (𝓝 (T.atLevel c A N n)) :=
  tendsto_remote ((T.bddFlags_avg (T.marked_marks c A p l) (measurable_const (a := t)) measurable_id).norm.pow 2) (T.tendsto_integral_band_narrow c A p l t)

theorem narrow_remote (t) : Tendsto (‖T.narrow c N n A t ·‖) (remote Z) (𝓝 √(T.atLevel c A N n)) := by
  simpa using (T.sq_narrow_remote c A p l t).sqrt

theorem tendsto_sq_narrow (h : A.AEContinuous) (t) : Tendsto (‖T.narrow c N n A t ·‖ ^ 2) (comap Z.pos atTop) (𝓝 (T.atLevel c A N n)) := by
  have m := T.marked_marks c A p l
  obtain ⟨B, b⟩ := (T.bddFlags_avg m (measurable_const (a := t)) measurable_id).bounded
  refine tendsto_iff_dist_tendsto_zero.2 (tendsto_zero_of_band_mean (f := fun z => |‖T.narrow c N n A t z‖ ^ 2 - T.atLevel c A N n|) (by simp)
    (fun _ => (((T.bddFlags_avg m (measurable_const (a := t)) measurable_id).norm.pow 2).sub (BddReal.const (T.atLevel c A N n))).abs.integrable) (T.tendsto_integral_band_narrow c A p l t) fun ε e => ?_)
  obtain ⟨η, e, u⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_Icc (a := 0) (b := B)).uniformContinuousOn_of_continuous
    (f := (|· ^ 2 - T.atLevel c A N n|)) (by fun_prop)) ε e
  refine (T.continuous_avg m (h.mono fun ζ h => A.continuousAt_marks c p l (map_continuous T.galois) h.1
    (by simpa [ContinuousAt] using h.2.1) (continuousAt_pi.1 h.2.2)) η e).imp fun δ h => ⟨h.1, h.2.mono fun z h z' d => ?_⟩
  exact sub_le_iff_le_add'.1 (le_of_abs_le (u _ ⟨by simp, b z⟩ _ ⟨by simp, b z'⟩ ((Flag.abs_norm_sub_le ..).trans (h t z' d))))

theorem atLevel_translate (u) : T.atLevel c (A.translate u) N n = T.atLevel c A N n := by
  refine tendsto_nhds_unique (T.sq_narrow_remote c _ p l 0) (((T.sq_narrow_remote c A p l (0 - Z.pos u)).comp (tendsto_mul_remote u⁻¹)).congr fun z => ?_)
  have : (A.translate u).marks c N n T.galois = fun ζ => R.gate (M.gate 0 n (T.galois u)) • A.marks c N n T.galois (ζ * u) := by
    funext ζ; simp [Style.marks, Style.translate, aut_smul, c.galois_mark]
  simp only [Function.comp, narrow, this, T.avg_aut ((T.marked_marks c A p l).translate u), T.avg_translate, norm_aut]

theorem abs_sqrt_atLevel_sub (A' : Style M Z) :
    |√(T.atLevel c A N n) - √(T.atLevel c A' N n)| ≤ ∫ ζ, d2 (A.marks c N n T.galois ζ) (A'.marks c N n T.galois ζ) :=
  have m := T.marked_marks c A p l; have m' := T.marked_marks c A' p l
  le_of_tendsto_of_tendsto' ((T.narrow_remote c A p l 0).sub (T.narrow_remote c A' p l 0)).abs (T.total_remote (m.d2 m'))
    fun z => (Flag.abs_norm_sub_le ..).trans (T.d2_avg_le m m' 0 z)

end

variable [Ladder T c M]

variable (M) in
theorem abs_atLevel_sub (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ A : Style M Z, A.Fits B j → ∀ n ≥ j,
    |T.atLevel c A N n - T.atLevel c A N j| ≤ ε j := by
  refine (Ladder.norm (T := T) (c := c) (M := M) B).imp fun ε h => ⟨h.1, ?_⟩
  filter_upwards [h.2, M.eventually_slack] with j h s N p l A f n k
  exact le_of_tendsto ((T.sq_narrow_remote c A p ((s N l).trans k) 0).sub (T.sq_narrow_remote c A p (s N l) 0)).abs
    ((tendsto_pos_remote.eventually_ge_atTop _).mono (h N p l n k A f 0))

theorem tendsto_atLevel (p : 0 < N) : Tendsto (T.atLevel c A N) atTop (𝓝 (T.coh c N A)) := by
  refine (Metric.cauchySeq_iff'.2 fun η e => ?_).tendsto_limUnder
  obtain ⟨B, f⟩ := A.exists_fits
  obtain ⟨ε, t, h⟩ := T.abs_atLevel_sub c M B
  exact (h.and (f.and ((eventually_ge_atTop (10 * N)).and (t.tendsto.eventually_lt_const e)))).exists.imp
    fun j ⟨h, f, l, e⟩ n k => (h N p l A f n k).trans_lt e

theorem coh_nonneg (p : 0 < N) : 0 ≤ T.coh c N A := ge_of_tendsto (T.tendsto_atLevel c A p) <|
  (eventually_ge_atTop _).mono fun _ l => ge_of_tendsto' (T.sq_narrow_remote c A p l 0) fun _ => sq_nonneg _

variable (M) in
theorem abs_atLevel_sub_coh (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ A : Style M Z, A.Fits B n →
    |T.atLevel c A N n - T.coh c N A| ≤ ε n :=
  (T.abs_atLevel_sub c M B).imp fun _ h => ⟨h.1, h.2.mono fun n h N p l A f => (abs_sub_comm ..).trans_le <|
    le_of_tendsto ((T.tendsto_atLevel c A p).sub_const _).abs (eventually_atTop.2 ⟨n, h N p l A f⟩)⟩

theorem coh_translate (p : 0 < N) (u) : T.coh c N (A.translate u) = T.coh c N A :=
  tendsto_nhds_unique_of_eventuallyEq (T.tendsto_atLevel c _ p) (T.tendsto_atLevel c A p)
    ((eventually_ge_atTop _).mono fun _ l => T.atLevel_translate c A p l u)

variable {A}

theorem tendsto_coh {A' : ℕ → Style M Z} (p : 0 < N) (h : Style.Converges A' A) : Tendsto (fun i => T.coh c N (A' i)) atTop (𝓝 (T.coh c N A)) := by
  choose n l k e using fun i : ℕ => ((eventually_ge_atTop (N + M.slack)).and ((eventually_ge_atTop i).and
    (Metric.tendsto_nhds.1 (T.tendsto_atLevel c (A' i) p).sqrt _ (Nat.one_div_pos_of_nat (n := i))))).exists
  obtain ⟨B, b⟩ := h.1
  have d : Tendsto (fun i => ∫ ζ, d2 (A.marks c N (n i) T.galois ζ) ((A' i).marks c N (n i) T.galois ζ)) atTop (𝓝 (∫ _ : Z, 0)) := by
    have K := Z.isCompact_setOf_pos_mem_Icc (-B) B
    refine tendsto_integral_of_dominated_convergence _
      (fun i => ((T.marked_marks c _ p (l i)).d2 (T.marked_marks c _ p (l i))).measurable.aestronglyMeasurable)
      (A.narrow.confined.integrable_volume.add ((integrableOn_const (C := B) K.measure_ne_top).integrable_indicator K.measurableSet))
      (fun i => .of_forall fun ζ => ?_) (h.2.mono fun ζ ⟨s, u, t⟩ => ?_)
    · grw [norm_of_nonneg (d2_nonneg ..), d2_triangle _ 0, d2_comm 0, d2_zero, d2_zero, Style.norm_marks_le, Style.norm_marks_le]
      have := b i ζ
      simp only [Pi.add_apply, indicator_apply]; grind
    · refine Metric.tendsto_nhds.2 fun ε e => ?_
      obtain ⟨η, q, m⟩ := c.exists_d2_mark_le N (show 0 < ε / 2 / (A.strength ζ + 1) by have := A.nonneg ζ; positivity)
      filter_upwards [Metric.tendsto_nhds.1 s _ (half_pos e), Metric.tendstoUniformly_iff.1 u η q, t] with i s u t
      have z := A.nonneg ζ
      grw [dist_zero_right, norm_of_nonneg (d2_nonneg ..), Style.marks, Style.marks, t,
        d2_triangle _ (A.strength ζ • c.mark N (n i) (M.form (A.type ζ) (T.galois ζ)) ((A' i).shift ζ)), d2_smul _ _ z,
        m (M.ample p (l i) ..) (A.finitary_shift _) ((A' i).finitary_shift _) (u · |>.le), d2_smul_smul _ z ((A' i).nonneg ζ), c.norm_mark_le]
      rw [dist_comm, dist_eq] at s
      linarith [show A.strength ζ * (ε / 2 / (A.strength ζ + 1)) ≤ ε / 2 by field_simp; simp]
  have := (((T.tendsto_atLevel c A p).comp (tendsto_atTop_mono k tendsto_id)).sqrt.congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun i => T.abs_sqrt_atLevel_sub c A p (l i) (A' i)) (by simpa using d))).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (e · |>.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  simpa only [sq_sqrt (T.coh_nonneg c _ p)] using this.pow 2

variable {T c} {φ ψ : M.TypeIndex → Z → ℝ}

theorem Slide.translate (h : T.Slide c M φ) (z : Z) : T.Slide c M fun i ζ => φ i (ζ * z) :=
  ⟨fun i => (h.1 i).comp (measurable_mul_const z), fun i => (h.2 i).translate z, fun {N A A' _} p f s => by
    rw [← T.coh_translate c A p z⁻¹, ← T.coh_translate c A' p z⁻¹]
    exact h.3 p f (by simpa using s.translate z⁻¹)⟩

theorem Slide.congr (h : T.Slide c M φ) (k : ∀ i, Measurable (ψ i) ∧ IsLocallyBounded (ψ i) ∧ φ i =ᵐ[volume] ψ i) : T.Slide c M ψ := by
  refine ⟨(k · |>.1), (k · |>.2.1), fun {N A A' _} p f s => ?_⟩
  rw [← h.3 p f (A.shifted_addShift (h.keeps p f).1)]
  refine tendsto_nhds_unique tendsto_const_nhds (T.tendsto_coh c (A' := fun _ => A') p ⟨A'.narrow.bounded.imp fun _ h _ => h, ?_⟩)
  filter_upwards [ae_all_iff.2 (k · |>.2.2)] with ζ e
  simp +contextual [Metric.tendstoUniformly_iff, Style.addShift, s.1, s.2, s.3, e]

end GaussianFoundations.SlidingFunctions.Tower
end
end

-- SlidingFunctions/Packets/SlidingMeans.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Module Set Matrix
variable {Z : Flow} {w : ℤ} {z : Z} {φ : Z → ℂ}

def size (w : ℤ) (z : Z) : ℝ := Real.exp (w * Z.pos z / 2)

theorem size_pos (w) (z : Z) : 0 < size w z := Real.exp_pos _
@[simp] theorem size_ne : size w z ≠ 0 := (size_pos w z).ne'
@[simp] theorem abs_size : |size w z| = size w z := Real.abs_exp _
theorem size_mul (y : Z) : size w (z * y) = size w z * size w y := by simp [size, ← Real.exp_add, mul_add, add_div]
theorem size_pow (j : ℕ) : size w (z ^ j) = size w z ^ j := by rw [size, size, ← Real.exp_nat_mul, Z.pos_pow]; ring_nf
theorem continuous_size : Continuous (size w : Z → ℝ) := by unfold size; have := Z.continuous_pos; fun_prop

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ}
  (c : Lead R) (M : Coefs ℓ) [Space T c M]

def slides : Submodule ℂ (M.TypeIndex → Z → ℂ) :=
  { carrier := {Φ | (∀ i, Continuous (Φ i)) ∧ ∀ r : ℂ →ₗ[ℝ] ℝ, T.Slide c M fun i ζ => r (Φ i ζ)}
    zero_mem' := ⟨fun _ => continuous_const, fun _ => by simpa using! Space.zero⟩, add_mem' h k := ⟨fun i => (h.1 i).add (k.1 i), fun r => by simpa using! Space.add (h.2 r) (k.2 r)⟩
    smul_mem' a _ h := ⟨fun i => (h.1 i).const_smul a, fun r => h.2 (r ∘ₗ .mulLeft ℝ a)⟩ }

def slidingSubmodule (w : ℤ) (a : M.TypeIndex → ℂ) : Submodule ℂ (Z → ℂ) := (slides T c M).comap (.pi fun i => .mulLeft ℂ fun ζ => a i * size w ζ)

variable {T c M}

theorem mem_slidingSubmodule {a} : φ ∈ slidingSubmodule T c M w a ↔ (fun i ζ => a i * size w ζ * φ ζ) ∈ slides T c M := .rfl

theorem mem_slides {ψ : M.TypeIndex → C(Z, ℝ)} (h : T.Slide c M fun i => ψ i) : (fun i ζ => (ψ i ζ : ℂ)) ∈ slides T c M :=
  ⟨by fun_prop, fun r => by convert Space.smul (r 1) h using 3 with i ζ; simpa [mul_comm] using r.map_smul (ψ i ζ) 1⟩

theorem slides_translate {Φ} (h : Φ ∈ slides T c M) (z) : (fun i ζ => Φ i (ζ * z)) ∈ slides T c M :=
  ⟨fun i => (h.1 i).comp (by fun_prop), fun r => Space.translate z (h.2 r)⟩

theorem translates_le_slidingSubmodule {a} (h : φ ∈ slidingSubmodule T c M w a) : translates ⊤ φ ≤ slidingSubmodule T c M w a := translates_le.2 fun z _ =>
  mem_slidingSubmodule.2 <| (Submodule.smul_mem_iff _ (s := (size w z : ℂ)) (by simp)).1 <| by
    convert slides_translate (mem_slidingSubmodule.1 h) z using 3; simp [size_mul]; ring

theorem finrank_slides_le {𝒮 : Submodule ℝ (M.TypeIndex → C(Z, ℝ))} [FiniteDimensional ℝ 𝒮] (h : ∀ ψ, ψ ∈ 𝒮 ↔ T.Slide c M fun i => ψ i) :
    FiniteDimensional ℂ (slides T c M) ∧ finrank ℂ (slides T c M) ≤ finrank ℝ 𝒮 := by
  have := Module.Free.of_divisionRing ℝ 𝒮
  let f : 𝒮 →ₗ[ℝ] M.TypeIndex → Z → ℂ := ⟨⟨fun ψ i ζ => ψ.1 i ζ, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  let V := Submodule.span ℂ (range (f ∘ finBasis ℝ 𝒮))
  have mem (ψ) : f ψ ∈ V := (Submodule.span_le (p := (V.restrictScalars ℝ).comap f)).2
    (range_subset_iff.2 fun i => Submodule.subset_span ⟨i, rfl⟩) ((finBasis ℝ 𝒮).mem_span ψ)
  have le : slides T c M ≤ V := fun Φ m => by
    have part (r : ℂ →L[ℝ] ℝ) := mem ⟨fun i => ⟨_, r.continuous.comp (m.1 i)⟩, (h _).2 (m.2 r)⟩
    convert add_mem (part Complex.reCLM) (V.smul_mem .I (part Complex.imCLM))
    ext; simp [f, mul_comm Complex.I]
  have := FiniteDimensional.span_of_finite ℂ (finite_range (f ∘ finBasis ℝ 𝒮))
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))⟩

variable (T c M) in
theorem finrank_slides : FiniteDimensional ℂ (slides T c M) ∧ finrank ℂ (slides T c M) ≤ M.s :=
  have ⟨_, _, le, h⟩ := Space.finrank_le (T := T) (c := c) (M := M)
  (finrank_slides_le h).imp_right le.trans'

variable {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {u : GalQ → ℂ}

theorem size_eq {p : ℕ} (h : Z.pos z = Real.log p) (hp : p.Prime) : size w z = radius p w := by
  rw [size, h, radius, Real.rpow_def_of_pos (mod_cast hp.pos)]; ring_nf

variable (T)

theorem eventually_eigen (h : IsChar H u) (wt : OfWeight u w) : ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ H → ∀ a ∈ eigen u (T.galois z), ‖a‖ = size w z :=
  eventually_frobs.2 <| (h.ofWeight_iff.1 wt).mono fun p h z m => by simpa [size_eq (pos_of_inClass m) p.2] using h _ 1 (isFrobMod_of_inClass m)

theorem eventually_norm (h : IsChar H u) (wt : OfWeight u w) : ∀ᶠ z in cofiniteFrobeniusFilter T, ‖u (T.galois z) / size w z‖ ≤ dim u :=
  (eventually_eigen T h wt).mono fun z e => by
    by_cases m : T.galois z ∈ H
    · simpa [div_le_iff₀ (size_pos w z)] using h.norm_le m fun a i => (e m a i).le
    · simp [h.eq_zero m]

open Classical in
def normalised (u : GalQ → ℂ) (w : ℤ) (z : Z) : ℂ := (if IsAlgebraic ℚ (u (T.galois z)) then u (T.galois z) else 0) / size w z

theorem measurable_normalised (h : u ∈ adic ι) : Measurable (normalised T u w) := by
  have m (s : Set ℂ) : MeasurableSet {z | u (T.galois z) ∈ {a | IsAlgebraic ℚ a} ∩ s} := by
    convert MeasurableSet.biUnion ((Algebraic.countable ℚ ℂ).mono (inter_subset_left (t := s))) fun a _ =>
      ((isClosed_eq_of_adic h ((adic ι).algebraMap_mem a)).preimage (map_continuous T.galois)).measurableSet using 1
    ext; simp
  refine Measurable.div (fun s _ => ?_) (Complex.continuous_ofReal.comp (continuous_size (Z := Z) (w := w))).measurable
  convert (m s).union ((MeasurableSet.const (0 ∈ s)).diff (m univ)) using 1
  ext z; by_cases a : IsAlgebraic ℚ (u (T.galois z)) <;> simp [a]

omit [Space T c M] in
theorem measurable_int (x i) : Measurable fun z => (M.int x i (T.galois z) : ℝ) := by
  borelize ℤ_[ℓ]
  classical
  have m : Measurable fun y : ℤ_[ℓ] => ((if h : ∃ a : ℤ, y = a then h.choose else 0 : ℤ) : ℝ) :=
    (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne <| (countable_range (Int.cast : ℤ → ℤ_[ℓ])).mono fun y h =>
      by_contra fun n => h (by rw [dite_eq_right fun ⟨a, e⟩ => n ⟨a, e.symm⟩, Int.cast_zero])
  exact m.comp (f := fun z => M.form i (T.galois z) ⬝ᵥ x) (Continuous.measurable (by unfold Coefs.form; fun_prop))

variable {T} in
theorem most_of_cofiniteFrobeniusFilter {Q : Z → Prop} (h : ∀ᶠ z in cofiniteFrobeniusFilter T, Q z) : ∀ᶠ ω in Integers.most D, Q (T.θ ω) := Integers.most_iff.1 fun len =>
  tendsto_nhds_of_eventually_eq ((ae_window h 0 len).mono fun ξ h => ae_iff.1 (add_zero ξ ▸ h.mono fun _ h => h.1))

variable [Calculus]

theorem eventually_frobPow (S : GaloisData k ℓ) : ∀ᶠ z in cofiniteFrobeniusFilter T, S.FrobPow (T.galois z) :=
  eventually_frobs.2 ((Rankin.eventually_good S).mono fun _ g _ m => g.frobPow (isFrobMod_of_inClass m))

variable [Relations] (m : u ∈ pieces k.fixingSubgroup (S.char ι)) (wt : OfWeight u w)
include m

theorem normalised_eq : ∀ᶠ z in cofiniteFrobeniusFilter T, normalised T u w z = u (T.galois z) / size w z := by
  obtain ⟨E, _, h⟩ := (S.relations ι).field
  filter_upwards [eventually_frobPow T S] with z f
  have : IsAlgebraic ℚ (u (T.galois z)) := (Algebra.IsAlgebraic.isAlgebraic (⟨_, h u m _ f⟩ : E)).algHom E.subtype.toRatAlgHom
  simp [normalised, this]

include wt

theorem bdd_normalised : Bdd T (normalised T u w) := ⟨measurable_normalised T (IsMotive.mem_adic ⟨_, S.isSystem ι, m⟩), dim u, by
  filter_upwards [normalised_eq T m (w := w), eventually_norm T (isIrr_of_mem m).isChar wt] with z e h; rwa [e]⟩

variable [Weights] [MeansSlide T c M] (c) {𝔠 : M.TypeIndex → (GalQ → ℂ) → ℂ} (spans : S.Spans ι M 𝔠 u) (one : 𝔠 0 u = 1)
include spans one

theorem exists_mean {ξ : ℕ → ℝ} (top : Tendsto ξ atTop atTop) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∃ ψ ∈ slidingSubmodule T c M w (𝔠 · u), Mean T (map (ξ ∘ k) atTop) (normalised T u w) ψ := by
  obtain ⟨n, x, a, sum, h⟩ := spans
  choose cls b conj eq using h
  let y (j i) (z : Z) : ℝ := M.int (x j) i (T.galois z) / size w z
  have int (j i) : ∀ᶠ z in cofiniteFrobeniusFilter T, y j i z = ι (M.form i (T.galois z) ⬝ᵥ x j : ℤ_[ℓ]) / size w z :=
    (eventually_frobPow T S).mono fun z f => by rw [(cls j).int i f]; simp [y]
  have bdd (j i) : Bdd T (y j i ·) := by
    refine ⟨((measurable_int T (x j) i).div continuous_size.measurable).complex_ofReal, ∑ v ∈ parts k.fixingSubgroup (S.char ι), ‖b j v * 𝔠 i v‖ * dim v, ?_⟩
    have le (v) (_ : v ∈ parts k.fixingSubgroup (S.char ι)) : ∀ᶠ z in cofiniteFrobeniusFilter T, ‖b j v * 𝔠 i v * (v (T.galois z) / size w z)‖ ≤ ‖b j v * 𝔠 i v‖ * dim v := by
      by_cases z : b j v = 0
      · simp [z]
      obtain ⟨τ, h⟩ := conj j v z
      exact (eventually_norm T (isIrr_of_mem h.mem).isChar (((PureSystem.conjugates m h).2 w).1 wt)).mono fun _ => norm_mul_le_of_le le_rfl
    filter_upwards [int j i, (Finset.eventually_all _).2 le] with z e le
    simpa only [e, eq, Finset.sum_div, mul_div_assoc] using norm_sum_le_of_le _ le
  obtain ⟨s, mono, means⟩ := T.exists_hasMeans (J := Fin n × M.TypeIndex) (ψ := fun j _ => y j.1 j.2) top (fun j _ => (bdd j.1 j.2).1.re) fun j B =>
    (bdd j.1 j.2).2.imp fun C h => (top.eventually (eventually_ae_of_eventually_frobs h (-B))).mono fun _ h => h.mono fun ω h l => by simpa using h (by grind)
  have this (j) : ∃ ψ : M.TypeIndex → Z → ℂ, (fun i ζ => size w ζ * ψ i ζ) ∈ slides T c M ∧ ∀ i, Mean T (map (ξ ∘ s) atTop) (y j i ·) (ψ i) := by
    choose φ h using fun i => means (j, i)
    have slide : T.Slide c M fun i ζ => φ i ζ * size w ζ := MeansSlide.out (a := fun n => size w (Z.real (ξ (s n)))⁻¹) (cls j).integral fun i => by
      convert (h i).mul_continuous (continuous_size (w := w)) using 3; simp [y, size_mul, ← mul_assoc]; ring
    obtain ⟨Φ, e⟩ := Space.exists_continuous slide
    have cont (i) : Continuous fun ζ => Φ i ζ / size w ζ := (Φ i).2.div continuous_size (by simp)
    refine ⟨fun i ζ => (Φ i ζ / size w ζ : ℝ), ?_, fun i => .of_real ((h i).congr_mean (cont i).measurable (Means.locallyBounded (cont i))
      ((e i).mono fun ζ e => eq_div_of_mul_eq size_ne e)) (bdd j i) (cont i)⟩
    simpa [mul_div_cancel₀] using mem_slides (Space.congr slide fun i => ⟨(Φ i).2.measurable, Means.locallyBounded (Φ i).2, e i⟩)
  choose ψ slide mean using this
  have total (i) := Mean.sum .univ (top.comp mono.tendsto_atTop) fun j => (mean j i).smul (a j)
  have same (i) : ∑ j, a j • (fun z => (y j i z : ℂ)) =ᶠ[cofiniteFrobeniusFilter T] 𝔠 i u • normalised T u w := by
    filter_upwards [normalised_eq T m (w := w), eventually_all.2 (int · i)] with z e int
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, int, ← mul_div_assoc, sum, Finset.sum_div]
  have main := (total 0).congr (bdd_normalised T m wt) (by simpa only [one, one_smul] using same 0)
  refine ⟨s, mono.tendsto_atTop, _, mem_slidingSubmodule.2 ?_, main⟩
  convert Submodule.sum_smul_mem _ (t := .univ) a fun j _ => slide j with i ζ
  rw [mul_right_comm, ← smul_eq_mul (𝔠 i u), ← Pi.smul_apply, ← (total i).unique (main.smul _) (same i)]
  simp [Finset.sum_mul, mul_assoc, mul_comm (size w ζ : ℂ)]

omit m wt spans one [Weights] [MeansSlide T c M] [Calculus] [Relations] in
theorem periodic_of_slides {a : M.TypeIndex → ℂ} (one : a 0 = 1) (h : φ ∈ slidingSubmodule T c M w a) (b : φ ∈ bounded Z) : φ ∈ periodic Z :=
  have := (finrank_slides T c M).1
  ⟨b, Submodule.finiteDimensional_of_le (S₂ := (slides T c M).map (.mulLeft ℂ (fun ζ => (size w ζ : ℂ)⁻¹) ∘ₗ .proj 0)) fun ψ m =>
    ⟨_, mem_slidingSubmodule.1 (translates_le_slidingSubmodule h m), by ext; simp [one]⟩⟩

theorem slides_of_tendsToZeroInMeanSquare (p : φ ∈ periodic Z) (h : TendsToZeroInMeanSquare T atTop (normalised T u w - φ)) : φ ∈ slidingSubmodule T c M w (𝔠 · u) := by
  obtain ⟨s, -, ψ, slide, mean⟩ := exists_mean T c m wt spans one tendsto_natCast_atTop_atTop
  have q := periodic_of_slides T c one slide mean.mem_bounded
  have mean := mean.mono (Ultrafilter.of_le _)
  exact translates_le_slidingSubmodule slide ((TendsToZeroInMeanSquare.lim (fun B b => (h B b).mono_left mean.le) mean p q).symm.mem q (V := ⊤) fun _ => trivial).1

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Packets/Traces.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Module Set Matrix
open Integers (placesOver most_iff)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)

class Earlier : Prop where
  lead (ℓ : ℕ) [Fact ℓ.Prime] : ∃ R : Digits L ℓ, Nonempty (Lead R)
  space {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} : M.Integral → Space T c M
  coherence {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} : M.Integral → ∀ N > 0, T.HasCoherence c (fun ζ => M.form 0 (T.galois ζ)) N
  means {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} : M.Integral → MeansSlide T c M
  every {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} : M.Integral → M.t = 0 → EveryPrime T c M
  recurrentFamilyOfRecurs {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData ⊥ ℓ} {M : Coefs ℓ} {r β Q} : M.IsModuleOfSystem S → M.t = 0 → M.RecurrenceHypothesis r β Q → T.RecurrenceConclusion M r β

theorem relation {I J V W : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {v : I → V} {a : J → ℂ}
    {b : J → I → ℂ} {i} (ind : LinearIndependent ℂ v) (h : v i = ∑ j, a j • ∑ i, b j i • v i) (w : I → W) : w i = ∑ j, a j • ∑ i, b j i • w i := by
  obtain ⟨f, e⟩ := ((Basis.span ind).constr ℂ w).exists_extend
  have e (i) : f (v i) = w i := by simpa only [Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Basis.coe_span_apply] using congr($e (Basis.span ind i))
  simpa [e] using congr(f $h)

variable [Calculus] {ℓ : ℕ} [Fact ℓ.Prime] {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ}
  {u v f : GalQ → ℂ} {w : ℤ}

theorem shortfall [H.FiniteIndex] (c : IsChar H f) (wt : OfWeight f w) (m : u ∈ pieces H f) :
    ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ H → dim u - (u (T.galois z) / size w z).re ≤ H.index * dim f - (induce H ⊤ f (T.galois z) / size w z).re := by
  have res {x : GalQ → ℂ} (c : IsChar H x) := (c.induce le_top).restrict (le_top (a := H))
  have mem : u ∈ pieces H (unit H * induce H ⊤ f) := by
    rw [c.pieces_bind (unit H * induce H ⊤ ·) (fun _ _ => by ext; simp [induce_apply, Finset.sum_add_distrib, mul_add]) fun _ => res]
    exact Multiset.mem_bind.2 ⟨u, m, (isIrr_of_mem m).mem_restrict_induce le_top⟩
  obtain ⟨s, e⟩ := Multiset.exists_cons_of_mem mem
  have eq : s.sum = unit H * induce H ⊤ f + (-1 : ℂ) • u := by rw [← (res c).sum_pieces, e]; simp
  have rest : IsChar H s.sum := .multiset_sum fun v m => (isIrr_of_mem (e ▸ Multiset.mem_cons_of_mem m)).isChar
  have d : (dim s.sum : ℝ) = H.index * dim f - dim u := Complex.ofReal_injective <| by
    push_cast
    rw [rest.cast_dim, c.cast_dim, (isIrr_of_mem m).isChar.cast_dim, eq]
    simp [induce_apply, card_reps (relIndex_ne_zero H ⊤), sub_eq_add_neg]
  filter_upwards [eventually_norm T rest (eq ▸ wt.induce.restrict.add ((wt.of_mem c m).smul _))] with z le i
  have := (Complex.re_le_norm _).trans le
  rw [d, eq] at this
  simp [i, add_div, neg_div] at this ⊢; linarith

variable [Relations] [Weights] [Earlier T] (wt : OfWeight (S.char ι) w)

include wt

theorem normalised_trace_near_dim (m : u ∈ pieces k.fixingSubgroup (S.char ι)) (ε : ℝ) (pos : ε > 0) :
    ∃ g : ℝ → Z, Continuous g ∧ (∀ a b, g (a + b) = g a * g b) ∧ ∃ δ > 0, ∀ᶠ z in cofiniteFrobeniusFilter T,
      dist (Z.phase z) 1 < δ → dist (Z.phase (g (Z.pos z))) 1 < δ → dim u - ε ≤ (normalised T u w z).re := by
  obtain ⟨S', M, Q, -, of, t, rec, int⟩ := PureSystem.recurs (Rankin.r_pos m) wt
  obtain ⟨g, c, add, at', δ, pos, near⟩ := Earlier.recurrentFamilyOfRecurs (T := T) of t rec ε pos
  obtain ⟨η, e, inside⟩ := Metric.isOpen_iff.1 (isOpen_pre T k.fixingSubgroup_isOpen) 1 (one_mem _)
  have ph (z : Z) : dist (Z.phase z) 1 = dist z (Z.real (Z.pos z)) := by rw [← dist_mul_left (Z.real (Z.pos z)), Z.real_mul_phase, mul_one]
  refine ⟨g, c, add, min η (δ / 3), by positivity, eventually_frobs.2 ?_⟩
  filter_upwards [near, Rankin.eventually_good S, inertia_small T (Metric.ball_mem_nhds 1 (show 0 < δ / 3 by positivity)),
    eventually_frobs.1 (shortfall T (S.isChar ι) wt m), eventually_frobs.1 (normalised_eq T m (w := w))] with p near good small short eq z cls a b
  rw [lt_min_iff] at a b
  obtain ⟨σ, frob, same⟩ := isFrobMod_of_inClass cls
  have le := near ((ae_inClass T p).mono fun v h => by
    obtain ⟨x, i⟩ := exists_conj cls h
    have i := small i
    rw [Metric.mem_ball, ← dist_mul_left (x * z * x⁻¹), mul_inv_cancel_left, mul_one] at i
    rw [ph, pos_of_inClass cls] at a b
    rw [← dist_mul_left x, ← dist_mul_right _ _ x⁻¹, ← Z.real_comm, mul_inv_cancel_right] at a
    rw [at', dist_comm] at b
    linarith [dist_triangle4 (T.θ (p, v)) (x * z * x⁻¹) (Z.real (Real.log p)) (g (Real.log p))]) σ frob
  have short := short z cls (by simpa using inside a.1)
  rw [eq_of_mem_kernel ((good.isGood ι).induce.le same), ← (int p σ good frob.mod).2, S.dim_char] at short
  rw [← radius, ← size_eq (pos_of_inClass cls) p.2, ← le_div_iff₀ (size_pos ..)] at le
  rw [eq z cls]
  simp at le short ⊢; linarith

theorem packets_of_system (pos : 0 < S.r) : ∃ P : (parts k.fixingSubgroup (S.char ι)) → Finset (Z → ℂ), (∀ u v, ∀ χ ∈ P u, χ ∈ P v → u = v) ∧
    ∀ u : (parts k.fixingSubgroup (S.char ι)), IsPacket (pre T k.fixingSubgroup) (dim u.1) (P u) ∧ TendsToZeroInMeanSquare T atTop (normalised T u w - packet (dim u.1) (P u)) := by
  classical
  obtain ⟨R, ⟨c⟩⟩ := Earlier.lead T ℓ
  obtain ⟨M₀, of, -⟩ := Links.exists_coefs pos
  obtain ⟨M, of, int, -, -, 𝔠, one, spans, i, inj⟩ := (S.relations ι).separate of
  have := Earlier.space (T := T) c int
  have := Earlier.means (T := T) c int
  obtain ⟨_, le⟩ := finrank_slides T c M
  rw [Links.s_eq of ι, ← Finset.sum_coe_sort] at le
  have m (u : (parts k.fixingSubgroup (S.char ι))) := mem_parts.1 u.2
  have pure (u) := wt.of_mem (S.isChar ι) (m u)
  let first : (M.TypeIndex → Z → ℂ) →ₗ[ℂ] Z → ℂ := .mulLeft ℂ (fun ζ => (size w ζ : ℂ)⁻¹) ∘ₗ .proj 0
  have back (u) (φ : Z → ℂ) : first (fun i ζ => 𝔠 i u * size w ζ * φ ζ) = φ := by ext; simp [first, one]
  refine exists_packets (W := fun u : (parts k.fixingSubgroup (S.char ι)) => slidingSubmodule T c M w (𝔠 · u)) (V := (first.domRestrict (slides T c M)).range) k.fixingSubgroup_isOpen
    (fun u => ?_) (fun u v len pos => ?_) (fun u φ h => ⟨⟨_, h⟩, back u φ⟩) ((LinearMap.finrank_range_le _).trans le) fun full u v φ a b ne => ?_
  · have cls := (isIrr_of_mem (m u)).isChar.mem_classes
    exact ⟨(isIrr_of_mem (m u)).dim_pos, bdd_normalised T (m u) (pure u),
      ⟨fun z n => by simp [normalised, cls.1 (T.galois z) n], fun g i z => by simp [normalised, cls.2 (T.galois g) i, size_mul, mul_comm]⟩,
      (Rankin.eventually_good S).mono fun p g x i z => by
        simp [normalised, size, T.pos_inertia p x i, ((g.isGood ι).of_mem (S.isChar ι) (m u)).le (T.galois_inertia p x i) _],
      fun _ => translates_le_slidingSubmodule, exists_mean T c (m u) (pure u) (spans _ (m u)) (congrFun one _), normalised_trace_near_dim T wt (m u)⟩
  · have twist : Twists ι u v ↔ u = v := by
      refine ⟨fun h => ?_, fun e => ⟨0, by simp [e]⟩⟩
      obtain ⟨j, e⟩ := twists_iff.1 h
      obtain rfl : j = 0 := by have := (pure v).unique (e ▸ (pure u).twist ι j) (isIrr_of_mem (m v)); omega
      ext σ; simp [e]
    convert (PureMotives.mean_places T ⟨_, S.isSystem ι, m u⟩ ⟨_, S.isSystem ι, m v⟩ (pure u) (pure v) pos).congr' _
    · exact twist.symm
    filter_upwards [ae_window ((normalised_eq T (m u) (w := w)).and (normalised_eq T (m v) (w := w))) 0 len] with ξ h
    rw [add_zero] at h
    exact integral_congr_ae (h.mono fun ω h => by simp only [h.1, size_eq (T.pos_θ ω) ω.1.2])
  have : (first.domRestrict (slides T c M)).ker = ⊥ := Submodule.finrank_eq_zero.1 (by
    have := (first.domRestrict (slides T c M)).finrank_range_add_finrank_ker; omega)
  have := @LinearMap.ker_eq_bot.1 this ⟨_, mem_slidingSubmodule.1 a⟩ ⟨_, mem_slidingSubmodule.1 b⟩ ((back ..).trans (back ..).symm)
  obtain ⟨z, ne⟩ := Function.ne_iff.1 ne
  exact Subtype.ext (inj (m u) (m v) (by simpa [show φ z ≠ 0 from ne] using congr(($this).1 i z)))

omit [Relations] [Earlier T] in
theorem tendsto_class {R : Digits L ℓ} {c : Lead R} {M : Coefs ℓ} [Space T c M] [every : EveryPrime T c M] {x ψ} {p : Nat.Primes} (of : M.IsModuleOfSystem S)
    (cls : M.IntClass S x) (eq : ∀ σ, ι (M.form 0 σ ⬝ᵥ x : ℤ_[ℓ]) = f σ) (b : ψ ∈ bounded Z) (slide : ψ ∈ slidingSubmodule T c M w 1)
    (most : Tendsto (fun ω => f (T.galois (T.θ ω)) / size w (T.θ ω) - ψ (T.θ ω)) (Integers.most D) (𝓝 0)) (good : S.Good p) (un : T.inertia p ≤ kernel ψ) :
    ∀ᵐ v ∂placesOver D p, Tendsto (fun j : ℕ => f (T.galois (T.θ (p, v) ^ j)) / size w (T.θ (p, v) ^ j) - ψ (T.θ (p, v) ^ j)) atTop (𝓝 0) := by
  obtain ⟨Q, pure⟩ := PureSystem.pure of wt
  obtain ⟨cont, C, le⟩ := b
  let Δ (z) := f (T.galois z) / size w z - ψ z
  suffices main : ∀ r : ℂ →L[ℝ] ℝ, r 1 = 1 → ∀ᵐ v ∂placesOver D p, Tendsto (fun j : ℕ => r (Δ (T.θ (p, v) ^ j))) atTop (𝓝 0) by
    filter_upwards [main Complex.reCLM rfl, main (Complex.reCLM + Complex.imCLM) (by simp)] with v a b
    change Tendsto (fun j => Δ _) _ _
    simpa using a.ofReal.add ((b.sub a).ofReal.mul_const Complex.I)
  intro r one
  have diff {z} (h : S.FrobPow (T.galois z)) : (M.int x 0 (T.galois z) - size w z * r (ψ z)) / size w z = r (Δ z) := by
    simp only [Δ, ← eq, cls.int 0 h]
    simpa [sub_div, one] using (r.map_smul (M.int x 0 (T.galois z) / size w z) 1).symm
  have slide : T.Slide c M fun _ z => size w z * r (ψ z) := by simpa [← Complex.real_smul] using (mem_slidingSubmodule.1 slide).2 r.toLinearMap
  have := every.out pure cls.integral (continuous_size.fun_mul (r.continuous.comp' cont)) slide ⟨‖r‖ * C, fun z => ?_⟩ (fun ε pos => most_iff.2 ?_)
    p ((Links.coefs_good of).2 good) fun g i z => by simp [size, T.pos_inertia p g i, un i z]
  · filter_upwards [this, T.isFrobenius p] with v h f
    refine (h (by simpa using cls.small good f)).congr fun i => ?_
    rw [← diff (by simpa using (good.frobPow f).pow i), size_pow, size_eq (T.pos_θ _) p.2, radius, mul_comm (i : ℝ), Real.rpow_mul_natCast (by simp)]
  · rw [abs_mul, abs_size, mul_comm, size, div_mul_eq_mul_div]; gcongr; exact r.le_opNorm_of_le (le z)
  filter_upwards [((r.continuous.abs.tendsto' 0 0 (by simp)).comp most).eventually_le_const pos, most_of_cofiniteFrobeniusFilter (eventually_frobPow T S)] with ω near f
  rwa [← radius, ← size_eq (T.pos_θ ω) ω.1.2, ← div_le_iff₀ (size_pos ..), ← abs_size, ← abs_div, abs_size, diff f]

variable [IntegerFacts]

theorem tendsto_powers {φ : (parts k.fixingSubgroup (S.char ι)) → Z → ℂ} (per : ∀ u, φ u ∈ periodic Z) (fade : ∀ u : (parts k.fixingSubgroup (S.char ι)), TendsToZeroInMeanSquare T atTop (normalised T u w - φ u)) {p : Nat.Primes}
    (good : S.Good p) (un : ∀ u, T.inertia p ≤ kernel (φ u)) (u : (parts k.fixingSubgroup (S.char ι))) : ∀ᵐ v ∂placesOver D p,
      Tendsto (fun j : ℕ => u.1 (T.galois (T.θ (p, v) ^ j)) / size w (T.θ (p, v) ^ j) - φ u (T.θ (p, v) ^ j)) atTop (𝓝 0) := by
  have m (u : (parts k.fixingSubgroup (S.char ι))) := mem_parts.1 u.2
  obtain ⟨R, ⟨c⟩⟩ := Earlier.lead T ℓ
  obtain ⟨M, of, t⟩ := Links.exists_coefs (Rankin.r_pos (m u))
  have int := IntegerFacts.integral of t
  have := Earlier.space (T := T) c int
  have := Earlier.means (T := T) c int
  have := Earlier.every (T := T) c int t
  obtain ⟨n, x, a, sum, h⟩ := (S.relations ι).spans of t _ (m u)
  choose cls b _ eq using h
  simp only [Pi.one_apply, one_mul, mul_one, ← Finset.sum_coe_sort (parts k.fixingSubgroup (S.char ι))] at sum eq
  let Δ (u : (parts k.fixingSubgroup (S.char ι))) (z) := u.1 (T.galois z) / size w z - φ u z
  have split (j z) : (∑ u : (parts k.fixingSubgroup (S.char ι)), b j u * u.1 (T.galois z)) / size w z - (∑ u : (parts k.fixingSubgroup (S.char ι)), b j u • φ u) z = ∑ u : (parts k.fixingSubgroup (S.char ι)), b j u * Δ u z := by
    simp [Δ, mul_sub, Finset.sum_div, mul_div_assoc]
  have most (u) : Tendsto (fun ω => Δ u (T.θ ω)) (Integers.most D) (𝓝 0) := tendsto_of_norm 1 fun ε pos => by
    filter_upwards [most_iff.1 ((fade u).most ((measurable_normalised T (IsMotive.mem_adic ⟨_, S.isSystem ι, m u⟩)).sub (per u).1.1.measurable) pos),
      most_of_cofiniteFrobeniusFilter (normalised_eq T (m u) (w := w))] with ω h e
    simpa [e] using h
  have slide (u) := slides_of_tendsToZeroInMeanSquare T c (m u) (wt.of_mem (S.isChar ι) (m u)) ((S.relations ι).spans of t _ (m u)) rfl (per u) (fade u)
  have main (j) := tendsto_class T wt (c := c) (f := fun σ => ∑ u : (parts k.fixingSubgroup (S.char ι)), b j u * u.1 σ) (ψ := ∑ u : (parts k.fixingSubgroup (S.char ι)), b j u • φ u) of (cls j) (eq j 0)
    ((bounded Z).sum_smul_mem _ fun u _ => (per u).1) ((slidingSubmodule T c M w 1).sum_smul_mem _ fun u _ => slide u)
    (by simpa only [split, mul_zero, Finset.sum_const_zero] using tendsto_finsetSum .univ fun u _ => (most u).const_mul (b j u))
    good fun g i z => by simp [un _ i z]
  simp only [split] at main
  have ind : LinearIndepOn ℂ id ((parts k.fixingSubgroup (S.char ι)) : Set (GalQ → ℂ)) := (Characters.independent k.fixingSubgroup).mono fun _ m => isIrr_of_mem (mem_parts.1 m)
  have coef := relation (v := fun v : (parts k.fixingSubgroup (S.char ι)) => v.1) ind (a := a) (b := fun j v => b j v) (i := u)
    (by ext σ; simp only [sum 0 σ, eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]) Δ
  filter_upwards [eventually_all.2 main] with v h
  change Tendsto (fun j => Δ u _) _ _
  simpa only [coef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum .univ fun j _ => (h j).const_mul (a j)

end GaussianFoundations.SlidingFunctions.Packets
end
end

