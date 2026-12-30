import Conjectures.Bsd.PortErStripZeroFree.L077
import Conjectures.Bsd.PortErStripZeroFree.L089

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/Averages/Main.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology RampLaws
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {w : Nat.Primes →₀ ℝ} {s : ℝ}
  {m m' : PrimePlace L → L.SubspaceFlag} {S : Set Site} {y y' z z' : L.SubspaceFlag}

theorem le_rampPairing_add_add (v : L.Place) (a) (h : y.In (On S ·)) (h' : y'.In (On Sᶜ ·)) (k : z.In (On S ·)) (k' : z'.In (On Sᶜ ·)) :
    response v a y z + y'.mean * z.mean + (response v a y' z' + y.mean * z'.mean) ≤ response v a (y + y') (z + z') := by
  rw [← rampPairing_add_disjoint_left v a h k h', ← rampPairing_add_disjoint_left v a h' k' (by simpa using h), add_comm y']
  (apply le_of_limits; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; intro N p; beta_reduce)
  unfold hat; rw [(isSpec_redMap v N).scales.map_add fun s t => redAt_inf_indep ⟨S, k s, k' t⟩]; exact le_pair_add_right ..

private theorem add_simple (h : Avg D w s m) (k : IsMarks D m') (o : ∀ ω, (m ω).Simple ∧ (m ω).In (On S ·)) (o' : ∀ ω, (m' ω).Simple ∧ (m' ω).In (On Sᶜ ·)) :
    average D w s (fun ω => m ω + m' ω) = average D w s m + average D w s m' := by
  have h' := h.of_marks k
  have H := h.of_marks (h.marks.map₂ k (· + ·))
  have a := on_of h fun ω => (o ω).2
  have a' := on_of h' fun ω => (o' ω).2
  obtain ⟨f, e⟩ := gain_average h
  obtain ⟨f', e'⟩ := gain_average h'
  have i {m m'} (h : Avg D w s m) (k : IsMarks D m') (z : L.SubspaceFlag) := (integrable_gain h z).fun_add ((k.integrable Flag.mean (β := L.SubspaceFlag)).mul_const z.mean)
  have l := (integral_mono ((i h k _).fun_add (i h' h.marks _)) (integrable_gain H _) fun ω => le_rampPairing_add_add _ _ (o ω).2 (o' ω).2 a a').trans
    (gain_le H (ne_top_of_le_ne_top (by finiteness) (height_add_le ..)))
  rw [integral_add (i h k _) (i h' h.marks _), integral_add (integrable_gain h _) ((k.integrable _).mul_const _),
    integral_add (integrable_gain h' _) ((h.marks.integrable _).mul_const _), integral_mul_const, integral_mul_const, ← mean_eq h, ← mean_eq h', ← gain, ← gain] at l
  have t := div_le_div_of_nonneg_right (ENNReal.toReal_le_add (height_add_le ..) f f') h.pos.le
  refine eq_of_le_pair ?_
  rw [norm_average_add h k o o', Flag.norm_add_sq, (factors_on disjoint_compl_right).pair_eq a a']
  rw [add_div] at t; linarith

theorem converges_average {β : Type*} {μ : PrimePlace L → β} (h : Avg D w s m) (k : IsMarks D μ) (f : β → ℕ → L.SubspaceFlag) (g : β → L.SubspaceFlag)
    (t : ∀ ω, Converges (f (μ ω)) atTop (g (μ ω))) : Converges (fun n => average D w s fun ω => f (μ ω) n) atTop (average D w s fun ω => g (μ ω)) := by
  refine converges_iff_eventually.2 fun ε p => ?_
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p ((loads D w).real univ)
  filter_upwards [w.support.eventually_all.2 fun q _ => ((k.finite q).eventually_all (p := fun b n => d2 (f b n) (g b) < δ)).2
    (forall_mem_range.2 fun v => converges_iff_eventually.1 (t (q, v)) δ p)] with n e
  refine ((d2_le (h.of_marks (k.map (f · n))) (k.map g)).trans (integral_mono_of_nonneg (.of_forall (by simp)) (integrable_const δ) ?_)).trans_lt (by simpa)
  exact ae_loads.2 fun q n => .of_forall fun v => (rampDist_le_l2Dist ..).trans (e q (by simp [n.ne']) _ ⟨v, rfl⟩).le

instance inst : Averages L where
  mean_average := mean_eq
  average_aut h τ := map_eq h (Aut.isEmb τ).toIsSpec (MulAction.surjective τ) (fun _ => Aut.bundle_smul_iff₂ τ) (fun _ => Aut.ht_smul τ) fun v a => rampPairing_aut v a τ
  average_perm := perm_eq
  on_average h := on_of h
  average_add_apart {D w s m m' S} h k o o' := by
    obtain ⟨S, f, g, F, G⟩ := exists_simple_apart h.marks.countable k.countable (forall_mem_range.2 o) (forall_mem_range.2 o')
    rw [forall_mem_range] at F G
    refine (converges_average h (h.marks.prod k) (fun y n => f y.1 n + g y.2 n) (fun y => y.1 + y.2) fun ω => (F ω).2.add (G ω).2).unique ?_
    simp only [fun n => add_simple (h.map (f · n)) (k.map (g · n)) (fun ω => (F ω).1 n) fun ω => (G ω).1 n]
    exact (converges_average h h.marks f id fun ω => (F ω).2).add (converges_average h k g id fun ω => (G ω).2)
  d2_average_le h := d2_le h
  dist_average_le {D w s m m'} h k := by
    have a := add_le_add (excess_le h k (integrable_const 0) measurable_const) (excess_le (h.of_marks k) h.marks (integrable_const 0) measurable_const)
    rw [integral_zero, ← dist_eq_excess, ← integral_add (integrable_rampExcess h k (integrable_const 0) measurable_const)
      (integrable_rampExcess (h.of_marks k) h.marks (integrable_const 0) measurable_const)] at a
    have e (v a) (y z : L.SubspaceFlag) : rampDist₁ v a y z = rampExcess v a y z 0 + rampExcess v a z y 0 := by (apply eq_of_limits; exact tendsto_rampDist₁ ..; apply Tendsto.add; exact tendsto_rampExcess ..; exact tendsto_rampExcess ..; intro N p; beta_reduce); exact dist_eq_excess ..
    simpa only [e]
  excess_average_le h := excess_le_marks h
  convex_cost_average_le {D w s m m' φ} h k y l := by
    simpa using (cost_average_meanDeviation_le h k y .univ (by simp) one_pos (by rwa [loads_real_univ h.nonneg])).trans (lintegral_mono fun _ => rampCostMeanDeviation_le y ..)
  integral_rampPairing_le h := gain_le h
  height_average_ne_top h := (gain_average h).1
  integral_rampPairing_average h := (gain_average h).2
  isBundle_average h t := (isSteps_average h t).1
  integral_rampPairing_step := gain_step
  average_congr h := smul_eq_smul h

instance : Quotients L := by
  refine ⟨fun {D w s m S K V} c h o i k v l => ?_⟩
  have p := h.pos
  obtain e | q := h.degree_nonneg.eq_or_lt
  · have z : loads D w = 0 := by simpa [← e] using loads_univ (D := D) h.nonneg
    have y : average D w s m = 0 := Flag.norm_eq_zero.1 (le_antisymm (by simpa [z] using h.norm_le) (by simp))
    simp only [z, y, integral_zero_measure, meanOn_zero]; linarith [le_h0 (isSubbundlePair_top k) v l le_top (-c)]
  have b : IsSubbundlePair ⊥ K := ⟨by simp, k, bot_le⟩
  refine (ge_of_tendsto ((tendsto_h1 b).const_add _) ((eventually_gt_atTop (-c)).mono fun r _ => ?_)).trans (add_zero _).le
  obtain ⟨M, n, rfl⟩ : ∃ M > 0, r = s * (w.degree * M) - c := ⟨(r + c) / s / w.degree, div_pos (div_pos (by linarith) p) q, by field_simp; ring⟩
  have h' := h.of_marks (.const (M • ind K))
  have o' : (M • ind K).In (On Sᶜ ·) := ((isLat_class _).ind i).smul (isLat_class _) M
  have H := h.map (· + M • ind K)
  have e (v a ω) : response v a (m ω) (ind V) + M * rk K ≤ response v a (m ω + M • ind K) (ind V) := by
    (apply le_of_limits; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_const_nhds; exact tendsto_rampPairing ..; intro N p; beta_reduce)
    rw [rampFlag_add p (unit_pos _) (o ω) o']
    exact le_of_eq_of_le (by simp [-pair_ind, pair_smul_left _ _ n.le]; simp [(redAt _ N).mono l]) (le_pair_add_left ..)
  have A := (integral_mono ((h.integrable (ind V)).fun_add (integrable_const (M * rk K))) (H.integrable (ind V)) fun ω => e _ _ ω).trans (H.integral_ind_le v)
  rw [average_add_apart h h'.marks o fun _ => o', integral_add (h.integrable _) (integrable_const _), integral_const, loads_real_univ h.nonneg] at A
  have g (X t) : gain D w s (fun _ => M • ind K) (ind X) ≤ w.degree * (M * (t * rk X + ((ind K).meanOn (ind K t) - t * rk (ind K t)))) :=
    (integral_mono (h'.integrable _) (integrable_const _) fun _ => response_ind_le_mul_rk_add_excess _ _ (M * t) ..).trans_eq (by
      rw [← Flag.smul_zero M, excess_smul _ _ _ n.le, meanOn_apply_eq_mul_rk_add_excess, integral_const, loads_real_univ h.nonneg, smul_eq_mul]; ring)
  have gK : w.degree * (M * rk K) ≤ gain D w s (fun _ => M • ind K) (ind K) := le_of_eq_of_le
    (by rw [pair_smul_left _ _ n.le]; simp [loads_real_univ h.nonneg])
    (integral_mono (integrable_const (pair (M • ind K) (ind K))) (h'.integrable _) fun _ => pair_le_rampPairing ..)
  obtain ⟨t, rfl⟩ : ∃ t, c = s * t := ⟨c / s, by field_simp⟩
  have B := gain_step h' t
  have x := isBundle_average h' t
  rw [meanOn_apply_eq_mul_rk_add_excess] at B
  generalize average D w s m = Y, (average D w s fun _ => M • ind K) = Y' at *
  have C := meanOn_sub_le (Y + Y') Y t (bot_le (a := V))
  have E := excess_add_le Y Y' Y 0 0 t
  have g₀ := g (Y' t ⊔ K) 0
  have g₁ := g (Y' t ⊓ K) 1
  simp [excess_self _ le_rfl, ind_apply, zero_lt_one.not_ge] at A C E g₀ g₁
  have : gain D w s m (ind V) + w.degree * M * (rk K - rk (Y' t ⊓ K)) - Y.meanOn V - t * (rk V - rk (Y' t)) ≤
      (ht V + ht K - ht (Y' t ⊔ K) - ht (Y' t ⊓ K)) / s := by
    rw [gain]; simp only [sub_div, add_div]; linarith [(isGain h').supermodular x k]
  rw [le_div_iff₀ p, gain] at this
  linarith [le_h0 (isSubbundlePair_top k) (Bdl.sup x k) le_sup_right le_top (-(s * t)), le_h1 b (Bdl.inf x k) bot_le inf_le_right (s * (w.degree * M) - s * t),
    congrArg (s * t * ·) (rk_sup_add_inf (Y' t) K)]

end GaussianFoundations.Motives.Averages
end
end

-- SlidingFunctions/Averages/Bounded.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {L : Lin} [World L] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {y y' z : α → L.SubspaceFlag} {f g : α → ℝ}

def SqMeasurable (y : α → L.SubspaceFlag) : Prop := StronglyMeasurable fun x => Sq.mk (y x)

structure BddFlags (y : α → L.SubspaceFlag) : Prop where
  measurable : SqMeasurable y
  bounded : ∃ B, ∀ x, ‖y x‖ ≤ B

structure BddReal (f : α → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ B, ∀ x, |f x| ≤ B

theorem Averages.dist_le_d2 (y z : L.SubspaceFlag) : dist y z ≤ d2 y z := by simpa using Flag.dist_le_d2 y z

theorem Averages.continuous_of_le {F : L.SubspaceFlag → ℝ} (C : ℝ) (h : ∀ y z, F y - F z ≤ C * d2 y z) : Continuous fun y : Sq (L.Sub Unit) => F y.1 :=
  (LipschitzWith.of_le_add_mul' C fun y z => sub_le_iff_le_add'.1 (h y.1 z.1)).continuous

namespace SqMeasurable

theorem const (y : L.SubspaceFlag) : SqMeasurable fun _ : α => y := stronglyMeasurable_const
theorem comp {g : β → α} (h : SqMeasurable y) (k : Measurable g) : SqMeasurable fun x => y (g x) := (StronglyMeasurable.comp_measurable h k :)

theorem of_countable [Countable α] [MeasurableSingletonClass α] (y : α → L.SubspaceFlag) : SqMeasurable y := StronglyMeasurable.of_discrete

theorem map {F : L.SubspaceFlag → L.SubspaceFlag} (h : SqMeasurable y) (l : ∀ y z, d2 (F y) (F z) ≤ d2 y z) : SqMeasurable fun x => F (y x) :=
  (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (F y.1)) fun _ _ => l ..).continuous.comp_stronglyMeasurable h

theorem aut (h : SqMeasurable y) (τ : Aut L) : SqMeasurable fun x => τ • y x := h.map (by simp)

theorem add (h : SqMeasurable y) (k : SqMeasurable z) : SqMeasurable fun x => y x + z x :=
  (Sq.continuous_add.comp_stronglyMeasurable (StronglyMeasurable.prodMk h k) :)

theorem smul (h : SqMeasurable y) (k : Measurable f) : SqMeasurable fun x => f x • y x :=
  (Sq.continuous_smul.comp_stronglyMeasurable (k.stronglyMeasurable.prodMk h) :)

theorem shift (h : SqMeasurable y) (k : Measurable f) : SqMeasurable fun x => (y x).shift (f x) :=
  (Sq.continuous_shift.comp_stronglyMeasurable (StronglyMeasurable.prodMk h k.stronglyMeasurable) :)

theorem ite {P : α → Prop} [DecidablePred P] (u : MeasurableSet {x | P x}) (h : SqMeasurable y) (k : SqMeasurable z) :
    SqMeasurable fun x => if P x then y x else z x := by
  simp only [SqMeasurable, apply_ite Sq.mk]; exact StronglyMeasurable.ite u h k

theorem indicator {U : Set α} (h : SqMeasurable y) (u : MeasurableSet U) : SqMeasurable (U.indicator y) := by classical exact ite u h (const 0)

theorem choice [Countable β] [MeasurableSingletonClass β] {y : β → α → L.SubspaceFlag} {i : α → β} (h : ∀ b, SqMeasurable (y b)) (k : Measurable i) :
    SqMeasurable fun x => y (i x) x := by
  borelize (Sq (L.Sub Unit))
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨(measurable_from_prod_countable_right (f := fun x : β × α => Sq.mk (y x.1 x.2))
    fun b => StronglyMeasurable.measurable (h b)).comp (k.prodMk measurable_id), ?_⟩
  exact (TopologicalSpace.IsSeparable.iUnion fun b => StronglyMeasurable.isSeparable_range (h b)).mono
    (range_subset_iff.2 fun x => mem_iUnion.2 ⟨i x, x, rfl⟩)

theorem measurable_apply (h : SqMeasurable y) (F : L.SubspaceFlag → α → ℝ) (m : ∀ y, Measurable (F y)) (c : ∀ x, Continuous fun y : Sq _ => F y.1 x) :
    Measurable fun x => F (y x) x :=
  measurable_of_tendsto_metrizable (fun n => (StronglyMeasurable.approx h n).measurable_bind (fun y => F y.1) fun _ => m _)
    (tendsto_pi_nhds.2 fun x => ((c x).tendsto _).comp (StronglyMeasurable.tendsto_approx h x))

theorem norm (h : SqMeasurable y) : Measurable fun x => ‖y x‖ := (Sq.continuous_norm.comp_stronglyMeasurable h).measurable

theorem mean (h : SqMeasurable y) : Measurable fun x => (y x).mean :=
  ((continuous_mean.comp Sq.continuous_val).comp_stronglyMeasurable h).measurable

theorem height (h : SqMeasurable y) : Measurable fun x => (y x).height := by
  borelize (Sq (L.Sub Unit))
  exact (lowerSemicontinuous_height.comp Sq.continuous_val).measurable.comp (StronglyMeasurable.measurable h)

variable (h : SqMeasurable y) (k : SqMeasurable z)
include h k

protected theorem d2 : Measurable fun x => d2 (y x) (z x) :=
  ((Sq.continuous_d2.comp_stronglyMeasurable (StronglyMeasurable.prodMk h k)).measurable :)

protected theorem pair : Measurable fun x => pair (y x) (z x) :=
  ((Sq.continuous_pair.comp_stronglyMeasurable (StronglyMeasurable.prodMk h k)).measurable :)

protected theorem dist : Measurable fun x => dist (y x) (z x) :=
  ((Sq.continuous_val.comp_stronglyMeasurable h).dist (Sq.continuous_val.comp_stronglyMeasurable k)).measurable

protected theorem excess (m : Measurable f) : Measurable fun x => excess (y x) (z x) (f x) := by
  simp only [excess_eq]
  exact (((((h.shift m.neg).dist k).add h.mean).sub k.mean).sub (measurable_const.mul m)).div_const _

variable [Sheaves L] [Places L] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a)
include hv ha
open Averages

protected theorem response : Measurable fun x => response (v x) (a x) (y x) (z x) :=
  h.measurable_apply (fun y x => response (v x) (a x) y (z x)) (fun y => k.measurable_apply (fun z x => response (v x) (a x) y z)
    (fun _ => hv.response ha) fun _ => continuous_of_le ‖y‖ fun _ _ => le_of_abs_le (abs_rampPairing_sub_right ..))
    fun x => continuous_of_le (F := (response _ _ · _)) ‖z x‖ fun _ _ => (le_of_abs_le (abs_rampPairing_sub_left ..)).trans
      ((mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp)).trans_eq (mul_comm ..))

omit hv ha [Sheaves L] [Places L] in
theorem measurable_apply₂ (F : α → L.SubspaceFlag → L.SubspaceFlag → ℝ) (m : ∀ y z, Measurable (F · y z)) (C : α → ℝ)
    (l : ∀ x y z y' z', F x y z - F x y' z' ≤ C x * (d2 y y' + d2 z z')) : Measurable fun x => F x (y x) (z x) :=
  h.measurable_apply (fun y x => F x y (z x)) (fun y => k.measurable_apply (fun z x => F x y z) (m y)
    fun x => continuous_of_le (C x) fun z z' => by simpa using l x y z y z')
    fun x => continuous_of_le (F := (F x · _)) (C x) fun y y' => by simpa using l x y (z x) y' (z x)

protected theorem rampDist : Measurable fun x => rampDist (v x) (a x) (y x) (z x) :=
  h.measurable_apply₂ k (fun x => rampDist (v x) (a x)) (fun _ _ => hv.rampDist ha) (fun _ => 1) fun x y z y' z' => by
    grw [rampDist_triangle _ _ y y' z, rampDist_triangle _ _ y' z' z, rampDist_le_l2Dist _ _ y, rampDist_le_l2Dist _ _ z', d2_comm z']; linarith

protected theorem rampDist₁ : Measurable fun x => rampDist₁ (v x) (a x) (y x) (z x) :=
  h.measurable_apply₂ k (fun x => rampDist₁ (v x) (a x)) (fun _ _ => hv.rampDist₁ ha) (fun _ => 1) fun x y z y' z' => by
    grw [rampDist₁_triangle _ _ y y' z, rampDist₁_triangle _ _ y' z' z, rampDist₁_le_dist _ _ y, rampDist₁_le_dist _ _ z', Averages.dist_le_d2,
      Averages.dist_le_d2, d2_comm z']; linarith

protected theorem flagDist : Measurable fun x => flagDist (v x) (a x) (y x) (z x) :=
  h.measurable_apply₂ k (fun x => flagDist (v x) (a x)) (fun _ _ => measurable_flagDist _ _ hv ha) (fun _ => 1) fun x y z y' z' => by
    have i (y z : L.SubspaceFlag) : Integrates _ (flagDist (v x) (a x) y z) := ⟨integrable_locDist_step (v x) (a x) y z, rfl⟩
    linarith [(i y z).le ((i y' z').add ((integrates_dist y y').add (integrates_dist z z'))) fun _ => Integers.locDist_le_add ..,
      Averages.dist_le_d2 y y', Averages.dist_le_d2 z z']

protected theorem midRampPairing (j : SqMeasurable y') : Measurable fun x => midRampPairing (v x) (a x) (y x) (z x) (y' x) :=
  h.measurable_apply₂ k (fun x y z => midRampPairing (v x) (a x) y z (y' x)) (fun y z => j.measurable_apply (fun w x => midRampPairing (v x) (a x) y z w)
    (fun _ => hv.midRampPairing ha) fun _ => continuous_of_le _ fun _ _ => le_of_abs_le (abs_midRampPairing_sub_right ..)) (‖y' ·‖ / 2) fun x y z w w' =>
      (le_of_abs_le (abs_midRampPairing_sub_left ..)).trans (by have := (y' x).norm_nonneg; grw [rampDist_le_l2Dist, rampDist_le_l2Dist]; linarith)

end SqMeasurable

namespace BddReal

theorem integrable {μ : Measure α} [IsFiniteMeasure μ] (h : BddReal f) : Integrable f μ :=
  h.bounded.elim fun B b => .of_bound h.measurable.aestronglyMeasurable B (.of_forall b)

theorem of_le (h : BddReal g) (m : Measurable f) (l : ∀ x, |f x| ≤ g x) : BddReal f :=
  ⟨m, h.bounded.imp fun _ b x => (l x).trans (le_of_abs_le (b x))⟩

theorem const (c : ℝ) : BddReal fun _ : α => c := ⟨measurable_const, _, fun _ => le_rfl⟩
theorem comp {g : β → α} (h : BddReal f) (k : Measurable g) : BddReal fun x => f (g x) := ⟨h.1.comp k, h.2.imp fun _ b _ => b _⟩

theorem map₂ (h : BddReal f) (k : BddReal g) (F : ℝ × ℝ → ℝ) (c : Continuous F := by fun_prop) : BddReal fun x => F (f x, g x) := by
  obtain ⟨m, A, a⟩ := h
  obtain ⟨n, B, b⟩ := k
  exact ⟨by fun_prop, (((isCompact_Icc (a := -A)).prod (isCompact_Icc (a := -B))).exists_bound_of_continuousOn c.continuousOn).imp
    fun _ l x => l (f x, g x) ⟨abs_le.1 (a x), abs_le.1 (b x)⟩⟩

theorem map (h : BddReal f) (F : ℝ → ℝ) (c : Continuous F := by fun_prop) : BddReal fun x => F (f x) := h.map₂ h (F ·.1)

theorem add (h : BddReal f) (k : BddReal g) : BddReal fun x => f x + g x := h.map₂ k fun x => x.1 + x.2
theorem sub (h : BddReal f) (k : BddReal g) : BddReal fun x => f x - g x := h.map₂ k fun x => x.1 - x.2
theorem mul (h : BddReal f) (k : BddReal g) : BddReal fun x => f x * g x := h.map₂ k fun x => x.1 * x.2
protected theorem max (h : BddReal f) (k : BddReal g) : BddReal fun x => max (f x) (g x) := h.map₂ k fun x => max x.1 x.2
protected theorem min (h : BddReal f) (k : BddReal g) : BddReal fun x => min (f x) (g x) := h.map₂ k fun x => min x.1 x.2
theorem neg (h : BddReal f) : BddReal fun x => -f x := h.map (-·)
protected theorem abs (h : BddReal f) : BddReal fun x => |f x| := h.map (|·|)
theorem sqrt (h : BddReal f) : BddReal fun x => √(f x) := h.map (√·)
theorem exp (h : BddReal f) : BddReal fun x => Real.exp (f x) := h.map Real.exp
theorem pow (h : BddReal f) (n : ℕ) : BddReal fun x => f x ^ n := h.map (· ^ n)
theorem div_const (h : BddReal f) (c : ℝ) : BddReal fun x => f x / c := h.map (· / c)

theorem indicator {U : Set α} (h : BddReal f) (u : MeasurableSet U) : BddReal (U.indicator f) :=
  h.abs.of_le (h.1.indicator u) (norm_indicator_le_norm_self f)

protected theorem integral {f : α → β → ℝ} {μ : Measure β} [IsFiniteMeasure μ] (h : BddReal fun x : α × β => f x.1 x.2) :
    BddReal fun x => ∫ y, f x y ∂μ :=
  ⟨h.1.stronglyMeasurable.integral_prod_right'.measurable,
    h.2.elim fun B b => ⟨_, fun x => norm_integral_le_of_norm_le_const (C := B) (f := f x) (.of_forall fun y => b (x, y))⟩⟩

end BddReal

namespace BddFlags

theorem norm (h : BddFlags y) : BddReal fun x => ‖y x‖ := ⟨h.1.norm, by simpa only [abs_of_nonneg (Flag.norm_nonneg _)] using h.2⟩

theorem of_le (m : SqMeasurable y) (l : ∀ x, ‖y x‖ ≤ g x) (h : BddReal g := by fun_prop) : BddFlags y :=
  ⟨m, h.bounded.imp fun _ b x => (l x).trans (le_of_abs_le (b x))⟩

theorem const (y : L.SubspaceFlag) : BddFlags fun _ : α => y := ⟨.const y, _, fun _ => le_rfl⟩
theorem comp {g : β → α} (h : BddFlags y) (k : Measurable g) : BddFlags fun x => y (g x) := ⟨h.1.comp k, h.2.imp fun _ b _ => b _⟩
theorem aut (h : BddFlags y) (τ : Aut L) : BddFlags fun x => τ • y x := ⟨h.1.aut τ, by simpa using h.2⟩
theorem add (h : BddFlags y) (k : BddFlags z) : BddFlags fun x => y x + z x := of_le (h.1.add k.1) (fun _ => Flag.norm_add_le ..) (h.norm.add k.norm)

theorem smul (h : BddFlags y) (k : BddReal f) : BddFlags fun x => f x • y x :=
  of_le (h.1.smul k.1) (fun x => (smul_max (y x) (f x) ▸ Flag.norm_smul (y x) (le_max_right (f x) 0)).le) ((k.max (.const 0)).mul h.norm)

theorem of_finite [Finite α] [MeasurableSingletonClass α] (y : α → L.SubspaceFlag) : BddFlags y := ⟨.of_countable y, Finite.exists_le _⟩

theorem ite {P : α → Prop} [DecidablePred P] (u : MeasurableSet {x | P x}) (h : BddFlags y) (k : BddFlags z) :
    BddFlags fun x => if P x then y x else z x := of_le (g := fun x => max ‖y x‖ ‖z x‖) (.ite u h.1 k.1) (fun x => by split_ifs <;> simp) (h.norm.max k.norm)

theorem indicator {U : Set α} (h : BddFlags y) (u : MeasurableSet U) : BddFlags (U.indicator y) := by classical exact ite u h (const 0)

theorem mean (h : BddFlags y) : BddReal fun x => (y x).mean :=
  h.norm.of_le h.1.mean fun x => by simpa using (abs_mean_sub_le (y x) 0).trans (Averages.dist_le_d2 ..)

variable (h : BddFlags y) (k : BddFlags z)
include h k

protected theorem d2 : BddReal fun x => d2 (y x) (z x) :=
  (h.norm.add k.norm).of_le (h.1.d2 k.1) fun _ => (abs_of_nonneg (by simp)).trans_le (d2_le_norm_add ..)

protected theorem dist : BddReal fun x => dist (y x) (z x) := (h.d2 k).of_le (h.1.dist k.1) (by simp [Averages.dist_le_d2])
protected theorem pair : BddReal fun x => pair (y x) (z x) := (h.norm.mul k.norm).of_le (h.1.pair k.1) fun _ => abs_pair_le ..

variable [Sheaves L] [Places L] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a)
include hv ha

protected theorem response : BddReal fun x => response (v x) (a x) (y x) (z x) :=
  (h.norm.mul k.norm).of_le (h.1.response k.1 hv ha) fun _ => abs_rampPairing_le ..

protected theorem rampDist : BddReal fun x => rampDist (v x) (a x) (y x) (z x) :=
  (h.d2 k).of_le (h.1.rampDist k.1 hv ha) fun _ => (abs_of_nonneg (by simp)).trans_le (rampDist_le_l2Dist ..)

protected theorem rampDist₁ : BddReal fun x => rampDist₁ (v x) (a x) (y x) (z x) :=
  (h.dist k).of_le (h.1.rampDist₁ k.1 hv ha) fun _ => (abs_of_nonneg (by simp)).trans_le (rampDist₁_le_dist ..)

protected theorem flagDist : BddReal fun x => flagDist (v x) (a x) (y x) (z x) :=
  (h.dist k).of_le (h.1.flagDist k.1 hv ha) fun _ => (abs_of_nonneg (flagDist_nonneg ..)).trans_le (flagDist_le_dist ..)

protected theorem midRampPairing (j : BddFlags y') : BddReal fun x => midRampPairing (v x) (a x) (y x) (z x) (y' x) :=
  (((h.norm.add k.norm).div_const 2).mul j.norm).of_le (h.1.midRampPairing k.1 hv ha j.1) fun _ => abs_midRampPairing_le ..

end GaussianFoundations.SlidingFunctions.BddFlags
end
end

-- SlidingFunctions/Averages/Notation.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {Z : Flow}

structure Marked (m : Z → L.SubspaceFlag) : Prop extends BddFlags m where
  support : ∃ ξ, ∀ ζ, m ζ ≠ 0 → |Z.pos ζ| ≤ ξ

structure Confined (f : Z → ℝ) : Prop extends BddReal f where
  support : ∃ ξ, ∀ ζ, f ζ ≠ 0 → |Z.pos ζ| ≤ ξ

structure IsFlatCone (C : Set L.SubspaceFlag) : Prop where
  neutral {y} : y ∈ C → y.In (Neutral ·)
  zero : 0 ∈ C
  add {y z} : y ∈ C → z ∈ C → y + z ∈ C
  smul {y} {c : ℝ} : 0 ≤ c → y ∈ C → c • y ∈ C
  pair_add {x y z} : x ∈ C → y ∈ C → z ∈ C → pair (y + z) x = pair y x + pair z x

structure IsOrthogonalStaircase {ι : Type*} (ϱ : L.SubspaceFlag) (y : ι → L.SubspaceFlag) : Prop where
  flat : ∃ C, IsFlatCone C ∧ ϱ ∈ C ∧ ∀ i, y i ∈ C
  norm_le (i) : ‖y i‖ ≤ 1
  pair_eq : Pairwise fun i j => pair (y i) (y j) = 0

theorem isFlatCone_chart {ℓ : ℕ} {I : Type} (R : Charts L ℓ I) (τ : Aut L) : IsFlatCone ((τ • R.q ·) '' Ici 0) := by
  have p (a b c) : pair (R.q (a + b)) (R.q c) = pair (R.q a) (R.q c) + pair (R.q b) (R.q c) := by
    simp only [R.pair_q]; exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])
  have s (t : ℝ) (a c) : pair (R.q (t • a)) (R.q c) = t * pair (R.q a) (R.q c) := by
    simp only [R.pair_q, Finsupp.mul_sum, ← mul_assoc]; exact Finsupp.sum_smul_index (by simp)
  have a (a b) : R.q a + R.q b = R.q (a + b) := eq_of_le_pair <| by
    rw [Flag.norm_add_sq]; simp only [← pair_self]
    linarith [le_pair_add_left (R.q a) (R.q b) (R.q (a + b)), p a b (a + b), p a b a, p a b b, Flag.pair_comm (R.q a) (R.q b),
      Flag.pair_comm (R.q a) (R.q (a + b)), Flag.pair_comm (R.q b) (R.q (a + b))]
  refine ⟨?_, ⟨0, self_mem_Ici, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨c, -, rfl⟩; exact (in_neutral_aut τ).2 (R.neutral_q c)
  · simp [show R.q 0 = 0 by simpa using R.pair_q 0 0]
  · rintro _ _ ⟨b, h, rfl⟩ ⟨c, k, rfl⟩; exact ⟨b + c, add_nonneg (a := b) h k, by simp only [← a, aut_add]⟩
  · rintro _ t n ⟨c, h, rfl⟩
    refine ⟨t • c, smul_nonneg (b₁ := c) n h, (congrArg (τ • ·) (eq_of_le_pair ?_)).trans (aut_smul ..)⟩
    rw [Flag.norm_smul _ n, pair_smul_right _ _ n, ← pair_self, s, Flag.pair_comm, s, pair_self]; linarith
  · rintro _ _ _ ⟨_, -, rfl⟩ ⟨_, -, rfl⟩ ⟨_, -, rfl⟩; simp only [← aut_add, pair_aut, a, p]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

structure Loaded (w : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) : Prop where
  nonneg (p) : 0 ≤ w p
  pos : 0 < s
  marks : BddFlags m

namespace Frobenius
variable (T : Frobenius D Z)

def total (f : Z → ℝ) (z : Z) : ℝ := ∫ ω, f (T.θ ω * z⁻¹) ∂weights D

def resp (m : Z → L.SubspaceFlag) (t : ℝ) (z : Z) (y : L.SubspaceFlag) : ℝ :=
  ∫ ω, response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) (m (T.θ ω * z⁻¹)) y ∂weights D

end GaussianFoundations.SlidingFunctions.Frobenius
end
end

-- SlidingFunctions/Averages/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open scoped ENNReal
variable (L : Lin) [World L] [Sheaves L] [Places L]

class Averaging.AnyLoads (D : PrimeDivisors L Nat.Primes) : Prop where
  d2_le {w s m m'} : Loaded w s m → BddFlags m' → d2 (average D w s m) (average D w s m') ≤ ∫ ω, d2 (m ω) (m' ω) ∂loads D w
  dist_le {w s m m'} : Loaded w s m → BddFlags m' → dist (average D w s m) (average D w s m') ≤ ∫ ω, dist (m ω) (m' ω) ∂loads D w
  bessel {ι : Type} [Fintype ι] {w s m κ ϱ} {y : ι → L.SubspaceFlag} {U : ι → Set (PrimePlace L)} {δ : ℝ} {x : L.SubspaceFlag} : Loaded w s m → BddReal κ →
    (∀ ω, 0 ≤ κ ω) → (∀ ω, (m ω).In (Neutral ·)) →
    IsOrthogonalStaircase ϱ y → (∀ i, MeasurableSet (U i)) → (∀ ω, κ ω ≠ 0 → ∃ i, ω ∈ U i) → (∀ i, ∀ ω ∈ U i, d2 (ϱ + m ω) (ϱ + y i) ≤ δ) →
    x.height ≠ ∞ → ∫ ω, response ω.2 (markOrder D w s ω) (κ ω • m ω) x ∂loads D w ≤
      (√(∑ i, (∫ ω in U i, κ ω ∂loads D w) ^ 2) + δ * ∫ ω, κ ω ∂loads D w) * ‖x‖ + x.height.toReal / s

variable {L} {D : PrimeDivisors L Nat.Primes} {Z : Flow}

class Frobenius.Calculus (T : Frobenius D Z) : Prop where
  avg_eq (T) {m} (h : Marked m) (t z) {w : Nat.Primes →₀ ℝ} : (∀ p, 0 ≤ w p) → (∀ ω, m (T.θ ω * z⁻¹) ≠ 0 → w ω.1 = log ω.1 / ω.1) →
    T.avg m t z = average D w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹)
  sqMeasurable_avg (T) {α : Type} [MeasurableSpace α] {m : α → Z → L.SubspaceFlag} {t : α → ℝ} {z : α → Z} : SqMeasurable (fun x : α × Z => m x.1 x.2) →
    (∀ x, Marked (m x)) → Measurable t → Measurable z → SqMeasurable fun x => T.avg (m x) (t x) (z x)
  avg_smul (T) {m} (h : Marked m) (t z) {c : ℝ} : 0 < c → T.avg (fun ζ => c • m ζ) t z = c • T.avg m (t - log c) z
  mean_avg (T) {m} (h : Marked m) (t z) : (T.avg m t z).mean = T.total (fun ζ => (m ζ).mean) z
  bundle_avg (T) {m} (h : Marked m) (t z τ) : Bdl (T.avg m t z τ)
  avg_aut (T) {m} (h : Marked m) (t z) (τ : Aut L) : T.avg (fun ζ => τ • m ζ) t z = τ • T.avg m t z
  avg_perm (T) {m} (h : Marked m) (t z g) : T.avg (fun ζ => (m ζ).map (.ofEmb (perm g))) t z = (T.avg m t z).map (.ofEmb (perm g))
  on_avg (T) {m S} (h : Marked m) (t z) : (∀ ζ, (m ζ).In (On S ·)) → (T.avg m t z).In (On S ·)
  avg_flat (T) {m C y} (h : Marked m) (t z) : IsFlatCone C → (∀ ζ, m ζ ∈ C) → y ∈ C → (∀ x ∈ C, pair y x = T.total (fun ζ => pair (m ζ) x) z) →
    T.avg m t z = y
  d2_avg_le (T) {m m'} (h : Marked m) (h' : Marked m') (t z) : d2 (T.avg m t z) (T.avg m' t z) ≤ T.total (fun ζ => d2 (m ζ) (m' ζ)) z
  dist_avg_le (T) {m m'} (h : Marked m) (h' : Marked m') (t z) : dist (T.avg m t z) (T.avg m' t z) ≤ T.total (fun ζ => dist (m ζ) (m' ζ)) z
  d2_avg_move (T) {m m'} (h : Marked m) (h' : Marked m') (t t' z z') : d2 (T.avg m t z) (T.avg m' t' z') ≤
    (∫ ω, d2 (m (T.θ ω * z⁻¹)) (m' (T.θ ω * z'⁻¹)) ∂weights D) + 2 * |Z.pos z - t - (Z.pos z' - t')| * T.total (‖m ·‖) z
  lintegral_avg_le (T) {m : Z → L.SubspaceFlag} {κ φ B} {Λ : ℝ} (h : BddFlags m) (k : Confined κ) (t z) : (∀ ζ, 0 ≤ κ ζ) → IsYoung φ → T.total κ z ≤ Λ →
    (∀ ζ, ∫⁻ x, .ofReal (φ (Λ * x)) ∂(m ζ).law ≤ B) → ∫⁻ x, .ofReal (φ x) ∂(T.avg (fun ζ => κ ζ • m ζ) t z).law ≤ B
  momentLE_avg (T) {B ξ m} (h : IsMarking B ξ m) (t z) : (T.avg m t z).MomentLE ((8 * ξ + 4) ^ 4 * B)
  avg_levels_mem_Icc (T) {m κ} (h : Marked m) (k : Confined κ) (t z) : (∀ ζ, (m ζ).LawSupportedIn (Icc (-κ ζ) (κ ζ))) →
    (T.avg m t z).LawSupportedIn (Icc (-T.total κ z) (T.total κ z))
  norm_avg_le (T) {m} (h : Marked m) (t z) : ‖T.avg m t z‖ ≤ T.total (‖m ·‖) z
  height_avg_le (T) {m} (h : Marked m) (t z) : (T.avg m t z).height ≤ .ofReal (exp (Z.pos z - t) * T.total (‖m ·‖) z ^ 2 / 4)
  le_pair_avg (T) {m} {y : L.SubspaceFlag} (h : Marked m) (t z) : y.In (Neutral ·) → T.total (fun ζ => pair (m ζ) y) z ≤ pair (T.avg m t z) y
  resp_le (T) {m} {y : L.SubspaceFlag} (h : Marked m) (t z) : y.height ≠ ∞ → T.resp m t z y ≤ pair (T.avg m t z) y + y.height.toReal / exp (Z.pos z - t)
  resp_avg (T) {m} (h : Marked m) (t z) : T.resp m t z (T.avg m t z) = ‖T.avg m t z‖ ^ 2 + (T.avg m t z).height.toReal / exp (Z.pos z - t)
  avg_rise (T) {m m'} (h : Marked m) (h' : Marked m') (t z) :
    ‖T.avg m' t z‖ ^ 2 - ‖T.avg m t z‖ ^ 2 - 2 * (T.resp m' t z (T.avg m t z) - T.resp m t z (T.avg m t z)) ∈
      Icc (d2 (T.avg m t z) (T.avg m' t z) ^ 2) (T.total (fun ζ => d2 (m ζ) (m' ζ)) z ^ 2)
  d2_avg_unit_sq (T) {m} {t t' : ℝ} (h : Marked m) (z) : t ≤ t' → d2 (T.avg m t z) (T.avg m t' z) ^ 2 ≤
    ‖T.avg m t' z‖ ^ 2 - ‖T.avg m t z‖ ^ 2 + 2 * (exp (t' - t) - 1) * ((T.avg m t z).height.toReal / exp (Z.pos z - t))
  avg_bessel (T) {ι : Type} [Fintype ι] {m : Z → L.SubspaceFlag} {κ ϱ} {y : ι → L.SubspaceFlag} {U : ι → Set Z} {δ : ℝ} (h : BddFlags m) (k : Confined κ) (t z) :
    (∀ ζ, 0 ≤ κ ζ) → (∀ ζ, (m ζ).In (Neutral ·)) →
    IsOrthogonalStaircase ϱ y → (∀ i, MeasurableSet (U i)) → (∀ ζ, κ ζ ≠ 0 → ∃ i, ζ ∈ U i) → (∀ i, ∀ ζ ∈ U i, d2 (ϱ + m ζ) (ϱ + y i) ≤ δ) →
      ‖T.avg (fun ζ => κ ζ • m ζ) t z‖ ≤ √(∑ i, T.total ((U i).indicator κ) z ^ 2) + δ * T.total κ z
  d2_avg_add_le (T) {m κ} {R : L.SubspaceFlag} (h : Marked m) (k : Confined κ) (t z) : (∀ ζ, 0 ≤ κ ζ) → R.In (Neutral ·) → (∀ ζ, 0 ≤ pair (m ζ) R) →
    d2 (T.avg (fun ζ => m ζ + κ ζ • R) t z) (T.avg m t z + T.total κ z • R) ≤ √(2 * T.total κ z * pair (T.avg m t z) R)
  avg_unmarked (T) {m p} {R : L.SubspaceFlag} {Δ η : ℝ} (h : Marked m) (t z) : R.In (Neutral ·) → (∀ ζ, 0 ≤ pair (m ζ) R) → (∀ v, m (T.θ (p, v) * z⁻¹) = 0) →
    0 < Δ → pair (T.avg m t z) R ≤ η → ∫ v, response v (Δ * D.ord p v) (T.avg m t z) R ∂placesOver D p ≤
      η + 2 * √(√η) * ‖T.avg m t z‖ + √η * ‖R‖ ^ 2 * (exp (Z.pos z - t) / Δ)
  lipschitz_avg (T) : ∃ C > 0, ∀ (m : Z → L.SubspaceFlag) (B ξ : ℝ) (J : Finset ℝ), Marked m → (∀ ζ, ‖m ζ‖ ≤ B) → (∀ a ∈ J, ξ ≤ a) →
    (∀ ζ, ∀ r ≥ 0, (∀ a ∈ J, a ∉ Icc (Z.pos ζ) (Z.pos ζ + r)) → m (ζ * Z.real r) = m ζ) → ∀ t z, ∀ r ≥ 0,
      d2 (T.avg m t z) (T.avg m t (z * Z.real r)) ≤ 2 * B * J.card * (r + C * exp (-(Z.pos z + ξ) / 4)) + 2 * r * T.total (‖m ·‖) z

class Tower.Calculus (T : Tower D Z) : Prop where
  avg_add_apart (T) {m m' S} (h : Marked m) (h' : Marked m') (t z) : (∀ ζ, (m ζ).In (On S ·)) → (∀ ζ, (m' ζ).In (On Sᶜ ·)) →
    T.avg (fun ζ => m ζ + m' ζ) t z = T.avg m t z + T.avg m' t z
  tendsto_total (T) {f : Z → ℝ} : Confined f → (∀ᵐ ζ, ContinuousAt f ζ) → Tendsto (T.total f) (comap Z.pos atTop) (𝓝 (∫ ζ, f ζ))
  tendsto_mean_total (T) {f : Z → ℝ} : Confined f → Tendsto (fun ξ => ∫ z in unitBand Z ξ, |T.total f z - ∫ ζ, f ζ|) atTop (𝓝 0)
  continuous_avg (T) {m} : Marked m → (∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ z in comap Z.pos atTop, ∀ t z',
    dist z z' ≤ δ → d2 (T.avg m t z) (T.avg m t z') ≤ ε

variable (L) in
class Averaging : Prop where
  le_rampPairing_add_left (v : L.Place) (a) {y y' : L.SubspaceFlag} (z) : y.In (Neutral ·) → y'.In (Neutral ·) → response v a y z + pair y' z ≤ response v a (y + y') z
  anyLoads (D : PrimeDivisors L Nat.Primes) : Averaging.AnyLoads L D
  frobenius {D : PrimeDivisors L Nat.Primes} {Z} (T : Frobenius D Z) : T.Calculus
  tower {D : PrimeDivisors L Nat.Primes} {Z} (T : Tower D Z) : T.Calculus

instance fgx759_1 : FoundationFieldType (@Averaging.anyLoads) := @Averaging.anyLoads
instance fgx759_2 : FoundationFieldType (@Averaging.frobenius) := @Averaging.frobenius
instance fgx759_3 : FoundationFieldType (@Averaging.tower) := @Averaging.tower
export Averaging (le_rampPairing_add_left)

namespace Loaded
export Averaging.AnyLoads (d2_le dist_le bessel)
end Loaded

namespace Tower
export Tower.Calculus (avg_add_apart tendsto_total tendsto_mean_total continuous_avg)
end Tower

namespace Frobenius
export Frobenius.Calculus (avg_eq sqMeasurable_avg avg_smul mean_avg bundle_avg avg_aut avg_perm on_avg avg_flat d2_avg_le dist_avg_le d2_avg_move
  lintegral_avg_le momentLE_avg avg_levels_mem_Icc norm_avg_le height_avg_le le_pair_avg resp_le resp_avg avg_rise d2_avg_unit_sq avg_bessel d2_avg_add_le
  avg_unmarked lipschitz_avg)

end GaussianFoundations.SlidingFunctions.Frobenius
end
end

-- SlidingFunctions/Averages/Weights.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window primesIn weight_pos)
open scoped ENNReal
variable {L : Lin} [World L] {Z : Flow} {f g : Z → ℝ} {m m' : Z → L.SubspaceFlag} {B ξ a b : ℝ}

theorem band_measurableSet (Z : Flow) (ξ) : MeasurableSet (unitBand Z ξ) := Z.measurable_pos measurableSet_Ico
@[simp] theorem volume_band_eq_one (Z : Flow) (ξ) : volume (unitBand Z ξ) = 1 := by simp [unitBand, Z.volume_preimage_pos]
instance : IsProbabilityMeasure (volume.restrict (unitBand Z ξ)) := ⟨by simp⟩

theorem tendsto_zero_of_band_mean (n : ∀ z, 0 ≤ f z) (i : ∀ ξ, IntegrableOn f (unitBand Z ξ)) (t : Tendsto (fun ξ => ∫ z in unitBand Z ξ, f z) atTop (𝓝 0))
    (c : ∀ ε > 0, ∃ δ > 0, ∀ᶠ z in comap Z.pos atTop, ∀ z', dist z z' ≤ δ → f z ≤ f z' + ε) : Tendsto f (comap Z.pos atTop) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun z => l.trans_le (n z), fun ε p => ?_⟩
  obtain ⟨δ, q, c⟩ := c _ (half_pos p)
  have v : 0 < volume.real (Metric.ball (1 : Z) (min δ 2⁻¹)) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by positivity)).ne' measure_ball_lt_top.ne
  filter_upwards [c, (t.comp (tendsto_atTop_add_const_right _ (-2⁻¹) tendsto_comap)).eventually_lt_const (mul_pos (half_pos p) v)] with z c l
  have s : Metric.ball z (min δ 2⁻¹) ⊆ unitBand Z (Z.pos z + -2⁻¹) := fun x h => by
    have : -(2 : ℝ)⁻¹ < Z.pos x - Z.pos z ∧ Z.pos x - Z.pos z < 2⁻¹ := abs_lt.1 ((Z.abs_pos_sub_le x z).trans_lt (lt_min_iff.1 h).2)
    constructor <;> linarith
  have e : volume (Metric.ball z (min δ 2⁻¹)) = volume (Metric.ball (1 : Z) (min δ 2⁻¹)) := by
    rw [← measure_preimage_mul _ z, Metric.preimage_mul_left_ball, inv_mul_cancel]
  have := ((setIntegral_ge_of_const_le_real (c := f z - ε / 2) measurableSet_ball measure_ball_lt_top.ne
    (fun x h => sub_le_iff_le_add.2 (c x (lt_min_iff.1 (Metric.mem_ball'.1 h)).1.le)) ((i _).mono_set s)).trans
      (setIntegral_mono_set (i _) (.of_forall n) (.of_forall fun _ h => s h))).trans_lt l
  rw [measureReal_def, e, ← measureReal_def] at this; nlinarith

private theorem support₂ {P Q R : Z → Prop} (h : ∃ ξ, ∀ ζ, ¬P ζ → |Z.pos ζ| ≤ ξ) (k : ∃ ξ, ∀ ζ, ¬Q ζ → |Z.pos ζ| ≤ ξ)
    (l : ∀ ζ, P ζ → Q ζ → R ζ := by simp +contextual) : ∃ ξ, ∀ ζ, ¬R ζ → |Z.pos ζ| ≤ ξ :=
  let ⟨a, h⟩ := h; let ⟨b, k⟩ := k; ⟨max a b, by grind⟩

namespace Confined

theorem of_zero (h : Confined f) (k : BddReal g) (l : ∀ ζ, f ζ = 0 → g ζ = 0) : Confined g := ⟨k, support₂ h.2 h.2 fun ζ _ => l ζ⟩

theorem zero : Confined fun _ : Z => 0 := ⟨.const 0, by simp⟩
theorem add (h : Confined f) (k : Confined g) : Confined fun ζ => f ζ + g ζ := ⟨h.1.add k.1, support₂ h.2 k.2⟩
theorem sub (h : Confined f) (k : Confined g) : Confined fun ζ => f ζ - g ζ := ⟨h.1.sub k.1, support₂ h.2 k.2⟩
theorem mul (h : Confined f) (k : BddReal g) : Confined fun ζ => f ζ * g ζ := ⟨h.1.mul k, support₂ h.2 h.2⟩
theorem mul_left (h : Confined f) (k : BddReal g) : Confined fun ζ => g ζ * f ζ := ⟨k.mul h.1, support₂ h.2 h.2⟩
protected theorem abs (h : Confined f) : Confined fun ζ => |f ζ| := ⟨h.1.abs, support₂ h.2 h.2⟩
theorem indicator {U : Set Z} (h : Confined f) (u : MeasurableSet U) : Confined (U.indicator f) := ⟨h.1.indicator u, support₂ h.2 h.2⟩

theorem hasCompactSupport (h : Confined f) : HasCompactSupport f :=
  h.2.elim fun ξ l => .of_support_subset_isCompact (Z.isCompact_setOf_pos_mem_Icc (-ξ) ξ) fun ζ n => abs_le.1 (l ζ n)

theorem integrable_volume (h : Confined f) : Integrable f :=
  have := isFiniteMeasure_restrict.2 (h.hasCompactSupport.measure_ne_top (μ := volume))
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 h.1.integrable

theorem of_continuous (c : Continuous f) (h : HasCompactSupport f) : Confined f := ⟨⟨c.measurable, h.exists_bound_of_continuous c⟩,
  (h.exists_bound_of_continuousOn Z.continuous_pos.continuousOn).imp fun _ l ζ n => l ζ (subset_tsupport f n)⟩

end Confined

theorem Confined.marked (h : Confined f) (k : BddFlags m) : Marked fun ζ => f ζ • m ζ := ⟨k.smul h.1, support₂ h.2 h.2⟩

theorem IsNarrow.confined {ℓ} {δ : Z → Controls ℓ → UnitAddCircle} (h : IsNarrow f δ) : Confined f :=
  h.bounded.elim fun B b => ⟨⟨h.measurable_strength, B, fun ζ => (abs_of_nonneg (h.nonneg ζ)).trans_le (b ζ).1⟩, B, fun ζ => (b ζ).2⟩

theorem Averages.sq_norm_le {y : L.SubspaceFlag} (h : y.MomentLE B) : ‖y‖ ^ 2 ≤ max B 0 + 1 := by
  have : IsProbabilityMeasure y.law := isProbabilityMeasure_iff_real.2 (by simp)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← d2_zero, ← cost_diffMean_sq, cost_differenceMean_zero _ (by fun_prop), ENNReal.ofReal_add (by simp) (by simp)]
  refine (lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (show x ^ 2 ≤ x ^ 4 + 1 by nlinarith [sq_nonneg (x ^ 2 - 1)])).trans ENNReal.ofReal_add_le).trans ?_
  rw [lintegral_add_right _ measurable_const]; exact add_le_add (le_trans h (by simp)) (by simp)

theorem IsMarking.marked (h : IsMarking B ξ m) : Marked m :=
  ⟨⟨h.measurable, _, fun ζ => le_sqrt_of_sq_le (Averages.sq_norm_le (h.moment ζ))⟩, ξ, fun _ => h.support⟩

namespace Marked

theorem confined (h : Marked m) (k : BddReal g) (l : ∀ ζ, m ζ = 0 → g ζ = 0) : Confined g := ⟨k, support₂ h.2 h.2 fun ζ _ => l ζ⟩

theorem map {F : L.SubspaceFlag → L.SubspaceFlag} (h : Marked m) (l : ∀ y z, d2 (F y) (F z) ≤ d2 y z) (e : F 0 = 0) : Marked fun ζ => F (m ζ) :=
  ⟨.of_le (h.measurable.map l) (fun ζ => by simpa [e] using l (m ζ) 0) h.1.norm, support₂ h.2 h.2 (by simp +contextual [e])⟩

theorem zero : Marked fun _ : Z => (0 : L.SubspaceFlag) := ⟨.const 0, by simp⟩
theorem add (h : Marked m) (k : Marked m') : Marked fun ζ => m ζ + m' ζ := ⟨h.1.add k.1, support₂ h.2 k.2⟩
theorem smul (h : Marked m) (k : BddReal f) : Marked fun ζ => f ζ • m ζ := ⟨h.1.smul k, support₂ h.2 h.2⟩
theorem aut (h : Marked m) (τ : Aut L) : Marked fun ζ => τ • m ζ := ⟨h.1.aut τ, support₂ h.2 h.2⟩
theorem indicator {U : Set Z} (h : Marked m) (u : MeasurableSet U) : Marked (U.indicator m) := ⟨h.1.indicator u, support₂ h.2 h.2⟩

theorem translate (h : Marked m) (u : Z) : Marked fun ζ => m (ζ * u) :=
  ⟨h.1.comp (by fun_prop), h.2.elim fun ξ l => ⟨ξ + |Z.pos u|, fun ζ n => by have := l _ n; rw [Z.pos_mul] at this; grind⟩⟩

theorem norm (h : Marked m) : Confined fun ζ => ‖m ζ‖ := ⟨h.1.norm, support₂ h.2 h.2⟩
theorem mean (h : Marked m) : Confined fun ζ => (m ζ).mean := ⟨h.1.mean, support₂ h.2 h.2⟩
protected theorem d2 (h : Marked m) (k : Marked m') : Confined fun ζ => d2 (m ζ) (m' ζ) := ⟨h.1.d2 k.1, support₂ h.2 k.2⟩
protected theorem dist (h : Marked m) (k : Marked m') : Confined fun ζ => dist (m ζ) (m' ζ) := ⟨h.1.dist k.1, support₂ h.2 k.2⟩
protected theorem pair (h : Marked m) (k : BddFlags m') : Confined fun ζ => pair (m ζ) (m' ζ) := ⟨h.1.pair k, support₂ h.2 h.2⟩

end Marked

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {α : Type*} [MeasurableSpace α]

theorem measurable_primeCast {p : α → Nat.Primes} (h : Measurable p) : Measurable fun x => ((p x : ℕ) : ℝ) :=
  (Measurable.of_discrete (f := fun p : Nat.Primes => ((p : ℕ) : ℝ))).comp h

theorem measurable_ord_comp {p : α → Nat.Primes} {v : α → L.Place} (h : Measurable p) (k : Measurable v) : Measurable fun x => D.ord (p x) (v x) :=
  (measurable_from_prod_countable_right (f := fun ω : PrimePlace L => D.ord ω.1 ω.2) fun p => Places.measurable_order (D.div p)).comp (h.prodMk k)

theorem measurable_thick_comp {h ξ : α → ℝ} {ω : α → PrimePlace L} (a : Measurable h) (b : Measurable ξ) (c : Measurable ω) :
    Measurable fun x => D.thick (h x) (ξ x) (ω x) := ((a.mul (measurable_primeCast c.fst).log).mul b.exp).mul (measurable_ord_comp c.fst c.snd)

theorem measurableSet_prime (P : Nat.Primes → Prop) : MeasurableSet {ω : PrimePlace L | P ω.1} := measurable_fst (MeasurableSet.of_discrete (s := {p | P p}))

theorem lintegral_weights (f : PrimePlace L → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂weights D = ∑' p : Nat.Primes, .ofReal (log p / p) * ∫⁻ v, f (p, v) ∂placesOver D p := by
  simp [weights, (measurableEmbedding_prodMk_left _).lintegral_map]

theorem weights_apply (S) : weights D S = ∑' p : Nat.Primes, .ofReal (log p / p) * placesOver D p {v | (p, v) ∈ S} := by
  simp [weights, Measure.sum_apply_of_countable, (measurableEmbedding_prodMk_left _).map_apply, preimage]

theorem ae_weights {P : PrimePlace L → Prop} : (∀ᵐ ω ∂weights D, P ω) ↔ ∀ p, ∀ᵐ v ∂placesOver D p, P (p, v) := by
  simp [ae_iff, weights_apply, (weight_pos _).not_ge]

theorem window_eq_restrict (D : PrimeDivisors L Nat.Primes) (ι P) : window D ι P = (weights D).restrict {ω | log ω.1 ∈ Ico P (P + ι)} := by
  ext S s
  rw [Measure.restrict_apply s, weights_apply, Integers.window_apply, tsum_eq_sum (s := primesIn ι P) fun p h => by
    simp [-mem_Ico, Integers.mem_primesIn.not.1 h]]
  exact Finset.sum_congr rfl fun p h => by simp [-mem_Ico, Integers.mem_primesIn.1 h]

theorem window_eq_loads (D : PrimeDivisors L Nat.Primes) (ι P) : window D ι P = loads D (Marks.weights ι P) := by
  ext S
  rw [Integers.window_apply, loads, Marks.support_weights, Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun p h => by rw [Marks.weights_of_mem h, Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]; rfl

theorem weights_Ico (a b : ℝ) : weights D {ω | log ω.1 ∈ Ico a b} = window D (b - a) a univ := by simp [window_eq_restrict]

theorem window_one_le (D : PrimeDivisors L Nat.Primes) (P) : window D 1 P univ ≤ 4 := by
  grw [PrimeWeights.window_univ, ENNReal.ofReal_le_ofNat, Integers.sum_primesIn_le, show log 4 = log (2 ^ 2) by norm_num, log_pow, log_two_lt_d9, exp_one_lt_d9]
  norm_num

theorem weights_Icc_le (a b : ℝ) : weights D {ω | log ω.1 ∈ Icc a b} ≤ .ofReal (4 * (b - a) + 4) := by
  obtain l | l := lt_or_ge b a
  · simp [-mem_Icc, l]
  refine (measure_mono (t := ⋃ n ∈ Finset.range (⌊b - a⌋₊ + 1), {ω : PrimePlace L | log ω.1 ∈ Ico (a + n) (a + n + 1)}) fun ω h =>
    mem_biUnion (x := ⌊log ω.1 - a⌋₊) (Finset.mem_range_succ_iff.2 (by gcongr; exact h.2))
      ⟨by linarith [Nat.floor_le (sub_nonneg.2 h.1)], by linarith [Nat.lt_floor_add_one (log ω.1 - a)]⟩).trans ?_
  grw [measure_biUnion_finset_le, Finset.sum_le_card_nsmul _ _ 4 fun n _ => by rw [weights_Ico, add_sub_cancel_left]; exact window_one_le ..]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_nsmul]
  exact ENNReal.ofReal_le_ofReal (by simp; linarith [Nat.floor_le (sub_nonneg.2 l)])

theorem weights_ne_top {S : Set (PrimePlace L)} (h : ∀ ω ∈ S, log ω.1 ≤ b) : weights D S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono fun ω m => by exact ⟨(Integers.log_prime_pos _).le, h ω m⟩).trans (weights_Icc_le 0 b))

instance : SigmaFinite (weights D) := Measure.FiniteSpanningSetsIn.sigmaFinite (C := univ) ⟨fun n => {ω | log ω.1 ≤ n}, fun _ => trivial,
  fun _ => (weights_ne_top fun _ => id).lt_top, iUnion_eq_univ_iff.2 fun ω => exists_nat_ge (log ω.1)⟩

instance : IsFiniteMeasure ((weights D).restrict {ω | |log ω.1 - a| ≤ b}) :=
  isFiniteMeasure_restrict.2 (weights_ne_top fun _ h => sub_le_iff_le_add.1 (le_of_abs_le h))

theorem weights_interval (D : PrimeDivisors L Nat.Primes) : ∃ C > 0, ∀ a b S, a ≤ b → Ioo a b ⊆ S → S ⊆ Icc a b →
    |(weights D).real {ω | log ω.1 ∈ S} - (b - a)| ≤ C * exp (-a / 4) := by
  refine (PrimeWeights.window_real D).imp fun C ⟨p, h⟩ => ⟨p, fun a b S l i j => ?_⟩
  have c : Continuous fun ε => ε + C * exp (-a / 4) := by fun_prop
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (c.tendsto' 0 _ (zero_add _))) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  have k (a b) (l : a ≤ b) : |(weights D).real {ω | log ω.1 ∈ Ico a b} - (b - a)| ≤ C * exp (-a / 4) := by
    rw [measureReal_def, weights_Ico]; exact h _ (sub_nonneg.2 l) a
  have up : (weights D).real {ω | log ω.1 ∈ S} ≤ (weights D).real {ω | log ω.1 ∈ Ico a (b + ε)} :=
    measureReal_mono (fun _ m => ⟨(j m).1, by linarith [(j m).2]⟩) (weights_ne_top fun _ m => m.2.le)
  refine abs_le.2 ⟨?_, by linarith [le_of_abs_le (k a (b + ε) (by linarith))]⟩
  obtain s | s := le_total b (a + ε)
  · linarith [measureReal_nonneg (μ := weights D) (s := {ω | log ω.1 ∈ S}), mul_pos p (exp_pos (-a / 4))]
  have down : (weights D).real {ω | log ω.1 ∈ Ico (a + ε) b} ≤ (weights D).real {ω | log ω.1 ∈ S} :=
    measureReal_mono (fun _ m => i ⟨by linarith [m.1], m.2⟩) (weights_ne_top fun _ m => (j m).2)
  linarith [neg_le_of_abs_le (k _ _ s), show C * exp (-(a + ε) / 4) ≤ C * exp (-a / 4) by gcongr; linarith]

namespace Frobenius
variable (T : Frobenius D Z) (z : Z)

theorem measurable_θ_comp {ω : α → PrimePlace L} (h : Measurable ω) : Measurable fun x => T.θ (ω x) := T.measurable_θ.comp h

theorem pos_θ_mul_inv (ω) : Z.pos (T.θ ω * z⁻¹) = log ω.1 - Z.pos z := by simp [T.pos_θ, sub_eq_add_neg]

theorem integrable_of_zero {F : PrimePlace L → ℝ} (h : Confined f) (k : BddReal F) (e : ∀ ω, f (T.θ ω * z⁻¹) = 0 → F ω = 0) : Integrable F (weights D) :=
  h.2.elim fun ξ l => (integrableOn_iff_integrable_of_support_subset (s := {ω : PrimePlace L | |log ω.1 - Z.pos z| ≤ ξ}) fun ω n => by
    simpa only [pos_θ_mul_inv] using! l _ (mt (e ω) n)).1 k.integrable

theorem integrable_total (h : Confined f) (z : Z) : Integrable (fun ω => f (T.θ ω * z⁻¹)) (weights D) :=
  T.integrable_of_zero z h (h.1.comp (T.measurable_θ.mul measurable_const)) fun _ => id

theorem integrable_resp (h : Marked m) (z : Z) (y : L.SubspaceFlag) {a : PrimePlace L → ℝ} (k : Measurable a := by exact measurable_thick_comp measurable_const (measurable_const.sub (measurable_primeCast measurable_fst).log) measurable_id) :
    Integrable (fun ω => response ω.2 (a ω) (m (T.θ ω * z⁻¹)) y) (weights D) :=
  T.integrable_of_zero z h.norm ((h.1.comp (T.measurable_θ.mul measurable_const)).response (.const y) measurable_snd k) (by simp +contextual)

theorem total_nonneg (n : ∀ ζ, 0 ≤ f ζ) (z) : 0 ≤ T.total f z := integral_nonneg fun _ => n _
@[simp] theorem total_zero : T.total (fun _ => 0) z = 0 := integral_zero ..
theorem total_const_mul (c : ℝ) : T.total (fun ζ => c * f ζ) z = c * T.total f z := integral_const_mul ..
theorem total_mul_const (c : ℝ) : T.total (fun ζ => f ζ * c) z = T.total f z * c := integral_mul_const ..
theorem abs_total_le : |T.total f z| ≤ T.total (|f ·|) z := abs_integral_le_integral_abs

theorem total_add (h : Confined f) (k : Confined g) (z) : T.total (fun ζ => f ζ + g ζ) z = T.total f z + T.total g z :=
  integral_add (T.integrable_total h z) (T.integrable_total k z)

theorem total_sub (h : Confined f) (k : Confined g) (z) : T.total (fun ζ => f ζ - g ζ) z = T.total f z - T.total g z :=
  integral_sub (T.integrable_total h z) (T.integrable_total k z)

theorem total_mono (h : Confined f) (k : Confined g) (l : ∀ ζ, f ζ ≤ g ζ) (z) : T.total f z ≤ T.total g z :=
  integral_mono (T.integrable_total h z) (T.integrable_total k z) fun _ => l _

theorem total_le_weights (l : ∀ ζ, |f ζ| ≤ B) (s : ∀ ζ, f ζ ≠ 0 → Z.pos ζ ∈ Icc a b) (z) :
    T.total f z ≤ B * (weights D).real {ω | log ω.1 ∈ Icc (Z.pos z + a) (Z.pos z + b)} := by
  rw [total, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω : PrimePlace L | log ω.1 ∈ Icc (Z.pos z + a) (Z.pos z + b)})
    fun ω => not_imp_comm.1 fun n => by have := s _ n; rw [pos_θ_mul_inv] at this; grind]
  exact le_of_abs_le (norm_setIntegral_le_of_norm_le_const (E := ℝ) (weights_ne_top (S := {ω : PrimePlace L | log ω.1 ∈ Icc (Z.pos z + a) (Z.pos z + b)}) (b := Z.pos z + b) fun _ h => h.2).lt_top fun _ _ => l _)

theorem total_le (l : ∀ ζ, |f ζ| ≤ B) (p : 0 ≤ ξ) (s : ∀ ζ, f ζ ≠ 0 → |Z.pos ζ| ≤ ξ) (z) : T.total f z ≤ B * (8 * ξ + 4) :=
  (T.total_le_weights l (fun ζ n => abs_le.1 (s ζ n)) z).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((weights_Icc_le ..).trans_eq (by ring_nf))) ((abs_nonneg _).trans (l 1)))

theorem bddReal_total {z : α → Z} (h : Confined f) (k : Measurable z) : BddReal fun x => T.total f (z x) := by
  obtain ⟨⟨m, B, b⟩, ξ, s⟩ := h
  exact ⟨(show Measurable fun x : α × PrimePlace L => f (T.θ x.2 * (z x.1)⁻¹) from m.comp ((T.measurable_θ.comp measurable_snd).mul (k.comp measurable_fst).inv)).stronglyMeasurable.integral_prod_right'.measurable, _,
    fun _ => (T.abs_total_le _).trans (T.total_le (B := B) (by simpa) (abs_nonneg ξ) (fun ζ n => (s ζ (abs_ne_zero.1 n)).trans (le_abs_self ξ)) _)⟩

theorem lintegral_band_eq_lintegral_mul_window {f : Z → ℝ≥0∞} (h : Measurable f) (ξ) :
    ∫⁻ z in unitBand Z ξ, ∫⁻ ω, f (T.θ ω * z⁻¹) ∂weights D = ∫⁻ ζ, f ζ * window D 1 (ξ + Z.pos ζ) univ := by
  let S := {x : PrimePlace L × Z | log x.1.1 - Z.pos x.2 ∈ Ico ξ (ξ + 1)}
  have s : MeasurableSet S := measurableSet_Ico.preimage ((measurable_primeCast (measurable_fst.comp measurable_fst)).log.sub (Z.measurable_pos.comp measurable_snd))
  rw [lintegral_lintegral_swap (f := fun z ω => f (T.θ ω * z⁻¹)) (h.comp ((T.measurable_θ.comp measurable_snd).mul measurable_fst.inv)).aemeasurable]
  refine Eq.trans (lintegral_congr fun ω => ?_) ((lintegral_lintegral_swap (μ := weights D) (f := fun ω ζ => S.indicator (f ·.2) (ω, ζ))
    ((h.comp measurable_snd).indicator s).aemeasurable).trans (lintegral_congr fun ζ => ?_))
  · rw [← lintegral_mul_left_eq_self (μ := volume) _ (T.θ ω), ← lintegral_inv_eq_self (μ := volume), ← lintegral_indicator (band_measurableSet ..)]
    exact lintegral_congr fun z => by simp [indicator, S, unitBand, T.pos_θ]
  · rw [window_eq_restrict, Measure.restrict_apply_univ, ← lintegral_indicator_const (measurableSet_prime (log · ∈ _))]
    exact lintegral_congr fun ω => by simp only [indicator, S]; grind

theorem mean_total_le (i : Integrable f) (m : Measurable f) (n : ∀ ζ, 0 ≤ f ζ) (ξ) : ∫ z in unitBand Z ξ, T.total f z ≤ 4 * ∫ ζ, f ζ := by
  have : 0 ≤ ∫ ζ, f ζ := integral_nonneg n
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm, ENNReal.ofReal_mul this, ofReal_integral_eq_lintegral_ofReal i (.of_forall n),
    ← lintegral_mul_const _ m.ennreal_ofReal]
  refine (ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _).trans ?_))
  exact (T.lintegral_band_eq_lintegral_mul_window m.enorm ξ).trans_le (lintegral_mono fun ζ => by grw [window_one_le, enorm_of_nonneg (n ζ), ENNReal.ofReal_ofNat])

theorem avg_translate (m : Z → L.SubspaceFlag) (u : Z) (t z) : T.avg (fun ζ => m (ζ * u)) t z = T.avg m (t - Z.pos u) (u⁻¹ * z) := by
  simp only [avg, mul_inv_rev, inv_inv, mul_assoc, Z.pos_mul, Z.pos_inv]; congr 2; ring

end GaussianFoundations.SlidingFunctions.Frobenius
end
end

-- SlidingFunctions/Averages/Basic.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Frobenius
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Frobenius D Z) [T.Calculus]
  {m m' : Z → L.SubspaceFlag} {κ : Z → ℝ} {y : L.SubspaceFlag} {α : Type*} [MeasurableSpace α]

theorem bddFlags_avg {t : α → ℝ} {z : α → Z} (h : Marked m) (a : Measurable t) (b : Measurable z) : BddFlags fun x => T.avg m (t x) (z x) :=
  .of_le ((T.sqMeasurable_avg (m := fun _ : ℝ × Z => m) (h.measurable.comp measurable_snd) (fun _ => h) measurable_fst measurable_snd).comp (a.prodMk b) :)
    (fun _ => T.norm_avg_le h ..) (T.bddReal_total h.norm b)

theorem sqMeasurable_avg_comp {t : α → ℝ} {z : α → Z} (h : Marked m) (a : Measurable t) (b : Measurable z) :
    SqMeasurable fun x => T.avg m (t x) (z x) := (T.bddFlags_avg h a b).1

theorem height_avg_ne_top (h : Marked m) (t z) : (T.avg m t z).height ≠ ∞ := ne_top_of_le_ne_top (by simp) (T.height_avg_le h t z)

theorem bddReal_height_avg (h : Marked m) (t) : BddReal fun z => (T.avg m t z).height.toReal / exp (Z.pos z - t) :=
  .of_le (g := fun z => T.total (‖m ·‖) z ^ 2 / 4) (((T.bddReal_total h.norm measurable_id).pow 2).div_const 4)
    (((T.sqMeasurable_avg_comp h (measurable_const (a := t)) measurable_id).height.ennreal_toReal).div ((Z.measurable_pos.sub measurable_const).exp)) fun z => by
    rw [abs_of_nonneg (by positivity), div_le_iff₀' (exp_pos _), ← mul_div_assoc]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (T.height_avg_le h t z)

@[simp] theorem avg_zero (t z) : T.avg (fun _ => 0) t z = 0 :=
  Flag.norm_eq_zero.1 (le_antisymm (by simpa using T.norm_avg_le .zero t z) (by simp))

theorem avg_congr (h : Marked m) (h' : Marked m') (t z) (e : ∀ᵐ ω ∂weights D, m (T.θ ω * z⁻¹) = m' (T.θ ω * z⁻¹)) : T.avg m t z = T.avg m' t z :=
  d2_eq_zero.1 (le_antisymm ((T.d2_avg_le h h' t z).trans_eq (integral_eq_zero_of_ae (e.mono fun _ e => by simp [e]))) (by simp))

theorem avg_const (k : Confined κ) (p : ∀ ζ, 0 ≤ κ ζ) (n : y.In (Neutral ·)) (t z) : T.avg (fun ζ => κ ζ • y) t z = T.total κ z • y := by
  have h := k.marked (.const y)
  have q := T.total_nonneg p z
  have a := T.le_pair_avg h t z n
  have b := pow_le_pow_left₀ (Flag.norm_nonneg _) (T.norm_avg_le h t z) 2
  simp only [pair_smul_left _ _ (p _), Flag.norm_smul _ (p _), total_mul_const, pair_self] at a b
  refine eq_of_le_pair ?_
  rw [pair_smul_right _ _ q, Flag.norm_smul _ q]; nlinarith

theorem d2_avg_unit (h : Marked m) (t t' z) : d2 (T.avg m t z) (T.avg m t' z) ≤ 2 * |t' - t| * T.total (‖m ·‖) z := by
  simpa using T.d2_avg_move h h t t' z z

theorem mean_d2_avg_le (h : Marked m) (h' : Marked m') (t ξ) : ∫ z in unitBand Z ξ, d2 (T.avg m t z) (T.avg m' t z) ≤ 4 * ∫ ζ, d2 (m ζ) (m' ζ) :=
  (integral_mono ((T.bddFlags_avg h (measurable_const (a := t)) measurable_id).d2 (T.bddFlags_avg h' (measurable_const (a := t)) measurable_id)).integrable
      (T.bddReal_total (h.d2 h') measurable_id).integrable (T.d2_avg_le h h' t)).trans
    (T.mean_total_le (h.d2 h').integrable_volume (h.d2 h').measurable (by simp) ξ)

theorem two_mul_resp_le (h : Marked m) (t z) (f : y.height ≠ ∞) :
    2 * (T.resp m t z y - y.height.toReal / exp (Z.pos z - t)) - ‖y‖ ^ 2 ≤ ‖T.avg m t z‖ ^ 2 - d2 (T.avg m t z) y ^ 2 := by
  linarith [T.resp_le h t z f, d2_sq (T.avg m t z) y]

theorem avg_further (h : Marked m) (h' : Marked m') (t z) (d : ∀ ζ, m ζ = 0 ∨ m' ζ = 0) :
    ‖T.avg (fun ζ => m ζ + m' ζ) t z‖ ^ 2 - ‖T.avg m t z‖ ^ 2 - 2 * T.resp m' t z (T.avg m t z) ∈ Icc 0 (T.total (‖m' ·‖) z ^ 2) := by
  have e (y) : T.resp (fun ζ => m ζ + m' ζ) t z y = T.resp m t z y + T.resp m' t z y := Eq.trans
    (integral_congr_ae (.of_forall fun ω => by rcases d (T.θ ω * z⁻¹) with e | e <;> simp [e]))
    (integral_add (T.integrable_resp h z y) (T.integrable_resp h' z y))
  simpa [e, d2_comm (m _)] using Icc_subset_Icc_left (sq_nonneg _) (T.avg_rise h (h.add h') t z)

end GaussianFoundations.SlidingFunctions.Frobenius
end
end

-- SlidingFunctions/Averages/Existence.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
end GaussianFoundations.SlidingFunctions.Averages
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Places Filter Topology RampLaws
open Motives.Averages (gain IsGain IsSteps rampLength_eq)
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] {α : Type} [MeasurableSpace α] {y z : α → L.SubspaceFlag} {a c : α → ℝ}

theorem GaussianFoundations.SlidingFunctions.Averages.sqMeasurable_step (z : L.SubspaceFlag) : SqMeasurable fun t => ind (z t) := by
  refine stronglyMeasurable_of_tendsto atTop (f := fun (N : ℝ) t => Sq.mk (ind (z (⌊N * t⌋ / N))))
    (fun N => (SqMeasurable.of_countable fun n : ℤ => ind (z (n / N))).comp (measurable_const_mul N).floor) (tendsto_pi_nhds.2 fun x => ?_)
  have l : ∀ᶠ N : ℝ in atTop, ⌊N * x⌋ / N ∈ Icc (x - 1 / N) x := (eventually_gt_atTop 0).mono fun N p =>
    ⟨by field_simp; linarith [Int.lt_floor_add_one (x * N)], (div_le_iff₀' p).2 (Int.floor_le _)⟩
  have t := (z.tendsto_left x).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_id.const_div_atTop 1).const_sub x) tendsto_const_nhds (l.mono fun _ => And.left) (l.mono fun _ => And.right), l.mono fun _ => And.right⟩)
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa using (tendsto_iff_dist_tendsto_zero.1 t).sqrt)

theorem GaussianFoundations.SlidingFunctions.Averages.bddReal_excess (h : BddFlags y) (k : BddFlags z) (j : BddReal c) : BddReal fun x => excess (y x) (z x) (c x) :=
  ((h.dist k).add j.abs).of_le (h.1.excess k.1 j.1) fun x => by
    have i := ((memLp_sub (y x) (z x)).integrable one_le_two).abs
    exact (norm_integral_le_of_norm_le (G := ℝ) (i.fun_add (integrable_const |c x|)) (.of_forall fun x => by rw [Real.norm_eq_abs]; clear * -; grind)).trans_eq
      (by rw [integral_add i (integrable_const _)]; simp [dist_def])

theorem GaussianFoundations.SlidingFunctions.Averages.bddReal_spread (h : BddFlags y) (k : ℝ) : BddReal fun x => spread (y x) k := (bddReal_excess h (.const 0) (.const k)).add (bddReal_excess (.const 0) h (.const k))

theorem GaussianFoundations.SlidingFunctions.Averages.integrates_spread (y : L.SubspaceFlag) : Integrates (fun t => spread y |t|) (‖y‖ ^ 2) := by
  have i := (d2_sq_eq_excess y 0).1.integrable_indicator measurableSet_Ioi
  refine ⟨(i.add i.comp_neg).congr ((volume.ae_ne 0).mono fun t n => ?_), by rw [integral_comp_abs, ← d2_zero, (d2_sq_eq_excess y 0).2]; rfl⟩
  obtain h | h := n.lt_or_gt <;> simp [h, h.le, spread, abs_of_pos, abs_of_neg]

theorem GaussianFoundations.SlidingFunctions.Averages.summable_integral_spread (μ : Measure α) [IsFiniteMeasure μ] (h : BddFlags y) {ε : ℝ} (p : 0 < ε) :
    Summable fun n : ℕ => ∫ x, spread (y x) (ε * n) ∂μ := by
  refine (summable_nat_add_iff 1).1 (summable_of_sum_range_le (c := ∫ x, ε⁻¹ * (d2 (y x) 0 ^ 2 / 2) ∂μ)
    (fun _ => integral_nonneg fun _ => spread_nonneg ..) fun n => ?_)
  rw [← integral_finsetSum _ fun _ _ => (bddReal_spread h _).integrable]
  refine integral_mono (integrable_finsetSum _ fun _ _ => (bddReal_spread h _).integrable) ((BddReal.const ε⁻¹).mul (((h.d2 (.const 0)).pow 2).div_const 2)).integrable fun x => ?_
  have := ((((antitone_excess (y x) 0).add (antitone_excess 0 (y x))).comp_monotone (monotone_mul_left_of_nonneg p.le)).antitoneOn _).sum_le_integral (x₀ := 0) (a := n)
  simp only [zero_add, Function.comp] at this
  refine this.trans ((intervalIntegral.integral_comp_mul_left (spread (y x)) p.ne').trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [mul_zero, intervalIntegral.integral_of_le (by positivity), (d2_sq_eq_excess _ _).2, mul_div_cancel_left₀ _ two_ne_zero]
  exact setIntegral_mono_set (d2_sq_eq_excess _ _).1 (.of_forall (spread_nonneg _)) (.of_forall fun _ h => h.1)

variable [Sheaves L] [Places L]

theorem GaussianFoundations.SlidingFunctions.Averages.bddReal_sumRampPairing {v : α → L.Place} (h : BddFlags y) (k : BddFlags z) (j : BddReal c) (hv : Measurable v) (ha : Measurable a) (X) :
    BddReal fun x => sumRampPairing (v x) (a x) (c x) (y x) (z x) X := by
  refine .of_le (g := fun x => |c x| * rk X + (spread (y x) 0 + spread (z x) 0)) ((j.abs.mul (.const _)).add ((bddReal_spread h 0).add (bddReal_spread k 0))) (h.1.measurable_apply₂ k.1
    (fun x y z => sumRampPairing (v x) (a x) (c x) y z X) (fun _ _ => measurable_sumRampPairing _ _ _ hv ha j.1) (fun _ => 1) fun x y z y' z' => ?_)
    fun x => by simpa [sumRampPairing_bot] using abs_sumRampPairing_sub (v x) _ (c x) (y x) (z x) (bot_le (a := X)) 0
  refine le_of_limits ((tendsto_sumRampPairing ..).sub (tendsto_sumRampPairing ..)) tendsto_const_nhds fun N _ => (le_of_abs_le (abs_meanOn_sub_le_dist ..)).trans ?_
  have s (a b c d : (Loc (v x) N).SubspaceFlag) := (integrates_dist (a ⊔ b) (c ⊔ d)).le ((integrates_dist a c).add (integrates_dist b d)) fun _ => dist_sup_sup ..
  grw [sumFlag, sumFlag, s, dist_ramp_ramp_le, dist_ramp_ramp_le]; simpa using add_le_add (dist_le_d2 y y') (dist_le_d2 z z')

variable (D : PrimeDivisors L Nat.Primes) {w : Nat.Primes →₀ ℝ} {s : ℝ} {m m' : PrimePlace L → L.SubspaceFlag} {c : PrimePlace L → ℝ} {X : L.Sub Unit} {z : L.SubspaceFlag}
  (h : Loaded w s m)
include h

theorem GaussianFoundations.SlidingFunctions.Loaded.of_marks (k : BddFlags m') : Loaded w s m' := ⟨h.nonneg, h.pos, k⟩

theorem GaussianFoundations.SlidingFunctions.Averages.integrable_gain (z : L.SubspaceFlag) : Integrable (fun ω => response ω.2 (markOrder D w s ω) (m ω) z) (loads D w) :=
  (h.marks.response (.const z) measurable_snd (measurable_markOrder s)).integrable

theorem GaussianFoundations.SlidingFunctions.Averages.markedDeg_eq (x : Bdl X) : markedDeg D w s m X = s * gain D w s m (ind X) - ht X := by
  rw [markedDeg, gain, integral_loads h.nonneg le_rfl (integrable_gain D h _), Finset.mul_sum]
  refine congrArg (· - _) (Finset.sum_congr rfl fun p n => ?_)
  rw [← mul_assoc, ← integral_const_mul]
  exact integral_congr_ae ((ae_liesOver D p).mono fun v o => rampLength_eq o (mul_pos h.pos ((h.nonneg p).lt_of_ne' (by simpa using n))) x _)

theorem GaussianFoundations.SlidingFunctions.Averages.integrable_sumRampPairing (k : BddFlags m') (j : BddReal c) (X) :
    Integrable (fun ω => sumRampPairing ω.2 (markOrder D w s ω) (c ω) (m ω) (m' ω) X) (loads D w) :=
  (bddReal_sumRampPairing h.marks k j measurable_snd (measurable_markOrder s) X).integrable

theorem GaussianFoundations.SlidingFunctions.Averages.isGain_sum (k : BddFlags m') (j : BddReal c) : IsGain s fun X => ∫ ω, sumRampPairing ω.2 (markOrder D w s ω) (c ω) (m ω) (m' ω) X ∂loads D w := by
  have I := integrable_sumRampPairing D h k j
  have q := h.pos
  refine ⟨q, by simp [sumRampPairing_bot], fun {X Z} x z => ?_, ?_⟩
  · obtain ⟨δ, a, -, b, e⟩ := (cost_lengthBound_sup x z).exists_loss D
    have d : Integrable (fun ω : PrimePlace L => δ ω.1 ω.2 / (s * w ω.1)) (loads D w) := integrable_loads.2 fun p _ => (a p).div_const (s * w p)
    have l := integral_mono_ae ((I X).add (I Z)) (((I (X ⊔ Z)).add (I (X ⊓ Z))).add d) <| ae_loads.2 fun p n => by
      filter_upwards [e p, ae_liesOver D p] with v e ⟨o, _⟩
      refine sumRampPairing_supermodular _ _ _ _ (mul_pos (mul_pos q n) o) fun N r => ?_
      specialize e _ (div_pos r o)
      rw [div_mul_cancel₀ _ o.ne'] at e
      dsimp only [markOrder]; grw [← e]; field_simp; rfl
    have r : ∫ ω, δ ω.1 ω.2 / (s * w ω.1) ∂loads D w = (∑ p ∈ w.support, ∫ v, δ p v ∂placesOver D p) / s := by
      rw [integral_loads h.nonneg le_rfl d, Finset.sum_div]
      exact Finset.sum_congr rfl fun p n => by have := Finsupp.mem_support_iff.1 n; simp only [integral_div]; field_simp
    rw [integral_add' ((I _).add (I _)) d, integral_add' (I _) (I _), integral_add' (I _) (I _), r] at l
    grw [b] at l; simp only [sub_div, add_div] at l; linarith
  · obtain ⟨ε, p, l⟩ := exists_pos_mul_lt one_pos ((loads D w).real univ)
    refine ⟨⌈∫ ω, |c ω| ∂loads D w⌉₊, _, (summable_integral_spread (loads D w) h.marks p).add (summable_integral_spread (loads D w) k p), fun n X Z le => ?_⟩
    have u : Integrable (fun ω => (ε * n + |c ω|) * (rk Z - rk X)) (loads D w) := ((BddReal.const (ε * n)).add j.abs |>.mul (.const (rk Z - rk X))).integrable
    have J {m : PrimePlace L → L.SubspaceFlag} (k : BddFlags m) := (bddReal_spread k (ε * n)).integrable (μ := loads D w)
    rw [← integral_sub (I Z) (I X), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (u.add ((J h.marks).add (J k))) (.of_forall fun _ => by exact abs_sumRampPairing_sub _ _ _ _ _ le _)).trans ?_
    rw [integral_add' u ((J h.marks).add (J k)), integral_add' (J h.marks) (J k), integral_mul_const, integral_add (integrable_const _) j.abs.integrable,
      integral_const, smul_eq_mul, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_left (by simp) l.le) (Nat.le_ceil _)) (sub_nonneg.2 (rk_mono le))) le_rfl

theorem GaussianFoundations.SlidingFunctions.Averages.isGain : IsGain s fun X => gain D w s m (ind X) := by simpa only [sumRampPairing_self, gain] using isGain_sum D h h.marks (.const 0)

theorem GaussianFoundations.SlidingFunctions.Averages.steps_iff {Y : L.SubspaceFlag} : (∀ t, Bdl (Y t) ∧ ∀ X, Bdl X → markedDeg D w s m X - s * t * rk X ≤ markedDeg D w s m (Y t) - s * t * rk (Y t)) ↔
    Y = (isGain D h).flag := by
  refine Iff.trans ?_ ⟨(isGain D h).eq_flag, fun e => e ▸ (isGain D h).isSteps⟩
  refine forall_congr' fun t => and_congr_right fun b => forall₂_congr fun X x => Iff.trans ?_ (mul_le_mul_iff_right₀ h.pos)
  simp only [markedDeg_eq D h x, markedDeg_eq D h b, mul_sub, mul_div_cancel₀ _ h.pos.ne', mul_assoc]

theorem GaussianFoundations.SlidingFunctions.Averages.average_eq : average D w s m = (isGain D h).flag := by
  unfold Motives.average; simp only [steps_iff D h]; exact Classical.epsilon_singleton _

theorem GaussianFoundations.SlidingFunctions.Averages.isSteps : IsSteps s (fun X => gain D w s m (ind X)) (average D w s m) := average_eq D h ▸ (isGain D h).isSteps

theorem GaussianFoundations.SlidingFunctions.Averages.average_eq_of {Y : L.SubspaceFlag} (k : IsSteps s (fun X => gain D w s m (ind X)) Y) : average D w s m = Y :=
  (average_eq D h).trans ((isGain D h).eq_flag k).symm

theorem GaussianFoundations.SlidingFunctions.Averages.mean_eq : (average D w s m).mean = ∫ ω, (m ω).mean ∂loads D w := by rw [average_eq D h, IsGain.mean_flag]; simp [gain]

theorem GaussianFoundations.SlidingFunctions.Averages.integrates_gain (z : L.SubspaceFlag) :
    Integrates (fun t => gain D w s m (ind (z t)) - if t ≤ 0 then (average D w s m).mean else 0) (gain D w s m z) := by
  have k := h.marks
  have b : Measurable fun x : PrimePlace L × ℝ => response x.1.2 (markOrder D w s x.1) (m x.1) (ind (z x.2)) - if x.2 ≤ 0 then (m x.1).mean else 0 :=
    ((k.1.comp measurable_fst).response ((sqMeasurable_step z).comp measurable_snd) (measurable_snd.comp measurable_fst) ((measurable_markOrder s).comp measurable_fst)).sub
      (.ite (measurable_snd measurableSet_Iic) (k.1.mean.comp measurable_fst) measurable_const)
  have j (ω : PrimePlace L) := integrates_rampPairing ω.2 (markOrder D w s ω) (m ω) z
  have i := (integrable_prod_iff (μ := loads D w) (ν := volume) b.aestronglyMeasurable).2 ⟨.of_forall fun ω => (j ω).integrable,
    (BddReal.integrable (f := fun ω => pair z z + (‖m ω‖ ^ 2 + ‖m ω‖ ^ 2)) ((BddReal.const (pair z z)).add ((k.norm.pow 2).add (k.norm.pow 2)))).mono' b.aestronglyMeasurable.norm.integral_prod_right' <|
      .of_forall fun ω => Integrates.abs_le_of_le ⟨(j ω).integrable.norm, rfl⟩
        ((integrates_pair z z).add ((integrates_spread (m ω)).add (integrates_spread (m ω)))) fun t => by
          have k {X Z} (l : X ≤ Z) := abs_sumRampPairing_sub ω.2 (markOrder D w s ω) 0 (m ω) (m ω) l |t|
          simp only [sumRampPairing_self] at k
          rw [meanOn_apply_eq_mul_rk_add_excess]; split_ifs with h
          · refine le_trans (by simp [abs_sub_comm]) ((k (le_top (a := z t))).trans (add_le_add ?_ le_rfl))
            have := excess_swap z 0 t
            simp [abs_of_nonpos h] at this ⊢; linarith [excess_nonneg 0 z (-t)]
          · exact le_trans (by simp [← sumRampPairing_self _ _ _ ⊥, sumRampPairing_bot]) ((k (bot_le (a := z t))).trans (by simp [abs_of_pos (not_le.1 h)]))⟩
  refine Integrates.congr ⟨i.integral_prod_right, (integral_prod_symm _ i).symm.trans (integral_prod _ i)⟩ (fun t => ?_) (integral_congr_ae (.of_forall fun ω => (j ω).eq))
  dsimp only; split_ifs
  · rw [integral_sub (integrable_gain D h _) k.mean.integrable, mean_eq D h, gain]
  · simp [gain]

theorem GaussianFoundations.SlidingFunctions.Averages.gain_le (f : z.height ≠ ∞) : gain D w s m z ≤ pair (average D w s m) z + z.height.toReal / s := by
  have i := (integrates_pair (average D w s m) z).add ((integrates_ht f).mul s⁻¹)
  rw [div_eq_inv_mul, ← i.eq, ← (integrates_gain D h z).eq]
  refine integral_mono_ae (integrates_gain D h z).integrable i.integrable ((ae_finiteHeight f).mono fun t b => ?_)
  have := (isGain D h).le_meanOn b
  rw [← average_eq D h, div_eq_inv_mul] at this; dsimp only; linarith

theorem GaussianFoundations.SlidingFunctions.Averages.gain_average : (average D w s m).height ≠ ∞ ∧
    gain D w s m (average D w s m) = ‖average D w s m‖ ^ 2 + (average D w s m).height.toReal / s := by
  have b (t) := (isSteps D h t).1
  have i := (((integrates_gain D h (average D w s m)).sub (integrates_pair (average D w s m) (average D w s m))).mul s).congr (g := fun t => ht (average D w s m t))
    (fun t => by rw [average_eq D h, (isGain D h).meanOn_step t]; simp [mul_div_cancel₀ _ h.pos.ne']) rfl
  have f : (average D w s m).height ≠ ∞ := by simpa only [Flag.height, eht_eq_ofReal_of_finiteHeight (b _)] using i.integrable.lintegral_lt_top.ne
  exact ⟨f, by simp [(integrates_ht f).unique i fun _ => rfl, h.pos.ne']⟩

end
end
end

-- SlidingFunctions/Averages/Laws.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Places Filter Topology RampLaws
open Motives.Averages (gain IsGain rampExcess_mem)
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) {w w' : Nat.Primes →₀ ℝ} {s s' : ℝ} {p : Nat.Primes}
  {m m' : PrimePlace L → L.SubspaceFlag} {c : PrimePlace L → ℝ} {z R : L.SubspaceFlag} (h : Loaded w s m)
include h

theorem le_pair (n : z.In (Neutral ·)) : ∫ ω, pair (m ω) z ∂loads D w ≤ pair (average D w s m) z :=
  (integral_mono (h.marks.pair (.const z)).integrable (integrable_gain D h z) fun _ => pair_le_rampPairing ..).trans <| by
    simpa [height_eq_zero.2 n, gain] using gain_le (z := z) D h

theorem gain_le_mul (z) : gain D w s m z ≤ (∫ ω, ‖m ω‖ ∂loads D w) * ‖z‖ := by
  rw [← integral_mul_const]
  exact integral_mono (integrable_gain D h _) (h.marks.norm.integrable.mul_const _) fun _ => le_of_abs_le (abs_rampPairing_le ..)

theorem norm_le : ‖average D w s m‖ ≤ ∫ ω, ‖m ω‖ ∂loads D w := by
  have : 0 ≤ ∫ ω, ‖m ω‖ ∂loads D w := integral_nonneg fun _ => Flag.norm_nonneg _
  nlinarith [(gain_average D h).2.ge.trans (gain_le_mul D h _), div_nonneg (average D w s m).height.toReal_nonneg h.pos.le]

theorem height_le : (average D w s m).height ≤ .ofReal (s * (∫ ω, ‖m ω‖ ∂loads D w) ^ 2 / 4) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (gain_average D h).1 (by have := h.pos; positivity), mul_div_assoc, ← div_le_iff₀' h.pos]
  linarith [(gain_average D h).2.ge.trans (gain_le_mul D h _), sq_nonneg (2 * ‖average D w s m‖ - ∫ ω, ‖m ω‖ ∂loads D w)]

theorem gain_four (k : BddFlags m') (Y Y') :
    gain D w s m Y - gain D w s m' Y - gain D w s m Y' + gain D w s m' Y' ≤ (∫ ω, d2 (m ω) (m' ω) ∂loads D w) * d2 Y Y' := by
  have i := integrable_gain D h
  have j := integrable_gain D (h.of_marks k)
  have c := integral_mono ((((i Y).sub (j Y)).sub (i Y')).add (j Y')) ((h.marks.d2 k).integrable.mul_const (d2 Y Y'))
    fun _ => (le_of_abs_le (response_four_point ..)).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp))
  rwa [integral_add' (((i Y).sub (j Y)).sub (i Y')) (j Y'), integral_sub' ((i Y).sub (j Y)) (i Y'), integral_sub' (i Y) (j Y), integral_mul_const] at c

theorem le_rise (k : BddFlags m') : d2 (average D w s m) (average D w s m') ^ 2 ≤
    ‖average D w s m'‖ ^ 2 - ‖average D w s m‖ ^ 2 - 2 * (gain D w s m' (average D w s m) - gain D w s m (average D w s m)) := by
  linarith [(gain_average D h).2, gain_le D (h.of_marks k) (gain_average D h).1, d2_sq (average D w s m) (average D w s m'),
    Flag.pair_comm (average D w s m) (average D w s m')]

theorem rise_le (k : BddFlags m') : ‖average D w s m'‖ ^ 2 - ‖average D w s m‖ ^ 2 - 2 * (gain D w s m' (average D w s m) - gain D w s m (average D w s m)) ≤
    (∫ ω, d2 (m ω) (m' ω) ∂loads D w) ^ 2 - ((∫ ω, d2 (m ω) (m' ω) ∂loads D w) - d2 (average D w s m) (average D w s m')) ^ 2 := by
  have := le_rise D (h.of_marks k) h.marks
  rw [d2_comm] at this; linarith [gain_four D h k (average D w s m) (average D w s m')]

theorem d2_le (k : BddFlags m') : d2 (average D w s m) (average D w s m') ≤ ∫ ω, d2 (m ω) (m' ω) ∂loads D w := by
  have n : 0 ≤ ∫ ω, d2 (m ω) (m' ω) ∂loads D w := integral_nonneg fun _ => by simp
  nlinarith [(le_rise D h k).trans (rise_le D h k)]

theorem excess_le (k : BddFlags m') (j : BddReal c) :
    excess (average D w s m) (average D w s m') (∫ ω, c ω ∂loads D w) ≤ ∫ ω, excess (m ω) (m' ω) (c ω) ∂loads D w := by
  have h' := h.of_marks k
  have I := integrable_sumRampPairing D h k j
  have i := j.integrable (μ := loads D w)
  have a := (isGain D h).shift_le (c := 0) (isGain_sum D h k j) fun X Z l => by
    have g := integrable_gain D h
    rw [zero_mul, add_zero, gain, gain, ← integral_sub (g _) (g _), ← integral_sub (I _) (I _)]
    exact integral_mono ((g _).sub (g _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).1
  have b := (isGain D h').shift_le (c := ∫ ω, c ω ∂loads D w) (isGain_sum D h k j) fun X Z l => by
    have g := integrable_gain D h'
    rw [gain, gain, ← integral_sub' (g _) (g _), ← integral_sub (I _) (I _), ← integral_mul_const, ← integral_add ((g _).sub (g _)) (i.mul_const _)]
    exact integral_mono (((g _).sub (g _)).add (i.mul_const _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).2
  have l := mean_mono (sup_le a b)
  rw [shift_zero, ← average_eq D h, ← average_eq D h', mean_sup_shift, IsGain.mean_flag, mean_eq D h'] at l
  have e := bddReal_excess h.marks k j
  replace l := l.trans (integral_mono (I _) ((k.mean.add j).add e).integrable fun _ => (sumRampPairing_top ..).trans_le (add_le_add le_rfl (rampExcess_mem ..).2))
  rw [integral_add (k.mean.add j).integrable e.integrable, integral_add k.mean.integrable i] at l
  simpa using l

theorem map_eq {f : Flag.Map (L.Sub Unit) (L.Sub Unit)} (e : f.IsSpec) (onto : Function.Surjective f) (b : ∀ X, Bdl (f X) ↔ Bdl X)
    (k : ∀ X, Bdl X → ht (f X) = ht X) (r : ∀ v a (y z : L.SubspaceFlag), response v a (y.map f) (z.map f) = response v a y z) :
    average D w s (fun ω => (m ω).map f) = (average D w s m).map f := by
  refine average_eq_of D (h.of_marks ⟨((continuous_flagMap f e).comp_stronglyMeasurable h.marks.1 :), by simpa only [e.norm] using h.marks.2⟩) fun t => ?_
  obtain ⟨y, l⟩ := isSteps D h t
  refine ⟨(b _).2 y, onto.forall.2 fun X x => ?_⟩
  rw [b] at x
  simpa only [gain, map_apply, ← map_ind, r, k _ x, k _ y, e.rk_eq] using l X x

theorem perm_eq (g) : average D w s (fun ω => (m ω).map (.ofEmb (perm g))) = (average D w s m).map (.ofEmb (perm g)) :=
  map_eq D h (Map.isEmb_ofEmb _).toIsSpec (fun X => ⟨perm g⁻¹ X, by simp⟩) (by simp) (fun _ => ht_perm g) fun v a => rampPairing_perm v a g

theorem on_of {S} (o : ∀ ω, (m ω).In (On S ·)) : (average D w s m).In (On S ·) := fun t => by
  obtain ⟨A, a, n, d⟩ := (StronglyMeasurable.isSeparable_range h.marks.1).exists_countable_dense_subset
  choose! T l c i using fun y (k : y ∈ A) => In.exists_countable (y := y.1) (S := S) (by obtain ⟨ω, rfl⟩ := a k; exact o ω)
  refine ⟨_, iUnion₂_subset l, n.biUnion c, fun g e => ?_⟩
  have k (ω) : (m ω).map (.ofEmb (perm g)) = m ω := congrArg Sq.val <|
    EqOn.closure (fun y k => Sq.ext ((i y k).perm_eq fun x m => e x (mem_biUnion k m))) (continuous_flagMap _ (Map.isEmb_ofEmb (perm g)).toIsSpec) continuous_id (d ⟨ω, rfl⟩)
  simpa [k] using DFunLike.congr_fun (perm_eq D h g).symm t

theorem smul_eq_smul (k : Loaded w' s' m') (e : ∀ ω, (s * w ω.1) • m ω = (s' * w' ω.1) • m' ω) : average D w' s' m' = (s / s') • average D w s m := by
  classical
  have p := h.pos; have q := k.pos
  have f {w s m S} (h : Loaded w s m) (l : w.support ⊆ S) (z) :
      s * gain D w s m z = ∑ p ∈ S, ∫ v, response v (D.ord p v) ((s * w p) • m (p, v)) z ∂placesOver D p := by
    rw [gain, integral_loads h.nonneg l (integrable_gain D h _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae ((ae_liesOver D p).mono fun v o => (rampPairing_smul_left v _ _ o.pos (mul_nonneg h.pos.le (h.nonneg p))).symm)
  have g (z) : gain D w' s' m' z = s * gain D w s m z / s' := by
    rw [eq_div_iff q.ne', mul_comm, f h (Finset.subset_union_left (s₂ := w'.support)), f k (Finset.subset_union_right (s₁ := w.support))]
    simp only [Prod.forall.1 e]
  refine average_eq_of D k fun t => ?_
  rw [Flag.smul_apply _ (div_pos p q)]
  refine (isSteps D h _).imp_right fun l X x => ?_
  simp only [g]; generalize average D w s m _ = Z at l ⊢
  convert mul_le_mul_of_nonneg_left (l X x) (div_pos p q).le using 1 <;> field_simp

theorem congr_loads (k : ∀ p, 0 ≤ w' p) (e : ∀ ω, m ω ≠ 0 → w ω.1 = w' ω.1) : average D w' s m = average D w s m := by
  simpa [h.pos.ne'] using smul_eq_smul D h ⟨k, h.pos, h.marks⟩ fun ω => by by_cases x : m ω = 0 <;> simp [x, e]

theorem d2_add_smul_le (n : R.In (Neutral ·)) (l : ∀ ω, 0 ≤ pair (m ω) R) (i : BddReal c) (p : ∀ ω, 0 ≤ c ω) {ε : ℝ} (e : ∫ ω, c ω ∂loads D w = ε) :
    d2 (average D w s fun ω => m ω + c ω • R) (average D w s m + ε • R) ≤ √(2 * ε * pair (average D w s m) R) := by
  have k := h.marks.add ((BddFlags.const R).smul i)
  have q : 0 ≤ ε := e ▸ integral_nonneg p
  have a := pow_le_pow_left₀ (d2_nonneg ..) (d2_le D (h.of_marks k) h.marks) 2
  have b := (integral_mono (i.integrable.mul_const (‖R‖ ^ 2)) (k.pair (.const R)).integrable fun ω => le_trans
    (by rw [pair_smul_left _ _ (p ω), pair_self]; linarith [l ω]) (le_pair_add_left (m ω) (c ω • R) R)).trans (le_pair D (h.of_marks k) n)
  simp only [d2_add_self, Flag.norm_smul _ (p _), integral_mul_const, e] at a b
  refine Real.le_sqrt_of_sq_le ((d2_add_sq_le ..).trans ?_)
  rw [Flag.norm_smul _ q, pair_smul_right _ _ q, pair_smul_right _ _ q]; nlinarith

theorem unmarked_le_load (n : R.In (Neutral ·)) (l : ∀ ω, 0 ≤ pair (m ω) R) (u : ∀ v, m (p, v) = 0) {Δ ε : ℝ} (d : 0 < Δ) (e : 0 < ε) :
    ∫ v, response v (Δ * D.ord p v) (average D w s m) R ∂placesOver D p ≤
      pair (average D w s m) R + √(2 * ε * pair (average D w s m) R) / ε * ‖average D w s m‖ + ε * s / Δ / 2 * ‖R‖ ^ 2 := by
  classical
  wlog o : w p = ε generalizing w
  · have k (q) : 0 ≤ w.update p ε q := by rw [Finsupp.update_apply]; split_ifs; exacts [e.le, h.nonneg q]
    rw [← congr_loads D h k fun ω n => by rw [Finsupp.update_apply]; grind]; exact this ⟨k, h.pos, h.marks⟩ (by simp)
  have one {f : PrimePlace L → ℝ} (i : Integrable f (loads D w)) (x : ∀ q ≠ p, ∀ v, f (q, v) = 0) : ∫ ω, f ω ∂loads D w = ε * ∫ v, f (p, v) ∂placesOver D p := by
    rw [integral_loads h.nonneg le_rfl i, Finset.sum_eq_single p (by simp +contextual [x]) (by simp +contextual), o]
  have i : BddReal fun ω : PrimePlace L => if ω.1 = p then (1 : ℝ) else 0 :=
    BddReal.comp (f := fun q => if q = p then 1 else 0) ⟨.of_discrete, 1, by grind⟩ measurable_fst
  have a := d2_add_smul_le D h n l i (fun _ => by positivity) (ε := ε) (by simpa using one i.integrable (by simp +contextual))
  have k := h.of_marks (h.marks.add ((BddFlags.const R).smul i))
  have b := sub_le_sub (gain_le D k (gain_average D h).1) (gain_average D h).2.ge
  rw [gain, gain, ← integral_sub' (integrable_gain D k _) (integrable_gain D h _), one ((integrable_gain D k _).sub (integrable_gain D h _)) (by simp +contextual)] at b
  generalize average D w s (fun ω => _ + _) = Y' at a b
  generalize average D w s m = Y at a b ⊢
  have c := (le_of_abs_le (abs_pair_sub_le Y' (Y + ε • R) Y)).trans (mul_le_mul_of_nonneg_right a Y.norm_nonneg)
  rw [pair_add_self, pair_smul_right _ _ e.le] at c
  have j (c : ℝ) (y z : L.SubspaceFlag) : Integrable (fun v => response v (c * D.ord p v) y z) (placesOver D p) :=
    .of_bound (measurable_id.response ((measurable_order _).const_mul c)).aestronglyMeasurable _ (.of_forall fun _ => abs_rampPairing_le ..)
  have x := integral_mono_ae (j Δ Y R) ((j (s * ε) R Y).add (integrable_const (ε * s / Δ / 2 * ‖R‖ ^ 2))) <| (ae_ord_pos D p).mono fun v q =>
    (rampPairing_exchange v Y R (mul_pos d q) (div_pos (mul_pos e h.pos) d)).trans_eq (by simp only [Pi.add_apply]; congr 2; field_simp)
  rw [integral_add' (j ..) (integrable_const _), integral_const] at x
  simp only [markOrder, Pi.sub_apply, u, o, zero_add, ite_true, Flag.one_smul, rampPairing_zero_left, sub_zero] at b
  refine x.trans (add_le_add (le_of_mul_le_mul_left ?_ e) (by simp))
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ e.ne']; linarith

theorem unmarked_le (n : R.In (Neutral ·)) (l : ∀ ω, 0 ≤ pair (m ω) R) (u : ∀ v, m (p, v) = 0) {Δ η : ℝ} (d : 0 < Δ)
    (e : pair (average D w s m) R ≤ η) : ∫ v, response v (Δ * D.ord p v) (average D w s m) R ∂placesOver D p ≤
      η + 2 * √(√η) * ‖average D w s m‖ + √η * ‖R‖ ^ 2 * (s / Δ) := by
  have c : Continuous fun η => η + 2 * √(√η) * ‖average D w s m‖ + √η * ‖R‖ ^ 2 * (s / Δ) := by fun_prop
  refine ge_of_tendsto (c.continuousWithinAt (s := Ioi η)) (eventually_nhdsWithin_of_forall fun t (k : η < t) => ?_)
  have q : 0 < t := by linarith [(integral_nonneg l).trans (le_pair D h n)]
  have e := e.trans k.le
  refine (unmarked_le_load D h n l u d (Real.sqrt_pos.2 q)).trans (add_le_add (add_le_add e (mul_le_mul_of_nonneg_right ?_ (by simp))) ?_)
  · rw [div_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt q.le, Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_pos.2 q]
  · have : 0 ≤ √t * ‖R‖ ^ 2 * (s / Δ) := by have := h.pos; positivity
    exact le_of_eq_of_le (by ring) (half_le_self this)

end GaussianFoundations.SlidingFunctions.Averages
end
end

-- SlidingFunctions/Averages/Flatness.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
end GaussianFoundations.SlidingFunctions.Averages
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Places Filter Topology RampLaws
open Motives.Averages (gain)
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] {C : Set L.SubspaceFlag} {y y' ϱ : L.SubspaceFlag}

theorem GaussianFoundations.SlidingFunctions.Averages.exists_samples {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : α → L.SubspaceFlag} (h : BddFlags m) (μ : Measure β) [IsFiniteMeasure μ]
    {θ : β → α} (k : Measurable θ) : ∃ g : ℕ → SimpleFunc α α, Tendsto (fun n => ∫ x, d2 (m (g n (θ x))) (m (θ x)) ∂μ) atTop (𝓝 0) := by
  cases isEmpty_or_nonempty α
  · have := θ.isEmpty; exact ⟨fun _ => .ofIsEmpty, by simp [integral_of_isEmpty]⟩
  borelize (Sq (L.Sub Unit))
  have := (StronglyMeasurable.isSeparable_range h.1).separableSpace
  let f x := Sq.mk (m x)
  have o := mem_range_self (f := f) Classical.ofNonempty
  obtain ⟨B, b⟩ := h.2
  refine ⟨fun n => (SimpleFunc.approxOn f (StronglyMeasurable.measurable h.1) _ _ o n).map f.invFun, ?_⟩
  rw [← integral_zero (μ := μ) β ℝ]
  refine tendsto_integral_of_dominated_convergence (fun _ => B + B) (fun n => ((h.1.comp ((SimpleFunc.measurable _).comp k)).d2 (h.1.comp k)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun x => (abs_of_nonneg (d2_nonneg ..)).trans_le ((d2_le_norm_add ..).trans (add_le_add (b _) (b _))))
    (.of_forall fun x => converges_iff.2 ?_)
  exact (SimpleFunc.tendsto_approxOn (StronglyMeasurable.measurable h.1) o (subset_closure (mem_range_self (θ x)))).congr fun n =>
    (Function.invFun_eq (SimpleFunc.approxOn_mem _ o n _)).symm

theorem GaussianFoundations.SlidingFunctions.IsFlatCone.exists_sum (c : IsFlatCone C) {ι : Type*} {y : ι → L.SubspaceFlag} (h : ∀ i, y i ∈ C) {a : ι → ℝ} (p : ∀ i, 0 ≤ a i)
    (I : Finset ι) : ∃ x ∈ C, ∀ u ∈ C, pair x u = ∑ i ∈ I, a i * pair (y i) u := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨0, c.zero, by simp⟩
  | cons i I _ ih =>
    obtain ⟨x, k, e⟩ := ih
    exact ⟨_, c.add (c.smul (p i) (h i)) k, fun u j => by rw [c.pair_add j (c.smul (p i) (h i)) k, pair_smul_left _ _ (p i), e u j, Finset.sum_cons]⟩

variable [Sheaves L] [Places L]

theorem GaussianFoundations.SlidingFunctions.Averages.response_add_pair_le_response_add (v : L.Place) (a z) (h : y.In (Neutral ·)) (k : y'.In (Neutral ·)) : response v a y z + pair y' z ≤ response v a (y + y') z := by
  (apply le_of_limits; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_const_nhds; exact tendsto_rampPairing ..; intro N p; beta_reduce)
  obtain ⟨Q, f, m⟩ := factors_red (v := v) (N := N) (S := ∅) (isLat_class Neutral) (by simp) fun _ _ => redAt_inf
  rw [rampFlag, rampFlag, hat.eq_1 v N (y + y'), (isSpec_redMap v N).scales.map_add fun s t => redAt_inf (h s) (k t),
    ← f.add_assoc (on_base p (unit_pos a)) (m y h) (m y' k)]
  exact (add_le_add le_rfl ((isSpec_redMap v N).pair_le y' z)).trans (le_pair_add_left ..)

variable (D : PrimeDivisors L Nat.Primes) {w : Nat.Primes →₀ ℝ} {s : ℝ} {m : PrimePlace L → L.SubspaceFlag} (h : Loaded w s m)
include h

private theorem GaussianFoundations.SlidingFunctions.Averages.flat_finite (c : IsFlatCone C) (k : ∀ ω, m ω ∈ C) (g : SimpleFunc (PrimePlace L) (PrimePlace L)) :
    average D w s (fun ω => m (g ω)) ∈ C ∧ ∀ x ∈ C, pair (average D w s fun ω => m (g ω)) x = ∫ ω, pair (m (g ω)) x ∂loads D w := by
  classical
  let f (A : Finset (PrimePlace L)) ω := if g ω ∈ A then m (g ω) else 0
  have b (A) : BddFlags (f A) := .ite (g.measurableSet_preimage A) (h.marks.comp g.measurable) (.const 0)
  rw [show (fun ω => m (g ω)) = f g.range by simp only [f, g.mem_range_self, ite_true]]
  simp only [show ∀ ω, m (g ω) = f g.range ω by simp only [f, g.mem_range_self, ite_true, implies_true]]
  induction g.range using Finset.induction with
  | empty => simp [show average D w s (f ∅) = 0 from Flag.norm_eq_zero.1 (le_antisymm ((norm_le D (h.of_marks (b ∅))).trans (by simp [f])) (by simp)), c.zero]; simp [f]
  | insert a A n ih =>
    let κ := (g ⁻¹' {a}).indicator fun _ => (1 : ℝ)
    have i : BddReal κ := (BddReal.const 1).indicator (g.measurableSet_preimage _)
    have p : ∀ ω, 0 ≤ κ ω := indicator_nonneg (by simp)
    have q : 0 ≤ ∫ ω, κ ω ∂loads D w := integral_nonneg p
    have e (ω) : f (insert a A) ω = f A ω + κ ω • m a := by by_cases x : g ω = a <;> simp [f, κ, x, n]
    have j {x} (l : x ∈ C) : ∫ ω, pair (f (insert a A) ω) x ∂loads D w = pair (average D w s (f A)) x + (∫ ω, κ ω ∂loads D w) * pair (m a) x := by
      rw [ih.2 x l, ← integral_mul_const, ← integral_add ((b A).pair (.const x)).integrable (i.integrable.mul_const _)]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [e, c.pair_add l (show f A ω ∈ C from ite_mem.2 ⟨fun _ => k _, fun _ => c.zero⟩) (c.smul (p ω) (k a)), pair_smul_left _ _ (p ω)]
    suffices e : average D w s (f (insert a A)) = average D w s (f A) + (∫ ω, κ ω ∂loads D w) • m a from
      e ▸ ⟨c.add ih.1 (c.smul q (k a)), fun x l => by rw [j l, c.pair_add l ih.1 (c.smul q (k a)), pair_smul_left _ _ q]⟩
    have u := pow_le_pow_left₀ (d2_nonneg ..) (d2_le D (h.of_marks (b (insert a A))) (b A)) 2
    simp only [e, d2_add_self, Flag.norm_smul _ (p _), integral_mul_const] at u
    have l := mul_le_mul_of_nonneg_left ((j (k a)).ge.trans (le_pair D (h.of_marks (b _)) (c.neutral (k a)))) q
    refine d2_eq_zero.1 ((sq_nonpos_iff _).1 ((d2_add_sq_le ..).trans ?_))
    rw [pair_self] at l
    rw [Flag.norm_smul _ q, pair_smul_right _ _ q, pair_smul_right _ _ q]; linarith

theorem GaussianFoundations.SlidingFunctions.Averages.flat (c : IsFlatCone C) (k : ∀ ω, m ω ∈ C) (i : y ∈ C) (e : ∀ x ∈ C, pair y x = ∫ ω, pair (m ω) x ∂loads D w) : average D w s m = y := by
  obtain ⟨g, t⟩ := exists_samples h.marks (loads D w) measurable_id'
  have b (n) := h.marks.comp (g n).measurable
  have l : Converges _ _ _ := .of_le t (.of_forall fun n => d2_le D (h.of_marks (b n)) h.marks)
  have u {x} (j : x ∈ C) : pair (average D w s m) x ≤ pair y x :=
    le_of_tendsto_of_tendsto' (l.pair (.const x)) (by simpa using (t.mul_const ‖x‖).const_add (pair y x)) fun n => by
      rw [(flat_finite D h c k _).2 x j, e x j, ← integral_mul_const, ← sub_le_iff_le_add',
        ← integral_sub ((b n).pair (.const x)).integrable (h.marks.pair (.const x)).integrable]
      exact integral_mono (((b n).pair (.const x)).sub (h.marks.pair (.const x))).integrable (((b n).d2 h.marks).integrable.mul_const _)
        fun _ => le_of_abs_le (abs_pair_sub_le ..)
  have := le_of_tendsto_of_tendsto' ((Converges.const _).pair l) ((Converges.const y).pair l) fun n => u (flat_finite D h c k (g n)).1
  exact eq_of_le_pair (by simp only [← pair_self]; linarith [e y i, le_pair D h (c.neutral i), Flag.pair_comm y (average D w s m)])

theorem GaussianFoundations.SlidingFunctions.Averages.gain_le_bessel {ι : Type} [Fintype ι] {κ : PrimePlace L → ℝ} {y : ι → L.SubspaceFlag} {U : ι → Set (PrimePlace L)} {δ : ℝ} {z : L.SubspaceFlag} (k : BddReal κ)
    (p : ∀ ω, 0 ≤ κ ω) (n : ∀ ω, (m ω).In (Neutral ·)) (o : IsOrthogonalStaircase ϱ y) (u : ∀ i, MeasurableSet (U i)) (cover : ∀ ω, κ ω ≠ 0 → ∃ i, ω ∈ U i)
    (near : ∀ i, ∀ ω ∈ U i, d2 (ϱ + m ω) (ϱ + y i) ≤ δ) (f : z.height ≠ ∞) : gain D w s (fun ω => κ ω • m ω) z ≤
      (√(∑ i, (∫ ω in U i, κ ω ∂loads D w) ^ 2) + δ * ∫ ω, κ ω ∂loads D w) * ‖z‖ + z.height.toReal / s := by
  cases isEmpty_or_nonempty ι
  · simp [gain, show ∀ ω, κ ω = 0 by simpa using cover, div_nonneg, h.pos.le]
  let : MeasurableSpace ι := ⊤
  obtain ⟨j, J, mem⟩ : ∃ j : PrimePlace L → ι, Measurable j ∧ ∀ ω, κ ω ≠ 0 → ω ∈ U (j ω) :=
    ⟨fun ω => Classical.epsilon (ω ∈ U ·), (measurable_of_finite (Classical.epsilon (α := ι))).comp (measurable_pi_iff.2 fun i => (u i).mem), fun ω n => Classical.epsilon_spec (cover ω n)⟩
  obtain ⟨C, c, r, Y⟩ := o.flat
  let a i := ∫ ω in j ⁻¹' {i}, κ ω ∂loads D w
  have a₀ (i) : 0 ≤ a i := integral_nonneg p
  have q : 0 ≤ ∫ ω, κ ω ∂loads D w := integral_nonneg p
  obtain ⟨x, X, e⟩ := c.exists_sum Y a₀ .univ
  have size : ‖x‖ ≤ √(∑ i, (∫ ω in U i, κ ω ∂loads D w) ^ 2) := Real.le_sqrt_of_sq_le <| by
    rw [← pair_self, e x X]
    refine Finset.sum_le_sum fun i _ => le_trans ?_ (pow_le_pow_left₀ (a₀ i) ?_ 2)
    · rw [Flag.pair_comm, e _ (Y i), Fintype.sum_eq_single i fun _ n => by simp [o.pair_eq n], pair_self, ← mul_assoc, ← sq]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by simp) (o.norm_le i))
    · simp only [a]
      rw [← integral_indicator (u i), ← integral_indicator (J trivial)]
      exact integral_mono (k.indicator (J trivial)).integrable (k.indicator (u i)).integrable fun ω => by
        have := mem ω; have := p ω; simp only [indicator]; grind
  have b := (BddFlags.of_finite y).comp J
  have H := h.of_marks (((BddFlags.const ϱ).add b).smul k)
  have g := gain_le D H f
  rw [flat D H c (fun ω => c.smul (p ω) (c.add r (Y _))) (c.add (c.smul q r) X) fun u l => ?_] at g
  · have I := integrable_gain D (h.of_marks (h.marks.smul k)) z
    have l := integral_mono (I.sub (integrable_gain D H z)) (k.integrable.mul_const (δ * ‖z‖ - pair ϱ z)) fun ω => by
      by_cases o : κ ω = 0
      · simp [o]
      have a := response_add_pair_le_response_add ω.2 (markOrder D w s ω) z ((n ω).smul (isLat_class _) (κ ω)) (c.neutral (c.smul (p ω) r))
      have b := le_of_abs_le (abs_rampPairing_sub_left ω.2 (markOrder D w s ω) (κ ω • (ϱ + m ω)) (κ ω • (ϱ + y (j ω))) z)
      have := p ω; have := z.norm_nonneg
      rw [← Flag.smul_add _ _ (p ω), add_comm (m ω), pair_smul_left _ _ (p ω)] at a
      grw [rampDist_le_l2Dist, d2_smul _ _ (p ω), near _ _ (mem ω o)] at b
      dsimp only [Pi.sub_apply]; linarith
    rw [integral_sub' I (integrable_gain D H z), integral_mul_const] at l
    have d := le_of_abs_le (abs_pair_sub_le ((∫ ω, κ ω ∂loads D w) • ϱ + x) ((∫ ω, κ ω ∂loads D w) • ϱ) z)
    rw [d2_add_self, pair_smul_left _ _ q] at d
    unfold gain at g ⊢; linarith [mul_le_mul_of_nonneg_right size z.norm_nonneg]
  · simp only [pair_smul_left _ _ (p _), c.pair_add l r (Y _), mul_add]
    rw [c.pair_add l (c.smul q r) X, pair_smul_left _ _ q, integral_add (k.integrable.mul_const _) (k.mul (b.pair (.const u))).integrable, integral_mul_const,
      e u l, add_right_inj, ← setIntegral_univ, ← show ⋃ i, j ⁻¹' {i} = univ by ext; simp,
      integral_iUnion_fintype (fun _ => J trivial) (pairwise_disjoint_fiber j) fun _ => (k.mul (b.pair (.const u))).integrable]
    exact Finset.sum_congr rfl fun i _ => (integral_mul_const ..).symm.trans (setIntegral_congr_fun (J trivial) fun ω (e : j ω = i) => by simp [e])

end
end
end

-- SlidingFunctions/Averages/Calculus.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology Real
open Motives.Averages (gain)
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Frobenius D Z) {w : Nat.Primes →₀ ℝ}

theorem cost_convexFunctional_average_le_lintegral {s φ κ} {m m' : PrimePlace L → L.SubspaceFlag} (h : Loaded w s m) (k : BddFlags m') (y : IsYoung φ) (b : BddReal κ) (p : ∀ ω, 0 ≤ κ ω)
    (l : ∫ ω, κ ω ∂loads D w ≤ 1) : cost φ (average D w s fun ω => κ ω • m ω) (average D w s fun ω => κ ω • m' ω) ≤
      ∫⁻ ω, .ofReal (κ ω) * cost φ (m ω) (m' ω) ∂loads D w := by
  have key {m m' : PrimePlace L → L.SubspaceFlag} (j : BddFlags m) (k : BddFlags m') {φ} (y : IsYoung φ) :
      ∫⁻ c, .ofReal (excess (average D w s fun ω => κ ω • m ω) (average D w s fun ω => κ ω • m' ω) c) ∂y.upper ≤
        ∫⁻ ω, .ofReal (κ ω) * ∫⁻ c, .ofReal (excess (m ω) (m' ω) c) ∂y.upper ∂loads D w := by
    simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (p _)]
    rw [lintegral_lintegral_swap (((b.1.comp measurable_fst).mul ((j.1.comp measurable_fst).excess (k.1.comp measurable_fst) measurable_snd)).ennreal_ofReal.aemeasurable)]
    refine lintegral_mono_ae (y.ae_nonneg.mono fun c n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (b.mul (bddReal_excess j k (.const c))).integrable (.of_forall fun _ => mul_nonneg (p _) (by simp))]
    simp only [← excess_smul _ _ _ (p _)]
    exact ENNReal.ofReal_le_ofReal ((antitone_excess _ _ ((integral_mul_const ..).trans_le (mul_le_of_le_one_left n l))).trans
      (excess_le D (h.of_marks (j.smul b)) (k.smul b) (b.mul (.const c))))
  simp only [y.cost_meanDeviation_eq_lintegral_excess, mul_add]
  exact (add_le_add (key h.marks k y) (key k h.marks y.neg)).trans (le_lintegral_add ..)

variable {m m' : Z → L.SubspaceFlag} {f g κ : Z → ℝ} {z : Z} {P : Z → Prop}

theorem avg_eq (h : Marked m) (t z) (n : ∀ p, 0 ≤ w p) (e : ∀ ω, m (T.θ ω * z⁻¹) ≠ 0 → w ω.1 = log ω.1 / ω.1) :
    T.avg m t z = average D w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹) := by
  classical
  obtain ⟨ξ, l⟩ := h.support
  have f : {p | ∃ v, m (T.θ (p, v) * z⁻¹) ≠ 0}.Finite := (eventually_cofinite.1 (Integers.tendsto_log_prime.eventually_gt_atTop (ξ + Z.pos z))).subset
    fun p ⟨v, n⟩ => (sub_le_iff_le_add.1 (T.pos_θ_mul_inv z (p, v) ▸ le_of_abs_le (l _ n))).not_gt
  rw [Frobenius.avg, weighted, markedLoads, dite_eq_left f]
  refine congr_loads D ⟨n, exp_pos _, h.1.comp (T.measurable_θ.mul measurable_const)⟩ (fun p => ?_) fun ω x => ?_ <;> rw [Finsupp.indicator_apply]
  · split_ifs; exacts [(Integers.weight_pos p).le, le_rfl]
  · rw [dite_eq_left (f.mem_toFinset.2 ⟨_, x⟩), e ω x]

structure Sees (z : Z) (w : Nat.Primes →₀ ℝ) (P : Z → Prop) : Prop where
  nonneg (p) : 0 ≤ w p
  eq (ω) : P (T.θ ω * z⁻¹) ∨ w ω.1 = log ω.1 / ω.1
  integral {F : PrimePlace L → ℝ} : (∀ ω, P (T.θ ω * z⁻¹) → F ω = 0) → ∫ ω, F ω ∂weights D = ∫ ω, F ω ∂loads D w

theorem exists_sees (h : Confined f) (k : Confined g) (z) : ∃ w, Sees T z w fun ζ => f ζ = 0 ∧ g ζ = 0 := by
  obtain ⟨a, h⟩ := h.support
  obtain ⟨b, k⟩ := k.support
  have l (ω : PrimePlace L) (n : log ω.1 ∉ Ico 0 (0 + (max a b + Z.pos z + 1))) : f (T.θ ω * z⁻¹) = 0 ∧ g (T.θ ω * z⁻¹) = 0 := by
    have := T.pos_θ_mul_inv z ω; have := Integers.log_prime_pos ω.1; grind
  refine ⟨Marks.weights (max a b + Z.pos z + 1) 0, Marks.weights_nonneg _ _,
    fun ω => (em' _).imp (l ω) fun i => Marks.weights_apply.trans (ite_eq_left i), fun e => ?_⟩
  rw [← window_eq_loads, window_eq_restrict]; exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω n => e ω (l ω n)).symm

namespace Sees
variable {T} (s : Sees T z w P)
include s

theorem loaded (h : BddFlags m) (t) : Loaded w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹) := ⟨s.nonneg, exp_pos _, h.comp (T.measurable_θ.mul measurable_const)⟩

theorem avg (h : Marked m) (e : ∀ ζ, P ζ → m ζ = 0 := by simp +contextual) {t} :
    T.avg m t z = average D w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹) := avg_eq T h t z s.nonneg fun ω n => (s.eq ω).resolve_left (mt (e _) n)

theorem total (f : Z → ℝ) (e : ∀ ζ, P ζ → f ζ = 0 := by simp +contextual) : T.total f z = ∫ ω, f (T.θ ω * z⁻¹) ∂loads D w := s.integral fun _ => e _

theorem resp (m : Z → L.SubspaceFlag) (e : ∀ ζ, P ζ → m ζ = 0 := by simp +contextual) {t} : T.resp m t z = gain D w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹) :=
  funext fun y => (s.integral fun _ p => by simp [e _ p]).trans <| integral_congr_ae <| .of_forall fun ω => by
    obtain p | p := s.eq ω
    · simp [e _ p]
    · simp only [markOrder, PrimeDivisors.thick, p, exp_sub _ (log _), exp_log (Integers.prime_pos _)]; congr 1; ring

end Sees

theorem avg_smul (h : Marked m) (t z) {c : ℝ} (p : 0 < c) : T.avg (fun ζ => c • m ζ) t z = c • T.avg m (t - log c) z := by
  obtain ⟨w, s⟩ := exists_sees T h.norm .zero z
  have k := h.smul (.const c)
  have e : exp (Z.pos z - (t - log c)) = c * exp (Z.pos z - t) := by rw [← sub_add, exp_add, exp_log p, mul_comm]
  rw [s.avg h, s.avg k, smul_eq_smul D (s.loaded h.1 (t - log c)) (s.loaded k.1 t) fun ω => ?_, e, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  rw [Flag.smul_smul _ (mul_nonneg (exp_nonneg _) (s.nonneg _)) p.le, e]; ring_nf

theorem norm_avg_le (h : Marked m) (t z) : ‖T.avg m t z‖ ≤ T.total (‖m ·‖) z := by
  obtain ⟨w, s⟩ := exists_sees T h.norm .zero z
  rw [s.avg h, s.total _]; exact norm_le D (s.loaded h.1 t)

theorem avg_eq_zero (h : Marked m) (t) (l : T.total (‖m ·‖) z ≤ 0) : T.avg m t z = 0 :=
  Flag.norm_eq_zero.1 (le_antisymm ((norm_avg_le T h t z).trans l) (by simp))

theorem d2_avg_le (h : Marked m) (h' : Marked m') (t z) : d2 (T.avg m t z) (T.avg m' t z) ≤ T.total (fun ζ => d2 (m ζ) (m' ζ)) z := by
  obtain ⟨w, s⟩ := exists_sees T h.norm h'.norm z
  rw [s.avg h, s.avg h', s.total _]; exact d2_le D (s.loaded h.1 t) (h'.1.comp (T.measurable_θ.mul measurable_const))

theorem d2_avg_unit (h : Marked m) (t t' z) : d2 (T.avg m t z) (T.avg m t' z) ≤ 2 * |t - t'| * T.total (‖m ·‖) z := by
  wlog l : t' ≤ t generalizing t t'
  · rw [d2_comm, abs_sub_comm]; exact this _ _ (by linarith)
  have e (y : L.SubspaceFlag) : d2 (exp (t' - t) • y) y ≤ |t - t'| * ‖y‖ := by
    nth_rw 2 [← Flag.one_smul y]
    rw [d2_smul_smul _ (exp_nonneg _) zero_le_one, abs_of_nonpos (by simpa), abs_of_nonneg (by simpa)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (t' - t)]) (by simp)
  have k := h.smul (.const (exp (t' - t)))
  have a := (d2_avg_le T k h t' z).trans (T.total_mono (k.d2 h) (h.norm.mul_left (.const _)) (fun _ => e _) z)
  rw [avg_smul T h _ _ (exp_pos _), log_exp, sub_sub_cancel, T.total_const_mul] at a
  grw [d2_triangle _ (exp (t' - t) • T.avg m t z), a, d2_comm, e, norm_avg_le T h]; linarith

theorem d2_avg_move (h : Marked m) (h' : Marked m') (t t' z z') : d2 (T.avg m t z) (T.avg m' t' z') ≤
    (∫ ω, d2 (m (T.θ ω * z⁻¹)) (m' (T.θ ω * z'⁻¹)) ∂weights D) + 2 * |Z.pos z - t - (Z.pos z' - t')| * T.total (‖m ·‖) z := by
  have := (d2_triangle ..).trans (add_le_add (d2_avg_unit T h t _ z) (d2_avg_le T h (h'.translate (z * z'⁻¹)) (t' + Z.pos (z * z'⁻¹)) z))
  rw [T.avg_translate, add_comm (_ * _), abs_sub_comm] at this
  convert this using 2 <;> simp [Frobenius.total, mul_assoc]; ring_nf; simp

theorem lipschitz_avg : ∃ C > 0, ∀ (m : Z → L.SubspaceFlag) (B ξ : ℝ) (J : Finset ℝ), Marked m → (∀ ζ, ‖m ζ‖ ≤ B) → (∀ a ∈ J, ξ ≤ a) →
    (∀ ζ, ∀ r ≥ 0, (∀ a ∈ J, a ∉ Icc (Z.pos ζ) (Z.pos ζ + r)) → m (ζ * Z.real r) = m ζ) → ∀ t z, ∀ r ≥ 0,
      d2 (T.avg m t z) (T.avg m t (z * Z.real r)) ≤ 2 * B * J.card * (r + C * exp (-(Z.pos z + ξ) / 4)) + 2 * r * T.total (‖m ·‖) z := by
  refine (weights_interval D).imp fun C ⟨p, W⟩ => ⟨p, fun m B ξ J h b l e t z r n => (d2_avg_move T h h ..).trans (add_le_add ?_ (by simp [abs_of_nonneg n]))⟩
  have q : 0 ≤ 2 * B := by linarith [b 1, (m 1).norm_nonneg]
  let S a := {ω : PrimePlace L | log ω.1 ∈ Icc (Z.pos z + a) (Z.pos z + a + r)}
  have s (a) : MeasurableSet (S a) := measurableSet_prime (log · ∈ _)
  have i (a) : Integrable ((S a).indicator fun _ => 2 * B) (weights D) := (integrableOn_const (weights_ne_top (S := S a) (b := Z.pos z + a + r) fun _ h => h.2)).integrable_indicator (s a)
  refine (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) (integrable_finsetSum J fun a _ => i a) (.of_forall fun ω => ?_)).trans ?_
  · have o (a) (_ : a ∈ J) : 0 ≤ (S a).indicator (fun _ => 2 * B) ω := indicator_nonneg (fun _ _ => q) ω
    by_cases x : ∃ a ∈ J, ω ∈ S a
    · obtain ⟨a, j, x⟩ := x
      exact le_trans (by dsimp only; grw [indicator_of_mem x, d2_le_norm_add, b, b]; linarith) (Finset.single_le_sum o j)
    · refine le_trans ?_ (Finset.sum_nonneg o)
      dsimp only
      rw [← e (_ * (z * _)⁻¹) r n fun a j k => x ⟨a, j, by simp only [T.pos_θ_mul_inv] at k; simp [S] at k ⊢; grind⟩, ← Z.real_comm r z]; simp [mul_assoc]
  rw [integral_finsetSum _ fun a _ => i a, mul_right_comm, ← nsmul_eq_mul']
  refine Finset.sum_le_card_nsmul _ _ _ fun a j => ?_
  rw [integral_indicator_const _ (s a), smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (b := r + C * exp (-(Z.pos z + a) / 4)) ?_ (by grw [← l a j])) q
  linarith [le_of_abs_le (W (Z.pos z + a) (Z.pos z + a + r) _ (by simpa) Ioo_subset_Icc_self le_rfl)]

theorem lintegral_avg_le {φ B} {Λ : ℝ} (h : BddFlags m) (k : Confined κ) (t z) (p : ∀ ζ, 0 ≤ κ ζ) (y : IsYoung φ) (l : T.total κ z ≤ Λ)
    (b : ∀ ζ, ∫⁻ x, .ofReal (φ (Λ * x)) ∂(m ζ).law ≤ B) : ∫⁻ x, .ofReal (φ x) ∂(T.avg (fun ζ => κ ζ • m ζ) t z).law ≤ B := by
  have c := y.continuous.measurable
  rw [← cost_differenceMean_zero _ c]
  obtain rfl | q := ((T.total_nonneg p z).trans l).eq_or_lt
  · obtain ⟨C, n⟩ := h.bounded
    have := T.total_mono (k.marked h).norm (k.mul (.const C)) (fun ζ => (Flag.norm_smul _ (p ζ)).trans_le (mul_le_mul_of_nonneg_left (n ζ) (p ζ))) z
    rw [T.total_mul_const, l.antisymm (T.total_nonneg p z), zero_mul] at this
    simp [avg_eq_zero T (k.marked h) t this, y.cost_diffMean_self]
  obtain ⟨w, s⟩ := exists_sees T k .zero z
  have n (ω) := div_nonneg (p (T.θ ω * z⁻¹)) q.le
  rw [s.total _, ← div_le_one q, ← integral_div] at l
  have a := cost_convexFunctional_average_le_lintegral (s.loaded (h.smul (.const Λ)) t) (.const 0) y ((k.1.comp (T.measurable_θ.mul measurable_const)).div_const Λ) n l
  simp only [Pi.mul_apply, Flag.smul_smul _ (n _) q.le, div_mul_cancel₀ _ q.ne', Flag.smul_zero] at a
  rw [← s.avg .zero, avg_eq_zero T .zero t (by simp), ← s.avg (k.marked h)] at a
  refine a.trans ((lintegral_mono fun ω => mul_le_mul_right ((?_ : _ = _).trans_le (b (T.θ ω * z⁻¹))) _).trans ?_)
  · rw [← Flag.smul_zero Λ, cost_differenceMean_smul _ _ c q.le, cost_differenceMean_zero _ (by fun_prop)]
  · have bκ : BddReal fun ω => κ (T.θ ω * z⁻¹) / Λ := (k.1.comp (T.measurable_θ.mul_const z⁻¹)).div_const Λ
    rw [lintegral_mul_const _ bκ.1.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal bκ.integrable (.of_forall n)]
    exact mul_le_of_le_one_left' (by simpa)

theorem momentLE_avg {B ξ} (h : IsMarking B ξ m) (t z) : (T.avg m t z).MomentLE ((8 * ξ + 4) ^ 4 * B) := by
  have y : IsYoung (· ^ 4) := ⟨Even.convexOn_pow (by decide), by simp, fun _ => by positivity⟩
  obtain p | p := lt_or_ge ξ 0
  · rw [MomentLE, avg_eq_zero T h.marked t (by simp [fun ζ => of_not_not (mt (h.support (ζ := ζ)) (p.trans_le (abs_nonneg _)).not_ge)]),
      ← cost_differenceMean_zero _ (by fun_prop), y.cost_diffMean_self]; simp
  let κ := {ζ | |Z.pos ζ| ≤ ξ}.indicator fun _ => (1 : ℝ)
  have s (ζ) (n : κ ζ ≠ 0) : |Z.pos ζ| ≤ ξ := (mem_of_indicator_ne_zero n :)
  rw [show m = fun ζ => κ ζ • m ζ from funext fun ζ => by by_cases x : m ζ = 0; simp [x]; simp [κ, h.support x]]
  refine lintegral_avg_le T h.marked.1 ⟨(BddReal.const 1).indicator (measurableSet_le Z.measurable_pos.abs measurable_const), ξ, s⟩ t z (indicator_nonneg (by simp)) y
    (T.total_le (B := 1) (fun ζ => by simp only [κ, indicator]; split_ifs <;> simp) p s z) fun ζ => ?_
  simp only [one_mul, mul_pow, ENNReal.ofReal_mul (y.nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (h.moment ζ) _

theorem avg_levels_mem_Icc (h : Marked m) (k : Confined κ) (t z) (l : ∀ ζ, (m ζ).LawSupportedIn (Icc (-κ ζ) (κ ζ))) :
    (T.avg m t z).LawSupportedIn (Icc (-T.total κ z) (T.total κ z)) := by
  have e (y : L.SubspaceFlag) (c) : y.LawSupportedIn (Icc (-c) c) ↔ excess 0 y c ≤ 0 ∧ excess y 0 c ≤ 0 := by
    simp only [RampLaws.lawSupportedIn_Icc_iff₄, excess_nonpos_iff, Flag.le_def, shift_apply, const_apply, Flag.zero_apply, sub_nonpos]
    exact and_congr_left' ((Equiv.subRight c).forall_congr (by simp)).symm
  obtain ⟨w, s⟩ := exists_sees T h.norm k z
  rw [e, ← avg_eq_zero T (z := z) .zero t (by simp), s.avg h, s.avg .zero, s.total _]
  exact ⟨(excess_le D (s.loaded (.const 0) t) (h.1.comp (T.measurable_θ.mul measurable_const)) (k.1.comp (T.measurable_θ.mul measurable_const))).trans (integral_nonpos fun _ => ((e ..).1 (l _)).1),
    (excess_le D (s.loaded h.1 t) (.const 0) (k.1.comp (T.measurable_θ.mul measurable_const))).trans (integral_nonpos fun _ => ((e ..).1 (l _)).2)⟩

end GaussianFoundations.SlidingFunctions.Averages
end
end

-- SlidingFunctions/Averages/Measurable.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology Real TopologicalSpace
variable {α Ω X Y : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [PseudoMetricSpace Y] {F : α → Y}

theorem stronglyMeasurable_of_dist [PseudoMetricSpace X] [SecondCountableTopology X] (G : α → X) (m : ∀ a, Measurable fun x => dist (G x) (G a))
    (l : ∀ x x', dist (F x) (F x') ≤ dist (G x) (G x')) : StronglyMeasurable F := by
  let := PseudoMetricSpace.induced G inferInstance
  have : SecondCountableTopology α := secondCountableTopology_induced α X G
  have : OpensMeasurableSpace α := ⟨MeasurableSpace.generateFrom_le fun U (o : IsOpen U) => by
    choose! r p l using Metric.isOpen_iff.1 o
    obtain ⟨S, s, c, e⟩ := countable_cover_nhdsWithin fun x (h : x ∈ U) => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (p x h))
    rw [e.antisymm (iUnion₂_subset fun x h => l x (s h))]
    exact .biUnion c fun x _ => measurableSet_lt (m x) measurable_const⟩
  exact (LipschitzWith.mk_one l).continuous.stronglyMeasurable

theorem stronglyMeasurable_of_integral [MetricSpace X] [MeasurableSpace.CountablyGenerated Ω] (μ : Measure Ω) [SFinite μ] {f : α × Ω → X}
    (h : StronglyMeasurable f) (o : X) (i : ∀ x, Integrable (fun ω => dist (f (x, ω)) o) μ)
    (l : ∀ x x', dist (F x) (F x') ≤ ∫ ω, dist (f (x, ω)) (f (x', ω)) ∂μ) : StronglyMeasurable F := by
  let S := {o} ∪ range f
  have : SeparableSpace S := ((finite_singleton o).isSeparable.union h.isSeparable_range).separableSpace
  have k := kuratowskiEmbedding.isometry S
  let E := Submodule.span ℝ (range (kuratowskiEmbedding S))
  have : SeparableSpace E := ((isSeparable_range k.continuous).span (R := ℝ)).separableSpace
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨e, j⟩ : ∃ e : S → E, Isometry e := ⟨fun y => ⟨_, Submodule.subset_span (mem_range_self y)⟩, k⟩
  let g x : S := ⟨f x, .inr (mem_range_self x)⟩
  have G : StronglyMeasurable g := (Embedding.comp_stronglyMeasurable_iff .subtypeVal).1 h
  have I (x) : Integrable (fun ω => e (g (x, ω)) - e ⟨o, .inl rfl⟩) μ := (i x).mono'
    ((j.continuous.comp_stronglyMeasurable (G.comp_measurable measurable_prodMk_left)).sub stronglyMeasurable_const).aestronglyMeasurable
    (.of_forall fun ω => ((dist_eq_norm ..).symm.trans (j.dist_eq ..)).le)
  have d (x x') : dist (I x).toL1 (I x').toL1 = ∫ ω, dist (f (x, ω)) (f (x', ω)) ∂μ := by
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right, ← dist_eq_norm, j.dist_eq]; rfl
  refine stronglyMeasurable_of_dist (fun x => (I x).toL1) (fun a => ?_) (by simpa only [d])
  simp only [d]
  exact (h.dist (h.comp_measurable (measurable_const.prodMk measurable_snd))).integral_prod_right'.measurable

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Frobenius D Z)

theorem sqMeasurable_avg {m : α → Z → L.SubspaceFlag} {t : α → ℝ} {z : α → Z} (h : SqMeasurable fun x : α × Z => m x.1 x.2) (k : ∀ x, Marked (m x))
    (a : Measurable t) (b : Measurable z) : SqMeasurable fun x => T.avg (m x) (t x) (z x) := by
  have key {m : α → Z → L.SubspaceFlag} (h : SqMeasurable fun x : α × Z => m x.1 x.2) (k : ∀ x, Marked (m x)) : SqMeasurable fun x => T.avg (m x) 0 1 :=
    have θ : AEMeasurable (T.θ · * 1⁻¹) (weights D) := (T.measurable_θ.mul measurable_const).aemeasurable
    stronglyMeasurable_of_integral ((weights D).map (T.θ · * 1⁻¹)) h ⟨0⟩
      (fun x => (integrable_map_measure ((k x).d2 .zero).measurable.aestronglyMeasurable θ).2 (T.integrable_total ((k x).d2 .zero) 1))
      fun x x' => (d2_avg_le T (k x) (k x') 0 1).trans (integral_map θ ((k x).d2 (k x')).measurable.aestronglyMeasurable).ge
  have j (x) := (k x).translate (z x)⁻¹
  convert (key (m := fun x ζ => exp (Z.pos (z x) - t x) • m x (ζ * (z x)⁻¹)) ((h.comp (g := fun x : α × Z => (x.1, x.2 * (z x.1)⁻¹)) (measurable_fst.prodMk (measurable_snd.mul (b.comp measurable_fst).inv))).smul ((((Z.measurable_pos.comp b).sub a).exp).comp measurable_fst))
    fun x => (j x).smul (.const _)).smul (f := fun x => exp (t x - Z.pos (z x))) (a.sub (Z.measurable_pos.comp b)).exp with x
  rw [avg_smul T (j x) _ _ (exp_pos _), T.avg_translate, Flag.smul_smul _ (exp_nonneg _) (exp_nonneg _), ← exp_add]; simp

end GaussianFoundations.SlidingFunctions.Averages
end
end

-- SlidingFunctions/Averages/Limits.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Tower
end GaussianFoundations.SlidingFunctions.Tower
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Tower
open GaussianFoundations.Motives MeasureTheory Set Filter Topology Real
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {f g : Z → ℝ} {B ξ : ℝ}

private theorem GaussianFoundations.SlidingFunctions.Tower.along_real (c : Continuous f) (h : Confined f) : Tendsto (fun t => T.total f (Z.real t)) atTop (𝓝 (∫ ζ, f ζ)) :=
  (T.equidistributed f c h.hasCompactSupport).congr fun t => Eq.trans
    (by simp [(measurableEmbedding_prodMk_left _).integral_map, (Integers.weight_pos _).le, ← Z.real_neg, Z.real_comm])
    (integral_sum_measure (T.integrable_total h _)).symm

private theorem GaussianFoundations.SlidingFunctions.Tower.upper {f : ℕ → Z → ℝ} {t : ℕ → ℝ} (far : Tendsto t atTop atTop) (m : ∀ n, Measurable (f n)) (b : ∀ n ζ, |f n ζ| ≤ B)
    (s : ∀ n ζ, f n ζ ≠ 0 → |Z.pos ζ| ≤ ξ) (c : ∀ᵐ ζ, Tendsto (fun x : ℕ × Z => f x.1 x.2) (atTop ×ˢ 𝓝 ζ) (𝓝 (g ζ))) {a} (l : ∫ ζ, g ζ < a) :
    ∀ᶠ n in atTop, T.total (f n) (Z.real (t n)) < a := by
  let F (k : ℕ) ζ := ⨆ x : Ici k × Z, f x.1 x.2 - (k + 1) * dist x.2 ζ
  have top (k : ℕ) (n x ζ) : f n x - (k + 1) * dist x ζ ≤ B := (sub_le_self _ (by positivity)).trans (le_of_abs_le (b ..))
  have ge {k n} (h : k ≤ n) (x ζ) : f n x - (k + 1) * dist x ζ ≤ F k ζ := le_ciSup_of_le ⟨B, forall_mem_range.2 fun _ => top ..⟩ (⟨n, h⟩, x) le_rfl
  have le {k n} (h : k ≤ n) (ζ) : f n ζ ≤ F k ζ := by simpa using ge h ζ ζ
  have cont (k) : Continuous (F k) := (LipschitzWith.of_le_add_mul' (k + 1) fun ζ ζ' => ciSup_le fun x => by
    have := ge x.1.2 x.2 ζ'; grw [dist_triangle x.2 ζ ζ'] at this; simp only [F] at this; linarith).continuous
  have bound (k ζ) : |F k ζ| ≤ B := abs_le.2 ⟨(neg_le_of_abs_le (b ..)).trans (le le_rfl ζ), ciSup_le fun _ => top ..⟩
  have p := (abs_nonneg _).trans (b 0 1)
  have zero (k ζ) (n : ¬|Z.pos ζ| ≤ ξ + B) : F k ζ = 0 := by
    refine le_antisymm (ciSup_le fun x => ?_) (le_trans (by grind) (le le_rfl ζ))
    have := s x.1 x.2; have := b x.1 x.2; have := Z.abs_pos_sub_le x.2 ζ; have : 0 ≤ k * dist x.2 ζ := by positivity
    clear ge le top bound; grind
  have conf (k) : Confined (F k) := ⟨⟨(cont k).measurable, B, bound k⟩, _, fun ζ => not_imp_comm.1 (zero k ζ)⟩
  have lim : Tendsto (fun k => ∫ ζ, F k ζ) atTop (𝓝 (∫ ζ, g ζ)) := by
    refine tendsto_integral_of_dominated_convergence ({ζ | |Z.pos ζ| ≤ ξ + B}.indicator fun _ => B) (fun k => (cont k).aestronglyMeasurable)
      (Confined.integrable_volume ⟨(BddReal.const B).indicator (measurableSet_le Z.measurable_pos.abs measurable_const), _, fun _ => mem_of_indicator_ne_zero⟩)
      (fun k => .of_forall fun ζ => le_indicator_apply (fun _ => bound ..) fun n => by simp [zero k ζ n]) (c.mono fun ζ c => tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩)
    · exact ((c.comp (tendsto_id.prodMk tendsto_const_nhds)).eventually_const_lt l).mono fun k l => l.trans_le (le le_rfl ζ)
    obtain ⟨e, l, u⟩ := exists_between l
    obtain ⟨⟨N, δ⟩, ⟨-, q⟩, h⟩ := (atTop_basis.prod Metric.nhds_basis_ball).eventually_iff.1 (c.eventually_le_const l)
    filter_upwards [eventually_ge_atTop N, (tendsto_natCast_atTop_atTop.atTop_mul_const q).eventually_ge_atTop (B - e)] with k n j
    refine (ciSup_le fun x => ?_).trans_lt u
    obtain d | d := lt_or_ge (dist x.2 ζ) δ
    · exact (sub_le_self _ (by positivity)).trans (@h (x.1, x.2) ⟨n.trans x.1.2, d⟩)
    · grw [← d, le_of_abs_le (b ..)]; dsimp only at q j; linarith
  obtain ⟨k, l⟩ := (lim.eventually_lt_const l).exists
  filter_upwards [((T.along_real (cont k) (conf k)).comp far).eventually_lt_const l, eventually_ge_atTop k] with n l h
  exact (T.total_mono ⟨⟨m n, B, b n⟩, ξ, s n⟩ (conf k) (le h) _).trans_lt l

theorem GaussianFoundations.SlidingFunctions.Tower.tendsto_total_of_continuously {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Z → ℝ} {z : ι → Z}
    (far : Tendsto (fun i => Z.pos (z i)) l atTop) (m : ∀ i, Measurable (f i)) (b : ∀ i ζ, |f i ζ| ≤ B) (s : ∀ᶠ i in l, ∀ ζ, f i ζ ≠ 0 → |Z.pos ζ| ≤ ξ)
    (c : ∀ᵐ ζ, Tendsto (fun x : ι × Z => f x.1 x.2) (l ×ˢ 𝓝 ζ) (𝓝 (g ζ))) : Tendsto (fun i => T.total (f i) (z i)) l (𝓝 (∫ ζ, g ζ)) := by
  refine tendsto_of_subseq_tendsto fun i t => ?_
  obtain ⟨φ, h, s⟩ := extraction_of_eventually_atTop (t.eventually s)
  obtain ⟨u, -, ψ, k, lim⟩ := Z.isCompact_ker.tendsto_subseq fun n => Z.pos_phase (z (i (φ n)))
  refine ⟨φ ∘ ψ, ?_⟩
  replace t := t.comp (h.comp k).tendsto_atTop
  let F n ζ := f (i (φ (ψ n))) (ζ * (Z.phase (z (i (φ (ψ n)))))⁻¹)
  have M (n) : Measurable (F n) := (m _).comp (by fun_prop)
  have S (n ζ) (x : F n ζ ≠ 0) : |Z.pos ζ| ≤ ξ := by simpa using s _ _ x
  have C : ∀ᵐ ζ, Tendsto (fun x : ℕ × Z => F x.1 x.2) (atTop ×ˢ 𝓝 ζ) (𝓝 (g (ζ * u⁻¹))) :=
    ((measurePreserving_mul_right volume u⁻¹).quasiMeasurePreserving.ae c).mono fun ζ c =>
      (c.comp ((t.comp tendsto_fst).prodMk (tendsto_snd.mul (lim.comp tendsto_fst).inv)) :)
  rw [← integral_mul_right_eq_self g u⁻¹]
  refine (tendsto_order.2 ⟨fun a l => ?_, fun a => T.upper (far.comp t) M (fun _ _ => b ..) S C⟩).congr fun n => ?_
  · simpa [Frobenius.total, integral_neg] using T.upper (B := B) (f := (-F · ·)) (far.comp t) (fun n => (M n).neg) (by simp [F, b]) (by simpa using S)
      (C.mono fun _ => Tendsto.neg) (a := -a) (by simpa only [integral_neg, neg_lt_neg_iff])
  · simp only [Frobenius.total, F, Function.comp, mul_assoc, ← mul_inv_rev, ← Z.real_comm, Z.real_mul_phase]

theorem GaussianFoundations.SlidingFunctions.Averages.tendsto_total (h : Confined f) (c : ∀ᵐ ζ, ContinuousAt f ζ) : Tendsto (T.total f) (comap Z.pos atTop) (𝓝 (∫ ζ, f ζ)) :=
  let ⟨⟨m, _, b⟩, _, s⟩ := h
  T.tendsto_total_of_continuously (f := fun _ => f) tendsto_comap (fun _ => m) (fun _ => b) (.of_forall fun _ => s) (c.mono fun _ c => c.tendsto.comp tendsto_snd)

theorem GaussianFoundations.SlidingFunctions.Averages.tendsto_mean_total (h : Confined f) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, |T.total f z - ∫ ζ, f ζ|) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a l => .of_forall fun _ => l.trans_le (by positivity), fun ε p => ?_⟩
  have q : 0 < ε / 7 := by positivity
  obtain ⟨g, s, l, c, i⟩ := h.integrable_volume.exists_hasCompactSupport_integral_sub_le q
  have k := Confined.of_continuous c s
  have d := (h.sub k).abs
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_comap.1 (Metric.tendsto_nhds.1
    (Averages.tendsto_total T k (.of_forall fun _ => c.continuousAt)) _ q))] with ξ e
  refine (setIntegral_mono_on (g := fun z => T.total (fun ζ => |f ζ - g ζ|) z + 2 * (ε / 7)) (((T.bddReal_total h measurable_id).sub (.const _)).abs.integrable)
    ((T.bddReal_total d measurable_id).add (.const _)).integrable (band_measurableSet ..) fun z m => ?_).trans_lt ?_
  · have a := T.abs_total_le (f := fun ζ => f ζ - g ζ) z
    have b := (norm_integral_le_integral_norm _).trans l
    specialize e _ m.1 z rfl
    rw [T.total_sub h k] at a
    rw [integral_sub h.integrable_volume i] at b
    simp only [Real.dist_eq, Real.norm_eq_abs] at b e; clear * - a b e; grind
  · rw [integral_add (T.bddReal_total d measurable_id').integrable (integrable_const _), integral_const, probReal_univ, one_smul]
    simp only [Real.norm_eq_abs] at l
    linarith [T.mean_total_le d.integrable_volume d.measurable (by simp) ξ]

end
end
end

