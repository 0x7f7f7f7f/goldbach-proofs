import Conjectures.Bsd.PortErStripZeroFree.L075
import Conjectures.Bsd.PortErStripZeroFree.L086

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/Averages/Degree.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology RampLaws
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {w : Nat.Primes →₀ ℝ} {s Δ : ℝ}
  {m m' : PrimePlace L → L.SubspaceFlag} {c : PrimePlace L → ℝ} {X : L.Sub Unit} {v : L.Place}

theorem rampLength_eq (o : LiesOver D p v) (d : 0 < Δ) (x : Bdl X) (y : L.SubspaceFlag) : rampLength D p v Δ X y = Δ * response v (Δ * D.ord p v) y (ind X) := by
  have c : LipschitzWith 1 fun y => response v (Δ * D.ord p v) y (ind X) := .mk_one fun y z =>
    le_of_limits ((tendsto_meanOn_ramp_response_ind ..).dist (tendsto_meanOn_ramp_response_ind ..)) tendsto_const_nhds fun _ _ => (abs_meanOn_sub_le_dist ..).trans (dist_ramp_ramp_le ..)
  obtain ⟨z, k, t⟩ := exists_simple_off countable_empty (in_univ y)
  refine extendFrom_eq (mem_closure_of_tendsto t.tendsto (.of_forall fun n => (k n).1))
    ((c.continuous.const_mul Δ).continuousWithinAt.congr' (eventually_nhdsWithin_of_forall fun y (h : y.Simple) => ?_))
  obtain ⟨S, i⟩ := h.scores
  refine (Tendsto.limUnder_eq (tendsto_const_nhds.congr' ((eventually_ge_atTop (insert 1 S)).mono fun T l => ?_))).symm
  have b (τ) (m : τ ∈ T) := Finset.single_le_sum (fun τ _ => abs_nonneg τ) m
  have f : Fits T (∑ τ ∈ T, |τ|) y := ⟨lt_of_lt_of_le (by simp) (b 1 (l (by simp))), fun τ m => abs_le.1 (b τ m), i.mono fun _ m => l (Finset.mem_insert_of_mem m), h.bdl⟩
  have n := o.smul d.le
  have := o.pos
  dsimp only
  rw [locLen_deep (n.smul (add_pos f.pos f.pos).le) (f.ideal_le n.effective le_rfl) x, f.lenTo_eq n x]; field_simp; ring

variable (D w s m) in
def gain (z : L.SubspaceFlag) : ℝ := ∫ ω, response ω.2 (markOrder D w s ω) (m ω) z ∂loads D w

variable (h : Avg D w s m)
include h

theorem integrable_gain (z : L.SubspaceFlag) : Integrable (fun ω => response ω.2 (markOrder D w s ω) (m ω) z) (loads D w) :=
  h.marks.integrable_rampPairing (.const z) (measurable_markOrder s)

theorem markedDeg_eq (x : Bdl X) : markedDeg D w s m X = s * gain D w s m (ind X) - ht X := by
  rw [markedDeg, gain, integral_loads h.nonneg le_rfl (integrable_gain h _), Finset.mul_sum]
  refine congrArg (· - _) (Finset.sum_congr rfl fun p n => ?_)
  rw [← mul_assoc, ← integral_const_mul]
  exact integral_congr_ae ((ae_liesOver D p).mono fun v o => rampLength_eq o (mul_pos h.pos ((h.nonneg p).lt_of_ne' (by simpa using n))) x _)

theorem integrable_sumRampPairing (k : IsMarks D m') (i : Integrable c (loads D w)) (j : Measurable c) (X) :
    Integrable (fun ω => sumRampPairing ω.2 (markOrder D w s ω) (c ω) (m ω) (m' ω) X) (loads D w) :=
  ((i.abs.mul_const (rk X)).add ((h.marks.integrable (spread · 0)).add (k.integrable (spread · 0)))).mono'
    ((h.marks.prod k).measurable (fun b ω => sumRampPairing ω.2 (markOrder D w s ω) (c ω) b.1 b.2 X) fun _ =>
      measurable_sumRampPairing _ _ _ measurable_snd (measurable_markOrder s) j).aestronglyMeasurable
    (.of_forall fun ω => by simpa [sumRampPairing_bot] using abs_sumRampPairing_sub ω.2 _ (c ω) (m ω) (m' ω) (bot_le (a := X)) 0)

theorem isGain_sum (k : IsMarks D m') (i : Integrable c (loads D w)) (j : Measurable c) :
    IsGain s fun X => ∫ ω, sumRampPairing ω.2 (markOrder D w s ω) (c ω) (m ω) (m' ω) X ∂loads D w := by
  have I := integrable_sumRampPairing h k i j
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
    have J (f : L.SubspaceFlag → ℝ) : Integrable (fun ω => f (m ω) + f (m' ω)) (loads D w) := (h.marks.integrable f).add (k.integrable f)
    refine ⟨⌈∫ ω, |c ω| ∂loads D w⌉₊, fun n => ∫ ω, spread (m ω) (ε * n) + spread (m' ω) (ε * n) ∂loads D w, ?_, fun n X Z le => ?_⟩
    · have t (S) (y : L.SubspaceFlag) := (summable_spread y p).sum_le_tsum S fun _ _ => spread_nonneg ..
      exact summable_of_sum_le (fun _ => integral_nonneg fun _ => add_nonneg (spread_nonneg ..) (spread_nonneg ..)) fun S =>
        (integral_finsetSum S fun (n : ℕ) _ => J (spread · (ε * n))).ge.trans (integral_mono (integrable_finsetSum S fun (n : ℕ) _ => J (spread · (ε * n)))
          (J fun y => ∑' n : ℕ, spread y (ε * n)) fun _ => Finset.sum_add_distrib.trans_le (add_le_add (t ..) (t ..)))
    · have u : Integrable (fun ω => (ε * n + |c ω|) * (rk Z - rk X)) (loads D w) := ((integrable_const _).add i.abs).mul_const _
      rw [← integral_sub (I Z) (I X), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (u.add (J (spread · (ε * n)))) (.of_forall fun _ => by exact abs_sumRampPairing_sub _ _ _ _ _ le _)).trans ?_
      rw [integral_add' u (J (spread · (ε * n))), integral_mul_const, integral_add (integrable_const _) i.abs, integral_const, smul_eq_mul, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_left (by simp) l.le) (Nat.le_ceil _)) (sub_nonneg.2 (rk_mono le))) le_rfl

theorem isGain : IsGain s fun X => gain D w s m (ind X) := by
  simpa only [sumRampPairing_self, gain] using isGain_sum h h.marks (integrable_const 0) measurable_const

theorem steps_iff {Y : L.SubspaceFlag} : (∀ t, Bdl (Y t) ∧ ∀ X, Bdl X → markedDeg D w s m X - s * t * rk X ≤ markedDeg D w s m (Y t) - s * t * rk (Y t)) ↔
    Y = (isGain h).flag := by
  refine Iff.trans ?_ ⟨(isGain h).eq_flag, fun e => e ▸ (isGain h).isSteps⟩
  refine forall_congr' fun t => and_congr_right fun b => forall₂_congr fun X x => Iff.trans ?_ (mul_le_mul_iff_right₀ h.pos)
  simp only [markedDeg_eq h x, markedDeg_eq h b, mul_sub, mul_div_cancel₀ _ h.pos.ne', mul_assoc]

theorem average_eq : average D w s m = (isGain h).flag := by
  unfold average; simp only [steps_iff h]; exact Classical.epsilon_singleton _

theorem isSteps_average : IsSteps s (fun X => gain D w s m (ind X)) (average D w s m) := average_eq h ▸ (isGain h).isSteps
theorem average_eq_of {Y : L.SubspaceFlag} (k : IsSteps s (fun X => gain D w s m (ind X)) Y) : average D w s m = Y := (average_eq h).trans ((isGain h).eq_flag k).symm

omit h in
private theorem measurable_floor_sample {Ω : Type} [MeasurableSpace Ω] {g : Ω → ℝ → ℝ}
    (a : ∀ t, Measurable fun w => g w t) (N : ℝ) :
    Measurable fun x : Ω × ℝ => g x.1 (⌊N * x.2⌋ / N) :=
  (measurable_from_prod_countable_left (f := fun x : Ω × ℤ => g x.1 (x.2 / N)) fun n => a (n / N)).comp
    (measurable_fst.prodMk (measurable_snd.const_mul N).floor)

omit h in
private theorem measurable_from_floor_limit {Ω : Type} [MeasurableSpace Ω] (g : Ω → ℝ → ℝ)
    (a : ∀ t, Measurable fun w => g w t)
    (b : ∀ (w : Ω) (t : ℝ), Tendsto (fun N : ℝ => g w (⌊N * t⌋ / N)) atTop (𝓝 (g w t))) :
    Measurable fun x : Ω × ℝ => g x.1 x.2 :=
  measurable_limit (Ω := Ω × ℝ) (f := fun N x => g x.1 (⌊N * x.2⌋ / N)) (fun x => b x.1 x.2)
    fun N _ => measurable_floor_sample (g := g) a N

set_option maxHeartbeats 1300000 in
theorem integrates_gain (z : L.SubspaceFlag) :
    Integrates (fun t => gain D w s m (ind (z t)) - if t ≤ 0 then (average D w s m).mean else 0) (gain D w s m z) := by
  let f (ω : PrimePlace L) t := response ω.2 (markOrder D w s ω) (m ω) (ind (z t))
  have a₀ (t : ℝ) : Measurable fun ω => f ω t := by
    refine h.marks.measurable (fun y ω => response ω.2 (markOrder D w s ω) y (ind (z t))) fun y => ?_
    exact Measurable.response (y := y) (z := ind (z t)) (v := fun ω : PrimePlace L => ω.2) measurable_snd (measurable_markOrder (D := D) (w := w) s)
  have a : Measurable fun x : PrimePlace L × ℝ => f x.1 x.2 := by
    refine measurable_from_floor_limit f a₀ fun ω x => ?_
    have l : ∀ᶠ N : ℝ in atTop, ⌊N * x⌋ / N ∈ Icc (x - 1 / N) x := (eventually_gt_atTop 0).mono fun N p =>
      ⟨by field_simp; linarith [Int.lt_floor_add_one (x * N)], (div_le_iff₀' p).2 (Int.floor_le _)⟩
    have t := (z.tendsto_left x).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_id.const_div_atTop 1).const_sub x) tendsto_const_nhds (l.mono fun _ => And.left) (l.mono fun _ => And.right), l.mono fun _ => And.right⟩)
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun N => abs_rampPairing_sub_right ω.2 (markOrder D w s ω) (m ω) (ind (z (⌊N * x⌋ / N))) (ind (z x)))
      (by simpa using (tendsto_iff_dist_tendsto_zero.1 t).sqrt.const_mul ‖m ω‖))
  have b : Measurable fun x : PrimePlace L × ℝ => f x.1 x.2 - if x.2 ≤ 0 then (m x.1).mean else 0 :=
    a.sub (.ite (measurable_snd measurableSet_Iic) ((h.marks.measurable (fun y _ => y.mean) (by fun_prop)).comp measurable_fst) measurable_const)
  have j (ω : PrimePlace L) := integrates_rampPairing ω.2 (markOrder D w s ω) (m ω) z
  have i := (integrable_prod_iff (μ := loads D w) (ν := volume) b.aestronglyMeasurable).2 ⟨.of_forall fun ω => (j ω).integrable,
    (((integrable_gain h z).sub (h.marks.integrable (pair · z))).add (h.marks.integrable fun y => ∫ t, |y.meanOn (z t) - if t ≤ 0 then y.mean else 0|)).mono'
      b.aestronglyMeasurable.norm.integral_prod_right' <| .of_forall fun ω => Integrates.abs_le_of_le ⟨(j ω).integrable.norm, rfl⟩
        (((j ω).sub (integrates_pair (m ω) z)).add ⟨(integrates_pair (m ω) z).integrable.abs, rfl⟩) fun t => by
          have := pair_le_rampPairing ω.2 (markOrder D w s ω) (m ω) (ind (z t))
          simp only [pair_ind, Real.norm_eq_abs, abs_abs] at this ⊢
          exact (abs_sub_le _ ((m ω).meanOn (z t)) _).trans (by rw [abs_of_nonneg (sub_nonneg.2 this)]; simp)⟩
  refine Integrates.congr ⟨i.integral_prod_right, (integral_prod_symm _ i).symm.trans (integral_prod _ i)⟩ (fun t => ?_) (integral_congr_ae (.of_forall fun ω => (j ω).eq))
  dsimp only; split_ifs
  · rw [integral_sub (integrable_gain h _) (h.marks.integrable _), average_eq h, IsGain.mean_flag]; simp [gain]
  · simp [gain, f]

end GaussianFoundations.Motives.Averages
end
end

-- Motives/Averages/Properties.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology RampLaws
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {w w' : Nat.Primes →₀ ℝ} {s s' : ℝ}
  {m m' : PrimePlace L → L.SubspaceFlag} {c : PrimePlace L → ℝ} {z : L.SubspaceFlag} {φ : ℝ → ℝ}

def rampCostMeanDeviation (φ : ℝ → ℝ) (v : L.Place) (a : ℝ) (y z : L.SubspaceFlag) : ℝ≥0∞ := liminf (fun N => cost φ (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)) atTop

theorem rampCostMeanDeviation_le (k : IsYoung φ) (v : L.Place) (a) (y z : L.SubspaceFlag) : rampCostMeanDeviation φ v a y z ≤ cost φ y z :=
  liminf_le_of_frequently_le' (.of_forall fun _ => k.cost_differenceMean_mono (fun _ _ => excess_ramp_ramp_le ..) fun _ _ => excess_ramp_ramp_le ..)

theorem rampExcess_mem (v : L.Place) (a) (y z : L.SubspaceFlag) (c) : rampExcess v a y z c ∈ Icc 0 (excess y z c) :=
  ⟨by (apply le_of_limits; exact tendsto_const_nhds; exact tendsto_rampExcess ..; intro N p; beta_reduce); simp, by (apply le_of_limits; exact tendsto_rampExcess ..; exact tendsto_const_nhds; intro N p; beta_reduce); exact excess_ramp_ramp_le ..⟩

theorem measurable_rampExcess {Ω : Type} [MeasurableSpace Ω] {v : Ω → L.Place} {a c : Ω → ℝ} (h : Measurable v) (k : Measurable a) (l : Measurable c)
    (y z : L.SubspaceFlag) : Measurable fun ω => rampExcess (v ω) (a ω) y z (c ω) := by
  simpa [sumRampPairing_top] using (measurable_sumRampPairing y z ⊤ h k l).fun_sub (l.const_add z.mean)

theorem le_rampCostMeanDeviation (k : IsYoung φ) (v : L.Place) (a) (y z : L.SubspaceFlag) :
    ∫⁻ c, .ofReal (rampExcess v a y z c) ∂k.upper + ∫⁻ c, .ofReal (rampExcess v a z y c) ∂k.neg.upper ≤ rampCostMeanDeviation φ v a y z := by
  have l (y z ν) := (lintegral_congr (μ := ν) fun c => (ENNReal.tendsto_ofReal (tendsto_rampExcess v a y z c)).liminf_eq).ge.trans
    (lintegral_liminf_le fun _ => (antitone_excess ..).measurable.ennreal_ofReal)
  refine (add_le_add (l ..) (l ..)).trans ?_
  simp only [rampCostMeanDeviation, k.cost_meanDeviation_eq_lintegral_excess, atTop_basis.liminf_eq_iSup_iInf, iSup_true]
  exact ENNReal.iSup_add_iSup_le fun i j => le_iSup_of_le (max i j) (le_iInf₂ fun N n => add_le_add (iInf₂_le N (le_of_max_le_left n)) (iInf₂_le N (le_of_max_le_right n)))

variable (h : Avg D w s m)
include h

theorem mean_eq : (average D w s m).mean = ∫ ω, (m ω).mean ∂loads D w := by rw [average_eq h, IsGain.mean_flag]; simp [gain]

theorem gain_step (t) : gain D w s m (ind (average D w s m t)) = (average D w s m).meanOn (average D w s m t) + ht (average D w s m t) / s :=
  average_eq h ▸ (isGain h).meanOn_step t

theorem gain_le (f : z.height ≠ ∞) : gain D w s m z ≤ pair (average D w s m) z + z.height.toReal / s := by
  have i := (integrates_pair (average D w s m) z).add ((integrates_ht f).mul s⁻¹)
  rw [div_eq_inv_mul, ← i.eq, ← (integrates_gain h z).eq]
  refine integral_mono_ae (integrates_gain h z).integrable i.integrable ((ae_finiteHeight f).mono fun t b => ?_)
  have := (isGain h).le_meanOn b
  rw [← average_eq h, div_eq_inv_mul] at this; dsimp only; linarith

theorem gain_average : (average D w s m).height ≠ ∞ ∧
    gain D w s m (average D w s m) = ‖average D w s m‖ ^ 2 + (average D w s m).height.toReal / s := by
  have b (t) := (isSteps_average h t).1
  have i := (((integrates_gain h _).sub (integrates_pair (average D w s m) (average D w s m))).mul s).congr (g := fun t => ht (average D w s m t))
    (fun t => by rw [gain_step h]; simp [mul_div_cancel₀ _ h.pos.ne']) rfl
  have f : (average D w s m).height ≠ ∞ := by simpa only [Flag.height, eht_eq_ofReal_of_finiteHeight (b _)] using i.integrable.lintegral_lt_top.ne
  exact ⟨f, by simp [(integrates_ht f).unique i fun _ => rfl, h.pos.ne']⟩

theorem d2_le (k : IsMarks D m') : d2 (average D w s m) (average D w s m') ≤ ∫ ω, rampDist ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w := by
  have h' := h.of_marks k
  obtain ⟨f, e⟩ := gain_average h
  obtain ⟨f', e'⟩ := gain_average h'
  have a := gain_le h f'
  have b := gain_le h' f
  generalize average D w s m = Y, average D w s m' = Y' at *
  have i := integrable_gain h
  have j := integrable_gain h'
  have c := integral_mono ((((i Y).sub (j Y)).sub (i Y')).add (j Y')) ((h.marks.integrable_rampDist k (measurable_markOrder (w := w) s)).mul_const (d2 Y Y'))
    fun _ => le_of_abs_le (response_four_point ..)
  rw [integral_add' (((i Y).sub (j Y)).sub (i Y')) (j Y'), integral_sub' ((i Y).sub (j Y)) (i Y'), integral_sub' (i Y) (j Y), integral_mul_const] at c
  have n : 0 ≤ ∫ ω, rampDist ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w := integral_nonneg fun _ => by simp
  unfold gain at a b e e'
  nlinarith [d2_sq Y Y', Flag.pair_comm Y Y']

theorem integrable_rampExcess (k : IsMarks D m') (i : Integrable c (loads D w)) (j : Measurable c) :
    Integrable (fun ω => rampExcess ω.2 (markOrder D w s ω) (m ω) (m' ω) (c ω)) (loads D w) :=
  ((integrable_sumRampPairing h k i j ⊤).sub ((k.integrable Flag.mean).add i)).congr (.of_forall (by simp [sumRampPairing_top]))

theorem excess_le (k : IsMarks D m') (i : Integrable c (loads D w)) (j : Measurable c) : excess (average D w s m) (average D w s m') (∫ ω, c ω ∂loads D w) ≤
    ∫ ω, rampExcess ω.2 (markOrder D w s ω) (m ω) (m' ω) (c ω) ∂loads D w := by
  have h' := h.of_marks k
  have I := integrable_sumRampPairing h k i j
  have a := (isGain h).shift_le (c := 0) (isGain_sum h k i j) fun X Z l => by
    have g := integrable_gain h
    rw [zero_mul, add_zero, gain, gain, ← integral_sub (g _) (g _), ← integral_sub (I _) (I _)]
    exact integral_mono ((g _).sub (g _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).1
  have b := (isGain h').shift_le (c := ∫ ω, c ω ∂loads D w) (isGain_sum h k i j) fun X Z l => by
    have g := integrable_gain h'
    rw [gain, gain, ← integral_sub' (g _) (g _), ← integral_sub (I _) (I _), ← integral_mul_const, ← integral_add ((g _).sub (g _)) (i.mul_const _)]
    exact integral_mono (((g _).sub (g _)).add (i.mul_const _)) ((I _).sub (I _)) fun _ => (le_sumRampPairing_sub _ _ _ _ _ l).2
  have l := mean_mono (sup_le a b)
  rw [shift_zero, ← average_eq h, ← average_eq h', mean_sup_shift, IsGain.mean_flag, mean_eq h'] at l
  simp only [sumRampPairing_top] at l
  rw [integral_add ((k.integrable Flag.mean).fun_add i) (integrable_rampExcess h k i j), integral_add (k.integrable Flag.mean) i] at l
  simpa using l

theorem excess_le_marks (k : IsMarks D m') (i : Integrable c (loads D w)) :
    excess (average D w s m) (average D w s m') (∫ ω, c ω ∂loads D w) ≤ ∫ ω, excess (m ω) (m' ω) (c ω) ∂loads D w := by
  obtain ⟨d, j, e⟩ := i.aemeasurable
  replace i := i.congr e
  rw [integral_congr_ae e, integral_congr_ae (e.mono fun ω => congrArg (excess (m ω) (m' ω)))]
  refine (excess_le h k i j).trans (integral_mono (integrable_rampExcess h k i j) ?_ fun _ => (rampExcess_mem ..).2)
  refine (((h.marks.prod k).integrable fun b => dist b.1 b.2).add i.abs).mono' ((h.marks.prod k).measurable (fun b ω => excess b.1 b.2 (d ω))
    fun _ => (antitone_excess ..).measurable.comp j).aestronglyMeasurable (.of_forall fun ω => ?_)
  have i := ((memLp_sub (m ω) (m' ω)).integrable one_le_two).abs
  exact (norm_integral_le_of_norm_le (i.fun_add (integrable_const |d ω|)) (.of_forall fun x => by rw [Real.norm_eq_abs]; clear * -; grind)).trans_eq
    (by rw [integral_add i (integrable_const _)]; simp [dist_def])

theorem cost_average_meanDeviation_le (k : IsMarks D m') (y : IsYoung φ) {U : Set (PrimePlace L)} (u : MeasurableSet U) (e : ∀ ω ∉ U, m ω = m' ω) {ε : ℝ} (p : 0 < ε)
    (l : (loads D w).real U ≤ ε) : .ofReal ε * cost φ (ε⁻¹ • average D w s m) (ε⁻¹ • average D w s m') ≤
      ∫⁻ ω in U, rampCostMeanDeviation φ ω.2 (markOrder D w s ω) (m ω) (m' ω) ∂loads D w := by
  have key {m m'} (h : Avg D w s m) (k : IsMarks D m') (e : ∀ ω ∉ U, m ω = m' ω) {φ} (y : IsYoung φ) :
      .ofReal ε * ∫⁻ c, .ofReal (excess (ε⁻¹ • average D w s m) (ε⁻¹ • average D w s m') c) ∂y.upper ≤
        ∫⁻ ω in U, ∫⁻ c, .ofReal (rampExcess ω.2 (markOrder D w s ω) (m ω) (m' ω) c) ∂y.upper ∂loads D w := by
    have j : Measurable fun x : PrimePlace L × ℝ => rampExcess x.1.2 (markOrder D w s x.1) (m x.1) (m' x.1) x.2 :=
      (h.marks.prod k).measurable_comp measurable_fst (fun b x => rampExcess x.1.2 (markOrder D w s x.1) b.1 b.2 x.2) fun _ =>
        measurable_rampExcess (measurable_snd.comp measurable_fst) ((measurable_markOrder s).comp measurable_fst) measurable_snd ..
    rw [lintegral_lintegral_swap j.ennreal_ofReal.aemeasurable, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae (y.ae_nonneg.mono fun c n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rampExcess h k (integrable_const c) measurable_const).restrict
      (.of_forall fun _ => (rampExcess_mem ..).1), ← ENNReal.ofReal_mul p.le, ← excess_smul _ _ _ p.le, ← integral_indicator u]
    simp only [Flag.smul_smul _ p.le (inv_nonneg.2 p.le), mul_inv_cancel₀ p.ne', Flag.one_smul]
    refine ENNReal.ofReal_le_ofReal (le_trans (antitone_excess _ _ ?_)
      ((excess_le h k ((integrable_const c).indicator u) (measurable_const.indicator u)).trans_eq (integral_congr_ae (.of_forall fun ω => ?_))))
    · rw [integral_indicator_const _ u, smul_eq_mul]; gcongr
    · by_cases x : ω ∈ U
      · simp [x]
      · simpa [x, e ω x, excess_self _ le_rfl] using rampExcess_mem ω.2 (markOrder D w s ω) (m ω) (m' ω) 0
  rw [y.cost_meanDeviation_eq_lintegral_excess, mul_add]
  exact (add_le_add (key h k e y) (key (h.of_marks k) h.marks (fun ω x => (e ω x).symm) y.neg)).trans
    ((le_lintegral_add ..).trans (lintegral_mono fun _ => le_rampCostMeanDeviation y ..))

theorem map_eq {f : Flag.Map (L.Sub Unit) (L.Sub Unit)} (e : f.IsSpec) (onto : Function.Surjective f) (b : ∀ X, Bdl (f X) ↔ Bdl X)
    (k : ∀ X, Bdl X → ht (f X) = ht X) (r : ∀ v a (y z : L.SubspaceFlag), response v a (y.map f) (z.map f) = response v a y z) :
    average D w s (fun ω => (m ω).map f) = (average D w s m).map f := average_eq_of (h.map (·.map f)) fun t => by
  obtain ⟨y, l⟩ := isSteps_average h t
  refine ⟨(b _).2 y, onto.forall.2 fun X x => ?_⟩
  rw [b] at x
  simpa only [gain, map_apply, ← map_ind, r, k _ x, k _ y, e.rk_eq] using l X x

theorem perm_eq (g) : average D w s (fun ω => (m ω).map (.ofEmb (perm g))) = (average D w s m).map (.ofEmb (perm g)) :=
  map_eq h (Map.isEmb_ofEmb _).toIsSpec (fun X => ⟨perm g⁻¹ X, by simp⟩) (by simp) (fun _ => ht_perm g) fun v a => rampPairing_perm v a g

theorem on_of {S} (o : ∀ ω, (m ω).In (On S ·)) : (average D w s m).In (On S ·) := fun t => by
  choose! T l c i using forall_mem_range (p := fun y : L.SubspaceFlag => ∃ T ⊆ S, T.Countable ∧ y.In (On T ·)).2 fun ω => (o ω).exists_countable
  refine ⟨_, iUnion₂_subset l, h.marks.countable.biUnion c, fun g e => ?_⟩
  have k (ω) := (i (m ω) ⟨ω, rfl⟩).perm_eq fun x m => e x (mem_biUnion (mem_range_self ω) m)
  simpa [k] using DFunLike.congr_fun (perm_eq h g).symm t

theorem smul_eq_smul (k : Avg D w' s' m') (e : ∀ p, ∀ᵐ v ∂placesOver D p, (s * w p) • m (p, v) = (s' * w' p) • m' (p, v)) :
    s • average D w s m = s' • average D w' s' m' := by
  classical
  have p := h.pos; have q := k.pos
  have f {w s m S} (h : Avg D w s m) (l : w.support ⊆ S) (z) :
      s * gain D w s m z = ∑ p ∈ S, ∫ v, response v (D.ord p v) ((s * w p) • m (p, v)) z ∂placesOver D p := by
    rw [gain, integral_loads h.nonneg l (integrable_gain h _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae ((ae_liesOver D p).mono fun v o => (rampPairing_smul_left v _ _ o.pos (mul_nonneg h.pos.le (h.nonneg p))).symm)
  have g (z) : gain D w' s' m' z = s * gain D w s m z / s' := by
    rw [eq_div_iff q.ne', mul_comm, f h (Finset.subset_union_left (s₂ := w'.support)), f k (Finset.subset_union_right (s₁ := w.support))]
    exact Finset.sum_congr rfl fun p _ => integral_congr_ae ((e p).mono fun v e => by simp only [e])
  rw [average_eq_of k (Y := (s / s') • average D w s m) fun t => ?_, Flag.smul_smul _ q.le (by positivity), mul_div_cancel₀ _ q.ne']
  rw [Flag.smul_apply _ (div_pos p q)]
  refine (isSteps_average h _).imp_right fun l X x => ?_
  simp only [g]; generalize average D w s m _ = Z at l ⊢
  convert mul_le_mul_of_nonneg_left (l X x) (div_pos p q).le using 1 <;> field_simp

end GaussianFoundations.Motives.Averages
end
end

-- Motives/Averages/Bundle.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag Sheaf MeasureTheory Set Places Filter Topology RampLaws
open Integers (PrimePlace placesOver)
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] {X : L.Sub Unit} {β : Type*}

theorem height_finsetInf {I : Finset β} {V : β → L.Div} {F : β → L.Sheaf Unit} (n : ∀ i, 0 ≤ V i) (d : Pairwise fun i j => ddeg (V i ⊓ V j) = 0)
    (l : ∀ i ∈ I, ideal (V i) ≤ F i) (x : Bdl X) :
    ideal (∑ i ∈ I, V i) ≤ I.inf F ∧ Sheaf.Core.height (sheaf X ⊓ I.inf F) = ht X + ∑ i ∈ I, (Sheaf.Core.height (sheaf X ⊓ F i) - ht X) := by
  have p (I : Finset β) : 0 ≤ ∑ i ∈ I, V i := Finset.sum_nonneg fun i _ => n i
  induction I using Finset.cons_induction with
  | empty => simp [x]
  | cons i I m ih =>
    refine ⟨Finset.le_inf fun j k => (ideal_anti (Finset.single_le_sum (fun i _ => n i) k)).trans (l j k), ?_⟩
    rw [Finset.forall_mem_cons] at l
    obtain ⟨k, e⟩ := ih l.2
    have z : ddeg (V i ⊓ ∑ j ∈ I, V j) ≤ 0 := by
      refine (Finset.sum_induction V (fun U => 0 ≤ U ∧ ddeg (V i ⊓ U) ≤ 0) (fun U U' a b => ⟨add_nonneg a.1 b.1, ?_⟩) (by simp [n i])
        fun j k => ⟨n j, (d (ne_of_mem_of_not_mem k m).symm).le⟩).2
      refine (divisor_degree_mono (V := V i ⊓ U + V i ⊓ U') fun q => ?_).trans (by rw [map_add]; linarith [a.2, b.2])
      have : 0 ≤ (V i).1 q ∧ 0 ≤ U.1 q ∧ 0 ≤ U'.1 q := ⟨n i q, a.1 q, b.1 q⟩
      change min ((V i).1 q) (U.1 q + U'.1 q) ≤ min ((V i).1 q) (U.1 q) + min ((V i).1 q) (U'.1 q)
      clear * - this; grind
    have t : ideal (V i) ⊔ ideal (∑ j ∈ I, V j) = ⊤ := by
      rw [← ideal_inf (n i) (p I)]; exact Sheaf.eq_of_le le_top (by simp) (by simpa [height_ideal (le_inf (n i) (p I))])
    have a (U : L.Div) : Sheaf.Apart (sheaf X) (ideal U) := ⟨univ, by simp⟩
    have f : sheaf X ⊓ F i ⊔ sheaf X ⊓ I.inf F = sheaf X := le_antisymm (by simp) <| by
      grw [← k, ← l.1]; rw [← sheaf_mul (a _), ← sheaf_mul (a _), ← (a _).mul_sup (a _), t, Sheaf.mul_top]
    have := height_sup_add_inf (sheaf X ⊓ F i) (sheaf X ⊓ I.inf F)
    rw [f, ← inf_inf_distrib_left, height_sheaf x] at this
    rw [Finset.inf_cons, Finset.sum_cons]; linarith

variable [Places L] {D : PrimeDivisors L Nat.Primes} {w : Nat.Primes →₀ ℝ} {s b c : ℝ} {m m' : PrimePlace L → L.SubspaceFlag} {y : L.SubspaceFlag} {T : Finset ℝ}
  {V : L.Div} {E : L.Sheaf Unit} {S : Set Site}

theorem height_rampSheaf (n : 0 ≤ V) (h : Fits T b y) (x : Bdl X) :
    Sheaf.Core.height (sheaf X ⊓ rampSheaf V T b y) - ht X = b * ddeg V * rk X - ∫ v, order V v * response v (order V v) y (ind X) := by
  have p := (add_pos h.pos h.pos).le
  have e := lenMod_order (smul_div_nonneg p n) (sheaf X ⊓ rampSheaf V T b y)
  rw [len_eq, inf_assoc, inf_of_le_right (b := (ideal _).pow Unit) (by simpa using h.ideal_le n le_rfl), height_inf_ideal (smul_div_nonneg p n) x, lenMod,
    integral_congr_ae (g := fun v => order V v * (b * rk X) + order V v * response v (order V v) y (ind X))
      (by filter_upwards [order_smul n p, ae_hasOrder n] with v e o; rw [e, h.lenTo_eq o x, mul_add]),
    integral_add ((integrable_order V).mul_const _) ((integrable_order V).mul_bdd
      (measurable_id'.response (measurable_order V)).aestronglyMeasurable (.of_forall fun _ => abs_rampPairing_le ..)),
    integral_mul_const, integral_order n, map_smul, smul_eq_mul] at e
  linarith

theorem exists_pieces (h : Avg D w s m) {μ : PrimePlace L → β} (k : IsMarks D μ) : ∃ (I : Finset (Σ _ : Nat.Primes, β)) (V : _ → L.Div),
    (∀ i ∈ I, i.2 ∈ range μ) ∧ (∀ i, 0 ≤ V i) ∧ (∀ c ≥ (0 : ℝ), Pairwise fun i j => ddeg (c • V i ⊓ c • V j) = 0) ∧
      ∀ (f : β → L.SubspaceFlag) z, s * gain D w s (fun ω => f (μ ω)) z = ∑ i ∈ I, ∫ v, order (V i) v * response v (order (V i) v) (f i.2) z := by
  classical
  have (i : Σ _ : Nat.Primes, β) : ∃ V : L.Div, 0 ≤ V ∧ ∀ᵐ v, order V v = if μ (i.1, v) = i.2 then s * w i.1 * D.ord i.1 v else 0 := by
    obtain ⟨V, n, e⟩ := (k.isPart i.1 {i.2}).exists_div
    have p := mul_nonneg h.pos.le (h.nonneg i.1)
    exact ⟨_, smul_div_nonneg p n, by filter_upwards [e, order_smul n p] with v a b; simp [a, b, indicator_apply]⟩
  choose V n e using this
  refine ⟨w.support.sigma fun p => (k.finite p).toFinset, V, fun i m => ?_, n, fun c p i j d => ?_, fun f z => ?_⟩
  · obtain ⟨v, e⟩ := (k.finite _).mem_toFinset.1 (Finset.mem_sigma.1 m).2; exact ⟨_, e⟩
  · have a (i) := smul_div_nonneg p (n i)
    have o : ∀ᵐ v, i.1 ≠ j.1 → D.ord i.1 v = 0 ∨ D.ord j.1 v = 0 := by
      filter_upwards [ae_hasOrder (D.div_nonneg i.1), ae_hasOrder (D.div_nonneg j.1)] with v a b d
      exact (min_eq_iff.1 ((D.div_inf d ▸ a.inf b).unique (.zero v))).imp And.left And.left
    refine (integral_order (le_inf (a i) (a j))).symm.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [order_inf (a i) (a j), order_smul (n i) p, order_smul (n j) p, e i, e j, o] with v x y z e f o
    have : order (V i) v = 0 ∨ order (V j) v = 0 := by
      rw [e, f]; split_ifs with g g' <;> try simp only [true_or, or_true]
      exact (o fun q => d (Sigma.ext q (heq_of_eq (by rw [← g, ← g', q])))).imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _)
    obtain g | g := this <;> simp [x, y, z, g, mul_nonneg p (order_nonneg _ v)]
  · rw [gain, integral_loads h.nonneg le_rfl (integrable_gain (h.of_marks (k.map f)) _), Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, placesOver, integral_withDensity_eq_integral_toReal_smul (measurable_order _).ennreal_ofReal (by simp), ← integral_const_mul,
      ← integral_finsetSum _ fun b _ => (integrable_order _).mul_bdd (measurable_id'.response (measurable_order _)).aestronglyMeasurable
        (.of_forall fun _ => abs_rampPairing_le _ _ (f b) z)]
    refine integral_congr_ae (((k.finite p).toFinset.eventually_all.2 fun b _ => e ⟨p, b⟩).mono fun v e => ?_)
    dsimp only
    rw [Finset.sum_eq_single_of_mem (μ (p, v)) (by simp) fun b m d => by simp [e b m, d.symm], e _ (by simp)]
    simp [order_nonneg, markOrder, mul_assoc]

variable (D w s m) in
structure IsBundle (E : L.Sheaf Unit) (c : ℝ) : Prop where
  sat_eq : sat E = ⊤
  height_eq {X : L.Sub Unit} : Bdl X → Sheaf.Core.height (sheaf X ⊓ E) = ht X + c * rk X - s * gain D w s m (ind X)

theorem IsBundle.law_eq (h : Avg D w s m) (k : IsBundle D w s m E c) : Law ⊥ E = ((s • average D w s m).shift (-c)).law := by
  refine lattice.law_eq (toPair bot_le) (toSaturated (by simp)) (Flag.integrable _) fun r => ?_
  have p := h.pos
  obtain ⟨t, rfl⟩ : ∃ t, r = c - s * t := ⟨(c - r) / s, by field_simp; ring⟩
  obtain ⟨b, l⟩ := isSteps_average h t
  have e := gain_step h t
  rw [meanOn_apply_eq_mul_rk_add_excess, excess, ← Flag.const_zero, integral_joint_const _ _ _] at e
  rw [← H0_eq, Flag.shift, Flag.integral_comp _ _ _, smul_eq _ p.le, Flag.integral_comp _ _ _]
  have f (x : ℝ) : max (s * x + -c + (c - s * t)) 0 = s * max (x - 0 - t) 0 := by rw [mul_max_of_nonneg _ _ p.le]; ring_nf
  simp only [f, integral_const_mul]
  have g {X} (x : Bdl X) : Sheaf.Core.height (sheaf X ⊓ E) = c * rk X - s * (gain D w s m (ind X) - ht X / s) := by rw [k.height_eq x]; field_simp; ring
  replace e := congrArg (s * ·) e
  refine le_antisymm (H0_le bot_le fun G _ i => ?_) (le_of_eq_of_le ?_ (le_H0 bot_le (inf_le_right (a := sheaf (average D w s m t))) _))
  · simp only [height_bot, Lax.map_bot, rk_bot] at e ⊢
    linarith [mul_le_mul_of_nonneg_left (l _ (isBundle_sat G)) p.le, g (isBundle_sat G), height_anti (le_inf (le_sheaf_sat G) i) (by simp)]
  · simp only [height_bot, Lax.map_bot, rk_bot, g b, Hom.map_inf, k.sat_eq, inf_top_eq, sat_sheaf b] at e ⊢; linarith

theorem norm_average_add (h : Avg D w s m) (k : IsMarks D m') (o : ∀ ω, (m ω).Simple ∧ (m ω).In (On S ·)) (o' : ∀ ω, (m' ω).Simple ∧ (m' ω).In (On Sᶜ ·)) :
    ‖average D w s fun ω => m ω + m' ω‖ = ‖average D w s m + average D w s m'‖ := by
  classical
  obtain ⟨I, V, r, n, d, e⟩ := exists_pieces h (h.marks.prod k)
  replace r (i) (x : i ∈ I) : (i.2.1.Simple ∧ i.2.1.In (On S ·)) ∧ i.2.2.Simple ∧ i.2.2.In (On Sᶜ ·) := let ⟨ω, e⟩ := r i x; e ▸ ⟨o ω, o' ω⟩
  obtain ⟨T, b, f⟩ := exists_fits ((I.finite_toSet.image (·.2.1)).union (I.finite_toSet.image (·.2.2)))
    (by rintro _ (⟨i, x, rfl⟩ | ⟨i, x, rfl⟩); exacts [(r i x).1.1, (r i x).2.1])
  have f₁ (i) (x : i ∈ I) : Fits T b i.2.1 := f _ (.inl ⟨i, x, rfl⟩)
  have f₂ (i) (x : i ∈ I) : Fits T b i.2.2 := f _ (.inr ⟨i, x, rfl⟩)
  have key {T b} (g : L.SubspaceFlag × L.SubspaceFlag → L.SubspaceFlag) (f : ∀ i ∈ I, Fits T b (g i.2)) :
      IsBundle D w s (fun ω => g (m ω, m' ω)) (I.inf fun i => rampSheaf (V i) T b (g i.2)) (b * ∑ i ∈ I, ddeg (V i)) := by
    have l {X} := height_finsetInf (X := X) (fun i => smul_div_nonneg (abs_nonneg (b + b)) (n i)) (d _ (abs_nonneg _)) fun i x => (f i x).ideal_le (n i) (le_abs_self _)
    refine ⟨sat_of_ideal_le (l Bdl.top).1, fun x => ?_⟩
    rw [(l x).2, Finset.sum_congr rfl fun i m => height_rampSheaf (n i) (f i m) x, e g, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, add_sub_assoc]
  have A := key Prod.fst f₁
  have B := key Prod.snd f₂
  have C := key (fun y => y.1 + y.2) fun i x => (f₁ i x).add (f₂ i x)
  have l₁ := (Lies S).finsetInf fun i x => lies_rampSheaf (V := V i) (T := T) (c := b) (r i x).1.2
  have l₂ := (Lies Sᶜ).finsetInf fun i x => lies_rampSheaf (V := V i) (T := T) (c := b) (r i x).2.2
  have le := Finset.le_inf fun i x => ((Apart.mul_le_mul_left ⟨S, lies_rampSheaf (r i x).1.2, l₂⟩ (Finset.inf_le (f := fun i => rampSheaf (V i) T b i.2.1) x)).trans
    (Apart.mul_le_mul_right ⟨S, lies_rampSheaf (r i x).1.2, lies_rampSheaf (r i x).2.2⟩ (Finset.inf_le x))).trans
      (rampSheaf_mul_le (n i) (f₁ i x) (f₂ i x) (r i x).1.2 (r i x).2.2 le_rfl le_rfl)
  dsimp only at A B C
  generalize (I.inf fun i => rampSheaf (V i) T b i.2.1) = E, (I.inf fun i => rampSheaf (V i) T b i.2.2) = E', ∑ i ∈ I, ddeg (V i) = c at *
  have ap := Lies.apart_compl l₁ l₂
  have h' := h.of_marks k
  have top {m E c} (k : IsBundle D w s m E c) : Sheaf.Core.height E = c - s * ∫ ω, (m ω).mean ∂loads D w := by simpa [gain, ht_top] using k.height_eq Bdl.top
  rw [← Sheaf.eq_of_le le (by simp [sat_mul ap, A.sat_eq, B.sat_eq]) (by
    simp [height_mul ap, A.sat_eq, B.sat_eq, top A, top B, top C, integral_add (h.marks.integrable Flag.mean) (k.integrable Flag.mean)]; linarith)] at C
  have law : Law ⊥ (E * E') = Law ⊥ (Sheaves.product E E') := lattice.law_eq (toPair bot_le) (toSaturated (by simp)) (integrable_Law (by simp)) fun r => by
    rw [← H0_eq, ← H0_eq_integral (by simp)]; exact H0_smul ..
  rw [Law_product ap, A.law_eq h, B.law_eq h', C.law_eq (h.of_marks (h.marks.map₂ k _)), Measure.conv, ← (factors_on disjoint_compl_right).joint_eq
    (((on_of h fun ω => (o ω).2).smul (isLat_class _) s).shift _) (((on_of h' fun ω => (o' ω).2).smul (isLat_class _) s).shift _), ← law_add,
    shift_add, add_shift, shift_shift, ← Flag.smul_add _ _ h.pos.le, ← neg_add, ← add_mul] at law
  have q (y : L.SubspaceFlag) (c : ℝ) : ‖y‖ = √(∫ x, ((x + c) / s) ^ 2 ∂((s • y).shift (-c)).law) := by
    rw [Flag.shift, Flag.integral_comp _ _ _, smul_eq _ h.pos.le, Flag.integral_comp _ _ _]; simp [h.pos.ne', ← Flag.norm_sq]
  rw [q, law, ← q]

end GaussianFoundations.Motives.Averages
end
end

-- Motives/GaloisMarks/Means.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators

section
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {a b c : ℝ}

def MeanLE (μ : Measure Ω) (a : ℝ) (f : Ω → ℝ) : Prop := ∃ η, Integrable η μ ∧ ∫ ω, η ω ∂μ ≤ a ∧ ∀ᵐ ω ∂μ, f ω ≤ η ω

namespace MeanLE

theorem of (i : Integrable f μ) : MeanLE μ (∫ ω, f ω ∂μ) f := ⟨f, i, le_rfl, by simp⟩
theorem const (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ) : MeanLE μ (μ.real univ * c) fun _ => c := by simpa using of (integrable_const (μ := μ) c)

theorem mono (h : MeanLE μ a f) (l : a ≤ b) (k : ∀ᵐ ω ∂μ, g ω ≤ f ω) : MeanLE μ b g :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, EventuallyLE.trans k h.2.2⟩

theorem le (h : MeanLE μ a f) (l : a ≤ b) : MeanLE μ b f := h.mono l (by simp)

theorem add : MeanLE μ a f → MeanLE μ b g → MeanLE μ (a + b) fun ω => f ω + g ω :=
  fun ⟨_, i, x, h⟩ ⟨_, j, y, k⟩ => ⟨_, i.add j, (integral_add i j).trans_le (add_le_add x y), EventuallyLE.add_le_add h k⟩

theorem mul (h : MeanLE μ a f) (p : 0 ≤ c) : MeanLE μ (c * a) fun ω => c * f ω :=
  let ⟨_, i, x, h⟩ := h; ⟨_, i.const_mul c, by grw [integral_const_mul, x], h.mono fun _ h => mul_le_mul_of_nonneg_left h p⟩

theorem div (h : MeanLE μ a f) (p : 0 ≤ c) : MeanLE μ (a / c) fun ω => f ω / c := by simpa only [inv_mul_eq_div] using h.mul (inv_nonneg.2 p)

theorem sum (s : Finset I) {a : I → ℝ} {f : I → Ω → ℝ} (h : ∀ i, MeanLE μ (a i) (f i)) : MeanLE μ (∑ i ∈ s, a i) fun ω => ∑ i ∈ s, f i ω := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s _ ih => simpa using (h i).add ih

theorem expect [Fintype I] [Nonempty I] {f : I → Ω → ℝ} (h : ∀ i, MeanLE μ a (f i)) : MeanLE μ a fun ω => 𝔼 i, f i ω := by
  simpa [Fintype.expect_eq_sum_div_card] using (sum .univ h).div (Fintype.card I).cast_nonneg

theorem integral_le (h : MeanLE μ a f) (i : Integrable f μ) : ∫ ω, f ω ∂μ ≤ a := let ⟨_, j, x, h⟩ := h; (integral_mono_ae i j h).trans x

end MeanLE

theorem integrable_expect [Fintype I] {f : I → Ω → ℝ} (h : ∀ i, Integrable (f i) μ) : Integrable (fun ω => 𝔼 i, f i ω) μ := by
  simpa only [Fintype.expect_eq_sum_div_card] using (integrable_finsetSum .univ fun i _ => h i).div_const _

theorem integral_expect [Fintype I] {f : I → Ω → ℝ} (h : ∀ i, Integrable (f i) μ) : ∫ ω, 𝔼 i, f i ω ∂μ = 𝔼 i, ∫ ω, f i ω ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card, integral_div, integral_finsetSum _ fun i _ => h i]

theorem expect_mul_right [Fintype I] [Group I] (f : I → ℝ) (x : I) : 𝔼 g, f (g * x) = 𝔼 g, f g :=
  Fintype.expect_equiv (.mulRight x) _ _ fun _ => rfl

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {ℓ P H c h ξ : ℝ} {f : PrimePlace L → ℝ} {p : Nat.Primes}

theorem window_eq_loads : window D ℓ P = loads D (weights ℓ P) := by
  ext S m
  rw [Integers.window_apply, loads, support_weights, Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p h => by rw [weights_of_mem h, Measure.smul_apply, Measure.map_apply (by fun_prop) m]; rfl

theorem real_window : (window D ℓ P).real univ = (weights ℓ P).degree := by rw [window_eq_loads, loads_real_univ (weights_nonneg _ _)]

theorem ae_window {Q : PrimePlace L → Prop} (h : ∀ p : Nat.Primes, log p ∈ Ico P (P + ℓ) → ∀ᵐ v ∂placesOver D p, Q (p, v)) :
    ∀ᵐ ω ∂window D ℓ P, Q ω := by
  rw [window_eq_loads]; exact ae_loads.2 fun p k => h p (Integers.mem_primesIn.1 (support_weights ▸ Finsupp.mem_support_iff.2 k.ne'))

theorem integrable_window (h : ∀ p, Integrable (fun v => f (p, v)) (placesOver D p)) : Integrable f (window D ℓ P) := by
  rw [window_eq_loads]; exact integrable_loads.2 fun p _ => h p

theorem integral_window (i : Integrable f (window D ℓ P)) :
    ∫ ω, f ω ∂window D ℓ P = ∑ p ∈ primesIn ℓ P, log p / p * ∫ v, f (p, v) ∂placesOver D p := by
  rw [window_eq_loads] at i ⊢
  rw [integral_loads (weights_nonneg _ _) support_weights.le i]; exact Finset.sum_congr rfl fun p h => by rw [weights_of_mem h]

theorem integral_split (i : ∀ ℓ P, Integrable f (window D ℓ P)) (p : 0 ≤ ℓ) (P) (n : ℕ) :
    ∫ ω, f ω ∂window D (n * ℓ) P = ∑ k ∈ .range n, ∫ ω, f ω ∂window D ℓ (P + k * ℓ) := by
  induction n with
  | zero => simp [integral_window (i ..), show primesIn 0 P = ∅ by ext; simp]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← integral_add_measure (i ..) (i ..)]
    simp only [window_eq_loads, Nat.cast_succ, add_one_mul, weights_add (mul_nonneg n.cast_nonneg p) p, loads_add (weights_nonneg _ _) (weights_nonneg _ _)]

theorem ae_lies : ∀ᵐ ω ∂window D ℓ P, LiesOver D ω.1 ω.2 := ae_window fun p _ => ae_liesOver D p

theorem measurable_thick (h ξ) : Measurable (D.thick h ξ) :=
  measurable_from_prod_countable_right fun p => (Places.measurable_order (D.div p)).const_mul (h * log p * exp ξ)

theorem thick_pos {ω : PrimePlace L} (o : LiesOver D ω.1 ω.2) (p : 0 < h) (ξ) : 0 < D.thick h ξ ω := by
  have := o.pos; have := log_prime_pos ω.1; unfold PrimeDivisors.thick; positivity

theorem thick_le {ω : PrimePlace L} {h' ξ'} (o : LiesOver D ω.1 ω.2) (p : 0 ≤ h) (l : h ≤ h') (k : ξ ≤ ξ') : D.thick h ξ ω ≤ D.thick h' ξ' ω := by
  have := o.pos; have := log_prime_pos ω.1; have := p.trans l; unfold PrimeDivisors.thick; gcongr

theorem weight_le_log (l : P ≤ log p) : exp P * (log p / p) ≤ log p := by
  have := weight_pos p; grw [l, exp_log (prime_pos p), mul_div_cancel₀ _ (prime_pos p).ne']

section
variable {f : L.Place → ℝ → ℝ} (k : HasTotalLengthLeCost H f)
include k

theorem mean_over (p) {Δ : ℝ} (d : 0 < Δ) : MeanLE (placesOver D p) (H / Δ) fun v => f v (Δ * D.ord p v) := by
  obtain ⟨δ, i, -, s, l⟩ := k.exists_loss D
  exact (((MeanLE.of (i p)).le (by simpa using s {p})).div d.le).mono le_rfl ((l p).mono fun v l => (le_div_iff₀' d).2 (l Δ d))

theorem cost_exists_meanLE_window (pos : 0 < c) : ∃ u : Nat.Primes → ℝ, 0 ≤ u ∧ (∀ S, ∑ p ∈ S, u p ≤ H) ∧ ∀ ℓ P (Δ : Nat.Primes → ℝ),
    (∀ p : Nat.Primes, P ≤ log p → c * (log p / p) ≤ Δ p) →
      MeanLE (window D ℓ P) ((∑ p ∈ primesIn ℓ P, u p) / c) fun ω => f ω.2 (Δ ω.1 * D.ord ω.1 ω.2) := by
  obtain ⟨δ, i, n, s, l⟩ := k.exists_loss D
  refine ⟨_, fun p => integral_nonneg_of_ae (n p), s, fun ℓ P Δ d => ?_⟩
  have j : Integrable (fun ω => δ ω.1 ω.2 / (c * (log ω.1 / ω.1))) (window D ℓ P) := integrable_window fun p => (i p).div_const (c * (log p / p))
  refine ⟨_, j, ?_, ae_window fun p m => ?_⟩
  · rw [integral_window j, Finset.sum_div]; gcongr with p
    have := log_prime_pos p; have := prime_pos p
    simp only [integral_div]; field_simp; rfl
  · filter_upwards [n p, l p] with v (n : 0 ≤ δ p v) l
    have a := mul_pos pos (weight_pos p); have b := a.trans_le (d p m.1)
    exact ((le_div_iff₀' b).2 (l _ b)).trans (div_le_div_of_nonneg_left n a (d p m.1))

theorem mean_window (pos : 0 < c) (ℓ P) {Δ : Nat.Primes → ℝ} (d : ∀ p : Nat.Primes, P ≤ log p → c * (log p / p) ≤ Δ p) :
    MeanLE (window D ℓ P) (H / c) fun ω => f ω.2 (Δ ω.1 * D.ord ω.1 ω.2) :=
  let ⟨_, _, s, h⟩ := cost_exists_meanLE_window (D := D) k pos; (h ℓ P Δ d).le (by grw [s])

theorem mean_thick (pos : 0 < h) (ξ ℓ P) : MeanLE (window D ℓ P) (H / (h * exp ξ * exp P)) fun ω => f ω.2 (D.thick h ξ ω) :=
  mean_window k (by positivity) ℓ P (Δ := fun p => h * log p * exp ξ) fun p l => by grw [mul_assoc, weight_le_log l, mul_right_comm]

theorem mean_remote (pos : 0 < h) (ξ ℓ) {ε} (e : 0 < ε) : ∀ᶠ P in atTop, MeanLE (window D ℓ P) ε fun ω => f ω.2 (D.thick h (ξ - P) ω) := by
  have c := mul_pos pos (exp_pos ξ)
  obtain ⟨u, n, s, k⟩ := cost_exists_meanLE_window (D := D) k c
  obtain ⟨S, v⟩ := (summable_of_sum_le n s).vanishing (Iic_mem_nhds (mul_pos e c))
  filter_upwards [Integers.eventually_primesIn S.eventually_cofinite_notMem ℓ] with P d
  refine (k ℓ P (fun p => h * log p * exp (ξ - P)) fun p l => ?_).le ((div_le_iff₀ c).2 (v _ (Finset.disjoint_left.2 d)))
  calc _ = h * (exp P * (log p / p)) * exp (ξ - P) := by rw [exp_sub]; field_simp
    _ ≤ _ := by grw [weight_le_log l]

end

theorem meas_eval [Locals L] {I : Type*} {a : PrimePlace L → ℝ} {R : ∀ ω : PrimePlace L, I → (Loc ω.2 (a ω)).Sub Unit}
    (h : ∀ i, Meas Prod.snd a (R · i)) (t : Term I) : Meas Prod.snd a fun ω => t.eval (R ω) := by
  induction t with
  | leaf i => exact h i
  | sup s t a b => exact Families.sup _ a b
  | inf s t a b => exact Families.inf _ a b

theorem integrable_rk [Locals L] {R : ∀ ω : PrimePlace L, (Loc ω.2 (D.thick h ξ ω)).Sub Unit} (m : Meas Prod.snd (D.thick h ξ) R) (p : 0 < h) :
    Integrable (fun ω => rk (R ω)) (window D ℓ P) := Meas.integrable_rk m measurable_snd (measurable_thick h ξ) (ae_lies.mono fun _ o => thick_pos o p _)

namespace Strips
variable {G : Type} [Group G] [Fintype G] (A : Strips D G)

omit [Fintype G] in
theorem measurableSet_F (U : Set G) : MeasurableSet (A.F ⁻¹' U) :=
  measurableSet_setOfPred.2 (A.marks.measurable (fun g _ => g ∈ U) fun _ => measurable_const)

theorem eventually_colour (p : 0 < ℓ) (g) : ∀ᶠ P in atTop, ℓ / Fintype.card G / 2 ≤ (window D ℓ P).real (A.F ⁻¹' {g}) := by
  have o := A.isOpenProfile A.t ℓ g zero_le_one
  obtain ⟨φ, k, m, -⟩ := o.exists_within (ε := ℓ / Fintype.card G / 2) (by positivity)
  rw [A.mass_eq _ _ _ p.le, one_mul, sub_half] at m
  filter_upwards [(A.C.equidistributed φ k.continuous k.isOpen.compact).eventually_const_le m, Integers.eventually_primesIn A.C.eventually_good ℓ] with P l good
  have i := (integrable_const (μ := window D ℓ P) (1 : ℝ)).indicator (A.measurableSet_F {g})
  rw [← integral_indicator_one (A.measurableSet_F _), integral_window (by exact i)]
  rw [tsum_eq_sum (s := primesIn ℓ P) fun q n => ?_] at l
  · refine l.trans (Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ => k.isOpen.nonneg _)
      ((integrable_const 1).indicator (measurable_prodMk_left (A.measurableSet_F {g}))) ((A.col_frob (good q hq)).mono fun v e => ?_)) (weight_pos q).le)
    classical
    refine (k.le o _).trans ?_
    simp only [strip, constIndicatorProfile, indicator_apply]; split_ifs <;> simp_all
  · suffices ∀ v, φ (A.Z.real (-P) * A.C.frob (q, v)) = 0 by simp [this]
    refine fun v => le_antisymm ((k.le o _).trans (not_lt.1 fun m => n ?_)) (k.isOpen.nonneg _)
    replace m := mem_of_constIndicatorProfile_pos m
    simp [A.C.pos_frob] at m ⊢; constructor <;> linarith [m.1.1, m.1.2]

variable {A} {w : ℕ} {ω : PrimePlace L} {a d ξ' ℓ' h' : ℝ}

variable (A) in
structure Fine (ω : PrimePlace L) : Prop extends LiesOver D ω.1 ω.2 where
  crosses : A.Crosses ω

theorem ae_fine (g : p ∈ A.C.good) : ∀ᵐ v ∂placesOver D p, A.Fine (p, v) := by
  filter_upwards [ae_liesOver D p, A.crosses g] with v a b using ⟨a, b⟩

omit [Fintype G] in
theorem Fine.iterate [Locals L] (o : A.Fine ω) (f : Fits w ℓ h) (p : 0 < d) (l : 2 * d < h) (ξ g) (k : ℕ) :
    ReductionLE ω.2 (D.thick d (ξ - A.t) ω) (A.K w ξ ℓ h g) (A.K w (ξ + k * log ω.1) ℓ (h - 2 * d + 2 * (d / 2 ^ k)) (g * A.F ω ^ k)) := by
  have pos := thick_pos o.1 p (ξ - A.t)
  induction k with
  | zero => simp [o.regular.reductionLE_iff_redAt_le pos]
  | succ k ih =>
    have a : 0 < d / 2 ^ k := by positivity
    have b : d / 2 ^ k ≤ d := div_le_self p.le (one_le_pow₀ one_le_two)
    rw [pow_succ, pow_succ, ← div_div, ← mul_assoc]
    refine ih.trans ((o.crosses _ ⟨f.pos, f.le, by linarith, by linarith [f.thin]⟩ (by linarith) a (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)).mono ?_) pos
    have := o.pos; have := log_prime_pos ω.1
    unfold PrimeDivisors.thick
    rw [add_sub_right_comm, exp_add, exp_nat_mul, exp_log (prime_pos _)]; field_simp; gcongr; exact_mod_cast ω.1.2.two_le

end Strips
end GaussianFoundations.Motives.Marks
end
end

-- Motives/Boxes/MeanErrors.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Filter Real Topology
open Integers (PrimePlace placesOver window primesIn)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {ε ε' a b P : ℝ} {Q Q' Q'' : L.Place → ℝ → Prop}

theorem withError_affine (h : WithError D p ε Q) (a b : ℝ) (pos : 0 ≤ a) (l : a * ε + b ≤ ε')
    (k : ∀ᵐ v ∂placesOver D p, ∀ η, Q v η → Q' v (a * η + b)) : WithError D p ε' Q' := by
  obtain ⟨η, i, m, e⟩ := h
  refine ⟨fun v => a * η v + b, (i.const_mul a).add (integrable_const b), ?_, by filter_upwards [e, k] with v e k using k _ e⟩
  grw [integral_add (i.const_mul a) (integrable_const b), integral_const_mul, m]; simpa

theorem withError_mono (h : WithError D p ε Q) (l : ε ≤ ε') (k : ∀ᵐ v ∂placesOver D p, ∀ η, Q v η → Q' v η) : WithError D p ε' Q' :=
  withError_affine h 1 0 zero_le_one (by simpa) (by simpa)

theorem withError_add (h : WithError D p a Q) (h' : WithError D p b Q') (l : a + b ≤ ε) (k : ∀ v x y, Q v x → Q' v y → Q'' v (x + y)) :
    WithError D p ε Q'' := by
  obtain ⟨η, i, m, e⟩ := h; obtain ⟨η', i', m', e'⟩ := h'
  exact ⟨fun v => η v + η' v, i.add i', by rw [integral_add i i']; linarith, by filter_upwards [e, e'] with v using k _ _ _⟩

theorem withError_both (h : WithError D p a Q) (h' : WithError D p b Q') : WithError D p (a + b) fun v η => ∃ x y, η = x + y ∧ Q v x ∧ Q' v y :=
  withError_add h h' le_rfl fun _ x y h k => ⟨x, y, rfl, h, k⟩

theorem fails_le {A B C : L.Place → Prop} (l : 0 ≤ ε) (h : placesOver D p {v | ¬A v} ≤ .ofReal (ε / 2)) (h' : placesOver D p {v | ¬B v} ≤ .ofReal (ε / 2))
    (k : ∀ v, A v → B v → C v) : placesOver D p {v | ¬C v} ≤ .ofReal ε := by
  grw [show {v | ¬C v} ⊆ {v | ¬A v} ∪ {v | ¬B v} by grind, measure_union_le, h, h', ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem withError_markov {T : L.Place → Prop} (h : WithError D p (a * b) Q) (pos : 0 < a) (k : ∀ᵐ v ∂placesOver D p, ∀ η, Q v η → 0 ≤ η ∧ (η ≤ a → T v)) :
    placesOver D p {v | ¬T v} ≤ .ofReal b := by
  obtain ⟨η, i, m, e⟩ := h
  have := (mul_meas_ge_le_integral_of_nonneg (by filter_upwards [e, k] with v e k using (k _ e).1) i a).trans m
  grw [← le_of_mul_le_mul_left this pos, ofReal_measureReal]
  exact measure_mono_ae (by filter_upwards [e, k] with v e k n using le_of_not_ge (mt (k _ e).2 n))

theorem integral_window_le {f : PrimePlace L → ℝ} (i : Integrable f (window D 1 P)) (h : ∀ p ∈ primesIn 1 P, WithError D p ε fun v η => f (p, v) ≤ η) :
    ∫ ω, f ω ∂window D 1 P ≤ (window D 1 P).real univ * ε := by
  rw [Marks.window_eq_loads] at i ⊢
  rw [integral_loads (Marks.weights_nonneg _ _) Marks.support_weights.subset i, loads_real_univ (Marks.weights_nonneg _ _),
    Marks.degree_eq Marks.support_weights.subset, Finset.sum_mul]
  refine Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left ?_ (Marks.weights_nonneg ..)
  obtain ⟨η, j, l, e⟩ := h p m
  exact (integral_mono_ae (integrable_loads.1 i p (Marks.weights_of_mem m ▸ Integers.weight_pos p)) j e).trans l

variable (D) in
theorem eventually_window [PrimeWeights] : ∀ᶠ j in atTop, ∀ P, Far j P → (window D 1 P).real univ ∈ Icc 2⁻¹ 2 := by
  simpa only [Marks.window_eq_loads, loads_real_univ (Marks.weights_nonneg _ _), Marks.degree_weights] using
    ((PrimeWeights.tendsto_sum zero_le_one).eventually_mem (Icc_mem_nhds (a := 2⁻¹) (by norm_num) one_lt_two)).far

variable (D p) in
theorem ae_thick_pos : ∀ᵐ v ∂placesOver D p, ∀ h ξ, 0 < h → 0 < D.thick h ξ (p, v) :=
  (ae_ord_pos D p).mono fun _ o _ _ k => mul_pos (mul_pos (mul_pos k (Integers.log_prime_pos p)) (exp_pos _)) o

theorem sqrt_le_affine {x s : ℝ} (h : 0 ≤ x) (p : 0 < s) : √(4 * x) ≤ s⁻¹ * x + s := by
  obtain ⟨y, rfl⟩ : ∃ y, x = s * y := ⟨x / s, by field_simp⟩
  rw [sqrt_le_left (by positivity), inv_mul_cancel_left₀ p.ne']; nlinarith [sq_nonneg (y - s)]

theorem exists_tiny_sq {f : ℕ → ℝ} (h : Tiny f) : ∃ s, Tiny s ∧ ∀ᶠ j in atTop, 0 < s j ∧ f j ≤ s j ^ 2 :=
  exists_tiny (P := fun j s => f j ≤ s ^ 2) fun k => (h (k * 2)).mono fun _ l => by simpa [pow_mul] using le_of_abs_le l

end GaussianFoundations.Motives.Boxes
end
end

-- SlidingFunctions/Levels/Errors.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε ε' a b : ℝ} {Q Q' Q'' : Ω → ℝ → Prop} {f : Ω → ℝ}

def InMean (μ : Measure Ω) (ε : ℝ) (Q : Ω → ℝ → Prop) : Prop := ∃ η : Ω → ℝ, Integrable η μ ∧ ∫ v, η v ∂μ ≤ ε ∧ ∀ᵐ v ∂μ, Q v (η v)

namespace InMean

theorem zero (p : 0 ≤ ε) (h : ∀ v, Q v 0) : InMean μ ε Q := ⟨0, integrable_zero .., by simpa, .of_forall h⟩

theorem mono (h : InMean μ ε Q) (l : ε ≤ ε') (k : ∀ᵐ v ∂μ, ∀ η, Q v η → Q' v η) : InMean μ ε' Q' :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, by filter_upwards [h.2.2, k] with v e k using k _ e⟩

theorem affine [IsFiniteMeasure μ] (h : InMean μ ε Q) (a b : ℝ) (p : 0 ≤ a) (l : a * ε + μ.real univ * b ≤ ε')
    (k : ∀ᵐ v ∂μ, ∀ η, Q v η → Q' v (a * η + b)) : InMean μ ε' Q' := by
  obtain ⟨η, i, m, e⟩ := h
  refine ⟨fun v => a * η v + b, (i.const_mul a).add (integrable_const b), ?_, by filter_upwards [e, k] with v e k using k _ e⟩
  grw [integral_add (i.const_mul a) (integrable_const b), integral_const_mul, m]; simpa

theorem add (h : InMean μ a Q) (h' : InMean μ b Q') (l : a + b ≤ ε) (k : ∀ v x y, Q v x → Q' v y → Q'' v (x + y)) : InMean μ ε Q'' := by
  obtain ⟨η, i, m, e⟩ := h; obtain ⟨η', i', m', e'⟩ := h'
  exact ⟨fun v => η v + η' v, i.add i', by rw [integral_add i i']; linarith, by filter_upwards [e, e'] with v using k _ _ _⟩

theorem sum (d : ℕ) {Q : ℕ → Ω → ℝ → Prop} (h : ∀ k, InMean μ ε (Q k)) :
    InMean μ (d * ε) fun v η => ∃ e : ℕ → ℝ, η = ∑ k ∈ .range d, e k ∧ ∀ k, Q k v (e k) := by
  choose η i m e using h
  refine ⟨fun v => ∑ k ∈ .range d, η k v, integrable_finsetSum _ fun k _ => i k, ?_, (ae_all_iff.2 e).mono fun v h => ⟨_, rfl, h⟩⟩
  grw [integral_finsetSum _ fun k _ => i k, Finset.sum_le_sum fun k _ => m k]; simp

theorem integral_le (h : InMean μ ε Q) (p : ∀ v, 0 ≤ f v) (k : ∀ v η, Q v η → f v ≤ η) : ∫ v, f v ∂μ ≤ ε :=
  let ⟨_, i, m, e⟩ := h; (integral_mono_of_nonneg (.of_forall p) i (e.mono fun _ => k _ _)).trans m

end InMean
end

variable {Z : Flow}

structure Slow (K : Subgroup Z) (A : ℝ) (f : Z → ℝ) : Prop where
  colour (z) : ∀ u ∈ K, Z.pos u = 0 → f (u * z) = f z
  position (z) : ∀ δ ∈ Icc (0 : ℝ) 1, |f (Z.real δ * z) - f z| ≤ A * δ

namespace Slow
variable {K : Subgroup Z} {A : ℝ} {f : Z → ℝ} (h : Slow K A f)
include h

theorem nonneg : 0 ≤ A := by simpa using (abs_nonneg _).trans (h.position 1 1 (by simp))

theorem sub (a : ℝ) : Slow K A fun z => f z - a := ⟨by simpa using h.1, by simpa using h.2⟩

theorem abs_sub_le {z z' : Z} (m : Z.phase (z' * z⁻¹) ∈ K) (l : |Z.pos z' - Z.pos z| ≤ 1) : |f z' - f z| ≤ A * |Z.pos z' - Z.pos z| := by
  have e : z' = Z.real (Z.pos z' - Z.pos z) * (Z.phase (z' * z⁻¹) * z) := by
    rw [← mul_assoc, ← Z.pos_div, div_eq_mul_inv, Z.real_mul_phase, inv_mul_cancel_right]
  rw [← h.colour z _ m (Z.pos_phase _)]
  generalize Z.phase (z' * z⁻¹) * z = x, Z.pos z' - Z.pos z = δ at *
  subst e
  obtain p | p := le_total 0 δ
  · rw [abs_of_nonneg p] at l ⊢; exact h.position x δ ⟨p, l⟩
  · rw [abs_of_nonpos p] at l ⊢
    simpa [Z.real_neg, abs_sub_comm] using h.position (Z.real δ * x) (-δ) ⟨neg_nonneg.2 p, l⟩

theorem continuous (o : IsOpen (K : Set Z)) : Continuous f := continuous_iff_continuousAt.2 fun z => by
  have t : Tendsto (fun z' => |Z.pos z' - Z.pos z|) (𝓝 z) (𝓝 0) := Continuous.tendsto' (Z.continuous_pos.sub continuous_const).abs _ _ (by simp)
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (mul_zero A ▸ t.const_mul A))
  filter_upwards [t.eventually_le_const one_pos, (o.preimage (f := fun z' => Z.phase (z' * z⁻¹)) (Z.continuous_phase.comp (continuous_id.mul continuous_const))).mem_nhds (x := z) (by simp)]
    with z' l m using h.abs_sub_le m l

end Slow

theorem exists_point {K : Subgroup Z} (o : IsOpen (K : Set Z)) : ∃ C : ℕ, ∀ A f, Slow K A f → ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
    |f z| ≤ A * δ + C / δ * ∫ x in unitBand Z (Z.pos z), |f x| := by
  obtain ⟨s, cover⟩ := Z.isCompact_ker.elim_finite_subcover (fun g : Z.ker => (g.1 * ·) ⁻¹' K) (fun _ => o.preimage (by fun_prop))
    fun z m => mem_iUnion.2 ⟨⟨z⁻¹, by simpa⟩, by simp⟩
  refine ⟨s.card, fun A f h z δ ⟨p, l⟩ => ?_⟩
  let E := {x | Z.pos x ∈ Ico (Z.pos z) (Z.pos z + δ) ∧ Z.phase (x * z⁻¹) ∈ K}
  have sub : E ⊆ unitBand Z (Z.pos z) := fun x m => ⟨m.1.1, by linarith [m.1.2]⟩
  have slab : unitBand Z (Z.pos z) ⊆ {x | Z.pos z ≤ Z.pos x ∧ Z.pos x ≤ Z.pos z + 1} := fun _ m => ⟨m.1, m.2.le⟩
  have fin : volume E ≠ ⊤ := ((measure_mono (sub.trans slab)).trans_lt (Z.isCompact_setOf_pos_mem_Icc ..).measure_lt_top).ne
  have i : IntegrableOn (|f ·|) (unitBand Z (Z.pos z)) := ((h.continuous o).abs.continuousOn.integrableOn_compact (Z.isCompact_setOf_pos_mem_Icc ..)).mono_set slab
  have big : δ ≤ s.card * volume.real E := by
    have : {x | Z.pos z ≤ Z.pos x ∧ Z.pos x < Z.pos z + δ} ⊆ ⋃ g ∈ s, (g.1 * ·) ⁻¹' E := fun x m => by
      obtain ⟨g, a, b⟩ := mem_iUnion₂.1 (cover (Z.pos_phase (x * z⁻¹)))
      have e : Z.pos g = 0 := g.2
      refine mem_biUnion a ⟨by simpa [Z.pos_mul, e], ?_⟩
      dsimp only; rwa [mul_assoc, map_mul, Z.phase_apply g, e, neg_zero, Z.real_zero, one_mul]
    replace := (measure_mono (μ := volume) this).trans (measure_biUnion_finset_le ..)
    simp only [measure_preimage_mul, Z.volume_setOf_pos_mem_Ico, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul] at this
    simpa [Measure.real] using (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 this
  have low := (setIntegral_ge_of_const_le (c := |f z| - A * δ) (s := E)
    ((Z.measurable_pos measurableSet_Ico).inter (o.preimage (f := fun x => Z.phase (x * z⁻¹)) (Z.continuous_phase.comp (continuous_id.mul continuous_const))).measurableSet) fin (fun x m => by
      have d : |Z.pos x - Z.pos z| ≤ δ := abs_le.2 ⟨by linarith [m.1.1], by linarith [m.1.2]⟩
      have := (h.abs_sub_le m.2 (d.trans l)).trans (mul_le_mul_of_nonneg_left d h.nonneg)
      linarith [abs_sub_abs_le_abs_sub (f z) (f x), abs_sub_comm (f z) (f x)]) (i.mono_set sub)).trans
    (setIntegral_mono_set i (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ h => sub h))
  rw [← sub_le_iff_le_add']
  obtain q | q := le_total (|f z| - A * δ) 0
  · exact q.trans (by positivity)
  · grw [← low, div_mul_eq_mul_div, le_div_iff₀' p, smul_eq_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right big q

theorem exists_tiny_point {K : Subgroup Z} (o : IsOpen (K : Set Z)) {A ε : ℕ → ℝ} (hA : Moderate A) (hε : Tiny ε) :
    ∃ η, Tiny η ∧ ∀ᶠ j in atTop, ∀ f, Slow K (A j) f → ∀ z, ∫ x in unitBand Z (Z.pos z), |f x| ≤ ε j → |f z| ≤ η j := by
  obtain ⟨C, h⟩ := exists_point o
  obtain ⟨s, hs, sq⟩ := Boxes.exists_tiny_sq hε
  refine ⟨fun j => (A j + C) * s j, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [sq, hs.eventually_le one_pos] with j ⟨p, sq⟩ l f k z e
  grw [h _ f k z _ ⟨p, l⟩, e, sq]; apply le_of_eq; field_simp

structure Serves (J n : ℕ) : Prop where
  large : 16 ≤ log J
  lower : log J ^ 8 ≤ n
  upper : n ≤ log J ^ 9

theorem eventually_log_pow_le (C : ℝ) (k : ℕ) : ∀ᶠ J : ℕ in atTop, C * log J ^ k ≤ J := by
  filter_upwards [(((isLittleO_pow_log_id_atTop (n := k)).const_mul_left C).comp_tendsto tendsto_natCast_atTop_atTop).bound one_pos] with J h
  exact (le_abs_self _).trans (by simpa using h)

theorem tiny_exp_sq : Tiny fun J => exp (-log J ^ 2) := fun k => by
  filter_upwards [eventually_log_ge k, eventually_gt_atTop 0] with J l p
  rw [abs_exp, exp_neg, ← exp_log (x := J ^ k) (by positivity), log_pow, sq]; gcongr

theorem eventually_serves {P : ℕ → Prop} (h : ∀ᶠ J in atTop, P J) : ∀ᶠ n in atTop, ∃ J ≥ n, Serves J n ∧ P J := by
  obtain ⟨J₀, h⟩ := eventually_atTop.1 (h.and <| (eventually_log_ge 256).and <| (eventually_log_pow_le 1 9).and (eventually_ge_atTop 2))
  filter_upwards [eventually_cast_ge (log J₀ ^ 8)] with n l
  obtain ⟨J, a, b, c⟩ : ∃ J ≥ J₀, log J ^ 8 ≤ n ∧ n < log (J + 1 : ℕ) ^ 8 := by
    by_contra! k
    obtain ⟨J, a, b⟩ := ((eventually_ge_atTop J₀).and (eventually_log_ge (n + 1))).exists
    have : log J ^ 8 ≤ n := Nat.le_induction (motive := fun J _ => log J ^ 8 ≤ n) l k J a
    linarith [le_self_pow₀ (a := log J) (n := 8) (le_trans (by simp) b) (by simp)]
  obtain ⟨p, q, r, two⟩ := h J a
  have d : log (J + 1 : ℕ) ≤ 2 * log J := by
    refine le_trans ?_ (log_pow J 2).le; gcongr; norm_cast; nlinarith
  have e : n ≤ log J ^ 9 := by grw [c, d, mul_pow, pow_succ' _ 8]; gcongr; linarith
  exact ⟨J, Nat.cast_le.1 (e.trans (by linarith)), ⟨by linarith, b, e⟩, p⟩

theorem at_level {ε : ℕ → ℝ} (hε : Tiny ε) {P : ℕ → Prop} (h : ∀ᶠ J in atTop, P J) :
    ∃ η, Tiny η ∧ ∀ᶠ n in atTop, 0 < η n ∧ ∃ J, Serves J n ∧ ε J ≤ η n ∧ P J :=
  exists_tiny (P := fun n η => ∃ J, Serves J n ∧ ε J ≤ η ∧ P J) fun k => by
    filter_upwards [eventually_serves (h.and (hε k)), eventually_gt_atTop 0] with n ⟨J, l, s, p, e⟩ _
    exact ⟨J, s, (le_of_abs_le e).trans (by gcongr), p⟩

theorem exists_tiny_above {ε : ℕ → ℝ} (hε : Tiny ε) : ∃ η, Tiny η ∧ ∀ᶠ j in atTop, 0 < η j ∧ ∀ n ≥ j, ε n ≤ η j :=
  exists_tiny (P := fun j η => ∀ n ≥ j, ε n ≤ η) fun k => by
    filter_upwards [eventually_forall_ge_atTop.2 (hε k), eventually_gt_atTop 0] with j h _ n l using (le_of_abs_le (h n l)).trans (by gcongr)

namespace Serves
variable {J n : ℕ} (h : Serves J n) {ξ : ℝ}
include h

theorem far (k : High n ξ) : log J ^ 2 ≤ ξ := le_trans (by
  grw [← h.lower, ← rpow_natCast _ 8, ← rpow_mul (by positivity)]; norm_num) k

theorem gap : log J ^ 3 + 1 ≤ √n := by
  have := h.large
  grw [← h.lower, show log J ^ 8 = (log J ^ 4) ^ 2 by ring, sqrt_sq (by positivity)]
  nlinarith [one_le_pow₀ (a := log J) (n := 3) (by linarith)]

theorem near : (n : ℝ) ^ (1 / 20 : ℝ) + 3 ≤ log J := by
  have := h.large
  grw [h.upper, ← rpow_natCast _ 9, ← rpow_mul (by positivity), rpow_le_rpow_of_exponent_le (z := 1 / 2) (by linarith) (by norm_num),
    ← sqrt_eq_rpow, ← le_sub_iff_add_le, sqrt_le_left (by linarith)]
  nlinarith

end Serves

theorem high_of_le {j n : ℕ} {ξ : ℝ} (h : High n ξ) (l : j ≤ n) : High j ξ := le_trans (by gcongr) h

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
end
end

-- Motives/GaloisMarks/MarkingAverages.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks
end GaussianFoundations.Motives.Marks
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Marks
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] {M N Ω ξ ξ' ℓ P : ℝ}

def GaussianFoundations.Motives.Marks.Beyond (Ω ξ : ℝ) : Prop := Ω ^ 12 ≤ exp ξ

theorem GaussianFoundations.Motives.Marks.Beyond.mono (h : Beyond Ω ξ) (l : ξ ≤ ξ') : Beyond Ω ξ' := le_trans h (by gcongr)
theorem GaussianFoundations.Motives.Marks.Beyond.of_le (h : Beyond Ω ξ) (p : 0 ≤ M) (l : M ≤ Ω) : Beyond M ξ := le_trans (by gcongr) h
theorem GaussianFoundations.Motives.Marks.eventually_beyond (Ω) : ∀ᶠ ξ in atTop, Beyond Ω ξ := tendsto_exp_atTop.eventually_ge_atTop _

theorem GaussianFoundations.Motives.Marks.Beyond.error (h : Beyond Ω ξ) (p : 0 < Ω) : Ω * exp (-ξ / 4) ≤ (Ω ^ 2)⁻¹ := by
  have : Ω ^ 3 ≤ exp (ξ / 4) := le_of_pow_le_pow_left₀ four_ne_zero (exp_pos _).le (by rw [← pow_mul, ← exp_nat_mul]; exact h.trans_eq (by ring_nf))
  grw [neg_div, exp_neg, ← this]; field_simp; rfl

variable (D G) in
structure GaussianFoundations.Motives.Marks.Setup extends Strips D G where
  γ : G →* Aut L
  m : L.SubspaceFlag
  b : ℝ
  one_le : 1 ≤ b
  neutral : m.In (Neutral ·)
  markingLawSupportedInIcc : m.LawSupportedIn (Icc (-b) b)
  mean : m.mean = 0
  S : Set Site
  countable : S.Countable
  disjoint : Disjoint C.sites S
  on (g) : (γ g • m).In (On S ·)
  (ι x y : ℝ)
  cut : 0 < x ∧ x ≤ y ∧ y < ι ∧ ι ≤ 1 / 2 ∧ y - x ≤ ι / 2

namespace GaussianFoundations.Motives.Marks.Setup
end GaussianFoundations.Motives.Marks.Setup
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Marks GaussianFoundations.Motives.Marks.Setup
variable (A : Setup D G)

theorem GaussianFoundations.Motives.Marks.Setup.ι_pos : 0 < A.ι := by grind [A.cut]
theorem GaussianFoundations.Motives.Marks.Setup.b_pos : 0 < A.b := one_pos.trans_le A.one_le

structure GaussianFoundations.Motives.Marks.Setup.BoundsData (M : ℝ) : Prop where
  big : 10000 ≤ M
  b : 100 * A.b ≤ M * A.ι
  Γ : 100 * A.b * A.Γ ≤ M * A.ι ^ 2
  weighs : Weighs M
  good (p : Nat.Primes) : M < p → p ∈ A.C.good

namespace GaussianFoundations.Motives.Marks.Setup.BoundsData
end GaussianFoundations.Motives.Marks.Setup.BoundsData
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Marks GaussianFoundations.Motives.Marks.Setup GaussianFoundations.Motives.Marks.Setup.BoundsData
variable {A} (h : A.BoundsData M)
include h

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.pos : 0 < M := by linarith [h.big]
theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.one_le : 1 ≤ M := by linarith [h.big]
theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.b_le : 200 * A.b ≤ M := by nlinarith [h.b, A.cut.2.2.2.1, h.pos]

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.Γ_le : 400 * A.Γ ≤ M := by
  have := h.Γ; have n := A.Γ_nonneg; have p := h.pos; have i := A.ι_pos
  grw [← A.one_le, A.cut.2.2.2.1] at this; linarith

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.mono (l : M ≤ N) : A.BoundsData N :=
  ⟨h.big.trans l, h.b.trans (by have := A.ι_pos; gcongr), h.Γ.trans (by gcongr), h.weighs.mono l, fun p k => h.good p (l.trans_lt k)⟩

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.le_pow (n : ℕ) (k : n ≠ 0 := by norm_num) : M ≤ M ^ n := le_self_pow₀ h.one_le k
theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.pow_le (m n : ℕ) (k : m ≤ n := by norm_num) : M ^ m ≤ M ^ n := pow_le_pow_right₀ h.one_le k
theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.pow (n : ℕ) (k : n ≠ 0 := by norm_num) : A.BoundsData (M ^ n) := h.mono (h.le_pow n k)

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.gap (m n : ℕ) (k : m < n := by norm_num) : 10000 * M ^ m ≤ M ^ n := by have := h.pos; grw [h.big, ← pow_succ', h.pow_le _ _ k]

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.inv_gap (m n : ℕ) (k : m < n := by norm_num) : 10000 * (M ^ n)⁻¹ ≤ (M ^ m)⁻¹ := by
  have := h.pos; field_simp; exact h.gap m n k

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.lt_exp (f : Beyond M ξ) : M < exp ξ := (lt_self_pow₀ (by linarith [h.big]) (by norm_num)).trans_le f
theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.far_pos (f : Beyond M ξ) : 0 < ξ := one_lt_exp_iff.1 (h.one_le.trans_lt (h.lt_exp f))

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.far_good (f : Beyond M ξ) {p : Nat.Primes} (l : ξ ≤ log p) : p ∈ A.C.good :=
  h.good p ((h.lt_exp f).trans_le ((le_log_iff_exp_le (prime_pos p)).1 l))

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.weight (f : Beyond M ξ) (n : 0 ≤ ℓ) (l : ξ ≤ P) : ℓ - (M ^ 2)⁻¹ ≤ (weights ℓ P).degree ∧ (weights ℓ P).degree ≤ ℓ + (M ^ 2)⁻¹ := by
  have := abs_le.1 ((h.weighs n l).trans (f.error h.pos)); constructor <;> linarith

end

def GaussianFoundations.Motives.Marks.Setup.load (ξ : ℝ) : Nat.Primes →₀ ℝ := A.ι⁻¹ • (weights A.x ξ + weights (A.ι - A.y) (ξ + A.y))

def GaussianFoundations.Motives.Marks.Setup.len : ℝ := A.x + (A.ι - A.y)

theorem GaussianFoundations.Motives.Marks.Setup.len_mem : A.ι / 2 ≤ A.len ∧ A.len ≤ A.ι := by grind [A.cut, len]

theorem GaussianFoundations.Motives.Marks.Setup.load_apply (ξ p) : A.load ξ p =
    if ξ ≤ log p ∧ log p < ξ + A.x ∨ ξ + A.y ≤ log p ∧ log p < ξ + A.ι then A.ι⁻¹ * (log p / p) else 0 := by
  have := A.cut
  simp only [load, Finsupp.smul_apply, Finsupp.add_apply, weights_apply, smul_eq_mul]; split_ifs <;> grind

theorem GaussianFoundations.Motives.Marks.Setup.load_nonneg (ξ p) : 0 ≤ A.load ξ p := by have := weight_pos p; have := A.ι_pos; rw [load_apply]; positivity

theorem GaussianFoundations.Motives.Marks.Setup.mem_of_load {p} (h : A.load ξ p ≠ 0) : ξ ≤ log p ∧ log p < ξ + 1 / 2 := by have := A.cut; rw [load_apply] at h; grind

def GaussianFoundations.Motives.Marks.Setup.mark (ω : PrimePlace L) : L.SubspaceFlag := (A.γ (A.F ω))⁻¹ • A.m

theorem GaussianFoundations.Motives.Marks.Setup.avg (ξ) : Avg D (A.load ξ) (exp (ξ - A.t)) A.mark := ⟨A.load_nonneg ξ, exp_pos _, A.marks.map fun g => (A.γ g)⁻¹ • A.m⟩

def GaussianFoundations.Motives.Marks.Setup.Y (ξ : ℝ) (g : G) : L.SubspaceFlag := A.γ g • average D (A.load ξ) (exp (ξ - A.t)) A.mark

theorem GaussianFoundations.Motives.Marks.Setup.smul_Y (ξ g f) : A.γ g • A.Y ξ f = A.Y ξ (g * f) := by simp [Y, mul_smul]
theorem GaussianFoundations.Motives.Marks.Setup.smul_step (ξ g f τ) : A.γ g • A.Y ξ f τ = A.Y ξ (g * f) τ := by rw [← smul_Y]; rfl
theorem GaussianFoundations.Motives.Marks.Setup.rk_Y (ξ g τ) : rk (A.Y ξ g τ) = rk (A.Y ξ 1 τ) := by simp [Y]

variable {A} in
theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.degree (h : A.BoundsData M) (f : Beyond M ξ) : |A.ι * (A.load ξ).degree - A.len| ≤ 2 * (M ^ 2)⁻¹ := by
  obtain ⟨a, b, c, -⟩ := A.cut
  have := h.weight f a.le le_rfl; have := h.weight f (sub_nonneg.2 c.le) (P := ξ + A.y) (by linarith)
  rw [load, degree_smul, map_add, mul_inv_cancel_left₀ A.ι_pos.ne', len, abs_le]; constructor <;> linarith

variable {A} in
theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.degree_le (h : A.BoundsData M) (f : Beyond M ξ) : (A.load ξ).degree ≤ 2 := by
  have : (M ^ 1)⁻¹ ≤ A.ι := by rw [pow_one, inv_le_iff_one_le_mul₀' h.pos]; linarith [h.b, A.one_le]
  nlinarith [(abs_le.1 (h.degree f)).2, A.ι_pos, A.len_mem, h.inv_gap 1 2]

variable [Averages L]

@[simp] theorem GaussianFoundations.Motives.Marks.Setup.mean_Y (ξ g) : (A.Y ξ g).mean = 0 := by simp [Y, mean_average (A.avg ξ), mark, A.mean]
theorem GaussianFoundations.Motives.Marks.Setup.bundle_markingAverage (ξ g τ) : Bdl (A.Y ξ g τ) := by simpa [Y] using isBundle_average (A.avg ξ) τ

theorem GaussianFoundations.Motives.Marks.Setup.Y_eq (ξ g) : average D (A.load ξ) (exp (ξ - A.t)) (fun ω => A.γ (g * (A.F ω)⁻¹) • A.m) = A.Y ξ g := by
  simp [Y, ← average_aut (A.avg ξ), mark, mul_smul]

theorem GaussianFoundations.Motives.Marks.Setup.on_Y (ξ g τ) : On A.S (A.Y ξ g τ) :=
  A.Y_eq ξ g ▸ on_average ((A.avg ξ).of_marks (A.marks.map fun f => A.γ (g * f⁻¹) • A.m)) (fun _ => A.on _) τ

namespace GaussianFoundations.Motives.Marks.Setup.BoundsData
end GaussianFoundations.Motives.Marks.Setup.BoundsData
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Marks GaussianFoundations.Motives.Marks.Setup GaussianFoundations.Motives.Marks.Setup.BoundsData
variable {A} (h : A.BoundsData M) (f : Beyond M ξ)
include h f

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.markingAverage_lawSupportedIn (g) : (A.Y ξ g).LawSupportedIn (Icc (-(2 * A.b)) (2 * A.b)) := by
  have := mul_le_mul_of_nonneg_right (h.degree_le f) A.b_pos.le
  exact (Aut.lawSupportedIn_smul_iff ..).2 <| ((A.avg ξ).average_lawSupportedIn (.of_forall fun _ => (Aut.lawSupportedIn_smul_iff ..).2 A.markingLawSupportedInIcc)).mono
    (Icc_subset_Icc (by linarith) this)

omit h f [Averages L] [Sheaves L] [Places L] in
theorem GaussianFoundations.Motives.Marks.norm_le {y : L.SubspaceFlag} {b : ℝ} (h : y.LawSupportedIn (Icc (-b) b)) (p : 0 ≤ b) : ‖y‖ ≤ b :=
  sqrt_le_iff.2 ⟨p, (integral_mono_ae y.integrable_sq (integrable_const (b ^ 2)) (Eventually.mono h fun _ h => sq_le_sq' h.1 h.2)).trans (by simp)⟩

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.ht_Y (g τ) : ht (A.Y ξ g τ) ≤ M * exp (ξ - A.t) := by
  have := A.b_pos
  grw [Y, Aut.smul_apply, Aut.ht_smul _ (isBundle_average (A.avg ξ) τ), (A.avg ξ).ht_step_le, (A.avg ξ).integral_le (C := A.b) (fun _ => Flag.norm_nonneg _)
    (.of_forall fun _ => by simpa [mark] using norm_le A.markingLawSupportedInIcc this.le), h.degree_le f]
  nlinarith [h.b_le, exp_pos (ξ - A.t)]

theorem GaussianFoundations.Motives.Marks.Setup.BoundsData.step_le (f' : Beyond M ξ') {d : ℝ} (l : |ξ - ξ'| ≤ d) (k : M⁻¹ ≤ d) (one : d ≤ 1) (g τ) : A.Y ξ g τ ≤ A.Y ξ' g (τ - 12 * A.b / A.ι * d) := by
  obtain ⟨a, b, c, e, -⟩ := A.cut
  have i := A.ι_pos; have := A.b_pos
  set z := min ξ ξ'
  have fz : Beyond M z := by obtain e | e := min_choice ξ ξ' <;> simpa only [z, e]
  have p : 0 ≤ d := (abs_nonneg _).trans l
  have key (ℓ c q) : |weights ℓ (ξ + c) q - weights ℓ (ξ' + c) q| ≤ weights d (z + c) q + weights d (z + (c + ℓ)) q := by
    have := weight_pos q; simp only [weights_apply]; generalize log q / q = r at *; clear * - this l; grind
  have W (c) (n : 0 ≤ c) : (weights d (z + c)).degree ≤ 2 * d := by
    have := h.inv_gap 1 2; rw [pow_one] at this; linarith [h.weight fz p (le_add_of_nonneg_right n)]
  refine (Aut.smul_le_smul _).2 <| ((A.avg ξ).shift_loads (A.avg ξ') (fun _ => (Aut.lawSupportedIn_smul_iff ..).2 A.markingLawSupportedInIcc) (u := A.ι⁻¹ •
    ((weights d (z + 0) + weights d (z + (0 + A.x))) + (weights d (z + A.y) + weights d (z + (A.y + (A.ι - A.y)))))) (fun q => ?_) τ).trans
    (Flag.step_le _ ?_)
  · simp only [load, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
    grw [← key, ← key, ← abs_add_le, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 i), add_sub_add_comm, add_zero, add_zero]
  · have : |exp (ξ - A.t) - exp (ξ' - A.t)| / exp (ξ - A.t) ≤ 2 * d := by
      rw [abs_sub_comm] at l ⊢
      grw [← abs_exp (ξ - A.t), ← abs_div, abs_exp, sub_div, div_self (exp_pos _).ne', ← exp_sub, sub_sub_sub_cancel_right,
        abs_exp_sub_one_le (l.trans one), l]
    simp only [degree_smul, map_add]
    grw [h.degree_le f', this, W _ le_rfl, W _ (by linarith), W _ (by linarith), W _ (by linarith)]
    gcongr τ - ?_; field_simp; nlinarith

end
end
end
end
end

-- Motives/GaloisMarks/StripProfiles.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] {M Ω ξ ℓ e δ ε : ℝ} {w : ℕ}

theorem Strips.profiles (A : Strips D G) (ξ f) (k : Fits w ℓ e) : A.C.Profiles fun g => A.strip ξ ℓ e (g * f) :=
  ⟨fun _ => A.isOpenProfile _ _ _ k.thick.le, fun _ => A.energy_ne_top _ _ k, fun a b => mul_right_cancel ((mem_of_constIndicatorProfile_pos a).2.symm.trans (mem_of_constIndicatorProfile_pos b).2)⟩

theorem Strips.sum_mass_mul [Fintype G] (A : Strips D G) (ξ f) (p : 0 ≤ ℓ) : ∑ g, mass (A.strip ξ ℓ e (g * f)) = e * ℓ := by
  simpa only [A.mass_eq _ _ _ p] using A.sum_mass ξ e p

abbrev Strips.probe (A : Strips D G) (Ω ξ : ℝ) (g : G) := A.strip ξ (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ g

abbrev Strips.StripKernel (A : Strips D G) (w : ℕ) (Ω ξ : ℝ) (g : G) := A.K w ξ (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ g

abbrev cop (G : Type) [Fintype G] (w : ℕ) : ℝ := co G w (((w : ℝ) ^ 5) ^ 2)⁻¹ (((w : ℝ) ^ 5) ^ 5)⁻¹

namespace Setup
variable (A : Setup D G)

def start (i : Bool) : ℝ := bif i then A.y else 0
def length (i : Bool) : ℝ := bif i then A.ι - A.y else A.x

theorem isMark (g) {B} (l : A.b ≤ B) : A.C.IsMark B (A.γ g • A.m) :=
  ⟨(Aut.lawSupportedIn_smul_iff ..).2 (A.markingLawSupportedInIcc.mono (Icc_subset_Icc (by simpa) l)), by simp [A.mean], fun τ => On.compl (A.on g τ) A.disjoint⟩

namespace BoundsData
variable {A}

theorem inv_le (k : A.BoundsData Ω) (n : ℕ) (p : n ≠ 0 := by norm_num) : 0 < (Ω ^ n)⁻¹ ∧ (Ω ^ n)⁻¹ ≤ 10000⁻¹ :=
  ⟨inv_pos.2 (k.pow n p).pos, inv_anti₀ (by norm_num) (k.pow n p).big⟩

variable (h : A.BoundsData w)
include h

theorem fits (k : A.BoundsData Ω) : Fits w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ :=
  ⟨(k.inv_le 2).1, by linarith [k.inv_le 2], (k.inv_le 5).1, by linarith [k.inv_le 5, h.big]⟩

theorem fits_length (i) : Fits w (A.length i) A.ι⁻¹ := by
  have := A.cut
  refine ⟨?_, ?_, inv_pos.2 A.ι_pos, (inv_le_iff_one_le_mul₀ A.ι_pos).2 (by linarith [h.b, A.one_le])⟩ <;> cases i <;> simp [length] <;> linarith

variable [Fintype G]

theorem isLocalizedTestProfile_probe (k : A.BoundsData Ω) (ξ f) (l : (Ω ^ 2)⁻¹ ≤ ε) (s : ε ≤ 1 / 4) : A.C.IsLocalizedTestProfile (ξ - A.t) ε fun g => A.probe Ω ξ (g * f) := by
  have p := k.pos; have i := h.fits k
  refine ⟨A.profiles ξ f i, s, ?_, fun a => ⟨(mem_of_constIndicatorProfile_pos a).1.1.le, by linarith [(mem_of_constIndicatorProfile_pos a).1.2]⟩,
    fun _ z => (constIndicatorProfile_le i.thick.le z).trans (by linarith [k.inv_gap 2 5, i.thick]), ?_⟩
  · simp only [A.mass_eq _ _ _ i.pos.le]; positivity
  · simp only [A.mass_eq _ _ _ i.pos.le, Finset.mul_sum, Finset.sum_mul]; gcongr with g
    grw [A.toReal_energy_le _ _ i, ← l]; field_simp; linarith [k.Γ_le]

abbrev background : Background A.C w where
  I := Bool × G
  bound := 8 * A.b
  ψ i := A.strip (-(A.start i.1 + A.length i.1)) (A.length i.1) A.ι⁻¹ i.2
  mark i := A.γ i.2 • A.m
  height := 0
  bound_pos := by linarith [A.one_le]
  profiles := ⟨fun _ => A.isOpenProfile _ _ _ (inv_pos.2 A.ι_pos).le, fun i => A.energy_ne_top _ _ (h.fits_length i.1), fun {i j z} a b => by
    obtain ⟨a, c⟩ := mem_of_constIndicatorProfile_pos a; obtain ⟨b, d⟩ := mem_of_constIndicatorProfile_pos b
    refine Prod.ext ?_ (c.symm.trans d)
    have := A.cut
    revert a b; cases i.1 <;> cases j.1 <;> simp [start, length] <;> intros <;> linarith⟩
  isMark i := A.isMark _ (by linarith [A.one_le])
  ht_mark i τ := neutral_iff_le.1 ((Aut.neutral_smul _).2 (A.neutral τ))
  wide := by
    simp only [Fintype.sum_prod_type, A.sum_mass _ _ (h.fits_length _).pos.le]
    have : A.ι⁻¹ * A.len ≤ 1 := inv_mul_le_one_of_le₀ A.len_mem.2 A.ι_pos.le
    simp [length, len] at this ⊢; nlinarith [h.b_le, A.b_pos]

theorem top_eq : h.background.top = 8 * A.b * (A.len / A.ι) := by
  simp only [Background.top, Fintype.sum_prod_type, A.sum_mass _ _ (h.fits_length _).pos.le]
  simp only [length, len, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]; ring

theorem top_mem : 4 * A.b ≤ h.background.top ∧ h.background.top ≤ 8 * A.b := by
  have := A.ι_pos; have := A.b_pos
  rw [top_eq]; constructor <;> field_simp <;> linarith [A.len_mem]

theorem cost_background_le_mul_exp_neg : h.background.cost ≤ w * exp (-A.t) := by
  have := A.ι_pos; have := A.b_pos; have := h.pos; have := A.Γ_nonneg
  refine (Finset.sum_le_card_nsmul _ _ (w * exp (-A.t) / (2 * Fintype.card G)) fun i _ => ?_).trans_eq (by simp; field_simp)
  have f := h.fits_length i.1; have := f.pos
  have e : -(A.start i.1 + A.length i.1) - A.t ≤ -A.t := by have := A.cut; cases i.1 <;> simp [start, length] <;> linarith
  dsimp only
  grw [(A.comass_le _ _ f).2, A.toReal_energy_le _ _ f, e, mul_zero, add_zero]; field_simp
  have l : A.length i.1 ≤ A.ι := by have := A.cut; cases i.1 <;> simp [length] <;> linarith
  have a := mul_le_mul_of_nonneg_left h.Γ A.b_pos.le
  have b := mul_le_mul_of_nonneg_left h.b_le (a := w * A.ι ^ 2) (by positivity)
  grw [l]; nlinarith [show 0 ≤ w ^ 2 * A.ι ^ 2 by positivity]

theorem free {φ : A.Z → ℝ} (k : ∀ z, 0 < φ z → 0 ≤ A.Z.pos z + A.t ∨ A.Z.pos z + A.t ∈ Icc (-A.y) (-A.x) ∨ A.Z.pos z + A.t ≤ -1) :
    h.background.Free φ := fun i z z' a b e => by
  have a := (mem_of_constIndicatorProfile_pos a).1; have b := k z' b; have := A.cut
  revert a; cases i.1 <;> simp only [start, length, Bool.cond_true, Bool.cond_false, mem_Ioo, mem_Icc] at * <;> grind

theorem sees [Averages L] (l : w ≤ Ω) (far : Beyond Ω ξ) (f) (d : Ω⁻¹ ≤ δ) (s : δ ≤ 1 / 2) :
    h.background.Sees (ξ - A.t) δ (fun g => A.probe Ω ξ (g * f)) (A.load ξ) fun g ω => A.γ (g * f * (A.F ω)⁻¹) • A.m := by
  classical
  have k := h.mono l
  have i := A.ι_pos; have b := A.b_pos; have p := k.pos; have := h.pos
  have e : (Ω ^ 2)⁻¹ ≤ δ ^ 2 := by grw [← inv_pow, d]
  have big : 100 * A.b / A.ι * (Ω ^ 2)⁻¹ ≤ δ ^ 2 * w := by grw [e, mul_comm, (div_le_iff₀ i).2 h.b]
  obtain ⟨c₁, c₂, c₃, c₄, -⟩ := A.cut
  refine ⟨(inv_pos.2 p).trans_le d, h.isLocalizedTestProfile_probe k ξ f e (by nlinarith [inv_pos.2 p]),
    fun g => (A.avg ξ).of_marks (A.marks.map fun x => A.γ (g * f * x⁻¹) • A.m), fun g ω => A.isMark _ (by dsimp; linarith), ?_, fun g z => ?_, fun g => ?_⟩
  · rw [top_eq, ← mul_sub, sub_div' i.ne', mul_comm _ A.ι, abs_mul, abs_div]
    grw [k.degree far, ← big, abs_of_pos i, abs_of_pos (by dsimp; positivity)]; dsimp; field_simp; norm_num
  · have : ∑ p ∈ (A.load ξ).support, log p / p = A.ι * (A.load ξ).degree := by
      rw [degree_eq le_rfl, Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finsupp.mem_support_iff] at hq; rw [load_apply] at hq ⊢; split_ifs at hq ⊢ <;> first | contradiction | field_simp
    rw [this]
    exact mul_le_mul ((constIndicatorProfile_le (by positivity) z).trans (by linarith [k.inv_gap 2 5, k.inv_le 5])) (by nlinarith [k.degree_le far, h.big])
      (mul_nonneg i.le (A.avg ξ).degree_nonneg) (sq_nonneg _)
  set E := fun (q : Nat.Primes) => if log q < ξ + (Ω ^ 2)⁻¹ ∨ ξ + A.y ≤ log q ∧ log q < ξ + A.y + (Ω ^ 2)⁻¹ then (1 : ℝ) else 0
  have int : Integrable (fun ω => E ω.1) (loads D (A.load ξ)) := (IsMarks.of_prime E).integrable id
  refine ⟨fun ω => E ω.1, int, ?_, ae_loads.2 fun q hq => ?_⟩
  · set u := A.ι⁻¹ • (weights (Ω ^ 2)⁻¹ ξ + weights (Ω ^ 2)⁻¹ (ξ + A.y))
    have : ∫ ω, E ω.1 ∂loads D (A.load ξ) ≤ u.degree := by
      rw [integral_loads (A.load_nonneg ξ) (Finset.subset_union_left (s₂ := u.support)) int, degree_eq (Finset.subset_union_right (s₁ := (A.load ξ).support))]
      gcongr with q
      have := mul_pos (inv_pos.2 i) (weight_pos q)
      simp only [integral_const, probReal_univ, one_mul, u, E, load_apply, Finsupp.smul_apply, Finsupp.add_apply, weights_apply, smul_eq_mul,
        mul_add, mul_ite, mul_zero, mul_one]
      generalize A.ι⁻¹ * (log q / q) = r at *; generalize (Ω ^ 2)⁻¹ = e; clear * - this c₁ c₂; grind
    simp only [u, degree_smul, map_add] at this
    dsimp only
    grw [this, (k.weight far (by positivity) le_rfl).2, (k.weight far (by positivity) (by linarith)).2, ← big]; field_simp; norm_num
  · filter_upwards [A.col_frob (k.far_good far (A.mem_of_load hq.ne').1)] with v hv lt
    have z : E q = 0 := by simp only [E] at lt ⊢; split_ifs at lt ⊢ <;> simp at lt ⊢
    obtain ⟨j, x, y⟩ : ∃ j, ξ + A.start j + (Ω ^ 2)⁻¹ ≤ log q ∧ log q < ξ + A.start j + A.length j := by
      have hq := hq.ne'
      simp only [E, load_apply, Bool.exists_bool, start, length, Bool.cond_true, Bool.cond_false, ite_ne_right_iff] at z hq ⊢
      replace hq := hq.1; generalize (Ω ^ 2)⁻¹ = e at *; clear * - z hq; grind
    refine ⟨k.far_good far (A.mem_of_load hq.ne').1, (j, g * f * (A.F (q, v))⁻¹), (rampDist₁_le_dist ..).trans (by simp [z]), fun u hu => ?_⟩
    obtain ⟨⟨a, a'⟩, c⟩ := mem_of_constIndicatorProfile_pos hu
    dsimp only [Strips.strip]
    rw [slab_apply_of_mem, z, load_apply]
    · have := weight_pos q; split_ifs <;> [linarith; (rw [mul_zero]; positivity)]
    · simp [hv, c, A.C.pos_frob]; constructor <;> linarith

end BoundsData
end Setup
end GaussianFoundations.Motives.Marks
end
end

-- Motives/GaloisMarks/Sections.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos)
open Rules (IsOpenProfile mass comass)
open scoped BigOperators
variable {L : Lin} [World L] {X X' R : L.Sub Unit} {H a c τ Ω ξ ξ' : ℝ}

def surplus (y : L.SubspaceFlag) (τ : ℝ) : ℝ := ∫ x, max (x - τ) 0 ∂y.law

theorem surplus_sub (y : L.SubspaceFlag) (τ) (p : 0 ≤ c) : c * rk (y (τ + c)) ≤ surplus y τ - surplus y (τ + c) ∧ surplus y τ - surplus y (τ + c) ≤ c * rk (y τ) := by
  have l : τ ≤ τ + c := by linarith
  have i : IntervalIntegrable (fun t => rk (y t)) volume τ (τ + c) := Antitone.intervalIntegrable fun _ _ l => rk_mono (y.step_le l)
  rw [surplus, surplus, ← (integral_above y _).2, ← (integral_above y _).2, intervalIntegral.integral_Ioi_sub_Ioi (integral_above y _).1 l]
  exact ⟨by simpa using intervalIntegral.integral_mono_on l intervalIntegrable_const i fun _ h => rk_mono (y.step_le h.2),
    by simpa using intervalIntegral.integral_mono_on l i intervalIntegrable_const fun _ h => rk_mono (y.step_le h.1)⟩

theorem trimmed_bot : Trimmed H (⊥ : L.Sub Unit) := ⟨Bdl.bot, fun _ l => by simp [le_bot_iff.1 l]⟩

theorem trimmed_sup (h : Trimmed H X) (k : Trimmed H X') : Trimmed H (X ⊔ X') := ⟨Bdl.sup h.bdl k.bdl, fun {Y} b l => by
  have x := k.ht_sub_ht_inf_le_mul_exc b; have y := h.ht_sub_ht_inf_le_mul_exc (Bdl.sup k.bdl b)
  have u := ht_sup_add_inf k.bdl b; have v := ht_sup_add_inf h.bdl (Bdl.sup k.bdl b)
  simp only [exc, ← sup_assoc, sup_eq_left.2 l] at x y v; linarith⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G] {w : ℕ} {Q T : ℝ → L.Sub Unit} {p : Nat.Primes}

namespace Setup
variable (A : Setup D G) (w)

def Zeros (U : Set Nat.Primes) (Ω ξ a : ℝ) (R : L.Sub Unit) : Prop :=
  ∀ g, Vanishes D U ((a - ((w : ℝ) ^ 7)⁻¹ / 2) * exp (ξ - A.t)) R (A.StripKernel w Ω ξ g)

structure IsBand (Q : ℝ → L.Sub Unit) : Prop where
  anti : Antitone Q
  bdl (a : ℝ) : Bdl (Q a)
  ht_le (a : ℝ) : ht (Q a) ≤ w * exp (-A.t)
  on (a : ℝ) : On A.C.sites (Q a)
  band : ∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → A.Z.pos z < -(A.t + 1)) ∧ ∀ a ∈ Ioo (0 : ℝ) w, Q a = A.C.K w (a • ϑ)
  le_rk : ∀ a ∈ Icc (0 : ℝ) w, w - a ≤ w * rk (Q a)
  zeros {Ω ξ : ℝ} : w ^ 5 ≤ Ω → Beyond Ω ξ → ∀ a ∈ Icc (0 : ℝ) w, A.Zeros w {p | ξ + 1 < log p} Ω ξ a (Q a)

structure Below (ξ₀ τ e : ℝ) (X : L.Sub Unit) : Prop where
  trimmed : Trimmed (w ^ 9 * exp (-A.t)) X
  le {Ω ξ : ℝ} : w ^ 5 ≤ Ω → Beyond Ω ξ → ξ₀ < ξ → 𝔼 g, exc X (A.StripKernel w Ω ξ g ⊔ A.Y ξ g τ) ≤ e * co G w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹

namespace BoundsData
variable {A w} [Averages L] [Stepanov L] (h : A.BoundsData w)
include h

omit [Averages L] in
theorem exists_isBand : ∃ Q, A.IsBand w Q := by
  have p := h.pos
  obtain ⟨Q, a, b, c, d⟩ := Stepanov.exists_zeros A.C (w := w) (A.t + 1) (η := min ((w : ℝ) ^ 8)⁻¹ (w * exp (-A.t))) (by simpa using p) (by positivity)
  refine ⟨Q, a, fun a => (b a).1, fun a => (b a).2.1.trans (min_le_right ..), fun a => (b a).2.2, c, fun a m => (d a m).1, fun {Ω ξ} l f a m g => ?_⟩
  have k := (h.pow 5).mono l
  have := (d a m).2 G _ _ _ g (h.isLocalizedTestProfile_probe k ξ 1 le_rfl (by linarith [k.inv_le 2])) (by linarith [k.far_pos f])
  simp only [mul_one] at this
  refine this.mono (fun q (n : ξ - A.t + (A.t + 1) < log q) => show ξ + 1 < log q by linarith only [n]) ?_
  grw [min_le_left, ← l]; gcongr ?_ * _
  rw [show 2 * (((w : ℝ) ^ 5) ^ 2)⁻¹ * w = 2 * ((w : ℝ) ^ 9)⁻¹ by field_simp]; linarith [h.inv_gap 7 8, h.inv_gap 7 9, h.inv_le 7]

section
variable (l : w ^ 5 ≤ Ω) (f : Beyond Ω ξ)
include l f

omit [Stepanov L] in
theorem sees' : h.background.Sees (ξ - A.t) ((w : ℝ) ^ 4)⁻¹ (A.probe Ω ξ) (A.load ξ) fun g ω => A.γ (g * (A.F ω)⁻¹) • A.m := by
  simpa only [mul_one] using h.sees ((h.le_pow 5).trans l) f 1 (inv_anti₀ (h.pow 4).pos ((h.pow_le 4 5).trans l)) (by linarith [h.inv_le 4])

omit [Averages L] [Stepanov L] in
theorem slope_le : w ^ 9 * exp (-A.t) ≤ ((w : ℝ) ^ 4)⁻¹ ^ 2 * (∑ g, mass (A.probe Ω ξ g)) * exp (ξ - A.t) := by
  have := h.pos; have k := (h.pow 5).mono l; have := k.pos
  grw [A.sum_mass _ _ (by positivity), sub_eq_add_neg, exp_add, ← show _ ≤ exp ξ from f]; field_simp; grw [← l, ← pow_mul, h.pow_le 17 25]

omit [Averages L] [Stepanov L] in
theorem deep (q : A.IsBand w Q) (z : A.Zeros w {p | log p < ξ} Ω ξ a R) (b : Bdl X) (k : X ≤ R ⊓ Q c) (m : c ∈ Icc (0 : ℝ) w)
    (e : a + c = w - h.background.top + τ) : h.background.Deep (ξ - A.t) ((w : ℝ) ^ 4)⁻¹ (A.probe Ω ξ) (A.load ξ) τ X := fun g => by
  refine (((z g).inf (q.zeros l f c m g) (disjoint_left.2 fun p (a : log p < ξ) (b : ξ + 1 < log p) => by linarith)).of_le b k).mono
    (fun p hp => by_contra fun n => ?_) ?_
  · have := A.mem_of_load n; obtain (a : log p < ξ) | (b : ξ + 1 < log p) := hp <;> linarith
  · have := h.pos; rw [← e]; apply le_of_eq; field_simp; ring

omit f [Stepanov L] in
theorem meanAbove_eq (τ) :
    meanAbove (A.probe Ω ξ) (fun g => average D (A.load ξ) (exp (ξ - A.t)) fun ω => A.γ (g * (A.F ω)⁻¹) • A.m) τ = surplus (A.Y ξ 1) τ := by
  have := ((h.pow 5).mono l).pos
  simp only [meanAbove, Y_eq, surplus]; simp only [Y, Aut.law_smul, ← Finset.sum_mul]
  rw [A.sum_mass _ _ (by positivity)]; field_simp

theorem rk_le (k : X ≤ h.background.sections) (d : h.background.Deep (ξ - A.t) ((w : ℝ) ^ 4)⁻¹ (A.probe Ω ξ) (A.load ξ) τ X)
    (t : ht X ≤ w ^ 9 * exp (-A.t)) : w * rk X ≤ surplus (A.Y ξ 1) τ + 100 * ((w : ℝ) ^ 4)⁻¹ * w :=
  h.meanAbove_eq l τ ▸ Stepanov.rk_le (h.sees' l f) k d <| t.trans <| (h.slope_le l f).trans <| by
    have := (h.sees' l f).probe.mass_pos; gcongr; nlinarith [h.inv_le 4]

variable (q : A.IsBand w Q) (z : A.Zeros w {p | log p < ξ} Ω ξ a R) (n : Neutral R) (r : w * rk R = w - a) (m : a ∈ Icc (0 : ℝ) (w / 2))
include q z n r m

omit [Averages L] [Stepanov L] in
theorem isChain : h.background.IsChain (w ^ 9 * exp (-A.t)) ((w : ℝ) ^ 4)⁻¹ (fun τ => R ⊓ Q (w - h.background.top + τ - a)) ∧
    ∀ τ ∈ Icc (-h.background.top) h.background.top,
      h.background.Deep (ξ - A.t) ((w : ℝ) ^ 4)⁻¹ (A.probe Ω ξ) (A.load ξ) τ (R ⊓ Q (w - h.background.top + τ - a)) := by
  have p := h.pos; have := h.top_mem; have := h.b_le
  have e : ((w : ℝ) ^ 4)⁻¹ ^ 2 * (w ^ 9 * exp (-A.t)) = w * exp (-A.t) := by field_simp
  have mem (τ) (k : τ ∈ Icc (-h.background.top) h.background.top) : w - h.background.top + τ - a ∈ Icc (0 : ℝ) w :=
    ⟨by linarith [k.1, m.2], by linarith [k.2, m.1]⟩
  refine ⟨⟨by positivity, e ▸ h.cost_background_le_mul_exp_neg, fun _ _ _ _ l => inf_le_inf_left _ (q.anti (by linarith)), fun τ _ => ⟨Bdl.inf n.1 (q.bdl _), ?_⟩, fun τ k => ?_⟩,
    fun τ k => h.deep l f q z (Bdl.inf n.1 (q.bdl _)) le_rfl (mem τ k) (by ring)⟩
  · grw [e, inf_comm, ht_inf_neutral (q.bdl _) n, q.ht_le]
  · have := q.le_rk _ (mem τ k)
    generalize Q _ = X at this ⊢
    nlinarith [rk_sup_add_inf R X, rk_le_one (R ⊔ X)]

theorem le_rk (t : τ ∈ Icc (-(4 * A.b)) (4 * A.b)) : surplus (A.Y ξ 1) τ ≤
    w * rk (trim (w ^ 9 * exp (-A.t)) (h.background.sections ⊓ (R ⊓ Q (w - h.background.top + τ - a)))) + 1000 * ((w : ℝ) ^ 4)⁻¹ * w :=
  have c := h.isChain l f q z n r m
  h.meanAbove_eq l τ ▸ Stepanov.le_rk (h.sees' l f) c.1 c.2 (h.slope_le l f) τ ⟨by linarith [t.1, h.top_mem], by linarith [t.2, h.top_mem]⟩

theorem le_expect_excess (t : τ ∈ Icc (-(3 * A.b)) (3 * A.b)) : (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) * co G w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ ≤
    𝔼 g, exc (trim (w ^ 9 * exp (-A.t)) (h.background.sections ⊓ (R ⊓ Q (w - h.background.top + τ - a)))) (A.StripKernel w Ω ξ g) := by
  have c := h.isChain l f q z n r m
  have V := Stepanov.values (h.sees' l f) c.1 c.2 (h.slope_le l f)
  have k := (h.pow 5).mono l; have := k.pos; have := h.pos
  obtain ⟨i, j⟩ := pow_one (w : ℝ) ▸ h.inv_le 1
  set X := fun (τ) => trim (w ^ 9 * exp (-A.t)) (h.background.sections ⊓ (R ⊓ Q (w - h.background.top + τ - a)))
  have b x := Bdl.inf (Stepanov.isSections h.background).bdl (Bdl.inf n.1 (q.bdl x))
  have anti : Antitone X := fun _ _ l => trim_mono (b _) (b _) (inf_le_inf_left _ (inf_le_inf_left _ (q.anti (by linarith)))) _
  have key (g) : (w : ℝ)⁻¹ * (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) * co G w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ - exc (X τ) (A.StripKernel w Ω ξ g)) ≤
      ∫ x in -h.background.top..h.background.top, dist (A.StripKernel w Ω ξ g ⊔ X x) (A.StripKernel w Ω ξ g ⊔ A.Y ξ g x) := by
    have int {a b} : IntervalIntegrable (fun x => dist (A.StripKernel w Ω ξ g ⊔ X x) (A.StripKernel w Ω ξ g ⊔ A.Y ξ g x)) volume a b := by
      simp only [dist_eq_rk]
      refine .sub ?_ ?_ <;> exact Antitone.intervalIntegrable fun _ _ l => by have ax := anti l; have ay := (A.Y ξ g).antitone l; apply rk_mono; gcongr
    refine le_trans ?_ (intervalIntegral.integral_mono_interval (a := τ) (b := τ + (w : ℝ)⁻¹) (by linarith [t.1, h.top_mem]) (by linarith)
      (by linarith [t.2, h.top_mem, A.one_le]) (.of_forall fun _ => dist_nonneg) int)
    refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const
      (c := rk (A.Y ξ g (τ + (w : ℝ)⁻¹)) * co G w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ - exc (X τ) (A.StripKernel w Ω ξ g))) int fun x hx => ?_)
    · rw [intervalIntegral.integral_const, A.rk_Y ξ g]; simp
    have u := (abs_le.1 (abs_rk_sub_le (A.StripKernel w Ω ξ g ⊔ X x) (A.StripKernel w Ω ξ g ⊔ A.Y ξ g x))).1
    have := (h.fits k).co_pos (G := G)
    rw [(On.indep (A.on_K ..) (A.on_Y ξ g x) A.disjoint).rk_sup, A.rk_K _ _ (h.fits k)] at u
    grw [rk_mono ((A.Y ξ g).antitone hx.2), ← excess_mono₃ (anti hx.1) le_rfl, exc, sup_comm, A.rk_K _ _ (h.fits k)]; linarith
  simp only [Y_eq] at V
  replace V := (Finset.sum_le_sum fun g _ => key g).trans V
  rw [A.sum_mass _ _ (by positivity), ← Finset.mul_sum, ← Fintype.card_mul_expect, Finset.expect_sub_distrib, Fintype.expect_const, ← mul_assoc,
    ← le_div_iff₀' (by positivity)] at V
  rw [sub_mul, sub_le_comm]; refine V.trans ?_; unfold co; field_simp; linarith [h.big]

end

omit [Averages L] [Stepanov L] in
theorem zeros_top (k : A.BoundsData Ω) (U ξ) : A.Zeros w U Ω ξ 0 ⊤ := fun _ =>
  .zero Bdl.top (A.bundle_strip_kernel _ _ (h.fits k)) (mul_nonpos_of_nonpos_of_nonneg (by linarith [h.inv_le 7]) (exp_pos _).le)

omit [Fintype G] [Stepanov L] in
theorem exists_clamp (τ) : ∃ σ ∈ Icc (-(3 * A.b)) (3 * A.b), ∀ {Ω ξ : ℝ}, w ^ 5 ≤ Ω → Beyond Ω ξ → ∀ x, |x| ≤ 1 / 2 → ∀ g, A.Y ξ g (τ + x) = A.Y ξ g (σ + x) := by
  have := A.one_le
  refine ⟨max (-(3 * A.b)) (min τ (3 * A.b)), by grind, fun l f x e g => (((h.pow 5).mono l).markingAverage_lawSupportedIn f g).step_eq ?_⟩
  clear * - this e; grind

theorem one_law (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) ξ') (τ) : rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) ≤ rk (A.Y ξ' 1 τ) + (w : ℝ)⁻¹ := by
  obtain ⟨Q, q⟩ := h.exists_isBand
  obtain ⟨σ, ⟨s, s'⟩, e⟩ := h.exists_clamp τ
  have p := h.pos; have := h.top_mem; have := h.b_le; have := A.one_le
  obtain ⟨i, j⟩ := pow_one (w : ℝ) ▸ h.inv_le 1
  have key {ξ ξ'} (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) ξ') (τ) (t : τ ∈ Icc (-(4 * A.b)) (4 * A.b)) :
      surplus (A.Y ξ 1) τ ≤ surplus (A.Y ξ' 1) τ + 1100 * ((w : ℝ) ^ 4)⁻¹ * w := by
    have z := h.zeros_top (h.pow 5)
    have b := Bdl.inf (Stepanov.isSections h.background).bdl (Bdl.inf Bdl.top (q.bdl (w - h.background.top + τ - 0)))
    have x := trimmed_trim b (w ^ 9 * exp (-A.t)); have y := le_inf_iff.1 (trim_le b (w ^ 9 * exp (-A.t)))
    linarith [h.le_rk le_rfl f q (z _ _) Neutral.top (by simp) ⟨le_rfl, by positivity⟩ t,
      h.rk_le (τ := τ) le_rfl f' y.1 (h.deep le_rfl f' q (z _ _) x.bdl y.2 ⟨by linarith [t.1], by linarith [t.2]⟩ (by ring)) (x.ht_le (by positivity))]
  rw [e le_rfl f _ (by rw [abs_of_pos i]; linarith), ← add_zero τ, e le_rfl f' 0 (by simp), add_zero]
  have : ((w : ℝ) ^ 4)⁻¹ * w = ((w : ℝ) ^ 3)⁻¹ := by field_simp
  have k := h.inv_gap 2 3; rw [← inv_pow _ 2] at k
  refine le_of_mul_le_mul_left ?_ i
  linarith [key f f' σ ⟨by linarith, by linarith⟩, key f' f (σ + (w : ℝ)⁻¹) ⟨by linarith, by linarith⟩, surplus_sub (A.Y ξ 1) σ i.le,
    surplus_sub (A.Y ξ' 1) σ i.le, h.inv_le 3]

theorem exists_within (n : Neutral R) (o : On A.C.sites R) (r : w * rk R = w - a) (m : a ∈ Icc (0 : ℝ) (w / 2)) {ξ₀}
    (z : ∀ {Ω ξ : ℝ}, w ^ 5 ≤ Ω → ξ₀ < ξ → A.Zeros w {p | log p < ξ} Ω ξ a R) (τ) :
    ∃ X ≤ R, On (A.C.sites ∪ A.S) X ∧ A.Below w ξ₀ (τ - (w : ℝ)⁻¹) (100 * ((w : ℝ) ^ 4)⁻¹) X ∧
      (∀ ξ > ξ₀, Beyond (w ^ 5) ξ → (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) * cop G w ≤ 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g)) ∧
      ∀ ξ > ξ₀, Beyond (w ^ 5) ξ → ∀ c ∈ Icc (w : ℝ)⁻¹ (1 / 2), ∀ K, (Neutral K ∧ A.Zeros w {p | log p < ξ} (w ^ 5) ξ (a + c) K ∨
        a = 0 ∧ ∃ φ, IsOpenProfile φ ∧ mass φ = c ∧ (∀ z, 0 < φ z → 0 ≤ A.Z.pos z + A.t) ∧ K = A.C.K w φ) →
          c * (rk (A.Y ξ 1 (τ + c)) - (w : ℝ)⁻¹) ≤ w * exc X K := by
  obtain ⟨Q, q⟩ := h.exists_isBand
  obtain ⟨σ, ⟨s, s'⟩, e⟩ := h.exists_clamp τ
  have p := h.pos; have := h.top_mem; have := h.b_le; have := A.one_le
  obtain ⟨i, j⟩ := pow_one (w : ℝ) ▸ h.inv_le 1
  have S := Stepanov.isSections h.background
  have cube : ((w : ℝ) ^ 4)⁻¹ * w = ((w : ℝ) ^ 3)⁻¹ := by field_simp
  have low {ξ} (f : Beyond (w ^ 5) ξ) (k : ξ₀ < ξ) := h.le_rk (τ := σ) le_rfl f q (z le_rfl k) n r m ⟨by linarith, by linarith⟩
  have val {ξ} (f : Beyond (w ^ 5) ξ) (k : ξ₀ < ξ) := h.le_expect_excess le_rfl f q (z le_rfl k) n r m ⟨s, s'⟩
  generalize hd : w - h.background.top + σ - a = d at low val
  have : 0 < d ∧ d + 1 ≤ w := ⟨by linarith [m.2], by linarith [m.1]⟩
  have b := Bdl.inf S.bdl (Bdl.inf n.1 (q.bdl d))
  have x := trimmed_trim b (w ^ 9 * exp (-A.t)); obtain ⟨y, y'⟩ := le_inf_iff.1 (trim_le b (w ^ 9 * exp (-A.t)))
  have o := on_trim b ((On _).inf (S.on fun i => A.on i.2) (On.inl ((On _).inf o (q.on d)))) (w ^ 9 * exp (-A.t))
  generalize trim (L := L) _ _ = X at *
  refine ⟨X, y'.trans inf_le_left, o, ⟨x, fun {Ω ξ} l f k => ?_⟩,
    fun ξ k f => e le_rfl f (w : ℝ)⁻¹ (by rw [abs_of_pos i]; linarith) 1 ▸ val f k, fun ξ k f c ⟨c₀, c₁⟩ K cut => ?_⟩
  · have := Stepanov.below (τ := σ) (h.sees' l f) y (h.deep l f q (z l k) x.bdl y' ⟨by linarith, by linarith⟩ (by linarith)) (x.mono (h.slope_le l f))
    have P := ((h.pow 5).mono l).pos
    simp only [Y_eq, cube, sub_eq_add_neg τ, e l f (-(w : ℝ)⁻¹) (by rw [abs_neg, abs_of_pos i]; linarith)] at this ⊢
    rw [A.sum_mass _ _ (by positivity), ← le_div_iff₀' p] at this
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
    refine le_trans ?_ (this.trans_eq (by unfold co; field_simp))
    refine Finset.sum_le_sum fun g _ => excess_mono₃ le_rfl (sup_le_sup le_rfl ((A.Y ξ g).antitone ?_)); linarith [inv_anti₀ p (h.le_pow 3)]
  suffices w * rk (X ⊓ K) ≤ surplus (A.Y ξ 1) (σ + c) + 100 * ((w : ℝ) ^ 4)⁻¹ * w by
    have g := h.inv_gap 2 3; rw [← inv_pow _ 2] at g
    rw [e le_rfl f c (by rw [abs_of_pos] <;> linarith), excess_eq_rank_sub_rank_inf₂]
    linarith [low f k, (surplus_sub (A.Y ξ 1) σ (i.le.trans c₀)).1, mul_le_mul_of_nonneg_right c₀ i.le, h.inv_le 3]
  obtain ⟨n, z⟩ | ⟨rfl, φ, o, rfl, u, rfl⟩ := cut
  · exact h.rk_le le_rfl f (inf_le_of_left_le y) (h.deep le_rfl f q z (Bdl.inf x.bdl n.1)
      (le_inf inf_le_right (inf_le_of_left_le (y'.trans inf_le_right))) ⟨by linarith, by linarith⟩ (by linarith))
      ((ht_inf_neutral x.bdl n).trans (x.ht_le (by positivity)))
  obtain ⟨ϑ, o', one, v, eq⟩ := q.band
  have v' {d : ℝ} (p : 0 < d) z (k : 0 < (d • ϑ) z) := v z (pos_of_mul_pos_right k p.le)
  have m := mass_sup (o'.smul this.1.le) o fun z a b => by linarith [v' this.1 z a, u z b]
  rw [Rules.mass_smul, one, mul_one] at m
  refine le_trans ?_ (h.rk_le (X := h.background.sections ⊓ Q (d + mass φ)) le_rfl f inf_le_left (h.deep le_rfl f q (h.zeros_top (h.pow 5) _ _)
    (Bdl.inf S.bdl (q.bdl _)) (le_inf le_top inf_le_right) ⟨by linarith, by linarith⟩ (by linarith)) ?_)
  · grw [rk_mono (inf_le_inf_right _ (le_inf y (y'.trans inf_le_right))), inf_assoc, eq d ⟨by linarith, by linarith⟩, ← A.C.K_sup (o'.smul this.1.le) o (by linarith),
      eq _ ⟨by linarith, by linarith⟩]
    refine mul_le_mul_of_nonneg_left (Stepanov.rk_free (o'.smul (by linarith)) ((o'.smul this.1.le).sup o)
      (h.free fun z k => .inr (.inr (by linarith [v' (by linarith) z k]))) (h.free fun z k => ?_) (by simp [m, one]) (by linarith)) p.le
    exact (lt_sup_iff.1 k).elim (fun k => .inr (.inr (by linarith [v' this.1 z k]))) fun k => .inl (u z k)
  · grw [ht_inf_le S.bdl (q.bdl _), S.ht_le, h.cost_background_le_mul_exp_neg, q.ht_le, ← h.gap 1 9]; nlinarith [exp_pos (-A.t)]

theorem exists_sections (τ) : ∃ X, On (A.C.sites ∪ A.S) X ∧ A.Below w 0 (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X ∧
    (∀ {ξ}, Beyond (w ^ 5) ξ → (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) * cop G w ≤ 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g)) ∧
    ∀ {ξ ℓ e}, Beyond (w ^ 5) ξ → Fits w ℓ e →
    e * ℓ ∈ Icc (w : ℝ)⁻¹ (1 / 2) → (rk (A.Y ξ 1 (τ + e * ℓ)) - (w : ℝ)⁻¹) * co G w ℓ e ≤ 𝔼 g, exc X (A.K w ξ ℓ e g) := by
  have p := h.pos
  obtain ⟨X, -, o, b, v, k⟩ := h.exists_within (ξ₀ := 0) Neutral.top (On _).top (by simp) ⟨le_rfl, by positivity⟩
    (fun l _ => h.zeros_top ((h.pow 5).mono l) _ _) τ
  refine ⟨X, o, ⟨b.1, fun l f k => (b.le l f k).trans ?_⟩, fun f => v _ ((h.pow 5).far_pos f) f, fun {ξ ℓ e} f i m => ?_⟩
  · have := (h.fits ((h.pow 5).mono l)).co_pos (G := G); have := pow_one (w : ℝ) ▸ h.inv_gap 1 4
    gcongr; linarith [h.inv_le 4]
  have P := A.profiles ξ 1 i; simp only [mul_one] at P
  have s := A.sum_mass ξ e i.pos.le
  have pos := (h.pow 5).far_pos f
  have := k ξ pos f _ m _ (.inr ⟨rfl, _, isOpenProfile_sum P.isOpen .univ, (mass_sum P.isOpen _).trans s,
    fun z k => let ⟨g, _, k⟩ := exists_of_sum_pos k; by linarith [(mem_of_constIndicatorProfile_pos k).1.1], (K_sum A.C P.isOpen P.disjoint (s ▸ i.lt)).symm⟩)
  grw [excess_inf_le_sum₇, ← div_le_iff₀' p] at this
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by unfold co; field_simp)) this

set_option maxHeartbeats 950000 in
theorem exists_more (k : A.IsOrbit p w T) (small : log p ≤ w) (τ) {n : ℕ} (hn : n ≤ (w : ℝ) ^ 2 / 2) : ∃ X, A.Below w (log p) (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X ∧
    ∀ ξ > log p, Beyond (w ^ 5) ξ → n / w * (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) ≤ w * exc X (T (n / w)) := by
  have pos := h.pos
  have z {a Ω ξ : ℝ} (m : a ≤ w) (l : w ^ 5 ≤ Ω) (far : log p < ξ) : A.Zeros w {p | log p < ξ} Ω ξ a (T a) := fun g => by
    have i := h.fits ((h.pow 5).mono l)
    refine (Vanishes.of_primes (k.neutral a).1 (A.bundle_strip_kernel _ _ i) {p} (fun _ => (a - (Ω ^ 5)⁻¹ * log p) * exp (ξ - A.t)) fun q e d => ?_).mono (by simpa) ?_
    · obtain rfl := Finset.mem_singleton.1 e
      exact k.vanishes.mono fun v k => k ξ g i (sub_pos.1 (pos_of_mul_pos_left d (exp_pos _).le)) m
    · have := i.thick
      grw [Finset.sum_singleton, small, ← l]; gcongr; field_simp; linarith [(h.pow 17).big]
  suffices ∃ X, A.Below w (log p) (τ - (w : ℝ)⁻¹) (n * (100 * ((w : ℝ) ^ 4)⁻¹)) X ∧
      ∀ ξ > log p, Beyond (w ^ 5) ξ → n / w * (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) ≤ w * exc X (T (n / w)) from
    this.imp fun X ⟨b, k⟩ => ⟨⟨b.1, fun l f k => (b.le l f k).trans <| by
      have := (h.fits ((h.pow 5).mono l)).co_pos (G := G)
      gcongr; grw [hn]; field_simp; linarith [h.big]⟩, k⟩
  induction n with
  | zero => exact ⟨⊥, ⟨trimmed_bot, by simp [exc]⟩, by simp [exc]⟩
  | succ n ih =>
    push_cast at hn ⊢
    have m : (n + 1) / (w : ℝ) ≤ w / 2 := by grw [hn]; field_simp; rfl
    obtain ⟨i, j⟩ := pow_one (w : ℝ) ▸ h.inv_le 1
    have : 0 ≤ (n / w : ℝ) := by positivity
    rw [add_div, one_div] at m ⊢
    obtain ⟨X, b, x⟩ := ih (by linarith)
    obtain ⟨X', l, -, b', -, x'⟩ := h.exists_within (a := n / w) (k.neutral (n / w)) (k.on _) (by rw [k.rk_eq _ ⟨this, by linarith⟩]; field_simp)
      ⟨this, by linarith⟩ (z (by linarith)) τ
    refine ⟨X ⊔ X', ⟨trimmed_sup b.1 b'.1, fun l f k => ?_⟩, fun ξ far f => ?_⟩
    · grw [Finset.expect_le_expect fun g _ => excess_sup_le₂ X X' _, Finset.expect_add_distrib, b.le l f k, b'.le l f k]; linarith
    have u := x' ξ far f _ ⟨le_rfl, by linarith⟩ _ (.inl ⟨k.neutral _, z (by linarith) le_rfl far⟩)
    have v := x ξ far f
    have le : T (n / w + (w : ℝ)⁻¹) ≤ T (n / w) := k.anti (by linarith)
    generalize T (n / w + (w : ℝ)⁻¹) = U at *; generalize T (n / w) = V at *
    have : exc X V + exc X' U ≤ exc (X ⊔ X') U := by
      grw [excess_mono₃ (le_refl X) (sup_le l le)]; simp [exc, sup_assoc]
    grw [← this]; linarith

end BoundsData
end Setup
end GaussianFoundations.Motives.Marks
end
end

-- Motives/GaloisMarks/FarImages.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G] {I : Type*}
  {w : ℕ} {δ e ε ξ P H H' : ℝ} {N X : L.Sub Unit}

def shares (N : L.Sub Unit) (x : I → L.Sub Unit) (t : Term I) : ℝ := (rk (t.eval fun i => x i ⊔ N) - rk N) / (1 - rk N)

def Light (H : ℝ) (N X : L.Sub Unit) : Prop := Tracks (H * (1 - rk N)) (X ⊔ N) fun v a => redAt v a X ⊔ redAt v a N

namespace Light

theorem mono (h : Light H N X) (l : H ≤ H') : Light H' N X := Tracks.le h (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_le_one N)))

theorem of_ht (x : Bdl X) (n : Bdl N) (l : ht X + ht N - ht (X ⊓ N) ≤ H * (1 - rk N)) : Light H N X :=
  ⟨Bdl.sup x n, (cost_lengthBound_sup x n).mono (by linarith) fun v _ a _ => by simp [dist_of_le ((redAt v a).sup_le X N)]⟩

theorem of_trimmed (x : Trimmed H X) (p : 0 ≤ H) (n : Bdl N) (l : ht N ≤ H' * (1 - rk N)) : Light (H + H') N X := of_ht x.bdl n <| by
  have := x.ht_sub_ht_inf_le_mul_exc n; grw [exc, rk_le_one (X ⊔ N)] at this; linarith

theorem of_indep (i : Indep X N) (x : Bdl X) (n : Bdl N) (k : ht X ≤ H) (l : ht N ≤ H' * (1 - rk N)) : Light (H + H') N X := of_ht x n <| by
  rw [i.ht_inf x n]; nlinarith [rk_le_one N, rk_nonneg X, ht_nonneg n]

theorem of_le (k : N ≤ X) (x : Bdl X) (l : ht X ≤ H * (1 - rk N)) : Light H N X := by
  simpa only [Light, sup_eq_left.2 k, fun v a => sup_eq_left.2 ((redAt v a).mono k)] using (Tracks.leaf x).le l

theorem tracks {x : I → L.Sub Unit} (h : ∀ i, Light H N (x i)) (t : Term I) :
    Tracks (t.size * (H * (1 - rk N))) (t.eval fun i => x i ⊔ N) fun v a => t.eval fun i => redAt v a (x i) ⊔ redAt v a N := by
  induction t with
  | leaf i => exact Tracks.le (h i) (by simp)
  | sup s t a b => exact (a.sup b).le (add_mul ..).ge
  | inf s t a b => exact (a.inf b).le (add_mul ..).ge

end Light

structure Short (w : ℕ) (δ e : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 10
  ge : (w : ℝ)⁻¹ ≤ δ
  thick : 0 < e
  thin : 2 * e ≤ w
  deep : (w : ℝ)⁻¹ ≤ e

theorem Short.fits (s : Short w δ e) : Fits w (δ * (1 + δ)) (e * (1 + δ)) := by obtain ⟨⟩ := s; constructor <;> nlinarith

abbrev Strips.Kb (A : Strips D G) (w : ℕ) (δ e ξ : ℝ) (g : G) := A.K w ξ (δ * (1 + δ)) (e * (1 + δ)) g

namespace Setup.BoundsData
variable {A : Setup D G} (h : A.BoundsData w) (s : Short w δ e) (f : Beyond (w ^ 5) P)
include h s f

omit [Locals L] [Fintype G] in
theorem window_mem : δ - δ ^ 2 ≤ (window D δ P).real univ ∧ (window D δ P).real univ ≤ δ + δ ^ 2 := by
  have := h.pos
  have : (((w : ℝ) ^ 5) ^ 2)⁻¹ ≤ δ ^ 2 := by grw [← h.le_pow 5, ← inv_pow, s.ge]
  rw [real_window]; constructor <;> linarith [(h.pow 5).weight f s.pos.le le_rfl]

omit s [Locals L] in
theorem ae_fine : ∀ᵐ ω ∂window D δ P, log ω.1 ∈ Ico P (P + δ) ∧ A.Fine ω :=
  ae_window fun _ m => (Strips.ae_fine ((h.pow 5).far_good f m.1)).mono fun _ k => ⟨m, k⟩

omit f [Locals L] [Fintype G] in
theorem redLE_thick_K_Kp {ω : PrimePlace L} (o : A.Fine ω) (m : log ω.1 ∈ Ico P (P + δ)) (ξ g) {d} (p : 0 < d) (l : d ≤ e) :
    ReductionLE ω.2 (D.thick d (ξ - A.t) ω) (A.K w ξ (δ * (1 + δ)) (d + e * δ) g) (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω)) := by
  have := h.pos; have := s.thick; have := s.pos
  have a : (((w : ℝ) ^ 5) ^ 2)⁻¹ ≤ δ ^ 2 := by grw [← h.le_pow 5, ← inv_pow, s.ge]
  have b : (((w : ℝ) ^ 5) ^ 5)⁻¹ ≤ e * δ := by grw [← s.ge, ← s.deep]; field_simp; exact (h.pow 23).one_le
  exact o.crosses g ⟨s.fits.pos, s.fits.le, by positivity, by linarith [s.fits.thin]⟩ (by positivity) p (by linarith) (by linarith [m.2]) (by linarith [m.1])

omit [Locals L] in
theorem negligible (x) : w ^ 12 * exp x / (e * exp x * exp P) / (Fintype.card G * cop G w) ≤ δ ^ 2 := by
  have := h.pos; have := s.thick
  unfold cop co
  grw [← s.ge, ← s.deep, ← show _ ≤ exp P from f]; field_simp; exact (h.pow 9).one_le

variable [Stepanov L]

theorem far_images {Q : G → L.Sub Unit} (b : ∀ g, Bdl (Q g)) (l : ∀ g, A.Kb w δ e ξ g ≤ Q g) (t : ∑ g, ht (Q g) ≤ w ^ 12 * exp (ξ - A.t)) :
    MeanLE (window D δ P) (8 * δ ^ 2) fun ω => 𝔼 g, ((1 - rk (redAt ω.2 (D.thick e (ξ - A.t) ω) (Q g) ⊔
      redAt _ _ (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω)))) / cop G w - (1 - rk (Q g)) / (1 - rk (A.Kb w δ e ξ g))) := by
  have k := h.pow 5; have i := h.fits k; have pw := h.pos; have pe := s.thick; have pδ := s.pos
  have pc : 0 < cop G w := i.co_pos; have pb := s.fits.co_pos (G := G)
  obtain ⟨W, W'⟩ := h.window_mem s f
  obtain ⟨X, x, le, tX, r⟩ : ∃ X, Bdl X ∧ (∀ g, X ≤ Q g) ∧ ht X ≤ w ^ 12 * exp (ξ - A.t) ∧ 1 - rk X ≤ ∑ g, (1 - rk (Q g)) :=
    ⟨Finset.univ.inf Q, Bdl.finsetInf fun g _ => b g, fun g => Finset.inf_le (by simp), (ht_finsetInf_le fun g _ => b g).trans t,
      by simpa [exc] using excess_inf_le_sum₇ ⊤ .univ Q⟩
  set K := A.StripKernel w (w ^ 5) (ξ + P + δ)
  set u := fun (g) (ω : PrimePlace L) => 1 - rk (redAt ω.2 (D.thick e (ξ - A.t) ω) X ⊔ redAt _ _ (K g))
  have int g : Integrable (u g) (window D δ P) := (integrable_const 1).sub (integrable_rk (Families.sup _ (Meas.redAt _) (Meas.redAt _)) pe)
  have E : exp (ξ + P + δ - A.t) = exp (ξ - A.t) * exp P * exp δ := by rw [← exp_add, ← exp_add]; ring_nf
  have c := Stepanov.count (w := w) (Sheaf.Core.sheaf X) (primesIn δ P) (fun _ p => e * log p * exp (ξ - A.t))
    (h.isLocalizedTestProfile_probe k (ξ + P + δ) 1 le_rfl (by linarith [k.inv_le 2])) (by simpa using pw) (fun _ p _ => by have := log_prime_pos p; positivity) fun _ => by
      calc _ ≤ ∑ p ∈ primesIn δ P, log p / p * (e * exp (ξ + P + δ - A.t)) := Finset.sum_le_sum fun p m => by
            have := log_prime_pos p; have := prime_pos p
            rw [E]; field_simp; rw [← exp_add, ← log_le_iff_le_exp this]; exact (Integers.mem_primesIn.1 m).2.le
        _ ≤ _ := by
          rw [← Finset.sum_mul, ← degree_weights, ← real_window (D := D)]
          gcongr ?_ * (?_ * _) <;> nlinarith [k.inv_le 2, s.le, s.thin]
  simp only [mul_one, A.sum_mass _ _ i.pos.le, Sheaf.Core.sat_sheaf x, Sheaf.height_sheaf x] at c
  replace c : e * exp (ξ - A.t) * exp P * ∑ g, ∫ ω, u g ω ∂window D δ P ≤ _ := le_trans (by
    simp only [integral_window (int _), Finset.mul_sum]; gcongr ∑ g, ∑ p ∈ _, ?_ with g _ p m
    rw [← mul_assoc]
    refine mul_le_mul (by grw [mul_assoc, weight_le_log (Integers.mem_primesIn.1 m).1, mul_right_comm])
      (integral_congr_ae ((ae_liesOver D p).mono fun v o => ?_)).le (integral_nonneg fun _ => sub_nonneg.2 (rk_le_one _))
      (by have := log_prime_pos p; positivity)
    have a := thick_pos (ω := (p, v)) o pe (ξ - A.t)
    change _ = 1 - Places.lenTo (_ ⊔ Sheaf.Core.sheaf (K g)) v (D.thick e (ξ - A.t) (p, v)) / D.thick e (ξ - A.t) (p, v)
    rw [← o.regular.rk_imAt a, mul_div_cancel_left₀ _ a.ne', imAt_sup, imAt_sheaf _ _ x, imAt_sheaf _ _ (A.bundle_strip_kernel _ _ i)]) c
  set σ := 𝔼 g, (1 - rk (Q g)) / (1 - rk (A.Kb w δ e ξ g)) with hσ
  have σ₁ : σ ≤ 1 := Finset.expect_le Finset.univ_nonempty fun g _ => div_le_one_of_le₀ (by grw [rk_mono (l g)]) (sub_nonneg.2 (rk_le_one _))
  have σ₀ : 0 ≤ σ := Finset.expect_nonneg fun g _ => div_nonneg (sub_nonneg.2 (rk_le_one _)) (sub_nonneg.2 (rk_le_one _))
  have sum : ∑ g, (1 - rk (Q g)) = e * δ * (1 + δ) ^ 2 / w * σ := by
    simp only [hσ, A.rk_K _ _ s.fits, sub_sub_cancel, Fintype.expect_eq_sum_div_card, ← Finset.sum_div, co]; field_simp
  refine (((MeanLE.sum .univ fun g => .of (int g)).div (c := Fintype.card G * cop G w) (by positivity)).add (.const _ (-σ))).mono ?_ (.of_forall fun ω => ?_)
  · clear_value σ
    grw [r, sum, tX, ← le_div_iff₀' (by positivity), add_div, E] at c
    grw [c, add_div, h.negligible s f]
    have a : exp δ ≤ 1 + 2 * δ := by
      have := abs_exp_sub_one_le (x := δ); rw [abs_of_pos pδ] at this; linarith [(abs_le.1 (this (by linarith [s.le]))).2]
    have b : 10000 * (((w : ℝ) ^ 9)⁻¹ / e) ≤ δ ^ 2 := by grw [← s.ge, ← s.deep]; field_simp; exact (h.pow 6).big
    calc _ = exp δ * (δ * (1 + δ) ^ 2 * σ + 6 * (((w : ℝ) ^ 9)⁻¹ / e)) + δ ^ 2 - (window D δ P).real univ * σ := by unfold cop co; field_simp; ring
      _ ≤ (1 + 2 * δ) * (δ * (1 + δ) ^ 2 * σ + 6 * (δ ^ 2 / 12)) + δ ^ 2 - (δ - δ ^ 2) * σ := by gcongr ?_ * (_ + 6 * ?_) + _ - ?_ * _; linarith [sq_nonneg δ]
      _ = δ ^ 2 * ((5 + 5 * δ + 2 * δ ^ 2) * σ + 3 / 2 + δ) := by ring
      _ ≤ _ := by rw [mul_comm]; gcongr; grw [σ₁, s.le]; norm_num
  · rw [Finset.expect_sub_distrib, ← div_div, ← Fintype.expect_eq_sum_div_card, ← expect_mul_right (u · ω) (A.F ω), Finset.expect_div, sub_eq_add_neg]
    simp only [u]; gcongr with g; exact rk_mono (sup_le_sup ((redAt _ _).mono (le g)) le_rfl)

theorem far_terms {x : G → I → L.Sub Unit} {R : G → ∀ ω : PrimePlace L, I → (Loc ω.2 (D.thick e (ξ - A.t) ω)).Sub Unit}
    (m : ∀ g i, Meas Prod.snd (D.thick e (ξ - A.t)) (R g · i)) (o : ∀ g ω i, On A.C.sitesᶜ (R g ω i))
    (l : ∀ g i, Light (w ^ 11 * exp (ξ - A.t)) (A.Kb w δ e ξ g) (x g i)) (p : 0 ≤ ε)
    (near : ∀ ω : PrimePlace L, log ω.1 ∈ Ico P (P + δ) → A.Fine ω → ∀ i,
      𝔼 g, exc (redAt _ _ (x g i)) (R g ω i ⊔ redAt _ _ (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω))) ≤ ε * cop G w)
    (t : Term I) (n : t.size ≤ w) :
    𝔼 g, max (∫ ω, shares (A.Kb w δ e ξ g) (x g) t - rk (t.eval (R g ω)) ∂window D δ P) 0 ≤ δ * (9 * δ + 2 * (t.size * ε)) := by
  classical
  have k := h.pow 5; have i := h.fits k; have pw := h.pos; have pe := s.thick; have pδ := s.pos; have := t.size_pos
  have pc : 0 < cop G w := i.co_pos; have pb := s.fits.co_pos (G := G)
  obtain ⟨U, hU⟩ : ∃ U : G → Prop, ∀ g, U g ↔ 0 < ∫ ω, shares (A.Kb w δ e ξ g) (x g) t - rk (t.eval (R g ω)) ∂window D δ P := ⟨_, fun _ => .rfl⟩
  set d := fun (g ω) => if U g then shares (A.Kb w δ e ξ g) (x g) t - rk (t.eval (R g ω)) else 0
  have int g : Integrable (d g) (window D δ P) := by
    simp only [d]; split_ifs; exacts [(integrable_const _).sub (integrable_rk (meas_eval (m g) t) pe), integrable_const _]
  refine le_trans (b := ∫ ω, 𝔼 g, d g ω ∂window D δ P) ?_ (MeanLE.integral_le ?_ (integrable_expect int))
  · rw [integral_expect int]; gcongr with g; simp only [d]; split_ifs with u <;> rw [hU] at u; exacts [max_le le_rfl u.le, by simpa using not_lt.1 u]
  have T g := Light.tracks (l g) t
  have sum : ∑ g, t.size * (w ^ 11 * exp (ξ - A.t) * (1 - rk (A.Kb w δ e ξ g))) ≤ w ^ 12 * exp (ξ - A.t) := by
    simp only [A.rk_K _ _ s.fits, sub_sub_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, co]; grw [n, s.fits.lt]; field_simp; rfl
  have a := h.far_images s f (ξ := ξ) (Q := fun g => if U g then t.eval fun i => x g i ⊔ A.Kb w δ e ξ g else ⊤)
    (fun g => by split_ifs; exacts [(T g).bdl, Bdl.top]) (fun g => by split_ifs; exacts [t.le_eval fun _ => le_sup_right, le_top])
    (le_trans (by gcongr with g; split_ifs <;> linarith [(T g).sharp.nonneg, ht_nonneg (T g).bdl, ht_top (L := L) (ι := Unit)]) sum)
  have b := ((mean_thick (D := D) ((HasTotalLengthLeCost.sum fun g _ => (T g).hasTotalLengthLeCost_dist_of_tracks).le sum) pe (ξ - A.t) δ P).div (by positivity)).le (h.negligible s f _)
  refine ((a.add b).add (.const _ (t.size * ε))).mono ?_ ((h.ae_fine f).mono fun ω ⟨mem, fine⟩ => ?_)
  · grw [(h.window_mem s f).2, show δ + δ ^ 2 ≤ 2 * δ by nlinarith [s.le]]; linarith
  have c := t.expect_sum_le (near ω mem fine)
  rw [← mul_assoc, ← div_le_iff₀ pc] at c
  grw [← c, ← div_div, ← Fintype.expect_eq_sum_div_card, Finset.expect_div, Finset.expect_div, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  gcongr with g
  have cross := (h.redLE_thick_K_Kp s fine mem ξ g pe le_rfl).le fine.regular (thick_pos fine.1 pe _)
  rw [← mul_one_add] at cross
  have rK : rk (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω)) = 1 - cop G w := A.rk_K _ _ i
  have oK : On A.C.sitesᶜᶜ (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω)) := by simpa using A.on_K ..
  generalize A.StripKernel w _ _ _ = K at *
  have rN : 0 < 1 - rk (A.Kb w δ e ξ g) := by rwa [A.rk_K _ _ s.fits, sub_sub_cancel]
  simp only [d]; change redAt _ _ (A.Kb w δ e ξ g) ≤ _ at cross
  generalize A.Kb w δ e ξ g = N at *
  have pos := t.sum_nonneg fun i => exc_nonneg (redAt _ _ (x g i)) (R g ω i ⊔ redAt _ _ K)
  split_ifs; swap
  · simp; positivity
  have o' := t.eval_mem (Flag.isLat_class (On _)) (o g ω)
  have u := (t.exc_eval_le_sum (fun i => redAt _ _ (x g i) ⊔ redAt _ _ N) fun i => R g ω i ⊔ redAt _ _ K).trans <|
    t.sum_mono fun i => (excess_sup_le₂ ..).trans_eq (by rw [excess_eq_zero₂.2 (le_sup_of_le_right cross), add_zero])
  rw [← t.map_eval (Flag.isLat_class (On _)) (o g ω) (· ⊔ redAt _ _ K) (fun _ _ _ _ => sup_sup_distrib_right ..) fun _ _ a b => inf_sup_redAt a b oK] at u
  have v := (excess_triangle₄ (redAt _ _ (t.eval fun i => x g i ⊔ N)) _ _).trans (add_le_add ((excess_le_dist₂ ..).trans (dist_comm ..).le) u)
  have y := rk_sup_add_inf (t.eval (R g ω)) (redAt _ _ K)
  rw [rk_inf_redAt o' oK, Spec.rk_eq, rK] at y
  have z := rk_mono (sup_le_sup_left (le_sup_right (a := t.eval (R g ω)) (b := redAt _ _ K)) (redAt _ _ (t.eval fun i => x g i ⊔ N)))
  rw [exc] at v
  rw [show shares N (x g) t = 1 - (1 - rk (t.eval fun i => x g i ⊔ N)) / (1 - rk N) by unfold shares; field_simp; ring]
  generalize _ / (1 - rk N) = q; field_simp; linarith

end Setup.BoundsData
end GaussianFoundations.Motives.Marks
end
end

-- Integers/AbsoluteGalois/Roots.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Absolute
open Filter Galois Set Twist
variable {M Ω Ω' : Lin} [Tensor M] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {K F : SubField M} {S : Set Site} {P B : M.Sub ι}
  {R R' : Set (M.Sub ι)} {α : Type*} {l : Filter α} [CountableInterFilter l]

def andThen {N : SubField Ω} (σ : PartialFieldEmb F Ω) (τ : PartialFieldEmb N Ω') : PartialFieldEmb (into σ N) Ω' :=
  τ.comp (σ.restrict fun _ _ _ h => h.1) fun _ _ _ h => h.2

@[simp] theorem andThen_apply {N : SubField Ω} (σ : PartialFieldEmb F Ω) (τ : PartialFieldEmb N Ω') : andThen σ τ B = τ (σ B) := rfl

variable (l) in
def eventual (F : α → SubField M) : SubField M where
  Mem X := ∀ᶠ a in l, F a X
  top := by simp
  inf h k := (h.and k).mono fun a h => (F a).inf h.1 h.2
  map h := h.mono fun a => (F a).map
  comap h := h.mono fun a => (F a).comap
  perm_mem g _ h := h.mono fun a => (F a).perm_mem g
  closed _ _ := IsSeqClosed.isClosed fun _ _ m t => (eventually_countable_forall.2 m).mono fun a m => (F a).closed.of_tendsto t (.of_forall m)

theorem eventually_forall_mem {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T] {F : α → SubField M} {A : T → M.Sub ι}
    (c : Continuous A) (h : ∀ t, ∀ᶠ a in l, F a (A t)) : ∀ᶠ a in l, ∀ t, F a (A t) :=
  let ⟨_, n, d⟩ := TopologicalSpace.exists_countable_dense T
  ((eventually_countable_ball n).2 fun t _ => h t).mono fun a m => d.induction m (((F a).closed ι).preimage c)

variable [Complete M] [Complete Ω]

theorem eventually_presents (h : Presents P S R) (F : α → SubField M) (m : ∀ (κ : Type) [Finite κ] (X : M.Sub κ), ∀ᶠ a in l, F a X) :
    ∀ᶠ a in l, ∀ σ : PartialFieldEmb (F a) Ω, Presents (σ P) S ((σ ·) '' R) := by
  obtain ⟨p, A, c, r, o, off, int, rfl⟩ := h
  filter_upwards [eventually_in p.label F fun _ => m _ _, eventually_forall_mem c fun _ => m _ _, m _ P] with a u x y σ
  have h := Label.hasIntegral_of_continuous (u := carry p.label (F a).toLin u) ((F a).toLin.continuous x c)
    (fun V => (F a).toLin.on (u V) (o V)) fun t => (F a).toLin.on (x t) (off t)
  have e := (h.image (F a).incl).eq
  rw [show (carry p.label (F a).toLin u).image (F a).incl.toEmb = p.label from Label.ext fun V _ => (F a).incl_toLin (u V)] at e
  simp only [(F a).incl_toLin (x _), int.eq] at e
  refine ⟨⟨(carry p.label (F a).toLin u).image σ.toSitedFieldEmbedding.toEmb, p.full⟩, fun t => σ (A t), σ.continuous x c, by simp [x, y, r],
    fun V => σ.toSitedFieldEmbedding.on ((F a).toLin.on (u V) (o V)), fun t => σ.on (x t) (off t), ?_, range_comp _ A⟩
  simpa [← e, x] using h.image σ.toSitedFieldEmbedding

theorem presents_image (σ : SitedFieldEmbedding M Ω) : Presents P S R → Presents (σ P) S ((σ ·) '' R) := fun ⟨p, A, c, r, o, a, i, e⟩ =>
  ⟨⟨p.label.image σ.toEmb, p.full⟩, fun t => σ (A t), σ.continuous.comp c, by simpa, o.emb σ, fun t => σ.on (a t), i.image σ, e ▸ range_comp _ A⟩

theorem root_mem (pack : F.HasPackings) (σ : PartialFieldEmb F M) (n : S.Countable) (p : F P) (b : F B) (h : Presents P S R) (k : Presents (σ P) S R')
    (m : B ∈ R) : σ B ∈ R' := by
  obtain ⟨q, A, c, r, o, a, i, rfl⟩ := h
  obtain ⟨q', A', c', r', o', a', i', rfl⟩ := k
  simpa [b] using root_of_root (.of_image F.incl (pack.mono F.range_incl.ge)) F.incl σ.toSitedFieldEmbedding (P := F.toLin P) (B := F.toLin B) (p := q) (q := q')
    (by simpa [p]) (by simpa [p]) n o o' a a' c c' (m.elim fun t e _ => by rw [F.toLin.rk_eq b, ← e, r, r', σ.rk_eq p]) (by simpa [b] using m)

theorem root_algebraic (cl : IsClosure K F) (pack : K.HasPackings) (p : K P) (h : Presents P S R) (m : B ∈ R) : F B := by
  obtain ⟨q, A, c, r, o, a, i, rfl⟩ := h
  obtain ⟨t, rfl⟩ := m
  exact cl.le (isGaloisExt_of_roots (.id M) pack (fun _ : Unit => A) fun _ => ⟨q, A, c, by simp [r], .of_hasIntegral o a i p, rfl⟩)
    (SubField.sup_right (SubField.mem_iSup () (SubField.mem_iSup t (SubField.single_self _))))

end GaussianFoundations.Integers.Absolute
end
end

