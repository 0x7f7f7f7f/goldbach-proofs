import Conjectures.Bsd.PortErStripZeroFree.L022
import Conjectures.Bsd.PortErStripZeroFree.L024
import Conjectures.Bsd.PortErStripZeroFree.L028
import Conjectures.Bsd.PortErStripZeroFree.L031

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Graphs/DivisorKernels.lean
section
noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {φ ψ : Z → ℝ} {X Y : L.Sub ι}

namespace Point
variable [Graphs.Normalised c] (y : c.Point) {v v' : L.Place}

theorem unit_eq_zero (h : v ∉ y.Ω univ) : y.unit v = 0 := (y.unit_nonneg v).eq_of_not_lt' fun l => h ⟨_, trivial, pure_of_unit l⟩
theorem graph_nonneg (h : IsProfile φ) (v) : 0 ≤ y.graph φ v := mul_nonneg (y.unit_nonneg v) (h.nonneg _)
theorem ae_graph_nonneg (h : IsProfile φ) : 0 ≤ᵐ[volume] y.graph φ := .of_forall (y.graph_nonneg h)
theorem graph_mono (h : φ ≤ ψ) : y.graph φ ≤ y.graph ψ := fun v => mul_le_mul_of_nonneg_left (h _) (y.unit_nonneg v)
@[simp] theorem graph_zero : y.graph 0 = 0 := funext fun _ => mul_zero _
theorem graph_add : y.graph (φ + ψ) = y.graph φ + y.graph ψ := funext fun _ => mul_add ..
theorem graph_sub : y.graph (φ - ψ) = y.graph φ - y.graph ψ := funext fun _ => mul_sub ..
theorem graph_smul (h : ℝ) : y.graph (h • φ) = h • y.graph φ := funext fun _ => mul_left_comm ..
theorem graph_sup : y.graph (φ ⊔ ψ) = y.graph φ ⊔ y.graph ψ := funext fun v => mul_max_of_nonneg _ _ (y.unit_nonneg v)
theorem graph_inf : y.graph (φ ⊓ ψ) = y.graph φ ⊓ y.graph ψ := funext fun v => mul_min_of_nonneg _ _ (y.unit_nonneg v)

namespace Normal
variable {y} (n : y.Normal)
include n

theorem lintegral_eq {f : Z → ℝ≥0∞} (m : Measurable f) : ∫⁻ v, .ofReal (y.unit v) * f (y.offset v) = ∫⁻ σ, f σ := by
  rw [← n.preserving.lintegral_comp m, lintegral_withDensity_eq_lintegral_mul _ y.measurable_unit.ennreal_ofReal (by (have mathRule0 := @GaussianFoundations.Curve.Point.measurable_offset; fun_prop))]; rfl

theorem integral_graph (m : AEStronglyMeasurable φ) : ∫ v, y.graph φ v = ∫ σ, φ σ := by
  rw [← n.preserving.map_eq] at m ⊢
  rw [integral_map (by (have mathRule0 := @GaussianFoundations.Curve.Point.measurable_offset; fun_prop)) m, integral_withDensity_eq_integral_toReal_smul y.measurable_unit.ennreal_ofReal (by simp)]
  simp [graph, y.unit_nonneg]

theorem integrable_graph (i : Integrable φ) : Integrable (y.graph φ) := by
  have := n.preserving.integrable_comp_of_integrable i
  rw [integrable_withDensity_iff_integrable_smul' y.measurable_unit.ennreal_ofReal (by simp)] at this
  unfold graph; simpa [y.unit_nonneg] using this

theorem ae_offset {p : Z → Prop} (h : ∀ᵐ σ, p σ) : ∀ᵐ v, 0 < y.unit v → p (y.offset v) := by
  simpa [ae_withDensity_iff y.measurable_unit.ennreal_ofReal] using n.preserving.quasiMeasurePreserving.ae h

theorem frequently {S : Set Z} (m : MeasurableSet S) (h : volume S ≠ 0) : ∃ᵐ v, 0 < y.unit v ∧ y.offset v ∈ S := fun k => h <| by
  rw [← n.preserving.measure_preimage m.nullMeasurableSet, measure_eq_zero_iff_ae_notMem, ae_withDensity_iff y.measurable_unit.ennreal_ofReal]
  simpa using k

theorem exists_place {p : L.Place → Prop} (h : ∀ᵐ v, p v) : ∃ v, 0 < y.unit v ∧ p v :=
  ((n.frequently .univ (NeZero.ne _)).and_eventually h).exists.imp fun _ h => ⟨h.1.1, h.2⟩

theorem integral_abs_graph (h : IsProfile φ) (h' : IsProfile ψ) : ∫ v, |y.graph φ v - y.graph ψ v| = Z.dist₁ φ ψ := by
  rw [Flow.dist₁, ← n.integral_graph (φ := fun σ => |φ σ - ψ σ|) (h.integrable.sub h'.integrable).abs.1]
  simp only [graph, ← mul_sub, abs_mul, abs_of_nonneg (y.unit_nonneg _)]

theorem graph_shift (u : Z) (φ) : (u • y).graph φ =ᵐ[volume] y.graph (Z.shift u φ) := (n.unit_smul u).mono fun v e => by
  by_cases m : v ∈ y.Ω univ
  · simp [graph, e, offset_smul m, Flow.shift]
  · simp [graph, e, y.unit_eq_zero m]

theorem excAt_tr (p : 0 < y.unit v) (p' : 0 < y.unit v') {u u' : Z} (e : u * y.offset v = u' * y.offset v') (h : c.Alg X) (h' : c.Alg Y) (a) :
    excessAtDepth (c.tr u X) (c.tr u Y) v (y.unit v * (Z.exp u * a)) = excessAtDepth (c.tr u' X) (c.tr u' Y) v' (y.unit v' * (Z.exp u' * a)) := by
  have := n.tailOf_tr p p' (u := u⁻¹ * u') (by rw [mul_assoc, ← e]; simp) (.fst + .snd) (c.alg_tr u (c.Alg.prod h h')) (Z.exp u * a)
  rw [tr_tr, mul_inv_cancel_left, PHom.map_prod _ h h', PHom.map_prod _ h h',
    show Z.exp (u⁻¹ * u') * (Z.exp u * a) = Z.exp u' * a by have := Z.exp_pos u; simp; field_simp] at this
  simp only [excessAtDepth, this, rk_tr]

theorem exists_local (h : c.Alg X) (h' : c.Alg Y) : ∃ G : Z × ℝ → ℝ, Continuous G ∧ (∀ σ, ∀ a ≤ 0, G (σ, a) = 0) ∧
    ∀ v u a, excessUpToDepth (c.tr u X) (c.tr u Y) v (y.unit v * (Z.exp u * a)) = y.unit v * (Z.exp u * G (u * y.offset v, a)) := by
  obtain ⟨w, p, -⟩ := n.exists_place (.of_forall fun _ => trivial)
  obtain ⟨s, cs, hs⟩ : ∃ s : Z → Z, Continuous s ∧ ∀ σ, s σ * y.offset w = σ := ⟨(· * (y.offset w)⁻¹), by fun_prop, by simp⟩
  have k σ := mul_pos p (Z.exp_pos (s σ))
  refine ⟨fun x => excessUpToDepth (c.tr (s x.1) X) (c.tr (s x.1) Y) w (y.unit w * Z.exp (s x.1) * x.2) / (y.unit w * Z.exp (s x.1)),
    .div₀ (continuous_excessUpToDepth ((c.continuous_tr X).comp cs.fst') ((c.continuous_tr Y).comp cs.fst') (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)) w) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)) fun x => (k _).ne',
    fun σ a l => by simp only [excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonneg_of_nonpos (k σ).le l), zero_div], fun v u a => ?_⟩
  obtain e | q := (y.unit_nonneg v).eq_or_lt
  · simp [← e]
  dsimp only
  rw [excessUpToDepth_mul _ _ _ (k _), mul_div_cancel_left₀ _ (k _).ne', ← mul_assoc, excessUpToDepth_mul _ _ _ (mul_pos q (Z.exp_pos u))]
  simp only [mul_assoc, n.excAt_tr q p (u := u) (u' := s (u * y.offset v)) (hs _).symm h h']

theorem excMod_pullback (h : c.Alg X) (h' : c.Alg Y) (p : IsProfile φ) (u : Z) :
    excMod (y.graph (Z.pullback u φ)) (c.tr u X) (c.tr u Y) = Z.exp u * excMod (y.graph φ) X Y := by
  obtain ⟨G, k, -, e⟩ := n.exists_local h h'
  have m : AEStronglyMeasurable fun σ => G (σ, φ σ) := k.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk p.integrable.1)
  have key u : excMod (y.graph (Z.pullback u φ)) (c.tr u X) (c.tr u Y) = Z.exp u * ∫ σ, G (σ, φ σ) := by
    rw [← Flow.integral_pullback, ← n.integral_graph (φ := Z.pullback u fun σ => G (σ, φ σ))
      ((m.comp_measurePreserving (measurePreserving_mul_left volume u)).const_mul _)]
    exact integral_congr_ae (.of_forall fun v => e v u _)
  have := key 1
  rw [show Z.pullback 1 φ = φ by ext; simp [Flow.pullback]] at this
  rw [key]; simp_all

end Normal
end Point

variable (c) [RegularDivisors L] [MovingDivisors c] [Graphs.Core c]

theorem coe_graph (h : IsProfile φ) : ∀ᶠ y in c.generic, c.graph φ y =ᵐ[volume] y.graph φ := Div.coe_of (c.movingDiv_graph h)

theorem mass_graph (h : IsProfile φ) : (c.graph φ).mass = ∫ σ, φ σ := by
  obtain ⟨y, n, e, m⟩ := (c.normal.and ((c.coe_graph h).and (c.graph φ).mass_eq)).exists
  rw [← m, integral_congr_ae e, n.integral_graph h.integrable.1]

theorem dist_graph (h : IsProfile φ) (h' : IsProfile ψ) : dist (c.graph φ) (c.graph ψ) = Z.dist₁ φ ψ := by
  obtain ⟨y, n, e, e', m⟩ := (c.normal.and ((c.coe_graph h).and ((c.coe_graph h').and ((c.graph φ).dist_eq (c.graph ψ))))).exists
  rw [m, ← n.integral_abs_graph h h']; exact integral_congr_ae ((e.sub e').fun_comp abs)

@[simp] theorem graph_zero : c.graph 0 = 0 := Div.of_eq (by simpa using Div.coe_zero)

theorem graph_add (h : IsProfile φ) (h' : IsProfile ψ) : c.graph (φ + ψ) = c.graph φ + c.graph ψ := Div.of_eq <| by
  filter_upwards [c.coe_graph h, c.coe_graph h', (c.graph φ).coe_add (c.graph ψ)] with y e e' k using y.graph_add ▸ k.trans (e.add e')

theorem graph_sup (h : IsProfile φ) (h' : IsProfile ψ) : c.graph (φ ⊔ ψ) = c.graph φ ⊔ c.graph ψ := Div.of_eq <| by
  filter_upwards [c.coe_graph h, c.coe_graph h', (c.graph φ).coe_sup (c.graph ψ)] with y e e' k using y.graph_sup ▸ k.trans (e.sup e')

theorem graph_inf (h : IsProfile φ) (h' : IsProfile ψ) : c.graph (φ ⊓ ψ) = c.graph φ ⊓ c.graph ψ := Div.of_eq <| by
  filter_upwards [c.coe_graph h, c.coe_graph h', (c.graph φ).coe_inf (c.graph ψ)] with y e e' k using y.graph_inf ▸ k.trans (e.inf e')

theorem graph_mono (h : IsProfile φ) (h' : IsProfile ψ) (l : φ ≤ ψ) : c.graph φ ≤ c.graph ψ := by
  rw [← sup_eq_right, ← c.graph_sup h h', sup_eq_right.2 l]

theorem graph_shift (h : IsProfile φ) (u) : c.graph (Z.shift u φ) = (c.graph φ).tr u := Div.of_eq <| by
  filter_upwards [c.eventually_smul (c.coe_graph h), c.normal] with y e n
  rw [Div.coe_tr]; exact (e u).trans (n.graph_shift u φ)

theorem pureOn_graph (h : IsProfile φ) {S : Set Z} (s : φ.support ⊆ S) : (c.graph φ).PureOn S := by
  filter_upwards [c.coe_graph h, Div.coe_zero] with y e z
  filter_upwards [e, z] with v e z m
  rw [e, z]
  by_contra n
  exact m ⟨_, s (right_ne_zero_of_mul n), Point.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul n))⟩

theorem eventually_graph : ∀ᶠ y in c.generic, ∀ φ, IsProfile φ → (c.graph φ).Good y ∧ c.graph φ y =ᵐ[volume] y.graph φ := by
  obtain ⟨T, f, p, s⟩ : ∃ (T : Type) (f : T → Z → ℝ), (∀ t, IsProfile (f t)) ∧ ∀ φ, IsProfile φ → ∃ t, f t = φ :=
    ⟨{φ // IsProfile φ}, (·.1), (·.2), by simp⟩
  let _ : PseudoMetricSpace T := .induced (fun t => (p t).integrable.toL1 _) inferInstance
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ _
  have d (t t' : T) : dist t t' = Z.dist₁ (f t) (f t') := by
    change dist (Integrable.toL1 _ _) (Integrable.toL1 _ _) = _
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl
  have k : Continuous fun t => c.graph (f t) := (Isometry.of_dist_eq fun t t' => by rw [d, c.dist_graph (p t) (p t')]).continuous
  obtain ⟨S, cS, dS⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [eventually_separable (TopologicalSpace.isSeparable_range k) (.of_forall Div.isClosed_good) fun D _ => D.good, c.normal,
    (eventually_countable_ball cS).2 fun t _ => c.coe_graph (p t)] with y g n e φ h
  obtain ⟨t, rfl⟩ := s φ h
  rw [forall_mem_range] at g
  have iso {J : T → L.Place → ℝ} (i : ∀ t, Integrable (J t)) (h : ∀ t t', ∫ v, |J t v - J t' v| = Z.dist₁ (f t) (f t')) :
      Continuous fun t => (i t).toL1 _ := (Isometry.of_dist_eq fun t t' => by
    rw [d, ← h, dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl).continuous
  have := (iso (fun t => (c.graph (f t)).integrable y) fun t t' => by rw [← (g t).dist_eq (g t'), c.dist_graph (p t) (p t')]).ext_on dS
    (iso (fun t => n.integrable_graph (p t).integrable) fun t t' => n.integral_abs_graph (p t) (p t'))
    fun t m => (Integrable.toL1_eq_toL1_iff ..).2 (e t m)
  exact ⟨g t, (Integrable.toL1_eq_toL1_iff ..).1 (congrFun this t)⟩

@[simp] theorem alg_K (k φ) : c.Alg (c.K k φ) := Div.alg_K _ _
@[simp] theorem on_K (k φ) : On c.σ.sites (c.K k φ) := Div.on_K _ _
@[simp] theorem K_zero (k) : c.K k 0 = ⊤ := by simp [K]
theorem rk_K (h : IsProfile φ) (k : ℕ) : rk (c.K k φ) = max (k - ∫ σ, φ σ) 0 := by rw [K, Div.rk_K, c.mass_graph h]

theorem rk_K_inf_T (h : IsProfile φ) {k : ℕ} {w : ℝ} (l : w ≤ k) : rk (c.K k φ ⊓ c.σ.T k w) = max (w - ∫ σ, φ σ) 0 := by
  rw [K, Div.rk_K_inf_T _ l, c.mass_graph h]

theorem comap_widen_K {j k} (h : j ≤ k) (φ) : (c.K k φ).comap (.widen h) = c.K j φ := Div.comap_widen _ h
theorem K_sup (h : IsProfile φ) (h' : IsProfile ψ) (k) : c.K k (φ ⊔ ψ) = c.K k φ ⊓ c.K k ψ := by simp [K, c.graph_sup h h']
theorem K_anti (h : IsProfile φ) (h' : IsProfile ψ) (l : φ ≤ ψ) (k) : c.K k ψ ≤ c.K k φ := Div.K_anti (c.graph_mono h h' l) k
theorem K_shift (h : IsProfile φ) (k u) : c.K k (Z.shift u φ) = c.tr u (c.K k φ) := by rw [K, c.graph_shift h, Div.K_tr, K]
theorem dist_K_le (h : IsProfile φ) (h' : IsProfile ψ) (k) : dist (c.K k φ) (c.K k ψ) ≤ Z.dist₁ φ ψ := c.dist_graph h h' ▸ Div.dist_K_le ..

end GaussianFoundations.Curve
end
end

-- Graphs/SubspaceDrift.lean
section
noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {ι : Type} [Finite ι] (c : Curve L Z) [MovingDivisors c]
  [Graphs.Core c] {φ : Z → ℝ} {X Y X' Y' : L.Sub ι} {a b : ℝ}

theorem exists_excMod (hX : c.Alg X) (hY : c.Alg Y) (p : IsProfile φ) : ∃ r, ∀ᶠ y : c.Point in c.generic, excMod (y.graph φ) X (y Y) = r := by
  obtain ⟨B, e, l⟩ := Class.closure_iff_seq.1 hX
  choose r hr using fun n => ((MovingIn.const (Constants.sheaves_sheaf (c.reg_of_alg (c.alg_of_expr (e n))))).sup (MovingIn.value hY)).exists_lenMod (c.graph φ)
  refine ⟨limUnder atTop fun n => r n - rk Y * ∫ σ, φ σ, ?_⟩
  filter_upwards [eventually_countable_forall.2 hr, c.normal, c.coe_graph p, c.eventually_dom hY] with y hr n g d
  have i := n.integrable_graph p.integrable
  refine ((((continuous_excMod i (y.ae_graph_nonneg p) continuous_id (continuous_const (y := y Y))).tendsto X).comp l).congr fun m => ?_).limUnder_eq.symm
  simp [excMod_eq i (y.ae_graph_nonneg p) (c.isBundle_of_expr (e m)) (y.isBundle_point_apply Y), ← lenMod_congr g, hr, n.integral_graph p.integrable.1, d]

theorem exists_excTo (hX : c.Alg X) (hY : c.Alg Y) : ∃ G : Z × ℝ → ℝ, ∀ᶠ y : c.Point in c.generic,
    ∀ v u a, excessUpToDepth (c.tr u X) (y Y) v (y.unit v * (Z.exp u * a)) = y.unit v * (Z.exp u * G (u * y.offset v, a)) := by
  obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
  let φ (i : ℕ × ℚ × ℚ) := (Metric.ball (s i.1) i.2.1).indicator fun _ => max (i.2.2 : ℝ) 0
  choose r hr using fun i => c.exists_excMod hX hY (φ := φ i) (.const measurableSet_ball Metric.isBounded_ball (le_max_right ..))
  let P (G : Z × ℝ → ℝ) := Continuous G ∧ ∀ i, ∫ σ in Metric.ball (s i.1) (i.2.1 : ℚ), G (σ, (i.2.2 : ℚ)) = r i
  have le {G G'} (h : P G) (h' : P G') : G ≤ G' := fun x => by
    refine (ds.prodMap Rat.denseRange_cast).induction_on x (isClosed_le h.1 h'.1) fun ⟨n, a⟩ => not_lt.1 fun l => ?_
    have k {G} (h : P G) : Continuous fun σ => G (σ, a) := h.1.comp (by fun_prop)
    obtain ⟨δ, hδ, e⟩ := Metric.eventually_nhds_iff_ball.1 ((k h').continuousAt.eventually_lt (k h).continuousAt l)
    obtain ⟨q, q0, q1⟩ := exists_rat_btwn hδ
    have i {G} (h : P G) : IntegrableOn (fun σ => G (σ, a)) (Metric.ball (s n) q) :=
      ((k h).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
    have lt : ∀ᵐ σ ∂volume.restrict (Metric.ball (s n) q), G' (σ, a) < G (σ, a) :=
      ae_restrict_of_forall_mem measurableSet_ball fun σ m => e σ (Metric.ball_subset_ball q1.le m)
    have := ae_restrict_neBot.2 (Metric.measure_ball_pos volume (s n) q0).ne'
    obtain ⟨σ, l, e⟩ := (lt.and ((integral_eq_iff_of_ae_le (i h') (i h) (lt.mono fun _ => le_of_lt)).1 ((h'.2 (n, q, a)).trans (h.2 _).symm))).exists
    exact l.ne e
  refine ⟨Classical.epsilon P, ?_⟩
  filter_upwards [eventually_countable_forall.2 hr, c.normal] with y hr n
  obtain ⟨G, k, z, e⟩ := n.exists_local hX (c.alg_of_const (y.const Y))
  simp only [c.tr_const (y.const Y)] at e
  suffices h : P G by have h' := Classical.epsilon_spec ⟨G, h⟩; rwa [(le h' h).antisymm (le h h')]
  refine ⟨k, fun i => ?_⟩
  rw [← hr, ← integral_indicator measurableSet_ball, ← n.integral_graph ((Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_ball)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have := e v 1 (φ i (y.offset v))
  simp only [tr_one, Flow.exp_one, one_mul] at this
  simp only [Point.graph, this]; congr 1
  by_cases m : y.offset v ∈ Metric.ball (s i.1) i.2.1
  · simp only [φ, indicator_of_mem m]
    obtain l | l := le_total (i.2.2 : ℝ) 0
    · rw [z _ _ l, z _ _ (max_le l le_rfl)]
    · rw [max_eq_left l]
  · simp only [φ, indicator_of_notMem m, z _ _ le_rfl]

theorem exists_excAt (hX : c.Alg X) (hY : c.Alg Y) : ∃ H : Z → ℝ → ℝ, ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → ∀ z z' a,
    excessAtDepth (c.tr z X) (y (c.tr z' Y)) v (y.unit v * (Z.exp z * a)) = H (z * y.offset v * z'⁻¹) a := by
  obtain ⟨G, e⟩ := c.exists_excTo hX hY
  refine ⟨fun σ a => derivWithin (fun b => G (σ, b)) (Ici (max a 0)) (max a 0), ?_⟩
  filter_upwards [c.eventually_smul e, c.normal] with y e n v p z z' a
  obtain ⟨w, q, u⟩ := n.exists_place (n.unit_smul z')
  obtain ⟨x, hx⟩ : ∃ x, z * y.offset v = x * y.offset w := ⟨_ * (y.offset w)⁻¹, (inv_mul_cancel_right ..).symm⟩
  have t := n.excAt_tr p q hx hX (c.alg_of_const (y.const (c.tr z' Y))) a
  simp only [c.tr_const (y.const _)] at t
  have e := e z' w x
  simp only [u, Point.smul_apply, Point.offset_smul (S := univ) ⟨_, trivial, Point.pure_of_unit q⟩, ← mul_assoc] at e
  have k := mul_pos q (Z.exp_pos x)
  have d := ((hasDerivWithinAt_excessUpToDepth (c.tr x X) (y (c.tr z' Y)) w (mul_nonneg k.le (le_max_right a 0))).comp (s := Ici (max a 0)) (max a 0)
    (hasDerivAt_const_mul _).hasDerivWithinAt fun b m => mul_le_mul_of_nonneg_left m k.le).div_const (y.unit w * Z.exp x)
  simp only [Function.comp, e, mul_div_cancel_left₀ _ k.ne', mul_div_cancel_right₀ _ k.ne'] at d
  rw [t, hx, d.derivWithin (uniqueDiffWithinAt_Ici _), ← mul_assoc]
  obtain l | l := le_total a 0
  · simp [l, excessAtDepth_of_nonpos _ _ _ (mul_nonpos_of_nonneg_of_nonpos k.le l)]
  · simp [l]

theorem drift_eq {d} (h : ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → excessAtDepth X (y (c.tr (y.offset v) Y)) v (y.unit v * a) = d) :
    c.drift X Y a = d := by
  obtain ⟨y, n, e, e'⟩ := (c.normal.and (h.and (Classical.epsilon_spec (p := fun d => ∀ᶠ y : c.Point in c.generic,
    ∀ v, 0 < y.unit v → excessAtDepth X (y (c.tr (y.offset v) Y)) v (y.unit v * a) = d) ⟨d, h⟩))).exists
  obtain ⟨v, p, -⟩ := n.exists_place (.of_forall fun _ => trivial)
  exact (e' v p).symm.trans (e v p)

variable (hX : c.Alg X) (hY : c.Alg Y)
include hX hY

theorem eventually_drift : ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → ∀ z z' a,
    excessAtDepth (c.tr z X) (y (c.tr z' Y)) v (y.unit v * (Z.exp z * a)) = c.drift X (c.tr (z * y.offset v * z'⁻¹)⁻¹ Y) a := by
  obtain ⟨H, e⟩ := c.exists_excAt hX hY
  have (σ : Z) (a) : c.drift X (c.tr σ⁻¹ Y) a = H σ a := c.drift_eq (e.mono fun y e v p => by simpa using e v p 1 (σ⁻¹ * y.offset v) a)
  simpa only [this] using e

theorem exists_drift {p : c.Point → Prop} (h : ∀ᶠ y in c.generic, p y) : ∃ (y : c.Point) (v : L.Place), p y ∧ 0 < y.unit v ∧
    c.drift X Y = fun a => excessAtDepth X (y (c.tr (y.offset v) Y)) v (y.unit v * a) := by
  obtain ⟨y, n, h, e⟩ := (c.normal.and (h.and (c.eventually_drift hX hY))).exists
  obtain ⟨v, p, -⟩ := n.exists_place (.of_forall fun _ => trivial)
  exact ⟨y, v, h, p, funext fun a => by simpa using (e v p 1 (y.offset v) a).symm⟩

theorem monotone_drift : Monotone (c.drift X Y) := by
  obtain ⟨y, v, -, p, e⟩ := c.exists_drift hX hY c.normal
  exact e ▸ (monotone_excAt ..).comp (monotone_mul_left_of_nonneg p.le)

theorem drift_nonneg (a) : 0 ≤ c.drift X Y a := by obtain ⟨y, v, -, p, e⟩ := c.exists_drift hX hY c.normal; simp [e]

theorem drift_le_rk (a) : c.drift X Y a ≤ rk X ∧ c.drift X Y a ≤ Nat.card ι - rk Y := by
  obtain ⟨y, v, d, p, e⟩ := c.exists_drift hX hY (c.eventually_dom hY)
  rw [e]; refine ⟨(excessAt_le_excess ..).trans (excess_le_rk₂ ..), (excessAt_le_excess ..).trans ?_⟩
  simpa [exc, d] using rk_le_card (X ⊔ y (c.tr (y.offset v) Y))

theorem drift_of_nonpos (l : a ≤ 0) : c.drift X Y a = c.drift X Y 0 := by
  obtain ⟨y, v, -, p, e⟩ := c.exists_drift hX hY c.normal
  simp [e, excessAtDepth_of_nonpos _ _ _ (mul_nonpos_of_nonneg_of_nonpos p.le l)]

theorem continuousWithinAt_drift (a) : ContinuousWithinAt (c.drift X Y) (Ici a) a := by
  obtain ⟨y, v, -, p, e⟩ := c.exists_drift hX hY c.normal
  exact e ▸ (continuousWithinAt_excessAtDepth ..).comp (by fun_prop) fun b m => mul_le_mul_of_nonneg_left m p.le

theorem drift_zero : c.drift X Y 0 = exc X Y := by
  obtain ⟨y, n, d, d', e⟩ := (c.normal.and ((c.eventually_dom hX).and ((c.eventually_dom hY).and (c.eventually_drift hX hY)))).exists
  obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
  obtain ⟨v, p, h⟩ := n.exists_place (ae_all_iff.2 fun n => ae_excAt_zero X (y (c.tr (s n) Y)))
  have k := y.continuous_tr d'
  have := ds.induction_on (p := fun z => excessAtDepth X (y (c.tr z Y)) v 0 = exc (val v X) (val v (y (c.tr z Y)))) (y.offset v)
    (isClosed_eq (continuous_excAt continuous_const k v 0) (continuous_excess₃ continuous_const ((val v).continuous.comp k))) h
  have e := e v p 1 (y.offset v) 0
  simp only [tr_one, mul_zero, one_mul, mul_inv_cancel, inv_one] at e
  rw [← e, this, (Point.pure_of_unit p).val_eq d, exc, ← val_sup v (y.neutral _) (y.neutral _), Spec.rk_eq, Spec.rk_eq, ← exc,
    y.emb.exc_apply_apply (y.dom_tr _ d) (y.dom_tr _ d'), PartialRankEmbedding.exc_apply_apply _ hX hY]

theorem drift_tr (u a) : c.drift (c.tr u X) (c.tr u Y) (Z.exp u * a) = c.drift X Y a :=
  c.drift_eq ((c.eventually_drift hX hY).mono fun y e v p => by simpa only [mul_inv_cancel, inv_one, tr_one, tr_tr] using e v p u (u * y.offset v) a)

theorem drift_le (hX' : c.Alg X') (hY' : c.Alg Y') (a) : c.drift X Y a ≤ c.drift X' Y' a + (exc X X' + exc Y' Y) := by
  obtain ⟨y, v, ⟨d, d', e'⟩, p, e⟩ := c.exists_drift hX hY ((c.eventually_dom hY).and ((c.eventually_dom hY').and (c.eventually_drift hX' hY')))
  have e' := e' v p 1 (y.offset v) a
  simp only [tr_one, Flow.exp_one, one_mul, mul_inv_cancel, inv_one] at e'
  rw [e, ← e', ← (c.tr (y.offset v)).exc_apply_apply hY' hY, ← y.emb.exc_apply_apply (y.dom_tr _ d') (y.dom_tr _ d)]; apply excessAtDepth_le

theorem measurable_drift : Measurable fun p : Z × ℝ => c.drift X (c.tr p.1 Y) p.2 := by
  have k a : Continuous fun σ => c.drift X (c.tr σ Y) a := by
    have l : LipschitzOnWith 1 (fun Y => c.drift X Y a) {Y | c.Alg Y} := .of_le_add fun Y h Y' h' => by
      linarith [c.drift_le hX h hX h' a, excess_self₃ X, excess_le_dist₂ Y' Y, dist_comm Y Y']
    exact (l.continuousOn.comp_continuous (c.continuous_tr Y) fun σ => c.alg_tr σ hY :)
  exact (measurable_uncurry_of_continuous_of_measurable k fun σ => (c.monotone_drift hX (c.alg_tr σ hY)).measurable :)

theorem excMod_graph : ∀ᶠ y : c.Point in c.generic, ∀ φ, IsProfile φ → ∀ u u', excMod (y.graph φ) (c.tr u X) (y (c.tr u' Y)) =
    ∫ σ, Z.exp u * ∫ a in Ioc 0 (φ σ / Z.exp u), c.drift X (c.tr (u * σ * u'⁻¹)⁻¹ Y) a := by
  have m := c.measurable_drift hX hY
  have m : Measurable fun p : Z × ℝ => ∫ a in Ioc 0 p.2, c.drift X (c.tr p.1 Y) a := by
    have s : MeasurableSet {p : (Z × ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.2} := by measurability
    have := ((m.comp (measurable_fst.fst.prodMk measurable_snd)).indicator s).stronglyMeasurable.integral_prod_right' (ν := volume)
    simpa only [← integral_indicator measurableSet_Ioc, indicator_apply, mem_Ioc, mem_ofPred, Function.comp] using this.measurable
  filter_upwards [c.normal, c.eventually_drift hX hY] with y n e φ p u u'
  have := p.integrable.aemeasurable
  refine .trans (integral_congr_ae (.of_forall fun v => ?_)) (n.integral_graph
    ((m.comp_aemeasurable (f := fun σ => ((u * σ * u'⁻¹)⁻¹, φ σ / Z.exp u)) (by fun_prop)).aestronglyMeasurable.const_mul _))
  obtain z | q := (y.unit_nonneg v).eq_or_lt
  · simp [Point.graph, ← z]
  have := excessUpToDepth_mul (c.tr u X) (y (c.tr u' Y)) v (mul_pos q (Z.exp_pos u)) (φ (y.offset v) / Z.exp u)
  simp only [mul_assoc (y.unit v), e v q, mul_div_cancel₀ _ (Z.exp_pos u).ne'] at this
  exact this

theorem excMod_graph_le (p : IsProfile φ) {ε} (h : ∀ σ, 0 < φ σ → c.drift X (c.tr σ⁻¹ Y) (φ σ) ≤ ε) :
    ∀ᶠ y : c.Point in c.generic, excMod (y.graph φ) X (y Y) ≤ ε * ∫ σ, φ σ := by
  filter_upwards [c.normal, c.eventually_drift hX hY] with y n e
  have i := n.integrable_graph p.integrable
  rw [← n.integral_graph p.integrable.1, mul_comm, ← integral_mul_const]
  refine integral_mono (integrable_excessUpToDepth _ _ i) (i.mul_const _) fun v => (excessUpToDepth_le_mul _ _ v (y.graph_nonneg p v)).trans ?_
  obtain z | q := (y.graph_nonneg p v).eq_or_lt
  · simp [← z]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (h _ (pos_of_mul_pos_right q (y.unit_nonneg v)))) q.le
  simpa [Point.graph] using e v (pos_of_mul_pos_left q (p.nonneg _)) 1 1 (φ (y.offset v))

theorem eventually_exc_sections_le_excMod (b : Bdl X) (o : On c.σ.sitesᶜ X) (o' : On c.σ.sitesᶜ Y) (p : IsProfile φ) (k) : ∀ᶠ y : c.Point in c.generic,
    exc (c.σ.Γ k (sheaf X)) ((c.K k φ).left ι ⊔ Y.right (Fin k)) ≤ excMod (y.graph φ) X (y Y) := by
  filter_upwards [c.normal, c.eventually_dom hY, c.eventually_dom (c.alg_of_const (c.σ.const_Γ k (sheaf X))), (c.graph φ).good, c.coe_graph p]
    with y n d d' g e
  have := c.σ.vanLaws.layer (c.σ.dom_sheaf (c.reg_of_alg hX) o) (y.const Y) (y.on o') c.C.regularLaws.zero ((c.graph φ).regular y)
    (.of_forall ((c.graph φ).nonneg y)) k
  have z : c.σ.van k 0 = ⊤ := eq_of_le_of_rk_le le_top (by simp [c.σ.vanLaws.rk_eq c.C.regularLaws.zero])
  have dK := g.dom k
  rw [← excMod_congr e, excMod_eq (Div.integrable ..) (.of_forall (Div.nonneg _ y)) b (y.isBundle_point_apply _), K, ← y.emb.exc_apply_apply d' (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]
  rw [z, show (⊤ : L.Sub (Fin k)).left ι = ⊤ by simp, inf_top_eq] at this
  simpa (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [g.apply_K, y.map_const (c.σ.const_Γ ..)] using this

theorem exc_sections_le_of_drift_le (b : Bdl X) (o : On c.σ.sitesᶜ X) (o' : On c.σ.sitesᶜ Y) (p : IsProfile φ) {ε}
    (h : ∀ σ, 0 < φ σ → c.drift X (c.tr σ⁻¹ Y) (φ σ) ≤ ε) (k) :
    exc (c.σ.Γ k (sheaf X)) ((c.K k φ).left ι ⊔ Y.right (Fin k)) ≤ ε * ∫ σ, φ σ :=
  let ⟨_, h, h'⟩ := ((c.eventually_exc_sections_le_excMod hX hY b o o' p k).and (c.excMod_graph_le hX hY p h)).exists; h.trans h'

omit hY

theorem exists_drift_le {ε} (hε : 0 < ε) : ∃ δ > 0, ∀ σ, dist σ 1 < δ → ∀ a ≤ δ, c.drift X (c.tr σ X) a ≤ ε := by
  have t := ((c.continuousWithinAt_drift hX hX 0).mono Ioi_subset_Ici_self).tendsto
  rw [c.drift_zero hX hX, excess_self₃] at t
  obtain ⟨b, e, hb⟩ := ((t.eventually_lt_const (half_pos hε)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, e'⟩ := Metric.continuous_iff.1 (c.continuous_tr X) 1 _ (half_pos hε)
  refine ⟨min b δ, lt_min hb hδ, fun σ d a l => ?_⟩
  have := e' σ (lt_min_iff.1 d).2
  rw [tr_one, dist_comm] at this
  linarith [c.drift_le hX (c.alg_tr σ hX) hX hX a, excess_self₃ X, excess_le_dist₂ X (c.tr σ X), c.monotone_drift hX hX (le_min_iff.1 l).1]

omit hX in
theorem high_translates (e : c.Expr X) (o : On c.σ.sitesᶜ X) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) : ∃ r, ∃ δ > 0, ∀ u, r ≤ Z.pos u →
    ∀ Θ, MeasurableSet Θ → Θ ⊆ Metric.ball (1 : Z) δ → ∀ k,
      exc (c.σ.Γ k (sheaf (c.tr u X))) ((c.K k (Θ.indicator fun _ => τ)).left ι ⊔ (c.tr u X).right (Fin k)) ≤ η * volume.real Θ := by
  have hX := c.alg_of_expr e
  obtain ⟨δ, hδ, h⟩ := c.exists_drift_le hX (div_pos hη hτ)
  refine ⟨Real.log (τ / δ), δ, hδ, fun u l Θ m s k => ?_⟩
  refine (c.exc_sections_le_of_drift_le (c.alg_tr u hX) (c.alg_tr u hX) (c.isBundle_of_expr (c.expr_tr u e)) (c.on_tr u o) (c.on_tr u o)
    (.const m (Metric.isBounded_ball.subset s) hτ.le) (ε := η / τ) (fun σ p => ?_) k).trans_eq (by rw [integral_indicator_const _ m, smul_eq_mul]; field_simp)
  have m := mem_of_indicator_ne_zero p.ne'
  have := c.drift_tr hX (c.alg_tr (u * σ⁻¹ * u⁻¹) hX) u (τ / Z.exp u)
  rw [tr_tr, inv_mul_cancel_right, mul_div_cancel₀ _ (Z.exp_pos u).ne'] at this
  rw [indicator_of_mem m, tr_tr, this]
  refine h _ ?_ _ ((div_le_comm₀ (Z.exp_pos u) hδ).2 ((Real.log_le_iff_le_exp (by positivity)).1 l))
  rw [← mul_inv_cancel u, dist_mul_right, ← dist_mul_left u⁻¹, ← dist_inv_inv]; simpa using s m

theorem modulus_mem (σ : Z) (h : 0 < a) : c.modulus X σ a ∈ Icc (dist (c.tr σ X) X / 2) (c.drift X (c.tr σ⁻¹ X) a) := by
  have m := c.monotone_drift hX (c.alg_tr σ⁻¹ hX)
  have e : dist (c.tr σ X) X / 2 = c.drift X (c.tr σ⁻¹ X) 0 := by
    rw [c.drift_zero hX (c.alg_tr _ hX), ← (c.tr σ⁻¹).dist_eq (c.alg_tr σ hX) hX, dist_eq_two_mul_excess]; simp
  rw [e, modulus, mem_Icc, le_div_iff₀' h, div_le_iff₀' h]
  exact ⟨le_trans (by simp [h.le]) (setIntegral_mono_on (integrable_const _) m.intervalIntegrable.1 measurableSet_Ioc fun _ l => m l.1.le),
    (setIntegral_mono_on m.intervalIntegrable.1 (integrable_const _) measurableSet_Ioc fun _ l => m l.2).trans (by simp [h.le])⟩

theorem modulus_nonneg (σ : Z) (h : 0 ≤ a) : 0 ≤ c.modulus X σ a := div_nonneg (integral_nonneg (c.drift_nonneg hX (c.alg_tr _ hX))) h

theorem tendsto_modulus (σ : Z) : Tendsto (c.modulus X σ) (𝓝[>] 0) (𝓝 (dist (c.tr σ X) X / 2)) := by
  have t := ((c.continuousWithinAt_drift hX (c.alg_tr σ⁻¹ hX) 0).mono Ioi_subset_Ici_self).tendsto
  rw [show c.drift X (c.tr σ⁻¹ X) 0 = dist (c.tr σ X) X / 2 by
    rw [c.drift_zero hX (c.alg_tr _ hX), ← (c.tr σ⁻¹).dist_eq (c.alg_tr σ hX) hX, dist_eq_two_mul_excess]; simp] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (eventually_nhdsWithin_of_forall fun _ h => (c.modulus_mem hX σ h).1)
    (eventually_nhdsWithin_of_forall fun _ h => (c.modulus_mem hX σ h).2)

theorem convexOn_modulus (σ : Z) : ConvexOn ℝ (Ici 0) fun h => h * c.modulus X σ h := by
  have m := c.monotone_drift hX (c.alg_tr σ⁻¹ hX)
  refine ConvexOn.congr (f := fun h => ∫ a in 0..h, c.drift X (c.tr σ⁻¹ X) a) (convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} _ _ l l' => ?_) fun h l => ?_
  · simp only [intervalIntegral.integral_interval_sub_left m.intervalIntegrable m.intervalIntegrable]
    refine le_trans (b := c.drift X (c.tr σ⁻¹ X) y) ((div_le_iff₀' (sub_pos.2 l)).2 ?_) ((le_div_iff₀' (sub_pos.2 l')).2 ?_)
    · simpa using intervalIntegral.integral_mono_on (μ := volume) l.le m.intervalIntegrable intervalIntegrable_const fun _ h => m h.2
    · simpa using intervalIntegral.integral_mono_on (μ := volume) l'.le intervalIntegrable_const m.intervalIntegrable fun _ h => m h.1
  · obtain rfl | n := eq_or_ne h 0
    · simp
    · simp only [modulus, mul_div_cancel₀ _ n, intervalIntegral.integral_of_le l]

theorem monotoneOn_modulus (σ : Z) : MonotoneOn (c.modulus X σ) (Ioi 0) := fun a (ha : 0 < a) b (hb : 0 < b) l => by
  simpa [ha.ne', hb.ne'] using (c.convexOn_modulus hX σ).secant_mono (a := 0) self_mem_Ici ha.le hb.le ha.ne' hb.ne' l

theorem modulus_mul_le (σ u : Z) (h : 0 < a) : c.modulus X (σ * u) a ≤ c.modulus X σ a + dist (c.tr u X) X / 2 := by
  have i σ : Integrable (c.drift X (c.tr σ X)) (volume.restrict (Ioc 0 a)) := (c.monotone_drift hX (c.alg_tr σ hX)).intervalIntegrable.1
  have e : dist (c.tr u X) X / 2 = exc X X + exc (c.tr σ⁻¹ X) (c.tr (σ * u)⁻¹ X) := by
    rw [← (c.tr (σ * u)⁻¹).dist_eq (c.alg_tr u hX) hX, dist_eq_two_mul_excess]; simp
  rw [modulus, modulus, div_add' _ _ _ h.ne', e]; gcongr
  refine (integral_mono (i _) ((i σ⁻¹).add (integrable_const _)) (c.drift_le hX (c.alg_tr _ hX) hX (c.alg_tr _ hX))).trans ?_
  rw [integral_add' (i _) (integrable_const _)]; simp [h.le, mul_comm]

end GaussianFoundations.Curve
end
end

-- Graphs/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {t : ℝ}

theorem Point.Fine.quantile_meet {y : c.Point} (f : y.Fine) (l : c.S.t₁ < t) (z z' : Z) :
    quantile (y.meet z z') t =ᵐ[volume] y.graph fun σ => Z.exp z * c.S.q t (z * σ * z'⁻¹) := f.ae_unit_pos.mono fun v p => by
  by_cases m : v ∈ y.Ω univ
  · have k := mul_pos (p m) (Z.exp_pos z)
    have e := f.tail_meet (p m) z z'
    simp only [Point.graph, ← mul_assoc] at e ⊢
    have b := (e _).trans_le (c.S.s_q_le l _)
    refine (quantile_le (mul_nonneg k.le (by simp)) b).eq_of_not_lt fun h => lt_irrefl _ ((lt_quantile_iff ⟨_, b⟩ (by simp)).2 ?_)
    rwa [← div_lt_iff₀' k, c.S.lt_q_iff l (div_nonneg (by simp) k.le), ← e, mul_div_cancel₀ _ k.ne'] at h
  · rw [Point.graph, y.unit_eq_zero m, zero_mul]
    exact (quantile_le le_rfl ((tail_le_share ..).trans ((f.share_meet_le m z z').trans l.le))).antisymm (by simp)

variable (c)

theorem exists_bump [GraphHeights c] [GraphBoxes c] {V : Set Z} (hV : V ∈ 𝓝 1) : ∃ ψ, IsProfile ψ ∧ Continuous ψ ∧ tsupport ψ ⊆ V ∧
    0 < ∫ σ, ψ σ ∧ ∫ σ, Z.exp σ * ψ σ = ∫ σ, ψ σ ∧ ∀ h > (0 : ℝ), ∀ z k, Bdl (c.K k (h • Z.shift z ψ)) ∧
      ht (c.K k (h • Z.shift z ψ)) ≤ h * Z.exp z * ((∫ σ, ψ σ) * k + 450 * c.S.C₀ ^ 2 * h) := by
  obtain ⟨t, l, l', s⟩ := c.S.exists_bump hV
  refine ⟨_, c.S.isProfile_bump l, c.S.continuous_bump l, s, c.S.integral_bump_pos l l', ?_, fun h p z k => ?_⟩
  · conv_lhs => rw [← GraphBoxes.adj_bump l]
    simp [Flow.adj, (Z.exp_pos _).ne', integral_inv_eq_self]
  · simpa using GraphHeights.out (c := c) (k := k) z l l' p k.cast_nonneg le_rfl

theorem boxes [GraphBoxes c] (lip : c.Lipschitz) : ∃ C ≥ 0, ∀ {g : Equiv.Perm Site}, Disjoint (g '' c.σ.sites) c.σ.sites → ∀ {ψ}, IsProfile ψ →
    ∀ {Θ S : Set Z}, MeasurableSet Θ → Bornology.IsBounded Θ → MeasurableSet S → Bornology.IsBounded S → ∀ {a b ν : ℝ}, 0 ≤ a → 0 ≤ b → ∀ k' k,
    let e := exc ((c.σ.copy g).Γ k' (sheaf (c.K k ψ)))
      ((perm g (c.K k' (Θ.indicator fun _ => a))).left (Fin k) ⊔ (c.K k (S.indicator fun _ => b)).right (Fin k'))
    ((∀ σ, ∀ θ ∈ Θ, σ * θ ∈ S → Z.exp σ ≤ ν ∧ a ≤ Z.exp σ * ψ σ) → e ≤ C * ν * b ^ 2 * (volume.real Θ * volume.real S)) ∧
    (0 < ν → (∀ σ, ∀ θ ∈ Θ, σ * θ ∈ S → ν ≤ Z.exp σ ∧ b ≤ ψ σ) → e ≤ C * ν⁻¹ * a ^ 2 * (volume.real Θ * volume.real S)) := by
  obtain ⟨C, hC⟩ := GraphBoxes.thin_lipschitz lip
  have thin {m a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : a ≤ m) : GraphBoxes.ℓ c m a b ≤ C * b ^ 2 := by simpa [l] using hC m a b (ha.trans l) ha hb
  have C0 : 0 ≤ C := by simpa using (GraphBoxes.nonneg ..).trans (thin le_rfl zero_le_one le_rfl)
  refine ⟨C, C0, fun {g} d ψ p Θ S m k m' k' a b ν ha hb n' n => ?_⟩
  intro e
  have key M (h : ∀ σ, ∀ θ ∈ Θ, σ * θ ∈ S → Z.exp σ * GraphBoxes.ℓ c (ψ σ) ((Z.exp σ)⁻¹ * a) b ≤ M) : e ≤ M * (volume.real Θ * volume.real S) := by
    refine (GraphBoxes.exc_le n' p (.const m k ha) (.const m' k' hb) d (c.reg_of_alg (c.alg_K _ _)) (On.compl (c.on_K _ _) d) le_rfl).trans ?_
    have mp := measurePreserving_prod_mul_swap_right (volume : Measure Z) volume
    have ms := mp.measurable (m.prod m')
    have v := mp.measure_preimage (m.prod m').nullMeasurableSet
    rw [Measure.prod_prod, ← Measure.volume_eq_prod] at v
    refine (integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (Z.exp_pos _).le (GraphBoxes.nonneg ..))
      ((integrableOn_const (C := M) (v ▸ ENNReal.mul_ne_top k.measure_lt_top.ne k'.measure_lt_top.ne)).integrable_indicator ms)
      (.of_forall fun ⟨σ, θ⟩ => ?_)).trans_eq (by simp [integral_indicator_const _ ms, Measure.real, v, mul_comm])
    by_cases i : θ ∈ Θ ∧ σ * θ ∈ S
    · simpa [i] using h σ θ i.1 i.2
    have := Z.exp_pos σ
    rw [indicator_of_notMem (by exact i)]
    refine mul_nonpos_of_nonneg_of_nonpos this.le ((GraphBoxes.mono (p.nonneg σ) le_rfl le_rfl).trans ?_)
    rw [GraphBoxes.zero (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => ha) _)) (indicator_nonneg (fun _ _ => hb) _)]
    obtain i | i := not_and_or.1 i <;> simp [i]
  refine ⟨fun h => key _ fun σ θ i j => ?_, fun p h => key _ fun σ θ i j => ?_⟩ <;> have x := Z.exp_pos σ <;> obtain ⟨l, l'⟩ := h σ θ i j
  · exact (mul_le_mul l (thin (by positivity) hb ((inv_mul_le_iff₀ x).2 l')) (GraphBoxes.nonneg ..) (x.le.trans l)).trans_eq (by ring)
  · rw [GraphBoxes.symm]
    calc _ ≤ Z.exp σ * (C * ((Z.exp σ)⁻¹ * a) ^ 2) := by gcongr; exact thin hb (by positivity) l'
      _ = C * (Z.exp σ)⁻¹ * a ^ 2 := by field_simp
      _ ≤ _ := by gcongr

end GaussianFoundations.Curve
end
end

-- Graphs/TranslationDegree.lean
section
noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Filter Topology MeasureTheory ProbabilityTheory
variable {L : Lin} [World L] {Z : Flow} {ι α : Type} [Finite ι] [Finite α]

def convPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | j + 1 => convPow μ j ∗ μ

theorem tendsto_convPow {μ : Measure ℝ} [IsFiniteMeasure μ] {r ε : ℝ} (m : μ.real .univ = r) (p : 0 < r) (i : Integrable (fun x => x) μ) (hε : 0 < ε) :
    Tendsto (fun j => (convPow μ j).real {x | ε ≤ |x / (j + 1) - (∫ x, x ∂μ) / r|} / r ^ (j + 1)) atTop (𝓝 0) := by
  obtain ⟨ν, _, rfl⟩ : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ μ = ENNReal.ofReal r • ν := by
    have : NeZero μ := ⟨by rintro rfl; simp [← m] at p⟩
    exact ⟨(μ .univ)⁻¹ • μ, inferInstance, by rw [← m, ofReal_measureReal, smul_smul, ENNReal.mul_inv_cancel (NeZero.ne _) (by simp), one_smul]⟩
  rw [integrable_smul_measure (by simpa) (by simp)] at i
  obtain ⟨Ω, _, P, X, mX, law, ind, _⟩ := exists_iid ℕ ν
  have e j : convPow (ENNReal.ofReal r • ν) j = ENNReal.ofReal r ^ (j + 1) • P.map (∑ k ∈ .range (j + 1), X k) := by
    induction j with
    | zero => simp [convPow, (law 0).map_eq]
    | succ j ih =>
      rw [convPow, ih, Finset.sum_range_succ _ (j + 1), (ind.indepFun_sum_range_succ mX _).map_add_eq_map_conv_map (by fun_prop) (mX _),
        (law _).map_eq, Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, ← pow_succ]
  have s := strong_law_ae_real X (((law 0).map_eq ▸ i).comp_measurable (mX 0)) (fun _ _ h => ind.indepFun h) fun k => (law k).identDistrib (law 0)
  refine ((tendstoInMeasure_iff_measureReal_norm.1 (tendstoInMeasure_of_tendsto_ae (fun _ => Measurable.aestronglyMeasurable (by fun_prop)) s) ε hε).comp
    (tendsto_add_atTop_nat 1)).congr fun j => ?_
  rw [e, measureReal_ennreal_smul_apply, map_measureReal_apply (by fun_prop) (by measurability)]
  simp [(law 0).integral_eq, p.le, p.ne']

theorem excess_le_of_slopes₂ {S} {K : L.Sub α} {Y' Y : L.Sub ι} {N : L.Sub (α × ι)} (n : Neutral N) (k : Bdl K) (s : IsSubbundlePair Y' Y) (o : On S K)
    (o' : On Sᶜ Y') (oY : On Sᶜ Y) {a g : ℝ} (h : SlopesLe 0 K ⊤ a) (h' : SlopesLe 0 Y' Y (-a - g)) (b : ℝ) :
    g * exc N (K.left ι ⊔ Y'.right α) ≤ (g + a - b) * exc N (K.left ι ⊔ Y.right α) + (Nat.card α - rk K) * h0 Y ⊤ b := by
  have p := adds_tens_quot k s.2 ⟨S, o, oY⟩
  have q := adds_tens_quot k s.1 ⟨S, o, o'⟩
  have l : Y'.right α ≤ Y.right α := right_mono s.3
  have sub : IsSubbundlePair (K.left ι ⊔ Y'.right α) (K.left ι ⊔ Y.right α) := ⟨q.isSubbundlePair_tensor.1, p.isSubbundlePair_tensor.1, sup_le_sup_left l _⟩
  have r := adds_tens (X := ⊤) ⟨k, Bdl.top, le_top⟩ s ⟨S, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))⟩
  have t (Y : L.Sub ι) : (⊤ : L.Sub α).tens Y = Y.right α := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
  rw [t, t] at r
  have r := r.alike (alike_of_sup_inf r.isSubbundlePair_tensor sub (by order) (by rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ l, sup_comm, tens])
    (by linarith [p.ht_eq, q.ht_eq, r.ht_eq]))
  have key {U V : L.Sub (α × ι)} (s : IsSubbundlePair U V) w := (le_h0 ⟨Bdl.inf s.1 n.1, Bdl.inf s.2 n.1, inf_le_inf_right N s.3⟩ (Bdl.inf s.2 n.1)
    (inf_le_inf_right N s.3) le_rfl w).trans (h0_inf_le s n.1 w)
  have h1 := (key sub g).trans_eq ((r.le h h').h0_eq sub (by linarith))
  have h2 := (key p.isSubbundlePair_tensor (b - a)).trans (p.h0_le h _)
  rw [top_inf_eq, n.2, rk_top, add_sub_cancel] at h2
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm N, inf_comm N]; linarith [ht_nonneg (Bdl.inf sub.1 n.1)]

theorem excess_left_le {S} {K K' : L.Sub α} {Y' Y : L.Sub ι} (N : L.Sub (α × ι)) (l : K ≤ K') (l' : Y' ≤ Y) (o : On S K) (oK : On S K')
    (o' : On Sᶜ Y') (oY : On Sᶜ Y) : exc N (K.left ι) ≤
      exc N (K.left ι ⊔ Y.right α) + exc N (K'.left ι ⊔ Y'.right α) + (rk K' - rk K) * rk Y + (Nat.card α - rk K') * rk Y' := by
  have a : Y'.right α ≤ Y.right α := right_mono l'
  have b : K.left ι ≤ K'.left ι := left_mono l
  have h := rk_sup_add_inf (K.left ι ⊔ Y.right α) (K'.left ι ⊔ Y'.right α)
  rw [sup_sup_sup_comm, sup_eq_right.2 b, sup_eq_left.2 a, rk_left_sup_right ⟨S, oK, oY⟩, rk_left_sup_right ⟨S, o, oY⟩, rk_left_sup_right ⟨S, oK, o'⟩] at h
  have t := excess_triangle₄ N ((K.left ι ⊔ Y.right α) ⊓ (K'.left ι ⊔ Y'.right α)) (K.left ι)
  rw [excess_of_ge₂ (le_inf le_sup_left (le_sup_of_le_left b)), rk_left] at t
  linarith [excess_inf_le₂ N (K.left ι ⊔ Y.right α) (K'.left ι ⊔ Y'.right α)]

variable [Sheaves L] [Places L] [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphHeights c] {Y : L.Sub ι}

theorem exists_thin (e : c.Expr Y) (o : On c.σ.sitesᶜ Y) (u : Z) (k : ℕ) {η : ℝ} (hη : 0 < η) : ∃ D : c.Div, 0 < D.mass ∧ D.mass ≤ 1 ∧ Bdl (D.K k) ∧
    ht (D.K k) ≤ (Z.exp u * k + η) * D.mass ∧ exc (c.σ.Γ k (sheaf Y)) ((D.K k).left ι ⊔ (c.tr u Y).right _) ≤ η * D.mass := by
  have a := c.alg_of_expr e
  obtain ⟨δ, hδ, small⟩ := c.exists_drift_le a hη
  obtain ⟨t, l, l', s⟩ := c.S.exists_bump (Metric.ball_mem_nhds 1 hδ)
  have p := c.S.isProfile_bump l
  have μ0 := c.S.integral_bump_pos l l'
  obtain ⟨M, hM⟩ := (c.S.continuous_bump l).bddAbove_range_of_hasCompactSupport p.compact
  have ev C {x : ℝ} (h : 0 < x) : ∀ᶠ h in 𝓝 0, h * C < x := ((continuous_mul_const C).tendsto' 0 0 (by simp)).eventually_lt_const h
  obtain ⟨h, h0, h1, h2, h3⟩ := ((ev M hδ).and ((ev (∫ σ, c.S.bump t σ) one_pos).and (ev (Z.exp u * 450 * c.S.C₀ ^ 2) (mul_pos hη μ0)))).exists_gt
  have p := (p.shift u).smul h0.le
  have m : (c.graph (h • Z.shift u (c.S.bump t))).mass = h * ∫ σ, c.S.bump t σ := by simp [c.mass_graph p, integral_const_mul]
  have H := GraphHeights.out (c := c) (k := k) u l l' h0 k.cast_nonneg le_rfl
  simp only [Sections.T_self, inf_top_eq] at H
  refine ⟨_, m ▸ mul_pos h0 μ0, m ▸ h2.le, H.1, H.2.trans (by rw [m]; nlinarith), ?_⟩
  rw [c.mass_graph p]
  refine c.exc_sections_le_of_drift_le a (c.alg_tr u a) (c.isBundle_of_expr e) o (c.on_tr u o) p (fun σ q => ?_) k
  rw [c.tr_tr]
  refine small _ ?_ _ ((mul_le_mul_of_nonneg_left (hM ⟨_, rfl⟩) h0.le).trans h1.le)
  rw [← dist_inv_inv]; simpa using s (subset_tsupport _ (pos_of_mul_pos_right q h0.le).ne')

theorem slopes_tr_le (e : c.Expr Y) (o : On c.σ.sitesᶜ Y) (u : Z) {k : ℕ} (k1 : (1 : ℝ) ≤ k) {a g ρ : ℝ} (ha : 0 < a) (hg : 0 < g)
    (l : Z.exp u * k ≤ (1 - ρ) * a) : ρ * (rk Y - (slopes ⊥ (c.tr u Y)).real (.Ici (-a - g))) ≤ (slopes ⊥ Y).real (.Iio (1 - k)) := by
  have s : IsSubbundlePair ⊥ Y := ⟨Bdl.bot, c.isBundle_of_expr e, bot_le⟩
  have s' : IsSubbundlePair ⊥ (c.tr u Y) := ⟨Bdl.bot, c.isBundle_of_expr (c.expr_tr u e), bot_le⟩
  have r := c.reg_of_alg (c.alg_of_expr e)
  have rP := Constants.regular_step s c.Reg.bot r (1 - k)
  have oP := on_step s (Class.bot _) o (1 - k)
  have ou := c.on_tr u o
  have o' := on_step s' (Class.bot _) ou (-a - g)
  rw [slopes_Ici s', slopes_Iio s, rk_bot, sub_zero]
  have d0 := rk_mono (step_le s' (-a - g))
  rw [c.rk_tr, ← sub_nonneg] at d0
  generalize hd : rk Y - rk (step ⊥ (c.tr u Y) (-a - g)) = d at d0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, hb, b0⟩ := (((tendsto_h0 ⟨s'.2, Bdl.top, le_top⟩).eventually_lt_const (mul_pos hg (half_pos hε))).and (eventually_le_atBot 0)).exists
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos hε) (d / a + 1 + (g + a - b) / g)
  obtain ⟨D, m0, m1, bK, hK, thin⟩ := exists_thin c e o u k hη
  have sK : IsSubbundlePair (D.K k) ⊤ := ⟨bK, Bdl.top, le_top⟩
  have oK := on_step sK (D.on_K k) (Class.top _) a
  have lK := le_step sK a
  have h1 := (D.exc_sections_mem_Icc₂ rP (bundle_step s _) oP k).1.trans (excess_mono₃ (c.σ.Γ_mono (c.σ.dom_sheaf rP oP) (c.σ.dom_sheaf r o) (sheaf_mono s.2 (step_le s _))) le_rfl)
  rw [← sheaf_bot, H1_sheaf (subquotient_left_step s _), (slopesGe_step s _).h1_eq (subquotient_left_step s _) (by linarith)] at h1
  have h2 := excess_left_le (c.σ.Γ k (sheaf Y)) lK (step_le s' (-a - g)) (D.on_K k) oK o' ou
  have h3 := excess_le_of_slopes₂ (c.C.neutral (c.σ.const_Γ k (sheaf Y))) (bundle_step sK a) (subquotient_step_right s' _) oK o' ou (slopesLe_step sK a) (slopesLe_step s' _) b
  have h4 := (excess_mono₃ le_rfl (sup_le_sup_right (left_mono (κ := ι) lK) _)).trans thin
  have h5 := (mul_step_le_ht sK a).trans hK
  have h6 := rk_mono lK
  rw [D.rk_K, max_eq_left (by linarith)] at h2 h5 h6
  rw [Nat.card_fin] at h2 h3; rw [c.rk_tr] at h2
  generalize step (D.K k) ⊤ a = K' at *
  have h7 : rk K' - (k - D.mass) ≤ (1 - ρ + η / a) * D.mass := le_of_mul_le_mul_left (h5.trans (by field_simp; linarith)) ha
  have h8 := le_of_mul_le_mul_left (c := ((g + a - b) / g * η + ε / 2) * D.mass) (h3.trans <|
    (add_le_add (mul_le_mul_of_nonneg_left h4 (by linarith)) (mul_le_mul (show k - rk K' ≤ D.mass by linarith) hb.le
      (h0_nonneg ⟨s'.2, Bdl.top, le_top⟩ _) m0.le)).trans_eq (by field_simp)) hg
  refine le_of_mul_le_mul_left ?_ m0
  have := mul_le_mul_of_nonneg_left h7 d0
  have := mul_le_mul_of_nonneg_left small.le m0.le
  subst hd; simp only [div_eq_mul_inv] at *; linarith

theorem exists_power (e : c.Expr Y) (j : ℕ) : ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ), c.Expr X ∧ On c.σ.sitesᶜ X ∧ rk X = rk Y ^ (j + 1) ∧
    ∀ u, slopes ⊥ (c.tr u X) = convPow (slopes ⊥ (c.tr u Y)) j := by
  have s {ι : Type} [Finite ι] {Y : L.Sub ι} (e : c.Expr Y) u : IsSubbundlePair ⊥ (c.tr u Y) := ⟨Bdl.bot, c.isBundle_of_expr (c.expr_tr u e), bot_le⟩
  have copy g u : slopes ⊥ (c.tr u (perm g Y)) = slopes ⊥ (c.tr u Y) := by simpa using slopes_perm g (s e u)
  induction j with
  | zero => obtain ⟨g, o⟩ := exists_on_compl c.σ.countable Y; exact ⟨_, ‹_›, _, Constants.expr_perm g e, o, by simp, copy g⟩
  | succ j ih =>
    obtain ⟨κ, _, X, x, o, r, h⟩ := ih
    obtain ⟨S, n, oS⟩ := exists_on X
    obtain ⟨g, o'⟩ := exists_on_compl (n.union c.σ.countable) Y
    have p : On Sᶜ (perm g Y) := On.mono o' (by simp)
    have e' := Constants.expr_perm g e
    refine ⟨_, inferInstance, X.tens (perm g Y), c.Expr.tens x e', (On _).tens o (On.mono o' (by simp)), by rw [rk_tens ⟨S, oS, p⟩, r, Emb.rk_eq, ← pow_succ], fun u => ?_⟩
    rw [PHom.map_tens _ (c.alg_of_expr x) (c.alg_of_expr e'), convPow, ← h, ← copy g,
      ← (adds_tens_sub (s x u) (s e' u).2 ⟨S, (On _).prod (Class.bot _) (c.on_tr u oS), c.on_tr u p⟩).slopes_eq]; simp

theorem ht_tr_le (e : c.Expr Y) (u : Z) : ht (c.tr u Y) ≤ Z.exp u * ht Y := by
  obtain z | r := (rk_nonneg Y).eq_or_lt'
  · simp [rk_eq_zero.1 z]
  by_contra! l
  have x := Z.exp_pos u
  have h0 := div_nonneg (ht_nonneg (c.isBundle_of_expr e)) r.le
  have lln u {d} (hd : 0 < d) := have s : IsSubbundlePair ⊥ (c.tr u Y) := ⟨Bdl.bot, c.isBundle_of_expr (c.expr_tr u e), bot_le⟩
    integral_slopes s ▸ tendsto_convPow (by simpa using slopes_univ s) r (integrable_slopes s) hd
  rw [← div_lt_div_iff_of_pos_right r, mul_div_assoc, ← sub_pos] at l
  obtain ⟨d, hd, small⟩ := exists_pos_mul_lt l (2 * Z.exp u + 2)
  have t := lln 1 hd
  have t' := lln u hd
  simp only [c.tr_one, ht_bot, zero_sub, neg_div, sub_neg_eq_add] at t t'
  generalize ht Y / rk Y = h at *
  generalize ht (c.tr u Y) / rk Y = h' at *
  obtain ⟨ρ, hρ, lt⟩ := exists_pos_mul_lt (show 0 < h' - 2 * d - Z.exp u * (h + 2 * d) by linarith) (h' - 2 * d)
  obtain ⟨j, bad, big⟩ := ((t.eventually_lt ((t'.const_sub 1).const_mul ρ) (by simpa)).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually_ge_atTop 2)).exists
  obtain ⟨κ, _, X, e, o, rX, s⟩ := exists_power c e j
  have n0 : (0 : ℝ) < j + 1 := by positivity
  have p : 0 ≤ (j + 1) * (h + d) := by positivity
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, (j + 1) * (h + d) + 1 ≤ k ∧ k ≤ (j + 1) * (h + 2 * d) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
  have key := slopes_tr_le c e o u (k := k) (by linarith) (a := (j + 1) * (h' - 2 * d)) (ρ := ρ)
    (mul_pos n0 (by linarith [mul_nonneg x.le h0, mul_pos x hd])) (mul_pos n0 hd)
    (by linarith [mul_le_mul_of_nonneg_left k2 x.le, mul_lt_mul_of_pos_left lt n0])
  have s1 := s 1
  simp only [c.tr_one] at s1
  have r0 : 0 < rk X := rX ▸ pow_pos r _
  rw [← s1, ← s u, ← rX, one_sub_div r0.ne', ← mul_div_assoc, div_lt_div_iff_of_pos_right r0] at bad
  refine bad.not_ge (le_trans ?_ (key.trans (measureReal_mono (s₁ := Set.Iio (1 - k : ℝ)) fun y (m : y < 1 - k) => (le_abs' (a := d) (b := y / (j + 1) + h)).2 (.inl ?_))))
  · refine mul_le_mul_of_nonneg_left (sub_le_sub_left (measureReal_mono (s₁ := Set.Ici (-((j + 1) * (h' - 2 * d)) - (j + 1) * d)) fun y (m : -((j + 1) * (h' - 2 * d)) - (j + 1) * d ≤ y) =>
      (le_abs' (a := d) (b := y / (j + 1) + h')).2 (.inr ?_)) _) hρ.le
    rw [← sub_le_iff_le_add, le_div_iff₀ n0]; linarith
  · rw [← le_sub_iff_add_le, div_le_iff₀ n0]; linarith

theorem ht_tr (e : c.Expr Y) (u : Z) : ht (c.tr u Y) = Z.exp u * ht Y := (ht_tr_le c e u).antisymm <| by
  simpa [le_inv_mul_iff₀ (Z.exp_pos u)] using ht_tr_le c (c.expr_tr u e) u⁻¹

end GaussianFoundations.Graphs
end
end

-- Orbits/Staircase.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf MeasureTheory Set Metric Function
variable {Z : Flow} {Θ : Set Z} {a τ : ℝ} {π : Z}

namespace Orbits

def bar (a : ℝ) (Θ : Set Z) : Z → ℝ := Θ.indicator fun _ => a

theorem isProfile_bar (n : 0 ≤ a) (c : IsCompact Θ) : IsProfile (bar a Θ) := .const c.measurableSet c.isBounded n
theorem integral_bar (m : MeasurableSet Θ) : ∫ σ, bar a Θ σ = a * volume.real Θ := (integral_indicator_const a m).trans (mul_comm ..)

def slide (u : Z) (Θ : Set Z) : Set Z := (· * u⁻¹) ⁻¹' Θ

theorem bar_slide : bar a (slide π Θ) = Z.shift π (bar a Θ) := rfl
theorem compact_slide (u) (c : IsCompact Θ) : IsCompact (slide u Θ) := (Homeomorph.mulRight u⁻¹).isCompact_preimage.2 c
@[simp] theorem volume_slide : volume.real (slide π Θ) = volume.real Θ := congrArg ENNReal.toReal (measure_preimage_mul_right ..)

end Orbits

namespace Curve
open Orbits
variable {L F : Lin} [World L] [Sheaves L] [Places L] [Tensor F] (c : Curve L Z) [MovingDivisors c] [Graphs c] {k k' : ℕ} {g : Equiv.Perm Site}

def conditions {κ : Type} [Finite κ] (x : c.Valued F) (E : L.Sub (Fin k × κ)) (τ : ℝ) (Θ : Set Z) : ℝ := exc ⊤ (x E ⊔ (x (c.K k (bar τ Θ))).left κ)

def boxKernel (g : Equiv.Perm Site) (k' k : ℕ) (φ' φ : Z → ℝ) : L.Sub (Fin k' × Fin k) := (c.K k' φ').left _ ⊔ (perm g (c.K k φ)).right _

def multiples (g : Equiv.Perm Site) (k' k : ℕ) (ψ : Z → ℝ) : L.Sub (Fin k' × Fin k) := c.σ.Γ k' (sheaf (perm g (c.K k ψ)))

variable [RegularDivisors L]

theorem exc_top_K_eq_integral {φ : Z → ℝ} (p : IsProfile φ) (l : ∫ σ, φ σ ≤ k) : exc ⊤ (c.K k φ) = ∫ σ, φ σ := by simp [Orbits.excess_top₂, c.rk_K p, l]

theorem staircase (x : c.Valued F) (per : π ∈ c.periods x) (hg : Disjoint c.σ.sites (g '' c.σ.sites)) {α : Type} [Fintype α] {S : α → Set Z}
    {a b : α → ℝ} (cΘ : IsCompact Θ) (cS : ∀ j, IsCompact (S j)) (dis : Pairwise (Disjoint on S)) (τ₀ : 0 ≤ τ) (a₀ : ∀ j, 0 ≤ a j) (aτ : ∀ j, a j ≤ τ)
    (b₀ : ∀ j, 0 ≤ b j) (w' : τ * volume.real Θ ≤ k') (w : ∑ j, b j * volume.real (S j) ≤ k) {D D' : L.Sub (Fin k' × Fin k)} (h : c.C D) (h' : c.C D') :
    ∑ j, (a j * volume.real Θ * (b j * volume.real (S j)) - exc D (c.boxKernel g k' k (bar (a j) Θ) (bar (b j) (S j))) -
      exc D' (c.boxKernel g k' k (bar (a j) Θ) (bar (b j) (slide π (S j))))) ≤ c.conditions x (D ⊔ D') τ Θ := by
  have p j := isProfile_bar (b₀ j) (cS j)
  have anti {s t : ℝ} (n : 0 ≤ s) (l : s ≤ t) : c.K k' (bar t Θ) ≤ c.K k' (bar s Θ) :=
    c.K_anti (isProfile_bar n cΘ) (isProfile_bar (n.trans l) cΘ) (fun _ => indicator_le_indicator l) _
  have off φ := On.compl (On.image (c.on_K k φ) g) hg
  have sum (s : Finset α) : s.inf (fun j => c.K k (bar (b j) (S j))) = c.K k (∑ j ∈ s, bar (b j) (S j)) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s n ih =>
      have q := IsProfile.sum (s := s) fun j _ => p j
      rw [Finset.inf_cons, ih, Finset.sum_cons, ← c.K_sup (p i) q]
      congr 1; ext σ
      by_cases m : σ ∈ S i
      · have : ∑ j ∈ s, bar (b j) (S j) σ = 0 :=
          Finset.sum_eq_zero fun j o => indicator_of_notMem (disjoint_right.1 (dis (ne_of_mem_of_not_mem o n)) m) _
        simp [this, (p i).nonneg]
      · simpa [show bar (b i) (S i) σ = 0 from indicator_of_notMem m _] using q.nonneg σ
  rw [conditions, x.map_sup h h']
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) <| Orbits.staircase x (A := fun j => c.K k' (bar (a j) Θ))
    (K := fun j => perm g (c.K k (bar (b j) (S j)))) (K' := fun j => perm g (c.K k (bar (b j) (slide π (S j))))) (b := fun j => b j * volume.real (S j))
    (by simp) (by simp) (by simp) (by simp) (c.alg_of_const h) (c.alg_of_const h') (fun _ => c.on_K _ _) (fun _ => off _) (fun _ => off _)
    (fun i j => (le_total _ _).imp (anti (a₀ j)) (anti (a₀ i))) (fun j => anti (a₀ j) (aτ j)) (fun s => ?_) fun s => ?_
  · have e := integral_bar (a := a j) cΘ.measurableSet
    rw [c.exc_top_K_eq_integral (isProfile_bar (a₀ j) cΘ) (e ▸ (mul_le_mul_of_nonneg_right (aτ j) measureReal_nonneg).trans w'), e]; rfl
  · have e : ∫ σ, (∑ j ∈ s, bar (b j) (S j)) σ = ∑ j ∈ s, b j * volume.real (S j) := by
      simp only [Finset.sum_apply, integral_finsetSum s fun j _ => (p j).integrable, integral_bar (cS _).measurableSet]
    rw [← Hom.map_finsetInf, sum, ← (perm g).map_top, Emb.excess_hom_eq, c.exc_top_K_eq_integral (.sum fun j _ => p j), e]
    exact e ▸ (Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (b₀ j) measureReal_nonneg).trans w
  · rw [← c.mem_periods.1 per (s.inf fun j => perm g (c.K k (bar (b j) (S j)))) (c.Alg.finsetInf (by simp)), PHom.map_finsetInf _ (by simp)]
    simp only [bar_slide, c.K_shift (p _), c.tr_perm]

theorem area_le [IsMulCommutative Z] [GraphBoxes c] (lip : c.Lipschitz) : ∃ C ≥ 0, ∀ {g : Equiv.Perm Site}, Disjoint c.σ.sites (g '' c.σ.sites) →
    ∀ {F : Lin} [Tensor F] (x : c.Valued F) {π ψ ψ' B} (P : Stairs ψ ψ' π B) {τ Θ θ} {k' k : ℕ}, π ∈ c.periods x → IsProfile ψ → IsProfile ψ' →
      (∀ σ, Z.exp σ * ψ σ ≤ τ) → IsCompact Θ → Θ ⊆ ball θ P.δ → τ * volume.real Θ ≤ k' → ∫ σ, ψ' σ ≤ k →
      volume.real Θ * P.area C ≤ c.conditions x (c.multiples g k' k ψ ⊔ c.multiples g k' k ψ') τ Θ := by
  obtain ⟨C, C₀, box⟩ := c.boxes lip
  refine ⟨C, C₀, fun {g} hg F _ x π ψ ψ' B P τ Θ θ k' k per p p' hτ cΘ sub w' w => ?_⟩
  have cS j := compact_slide θ (P.compact j)
  have here j := P.near j _ (P.pt_mem j) (P.pt j) (by simpa using P.pos)
  have near j σ θ' (m : θ' ∈ Θ) (h : σ * θ' ∈ slide θ (P.set j)) := P.near j _ h σ (by
    rw [← dist_mul_right _ _ θ]; simpa using mem_ball'.1 (sub m))
  have e ψ φ' φ : exc (c.multiples g k' k ψ) (c.boxKernel g k' k φ' φ) =
      exc ((c.σ.copy g⁻¹).Γ k' (sheaf (c.K k ψ))) ((perm g⁻¹ (c.K k' φ')).left (Fin k) ⊔ (c.K k φ).right (Fin k')) := by
    rw [← (perm g⁻¹).excess_hom_eq, c.σ.copy_Γ, inv_inv, move_sheaf, boxKernel, Hom.map_sup, Lax.map_left, Lax.map_right, perm_inv_perm]; rfl
  have hg' : Disjoint (⇑g⁻¹ '' c.σ.sites) c.σ.sites := by simpa [image_image] using disjoint_image_of_injective g⁻¹.injective hg
  refine le_trans ?_ (c.staircase x per hg cΘ cS (fun i j n => (P.disjoint n).preimage _) ((mul_nonneg (Z.exp_pos 1).le (p.nonneg 1)).trans (hτ 1))
    P.a_nonneg (fun j => (here j).1.trans (hτ _)) P.b_nonneg w' (le_trans ?_ w) (c.σ.const_Γ ..) (c.σ.const_Γ ..))
  · rw [Stairs.area, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have cS' := compact_slide π (cS j)
    have one := (e ψ (bar _ _) (bar _ _)).trans_le <|
      (box hg' p cΘ.measurableSet cΘ.isBounded (cS j).measurableSet (cS j).isBounded (ν := P.ν j) (P.a_nonneg j) (P.b_nonneg j) k' k).1
        fun σ θ' m h => have n := near j σ θ' m h; ⟨n.2.2.1, n.1⟩
    have two := (e ψ' (bar _ _) (bar _ _)).trans_le <|
      (box hg' p' cΘ.measurableSet cΘ.isBounded cS'.measurableSet cS'.isBounded (P.a_nonneg j) (P.b_nonneg j) k' k).2
        (inv_pos.2 ((inv_pos.2 (Z.exp_pos _)).trans_le (here j).2.2.2)) fun σ θ' m h => by
          have n := near j (σ * π⁻¹) θ' m (by rwa [mul_assoc, mul_comm' π⁻¹, ← mul_assoc])
          rw [inv_mul_cancel_right] at n
          exact ⟨inv_le_of_inv_le₀ (Z.exp_pos _) n.2.2.2, n.2.1⟩
    simp only [volume_slide, inv_inv, multiples] at one two ⊢
    linarith
  · have i := p'.integrable.comp_mul_right π
    have m j := (P.compact j).measurableSet
    rw [← integral_mul_right_eq_self ψ' π]
    refine le_trans ?_ (setIntegral_le_integral (s := ⋃ j, P.set j) i (.of_forall fun _ => p'.nonneg _))
    rw [integral_iUnion_fintype m P.disjoint fun _ => i.integrableOn]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [volume_slide]
    exact setIntegral_ge_of_const_le_real (m j) (P.compact j).measure_ne_top (fun s h => (P.near j s h s (by simpa using P.pos)).2.1) i.integrableOn

end GaussianFoundations.Curve
end
end

-- Orbits/IndependentConditions.lean
section
noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Places MeasureTheory Filter Topology Finset Orbits
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {c : Curve L Z} [MovingDivisors c] [Graphs c]
  {Ω : Set Z} {τ ε : ℝ} {v : L.Place}

theorem eventually_land {Y : L.Sub Unit} (e : c.Expr Y) (o : On c.σ.sitesᶜ Y) (τ₀ : 0 < τ) (pos : 0 < ε) :
    ∀ᶠ u in Filter.comap Z.pos atTop, ∀ᶠ P in Orbits.fine Ω, ∀ k i, exc ((c.σ.Γ k (Sheaf.Core.sheaf (c.tr u Y))).reindex (.prodPUnit _))
      (c.K k (bar τ (P.set i)) ⊔ (c.tr (u * P.pt i) Y).pow _) ≤ ε * P.vol i := by
  obtain ⟨r, δ, δ₀, h⟩ := c.high_translates e o τ₀ pos
  filter_upwards [tendsto_comap.eventually_ge_atTop r] with u l
  filter_upwards [eventually_fine δ₀] with P f k i
  have m := compact_slide (P.pt i)⁻¹ (P.compact i)
  have a := c.alg_tr u (c.alg_of_expr e)
  have b := c.alg_K k (bar τ (slide (P.pt i)⁻¹ (P.set i)))
  specialize h u l _ m.measurableSet (fun σ m => by rw [Metric.mem_ball, ← dist_mul_right _ _ (P.pt i)]; simpa using f.2 i m) k
  rw [← bar, ← (c.tr (P.pt i)).exc_apply_apply (c.alg_of_const (c.σ.const_Γ ..)) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), c.tr_const (c.σ.const_Γ ..),
    PHom.map_sup _ (c.Alg.left b) (c.Alg.right a), PHom.map_left _ b, PHom.map_right _ a, ← c.K_shift (isProfile_bar τ₀.le m), ← bar_slide,
    volume_slide, ← excess_reindex _ _ (.prodPUnit _), reindex_sup, ← pow_eq_right, c.tr_tr] at h
  convert h using 3
  apply GaussianFoundations.Lin.Sub.ext; intro; simp [slide, Set.preimage_preimage]

variable [Fibres c]

theorem tendsto_packing (inj : ∀ s ∈ Ω, ∀ s' ∈ Ω, s⁻¹ * s' ∈ c.stab v → s = s') (τ₀ : 0 ≤ τ) (P : Packing Ω) :
    Tendsto (fun k => exc ⊤ (inter fun i => val v (c.K k (bar τ (P.set i))))) atTop (𝓝 (τ * ∑ i, P.vol i)) := by
  have p i := isProfile_bar τ₀ (P.compact i)
  simpa only [Fibres.corank_eq_excess_top, c.mass_graph (p _), integral_bar (P.compact _).measurableSet, mul_sum, K] using
    c.tendsto_corank_val v P.compact (fun i => c.pureOn_graph (p i) Set.support_indicator_subset)
      fun i j n s m s' m' h => (P.disjoint n).ne_of_mem m m' (inj _ (P.subset i m) _ (P.subset j m') h)

omit [Fibres c] in
theorem eventually_exc_top_val_eq_mul_volume (m : MeasurableSet Ω) (b : Bornology.IsBounded Ω) (τ₀ : 0 ≤ τ) (v : L.Place) :
    ∀ᶠ k in atTop, exc ⊤ (val v (c.K k (bar τ Ω))) = τ * volume.real Ω := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ σ, bar τ Ω σ)] with k l
  rw [← integral_bar m, ← c.exc_top_K_eq_integral (φ := bar τ Ω) (.const m b τ₀) l]; simp [Orbits.excess_top₂]

theorem Family.abs_sub_le (𝒴 : c.Family) (m : MeasurableSet Ω) (b : Bornology.IsBounded Ω) (inj : ∀ s ∈ Ω, ∀ s' ∈ Ω, s⁻¹ * s' ∈ c.stab v → s = s')
    (τ₀ : 0 < τ) (pos : 0 < ε) : ∀ᶠ u in Filter.comap Z.pos atTop, ∀ᶠ k in atTop,
      |exc (val v (𝒴.sections u k)) (val v (c.K k (bar τ Ω))) - τ * ∫ z in Ω, 𝒴.share v (u * z)| ≤ ε := by
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt pos (#(univ : Finset 𝒴.ι) * (volume.real Ω + 2 + τ * volume.real Ω) + 2 * τ + 1)
  filter_upwards [eventually_all.2 fun j => eventually_land (Ω := Ω) (𝒴.expr j) (𝒴.off j) τ₀ η₀] with u land
  have := fine_neBot m b
  obtain ⟨P, land, ⟨gap, _⟩, sum⟩ := ((eventually_all.2 land).and ((eventually_fine η₀).and
    (Metric.tendsto_nhds.1 (tendsto_sum b (f := fun z => 𝒴.share v (u * z)) (by (have mathRule0 := @GaussianFoundations.Curve.Family.continuous_share; fun_prop))) η η₀))).exists
  have e j := c.expr_tr u (𝒴.expr j)
  filter_upwards [eventually_all.2 fun j => c.enough_sections (c.reg_of_alg (c.alg_of_expr (e j))) (c.isBundle_of_expr (e j)) (c.on_tr u (𝒴.off j)) η₀,
    (tendsto_packing inj τ₀.le P).eventually_const_lt (sub_lt_self _ η₀), c.eventually_exc_top_val_eq_mul_volume m b τ₀.le v,
    eventually_all.2 fun i => c.eventually_exc_top_val_eq_mul_volume (P.compact i).measurableSet (P.compact i).isBounded τ₀.le v] with k fill onto whole part
  have on φ := on_val v (c.on_K k φ)
  set N := val v (c.K k (bar τ Ω))
  set M := inter fun i => val v (c.K k (bar τ (P.set i)))
  have le : N ≤ M := le_inter_iff.2 fun i => (val v).mono <| c.K_anti (isProfile_bar τ₀.le (P.compact i)) (.const m b τ₀.le)
    (Set.indicator_le_indicator_of_subset (P.subset i) fun _ => τ₀.le) k
  have rest : exc M N = exc ⊤ N - exc ⊤ M := by simp [excess_of_ge₂ le, Orbits.excess_top₂]
  let G j := (c.σ.Γ k (Sheaf.Core.sheaf (c.tr u (𝒴.Y j)))).reindex (.prodPUnit _)
  have key := abs_excess_sub_sum_le univ (K := fun i => val v (c.K k (bar τ (P.set i)))) (G := fun j => val v (G j))
    (Q := fun j i => val v (c.tr (u * P.pt i) (𝒴.Y j))) (e := η * volume.real Ω) (d := η * (2 + τ * volume.real Ω)) (by positivity) (fun _ => on _)
    (fun j _ _ => on_val v (c.on_tr _ (𝒴.off j))) (fun j _ => ?_) fun j _ => ?_
  · have s : val v (𝒴.sections u k) = univ.sup fun j => val v (G j) :=
      (c.place v).const.map_finsetSup fun _ _ => c.C.toClass.reindex (c.σ.const_Γ ..)
    simp only [part, mul_assoc, ← mul_sum, ← s] at key
    change |exc _ M - τ * P.sum fun z => 𝒴.share v (u * z)| ≤ _ at key
    rw [Real.dist_eq, abs_lt] at sum
    rw [abs_le] at key ⊢
    constructor
    · linarith [key.1, mul_lt_mul_of_pos_left sum.1 τ₀, excess_mono₃ (le_refl (val v (𝒴.sections u k))) le, mul_pos τ₀ η₀]
    · linarith [key.2, mul_lt_mul_of_pos_left sum.2 τ₀, excess_triangle₄ (val v (𝒴.sections u k)) M N, mul_lt_mul_of_pos_left gap τ₀]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.sum_vol_le b) η₀.le)
    rw [mul_sum]
    refine sum_le_sum fun i _ => le_trans ?_ (((val v).excess_spec_le ..).trans (land j k i))
    rw [val_sup_pow v (On.indep_compl (c.on_K _ _) (c.on_tr _ (𝒴.off j)))]
  · have h := fill j v _ M (c.on_tr u (𝒴.off j)) ((On _).inter fun _ => on _)
    rw [← excess_reindex _ _ (.prodPUnit (Fin k)), ← Lax.map_reindex, show (M.left Unit).reindex (.prodPUnit (Fin k)) = M by apply GaussianFoundations.Lin.Sub.ext; intro; simp, Fibres.corank_eq_excess_top, c.rk_tr] at h
    simp only [part, Spec.rk_eq, c.rk_tr, ← sum_mul, ← mul_sum]
    refine le_trans ?_ h
    nlinarith [mul_le_mul_of_nonneg_left onto.le (rk_nonneg (𝒴.Y j)), rk_le_one (𝒴.Y j), exc_nonneg M N]

namespace Periodic

theorem exc_sections_mem_Icc (v : c.Periodic) {𝒴 : c.Family} {a b : ℝ} (h : ∀ z, 𝒴.share v.place z ∈ Set.Icc a b) (τ₀ : 0 < τ) (pos : 0 < ε) :
    ∀ᶠ u in Filter.comap Z.pos atTop, ∀ᶠ k in atTop, exc (val v.place (𝒴.sections u k)) (val v.place (c.K k (bar τ (domain v.period)))) ∈
      Set.Icc (τ * (Z.pos v.period * a) - ε) (τ * (Z.pos v.period * b) + ε) := by
  refine (𝒴.abs_sub_le measurableSet_domain isBounded_domain (fun _ m _ => v.eq_of_mem m) τ₀ pos).mono fun u e => e.mono fun k e => ?_
  have i {f : Z → ℝ} (c : Continuous f) : IntegrableOn f (domain v.period) :=
    (c.continuousOn.integrableOn_compact isBounded_domain.isCompact_closure).mono_set subset_closure
  have j := i (f := fun z => 𝒴.share v.place (u * z)) (by (have mathRule0 := @GaussianFoundations.Curve.Family.continuous_share; fun_prop))
  have p := mul_le_mul_of_nonneg_left (integral_mono (i continuous_const) j fun _ => (h _).1) τ₀.le
  have q := mul_le_mul_of_nonneg_left (integral_mono j (i continuous_const) fun _ => (h _).2) τ₀.le
  rw [setIntegral_const, volume_domain v.pos, smul_eq_mul] at p q
  constructor <;> linarith [abs_le.1 e]

theorem chain (τ₀ : 0 < τ) (I : Finset c.Periodic) (diff : ∀ v ∈ I, ∀ v' ∈ I, v ≈ v' → v = v') (𝒴 : c.Family) (a : ℝ)
    (big : ∀ v ∈ I, ∀ z, 1 - a ≤ 𝒴.share v.place z) (pos : 0 < ε) : ∀ᶠ u in Filter.comap Z.pos atTop, ∀ᶠ k in atTop,
      ∀ (κ : Type) [Finite κ] (E : L.Sub (Fin k × κ)), Neutral E → ∑ v ∈ I, c.conditions (c.place v.place) E τ (domain v.period) ≤
        exc ((𝒴.sections u k).left κ) E + Nat.card κ * (a * τ * ∑ v ∈ I, Z.pos v.period + ε) := by
  classical
  induction I using Finset.strongInduction generalizing 𝒴 a ε with | H I ih
  obtain rfl | ne := I.eq_empty_or_nonempty
  · exact .of_forall fun _ => .of_forall fun _ κ _ _ _ => add_nonneg (exc_nonneg ..) (by simp; positivity)
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt pos (τ * ∑ v ∈ I, Z.pos v.period + 3)
  obtain ⟨v, m, sep⟩ := shares.exists_first ne fun v m v' m' θ e => diff v m v' m' ⟨θ, e⟩
  obtain ⟨𝒲, low, high⟩ := sep η η₀
  obtain ⟨𝒴', mul, le⟩ := 𝒴.exists_mul 𝒲
  have mem (𝒴 : c.Family) v z : 𝒴.share v z ∈ Set.Icc 0 1 := ⟨rk_nonneg _, rk_le_one _⟩
  filter_upwards [v.exc_sections_mem_Icc (fun z => ⟨big v m z, (mem ..).2⟩) τ₀ η₀,
    v.exc_sections_mem_Icc (fun z => ⟨(mem 𝒴' ..).1, (mul ..).trans_le ((mul_le_of_le_one_left (mem ..).1 (mem ..).2).trans (low z).le)⟩) τ₀ η₀,
    ih _ (erase_ssubset m) (fun v m v' m' => diff v (mem_of_mem_erase m) v' (mem_of_mem_erase m')) 𝒴' (a + η) (fun w m z => by
      obtain ⟨n, m⟩ := mem_erase.1 m
      rw [mul]; nlinarith [big w m z, high w m n z, (mem 𝒴 w.place z).2, (mem 𝒲 w.place z).2]) η₀] with u one two ih
  filter_upwards [one, two, ih] with k ⟨one, _⟩ ⟨_, two⟩ ih κ _ E n
  specialize ih κ E n
  have step := exc_top_sup_le_chain_step (val v.place E) ((val v.place (c.K k (bar τ (domain v.period)))).left κ)
    ((val v.place (𝒴.sections u k)).left κ) ((val v.place (𝒴'.sections u k)).left κ)
  have drop := (val v.place).excess_spec_le ((𝒴.sections u k).left κ) (E ⊔ (𝒴'.sections u k).left κ)
  rw [val_sup _ n (Neutral.left (c.C.neutral (𝒴'.const_sections u k))), Lax.map_left, Lax.map_left] at drop
  have add : exc ((𝒴.sections u k).left κ) E = exc ((𝒴.sections u k).left κ) (E ⊔ (𝒴'.sections u k).left κ) + exc ((𝒴'.sections u k).left κ) E := by
    simp only [exc, sup_comm E, ← sup_assoc, sup_eq_left.2 (left_mono (κ := κ) (le u k))]; ring
  have whole : exc ⊤ (val v.place (c.K k (bar τ (domain v.period)))) ≤ τ * Z.pos v.period := by
    rw [Orbits.excess_top₂, Spec.rk_eq, c.rk_K (φ := bar _ _) (.const measurableSet_domain isBounded_domain τ₀.le), integral_bar measurableSet_domain,
      volume_domain v.pos, sub_le_comm, Nat.card_fin]
    exact le_max_left ..
  have top := excess_left₂ (κ := κ) ⊤ (val v.place (c.K k (bar τ (domain v.period))))
  rw [left_top] at top
  rw [top, excess_left₂, excess_left₂] at step
  simp only [← add_sum_erase _ _ m] at small ⊢
  rw [conditions, place_apply, place_apply]
  have t {x y : ℝ} (l : x ≤ y) := mul_le_mul_of_nonneg_left l (Nat.card κ).cast_nonneg
  linarith [t one, t two, t whole, t small.le]

theorem sum_conditions_le {α : Type*} (I : Finset α) (v : α → c.Periodic) (diff : ∀ i ∈ I, ∀ j ∈ I, v i ≈ v j → i = j) (τ₀ : 0 < τ)
    (P : ∀ i, Packing (domain (v i).period)) (pos : 0 < ε) : ∀ᶠ k in atTop, ∀ (κ : Type) [Finite κ] (E : L.Sub (Fin k × κ)), Neutral E →
      ∑ i ∈ I, ∑ j, c.conditions (c.place (v i).place) E τ ((P i).set j) ≤ exc ⊤ E + Nat.card κ * ε := by
  classical
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt pos (#I + 1)
  obtain ⟨𝒴, e⟩ := Family.exists_one (c := c)
  obtain ⟨u, h⟩ := (tendsto_real.eventually <| chain τ₀ (I.image v)
    (forall_mem_image.2 fun i m => forall_mem_image.2 fun j n e => congrArg v (diff i m j n e)) 𝒴 0 (by simp [e]) η₀).exists
  filter_upwards [h, I.eventually_all.2 fun i _ => (tendsto_packing (fun _ m _ => (v i).eq_of_mem m) τ₀.le (P i)).eventually_const_lt (sub_lt_self _ η₀),
    I.eventually_all.2 fun i _ => eventually_all.2 fun j => c.eventually_exc_top_val_eq_mul_volume ((P i).compact j).measurableSet ((P i).compact j).isBounded τ₀.le (v i).place]
    with k h onto part κ _ E n
  specialize h κ E n
  rw [sum_image (g := v) fun i m j n e => diff i m j n (e ▸ Setoid.refl _)] at h
  have t {x y : ℝ} (l : x ≤ y) := mul_le_mul_of_nonneg_left l (Nat.card κ).cast_nonneg
  refine (sum_le_sum (g := fun i => c.conditions (c.place (v i).place) E τ (domain (v i).period) + Nat.card κ * η) fun i m => ?_).trans ?_
  · refine (sum_jetCorank_le _ fun j => (Places.val (v i).place).mono <| c.K_anti (isProfile_bar τ₀.le ((P i).compact j)) (.const measurableSet_domain isBounded_domain τ₀.le)
      (Set.indicator_le_indicator_of_subset ((P i).subset j) fun _ => τ₀.le) k).trans (add_le_add le_rfl (t ?_))
    simp only [part i m, ← mul_sum]; linarith [onto i m]
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith [t small.le, excess_mono₃ (le_top (a := (𝒴.sections (Z.real u) k).left κ)) (le_refl E)]

end Periodic
end GaussianFoundations.Curve
end
end

-- Orbits/Bezout.lean
section
noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf MeasureTheory Filter Topology Finset Orbits
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L Z) [MovingDivisors c] [Graphs c] {ψ ψ' : Z → ℝ} {k : ℕ}

structure IsBump (ψ : Z → ℝ) : Prop extends IsProfile ψ where
  continuous : Continuous ψ
  pos : 0 < ∫ σ, ψ σ
  balanced : ∫ σ, Z.exp σ * ψ σ = ∫ σ, ψ σ
  ht_le : ∃ C, ∀ h > (0 : ℝ), ∀ z k, Bdl (c.K k (h • Z.shift z ψ)) ∧ ht (c.K k (h • Z.shift z ψ)) ≤ h * Z.exp z * ((∫ σ, ψ σ) * k + C * h)

variable [RegularDivisors L]

theorem exc_top_multiples_sup_le {g : Equiv.Perm Site} (hg : Disjoint c.σ.sites (g '' c.σ.sites)) (p : IsProfile ψ) (p' : IsProfile ψ')
    (dis : ∀ σ, ψ σ = 0 ∨ ψ' σ = 0) (w : (∫ σ, ψ σ) + ∫ σ, ψ' σ = k) (b : Bdl (c.K k ψ)) (b' : Bdl (c.K k ψ')) (k') :
    exc ⊤ (c.multiples g k' k ψ ⊔ c.multiples g k' k ψ') ≤ ht (c.K k ψ) + ht (c.K k ψ') := by
  have dom φ : c.σ.Dom (sheaf (perm g (c.K k φ))) := c.σ.dom_sheaf (c.reg_of_alg (by simp)) (On.compl (On.image (c.on_K k φ) g) hg)
  have riemann {φ} (b : Bdl (c.K k φ)) : k' * rk (c.K k φ) - ht (c.K k φ) ≤ rk (c.multiples g k' k φ) := by
    have := c.σ.le_rk_Γ (k := k') (dom φ)
    rwa [sat_sheaf (Invariant.bdl_perm g b), height_sheaf (Invariant.bdl_perm g b), Emb.rk_eq, Invariant.ht_perm g b] at this
  have sup : ψ ⊔ ψ' = ψ + ψ' := funext fun σ => by obtain e | e := dis σ <;> simp [e, p.nonneg, p'.nonneg]
  have inf : c.K k ψ ⊓ c.K k ψ' = ⊥ := by
    rw [← rk_eq_zero, ← c.K_sup p p', sup, c.rk_K (p.add p'), integral_add' p.integrable p'.integrable, w]; simp
  replace inf : c.multiples g k' k ψ ⊓ c.multiples g k' k ψ' = ⊥ := by
    rw [multiples, multiples, ← c.σ.Γ_inf _ (dom _) (dom _), ← sheaf_inf (Invariant.bdl_perm g b) (Invariant.bdl_perm g b'), ← Hom.map_inf, inf]; simp
  have sum : rk (c.K k ψ) + rk (c.K k ψ') = k := by simp [c.rk_K p, c.rk_K p', ← w, p.integral_nonneg, p'.integral_nonneg, add_comm]
  have := rk_sup_add_inf (c.multiples g k' k ψ) (c.multiples g k' k ψ')
  rw [inf, rk_bot] at this
  rw [Orbits.excess_top₂, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul, ← sum]
  linarith [riemann b, riemann b']

variable [IsMulCommutative Z] [GraphBoxes c] [Fibres c] (lip : c.Lipschitz)
include lip

theorem bezout : ∃ C ≥ 0, ∀ {ψ ψ' : Z → ℝ} {k : ℕ}, IsProfile ψ → IsProfile ψ' → Continuous ψ → Continuous ψ' → (∀ σ, ψ σ = 0 ∨ ψ' σ = 0) →
    (∫ σ, ψ σ) + ∫ σ, ψ' σ = k → Bdl (c.K k ψ) → Bdl (c.K k ψ') → ∀ (I : Finset c.Orbit) (π : c.Orbit → Z) (B : c.Orbit → Set Z),
    (∀ γ, π γ ∈ Subgroup.zpowers γ.period) → (∀ γ, MeasurableSet (B γ) ∧ Bornology.IsBounded (B γ)) →
    ∑ γ ∈ I, Z.pos γ.period * ∫ σ in B γ, crossing C ψ ψ' (π γ) σ ≤ ht (c.K k ψ) + ht (c.K k ψ') := by
  obtain ⟨C, C₀, area⟩ := c.area_le lip
  refine ⟨C, C₀, fun {ψ ψ' k} p p' cψ cψ' dis w b b' I π B per hB => le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨g, hg⟩ := Site.exists_disjoint c.σ.countable c.σ.countable
  obtain ⟨τ, τ₀, hτ⟩ := ((Z.continuous_exp.mul cψ).bddAbove_range_of_hasCompactSupport p.compact.mul_left).exists_ge 1
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt pos (∑ γ ∈ I, (Z.pos γ.period + 1) + k)
  choose P hP using fun γ => exists_stairs (C := C) (π := π γ) cψ cψ' p.nonneg p'.nonneg (hB γ).1 (hB γ).2 (sub_lt_self _ η₀)
  choose Q fine hQ using fun γ : c.Orbit =>
    have := fine_neBot (Ω := domain γ.out.period) measurableSet_domain isBounded_domain
    ((eventually_fine (Ω := domain γ.out.period) (P γ).pos).and
      (((tendsto_sum_vol isBounded_domain).mul_const ((P γ).area C)).eventually_const_lt (sub_lt_self _ η₀))).exists
  obtain ⟨k', le, wide⟩ := ((Periodic.sum_conditions_le I Quotient.out (fun _ _ _ _ => Quotient.out_equiv_out.1) (one_pos.trans_le τ₀) Q η₀).and
    (I.eventually_all.2 fun γ _ => eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop (τ * (Q γ).vol j))).exists
  specialize le _ (c.multiples g k' k ψ ⊔ c.multiples g k' k ψ') (c.C.neutral (c.C.toClass.sup (c.σ.const_Γ ..) (c.σ.const_Γ ..)))
  replace le := le_trans (sum_le_sum fun γ m => sum_le_sum fun j _ => area hg (c.place γ.out.place) (P γ) (γ.out.stab_eq.ge (per γ)) p p'
    (fun σ => hτ _ ⟨σ, rfl⟩) ((Q γ).compact j) ((fine γ).2 j) (wide γ m j) (by linarith [p.integral_nonneg])) le
  refine (sum_le_sum (g := fun γ => ∑ j, (Q γ).vol j * (P γ).area C + (Z.pos γ.period + 1) * η) fun γ _ => ?_).trans ?_
  · have := hQ γ
    rw [volume_domain γ.out.pos, sum_mul] at this
    unfold Orbit.period; linarith [mul_lt_mul_of_pos_left (hP γ) γ.out.pos]
  · rw [sum_add_distrib, ← sum_mul]
    rw [Nat.card_fin] at le
    linarith [c.exc_top_multiples_sup_le hg p p' dis w b b' k']

variable {c} in
theorem IsBump.crossings (b : c.IsBump ψ) : Crossings (Orbit.period (c := c)) (corr ψ) ((∫ σ, ψ σ) ^ 2) := by
  obtain ⟨C, C₀, le⟩ := c.bezout lip
  obtain ⟨p, cψ, pos, -, D, height⟩ := b
  refine crossings_of_bezout (D := D) cψ p.compact (fun γ => γ.out.pos) p.nonneg (by rintro rfl; simp at pos) C₀ fun h h₀ z dis I j => ?_
  obtain ⟨s, e⟩ : ∃ s, s = ((1 + h) * ∫ σ, ψ σ)⁻¹ := ⟨_, rfl⟩
  have s₀ : 0 < s := by rw [e]; positivity
  obtain ⟨b, t⟩ := height s s₀ 1 1
  obtain ⟨b', t'⟩ := height _ (mul_pos s₀ h₀) z 1
  replace le := (le ((p.shift 1).smul s₀.le) ((p.shift z).smul (mul_pos s₀ h₀).le) (by unfold Flow.shift; fun_prop) (by unfold Flow.shift; fun_prop)
    (by simpa [Flow.shift, s₀.ne', h₀.ne'] using dis) (by simp [integral_const_mul, e]; field_simp) b b' I (fun γ => γ.period ^ j γ) (fun _ => tsupport ψ)
    (by simp) fun _ => ⟨IsCompact.measurableSet p.compact, IsCompact.isBounded p.compact⟩).trans (add_le_add t t')
  have scale π σ : crossing C (s • Z.shift 1 ψ) ((s * h) • Z.shift z ψ) π σ = s ^ 2 * crossing C ψ (fun σ => h * ψ (σ * z⁻¹)) π σ := by
    simp only [crossing, Flow.shift, Pi.smul_apply, smul_eq_mul, inv_one, mul_one]; ring
  simp only [scale, integral_const_mul, mul_left_comm _ (s ^ 2), ← mul_sum] at le
  refine le_of_mul_le_mul_left (le.trans_eq ?_) (pow_pos s₀ 2)
  rw [e, Z.exp_one, Nat.cast_one]; field_simp

end GaussianFoundations.Curve
end
end

-- Graphs/Boxes/SheavesOnSquare.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι κ : Type} [Finite ι] [Finite κ] {J J' : L.Place → ℝ} {ε : ℝ}

def out (k : ℕ) (f : Mat κ Unit) : Mat (Fin k × κ) (Fin k) := (Mat.pull (·, ())).comp (f.right (Fin k))

theorem left_map_out (k) (f : Mat κ Unit) (X : L.Sub (Fin k × κ)) : (X.map (out k f)).left Unit = X.map (f.right (Fin k)) := by
  apply GaussianFoundations.Lin.Sub.ext; intro; simp [out, funext_iff, Unique.forall_iff]

theorem left_le_comap_out (k) (f : Mat κ Unit) (N : L.Sub (Fin k)) : N.left κ ≤ N.comap (out k f) := fun x m => by
  simpa [out] using mem_left.1 (Lin.Sub.mem_comap.1 (left_le_comap N f m)) ()

structure Square (c : Curve L Z) where
  κ : Type
  [finite : Finite κ]
  f : Mat κ Unit
  Y : L.Sub κ
  B : L.Sub κ
  reg : c.Reg Y
  bdl : Bdl Y
  alg : c.Alg B
  offY : On c.σ.sitesᶜ Y
  offB : On c.σ.sitesᶜ B

namespace Square
instance fgx638_1 : FoundationFieldType (@finite) := @finite
variable (P : Square c)

def slice (y : c.Point) : L.Sheaf Unit := (sheaf (P.Y ⊓ y P.B)).map P.f

def gens (k : ℕ) : L.Sub (Fin k × P.κ) := c.σ.Γ k (sheaf P.Y) ⊓ P.B.right (Fin k)

def secs (k : ℕ) : L.Sub (Fin k) := (P.gens k).map (out k P.f)

theorem dom (y : c.Point) : c.σ.Dom (sheaf (P.Y ⊓ y P.B)) :=
  c.σ.dom_sheaf (c.Reg.inf P.reg (Constants.regular_const (y.const _))) ((On _).inf P.offY (y.on P.offB))

theorem dom_slice (y : c.Point) : c.σ.Dom (P.slice y) := c.σ.Dom.map (P.dom y)
theorem alg_gens (k) : c.Alg (P.gens k) := c.Alg.inf (c.alg_of_const (c.σ.const_Γ ..)) (c.Alg.right P.alg)

theorem apply_gens : ∀ᶠ y : c.Point in c.generic, ∀ k, y.Dom (P.gens k) ∧ y (P.gens k) = c.σ.Γ k (sheaf (P.Y ⊓ y P.B)) := by
  refine eventually_countable_forall.2 fun k => ?_
  filter_upwards [c.eventually_dom P.alg, c.eventually_dom (c.alg_of_const (c.σ.const_Γ k (sheaf P.Y)))] with y b g
  refine ⟨y.Dom.inf g (y.Dom.right b), ?_⟩
  rw [gens, y.emb.map_inf g (y.Dom.right b), y.emb.map_right b, y.map_const (c.σ.const_Γ ..), sheaf_inf P.bdl (y.isBundle_point_apply _),
    c.σ.Γ_inf_const (c.σ.dom_sheaf P.reg P.offY) (y.const _) (y.on P.offB)]

theorem eventually_apply_sections : ∀ᶠ y : c.Point in c.generic, ∀ k, y.Dom (P.secs k) ∧
    (y (P.secs k)).left Unit = (c.σ.Γ k (sheaf (P.Y ⊓ y P.B))).map (P.f.right (Fin k)) :=
  P.apply_gens.mono fun y h k => ⟨y.Dom.map (h k).1, by rw [secs, y.emb.map_map _ (h k).1, (h k).2, left_map_out]⟩

end Square

def Approach [c.Divisors] (P : ℕ → Square c) (D : c.Div) : Prop := ∀ᶠ y in c.generic, TendsTo (fun n => (P n).slice y) (D y)

def boxLen [c.Divisors] (D : c.Div) (J' J : L.Place → ℝ) : ℝ := ⨆ k, excMod J' (D.K k) (c.σ.van k J)

variable [RegularDivisors L]

theorem exc_van_le_integral (r : c.Regular J) {k} (X : L.Sub (Fin k)) : exc X (c.σ.van k J) ≤ ∫ v, J v := by
  have := rk_le_card (X ⊔ c.σ.van k J)
  rw [Nat.card_fin] at this
  rw [exc, c.σ.vanLaws.rk_eq r]; linarith [le_max_left (k - ∫ v, J v) 0]

theorem neutral_van (k J) : Neutral (c.σ.van k J) := c.C.neutral (c.σ.vanLaws.const k J)
theorem deg_nonneg (r : c.Regular J) : 0 ≤ ∫ v, J v := integral_nonneg_of_ae r.nonneg

variable [MovingDivisors c] {P : ℕ → Square c} {D : c.Div}

theorem exists_approach (D : c.Div) : ∃ P, Approach P D := by
  obtain ⟨I, m, t⟩ := D.moving
  obtain ⟨S, n, l⟩ := Curve.MovingIn.exists_lies_family m
  obtain ⟨g, d⟩ := Site.exists_disjoint n c.σ.countable
  choose κ _ f Y B r b a o o' e using fun i => ((m i).move g).exists_off c.σ.countable (l.mono fun y h => Lies.compl (Lies.image (h i) g) d)
  refine ⟨fun i => ⟨κ i, f i, Y i, B i, r i, b i, a i, o i, o' i⟩, ?_⟩
  filter_upwards [t, eventually_countable_forall.2 e] with y t e
  simpa only [e, Square.slice] using t.copy g

theorem le_boxLen (r' : c.Regular J') (r : c.Regular J) (D : c.Div) (k) : excMod J' (D.K k) (c.σ.van k J) ≤ boxLen D J' J :=
  le_ciSup (f := fun k => excMod J' (D.K k) (c.σ.van k J)) ⟨_, Set.forall_mem_range.2 fun _ =>
    (excMod_le_exc_mul_integral r'.integrable r'.nonneg ..).trans (mul_le_mul_of_nonneg_right (exc_van_le_integral r _) (deg_nonneg r'))⟩ k

namespace Approach
variable (h : Approach P D)
include h

theorem eventually_excess_sections_le (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ k, exc ((P n).secs k) (D.K k) ≤ ε := by
  obtain ⟨y, t, g, e⟩ := (h.and (D.good.and (eventually_countable_forall.2 fun n => (P n).eventually_apply_sections))).exists
  filter_upwards [t.lenMod.eventually_le_const hε] with n l k
  have := (excess_mono₃ (c.σ.map_Γ_le (P n).f ((P n).dom y)) le_rfl).trans ((c.σ.vanLaws.excess_le_lenMod ((P n).dom_slice y) (D.regular y) k).trans l)
  rw [← (e n k).2, ← g.apply_K, excess_left₂, y.emb.exc_apply_apply (e n k).1 (g.dom k)] at this
  simpa using this

theorem eventually_exc_map_widen_le (hε : 0 < ε) (j) : ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ l : j ≤ k, exc ((D.K j).map (.widen l)) ((P n).secs k) ≤ ε := by
  obtain ⟨y, t, g, e⟩ := (h.and (D.good.and (eventually_countable_forall.2 fun n => (P n).eventually_apply_sections))).exists
  filter_upwards [Metric.tendsto_nhds.1 (c.σ.vanLaws.tendsto (fun n => (P n).dom_slice y) t j) _ (half_pos hε)] with n a
  filter_upwards [(c.σ.tendsto_excess_sections_map (P n).f ((P n).dom y)).eventually_le_const (half_pos hε)] with k b l
  have a := (excess_mono₃ le_rfl (map_le_iff.2 (c.σ.comap_widen l _).ge)).trans
    ((excess_map_le₃ ((Mat.widen l).left Unit) ..).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le a.le)))
  have := (excess_triangle₄ ..).trans (add_le_add a b)
  rw [← (e n k).2, ← left_map, ← g.apply_K, ← y.emb.map_map _ (g.dom j), excess_left₂, y.emb.exc_apply_apply (y.Dom.map (g.dom j)) (e n k).1] at this
  simpa using this

variable (r' : c.Regular J') (r : c.Regular J) (hε : 0 < ε)
include r' r hε

theorem upper : ∀ᶠ n in atTop, ∀ k, excMod J' ((P n).secs k) (c.σ.van k J) ≤ boxLen D J' J + ε := by
  obtain ⟨δ, hδ, s⟩ := exists_pos_mul_lt hε (∫ v, J' v)
  have := deg_nonneg r'
  filter_upwards [h.eventually_excess_sections_le hδ] with n l k
  grw [excMod_le r'.integrable r'.nonneg _ _ (D.K k) (c.σ.van k J), le_boxLen r' r, l k, excess_self₃]; linarith

omit r in
theorem lower (J) : ∀ᶠ n in atTop, ∀ᶠ k in atTop, boxLen D J' J ≤ excMod J' ((P n).secs k) (c.σ.van k J) + ε := by
  obtain ⟨δ, hδ, s⟩ := exists_pos_mul_lt (half_pos hε) (∫ v, J' v)
  obtain ⟨j, big⟩ := exists_lt_of_lt_ciSup (sub_lt_self (boxLen D J' J) (half_pos hε))
  have := deg_nonneg r'
  filter_upwards [h.eventually_exc_map_widen_le hδ j] with n e
  filter_upwards [e, eventually_ge_atTop j] with k e l
  have big := big.le
  rw [← c.σ.vanLaws.comap_widen l] at big
  grw [excMod_comap_le r'.integrable r'.nonneg _ (neutral_van ..), excMod_le r'.integrable r'.nonneg _ _ ((P n).secs k) (c.σ.van k J), e l, excess_self₃] at big
  linarith

end Approach
end GaussianFoundations.Boxes
end
end

-- Graphs/Boxes/FactorExchange.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι κ : Type} [Finite ι] [Finite κ] {J J' : L.Place → ℝ} {ε : ℝ}
  {X N : L.Sub ι} {S : Set Site} {g : Equiv.Perm Site}

def IsPure (y : c.Point) (J : L.Place → ℝ) : Prop := ∀ᵐ v, J v ≠ 0 → ∃ s, y.Pure v s

namespace Square
variable (P : Square c)

abbrev swap (a : c.Alg P.Y) (b : Bdl P.B) : Square c := ⟨P.κ, P.f, P.B, P.Y, c.reg_of_alg P.alg, b, a, P.offB, P.offY⟩

theorem finiteHeight_gens (b : Bdl P.B) (k) : Bdl (P.gens k) := Bdl.inf (c.finiteHeight_of_const (c.σ.const_Γ ..)) (Bdl.right b)

theorem on_gens (hY : On S P.Y) (hB : On S P.B) (k) : On (S ∪ c.σ.sites) (P.gens k) :=
  (On _).inf (Set.union_comm .. ▸ c.σ.on_Γ (lies_sheaf hY)) ((On _).right (On.inl hB))

theorem Γ_gens (b : Bdl P.B) (e : perm g P.B = P.B) (k k') (o : On c.σ.sitesᶜ (perm g (c.σ.Γ k (sheaf P.Y)))) : c.σ.Γ k' (sheaf (perm g (P.gens k))) =
    ((c.σ.Γ k' (sheaf P.B)).right (Fin k)).comap (.pull fun p => (p.2.1, p.1, p.2.2)) ⊓ (perm g (c.σ.Γ k (sheaf P.Y))).right (Fin k') := by
  have C := c.C.perm g (c.σ.const_Γ k (sheaf P.Y))
  have d := c.σ.dom_sheaf (c.reg_of_alg P.alg) P.offB
  rw [gens, Hom.map_inf, Lax.map_right, e, inf_comm, sheaf_inf (Bdl.right b) (c.finiteHeight_of_const C), sheaf_right b, c.σ.Γ_inf_const (c.σ.Dom.right d) C o]
  congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [c.σ.mem_Γ_right d]

theorem excessMod_sections_le (b : Bdl P.B) : ∀ᶠ y : c.Point in c.generic, ∀ J, c.Regular J → IsPure y J → ∀ k N, Bdl N →
    excMod J (P.secs k) N ≤ lenMod J ((sheaf (P.gens k)).map (out k P.f) ⊔ sheaf N) - rk N * ∫ v, J v :=
  P.apply_gens.mono fun y e J r p k N n => excMod_map_le r.integrable r.nonneg _ (P.finiteHeight_gens b k) n <| p.mono fun v p z => by
    obtain ⟨s, p⟩ := p z
    rw [p.val_eq (e k).1, p.val_eq (y.Dom.map (e k).1), ← val_map _ _ (y.neutral _)]
    exact congrArg _ ((s • y).emb.map_map _ (e k).1)

end Square

theorem excMod_perm (r : c.Regular J) (b : Bdl X) (n : Bdl N) (g) : excMod J (perm g X) (perm g N) = excMod J X N := by
  rw [excMod_eq r.integrable r.nonneg b n, excMod_eq r.integrable r.nonneg (Invariant.bdl_perm g b) (Invariant.bdl_perm g n),
    ← lenMod_move J g (sheaf X ⊔ _), Hom.map_sup, move_sheaf, move_sheaf, Emb.rk_eq]

variable [RegularDivisors L]

theorem exc_sections_le_excMod (r : c.Regular J) (a : c.Reg X) (b : Bdl X) (o : On c.σ.sitesᶜ X) (n : c.C N) (o' : On c.σ.sitesᶜ N) (k) :
    exc (c.σ.Γ k (sheaf X)) ((c.σ.van k J).left ι ⊔ N.right (Fin k)) ≤ excMod J X N := by
  simpa [excMod_eq r.integrable r.nonneg b (c.finiteHeight_of_const n)] using c.σ.vanLaws.layer (c.σ.dom_sheaf a o) n o' c.C.regularLaws.zero r r.nonneg k

theorem lenMod_sub_le_exc_sections (r : c.Regular J) (f : Mat κ ι) {F : L.Sheaf κ} (d : c.σ.Dom F) (n : c.C N) (o : On c.σ.sitesᶜ N) (hε : 0 < ε) : ∀ᶠ k in atTop,
    lenMod J (F.map f ⊔ sheaf N) - rk N * ∫ v, J v ≤ exc ((c.σ.Γ k F).map (f.right (Fin k))) ((c.σ.van k J).left ι ⊔ N.right (Fin k)) + ε := by
  have h {ι : Type} [Finite ι] (F : L.Sheaf ι) (a : ℝ) : ∀ᶠ k : ℕ in atTop, H1 ⊥ F (k - a) ≤ ε / 3 :=
    ((tendsto_H1 bot_le).comp (tendsto_atTop_add_const_right _ (-a) tendsto_natCast_atTop_atTop)).eventually_le_const (by positivity)
  filter_upwards [h (F.map f ⊔ sheaf N) (∫ v, J v), h (F.map f ⊓ sheaf N) 0, h (F ⊓ ker f) 0] with k h₁ h₂ h₃
  have d' := c.σ.dom_const n o
  have a₁ := c.σ.vanLaws.lenMod_le (c.σ.Dom.sup (c.σ.Dom.map (f := f) d) d') r k
  have a₂ := c.σ.excess_sections_sup_le (k := k) (c.σ.Dom.map (f := f) d) d'
  have a₃ := (excess_sup_right_le _ _ (N.right (Fin k))).trans (c.σ.exc_sections_map_le_H1 (k := k) f d)
  have a₄ := c.σ.vanLaws.excess_le_lenMod d' r k
  rw [c.σ.Γ_const k n o] at a₂ a₄
  rw [lenMod_sheaf r.nonneg (c.finiteHeight_of_const n)] at a₄
  have a := (excess_triangle₄ _ _ ((c.σ.van k J).left ι)).trans (add_le_add ((excess_triangle₄ ..).trans (add_le_add a₂ a₃)) le_rfl)
  simp only [exc, sub_zero, sup_assoc, sup_comm (N.right (Fin k))] at *
  linarith

theorem Square.exchange (P : Square c) (a : c.Alg P.Y) (b : Bdl P.B) : ∀ᶠ y : c.Point in c.generic, ∀ J' J, c.Regular J' → c.Regular J → IsPure y J' → ∀ k, ∀ ε > 0,
    ∀ᶠ k' in atTop, excMod J' (P.secs k) (c.σ.van k J) ≤ excMod J ((P.swap a b).secs k') (c.σ.van k' J') + ε := by
  obtain ⟨S, off, n, o⟩ := On.exists_countable_family (X := fun i : Bool => cond i P.Y P.B) (Bool.forall_bool.2 ⟨P.offB, P.offY⟩)
  have oY : On S P.Y := o true
  have oB : On S P.B := o false
  obtain ⟨g, fix, d⟩ := exists_copy n c.σ.countable c.σ.countable (Set.subset_compl_iff_disjoint_right.1 off)
  have fix' s (m : s ∈ S) : g⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (fix s m).symm
  have O {ι : Type} [Finite ι] {X : L.Sub ι} (h : On (S ∪ c.σ.sites) X) : On c.σ.sitesᶜ (perm g X) ∧ On c.σ.sitesᶜ (perm g⁻¹ X) :=
    ⟨On.mono (On.copy h fix) (Set.union_subset off d.subset_compl_left), On.mono (On.copy h fix') (Set.union_subset off
      (Set.image_subset_iff.2 fun s m m' => Set.disjoint_left.1 d m ⟨_, m', by simp⟩))⟩
  filter_upwards [P.excessMod_sections_le b] with y s J' J r' r p k ε hε
  filter_upwards [lenMod_sub_le_exc_sections r' (out k P.f) (c.σ.dom_sheaf (c.reg_of_alg (c.alg_perm.2 (P.alg_gens k))) (O (P.on_gens oY oB k)).1)
    (c.C.perm g (c.σ.vanLaws.const k J)) (O (On.inr (c.σ.vanLaws.on k J))).1 hε] with k' l
  rw [← move_sheaf, ← move_sheaf, ← Hom.map_map, ← Hom.map_sup, lenMod_move, Emb.rk_eq, move_sheaf] at l
  have b' := (P.swap a b).finiteHeight_gens P.bdl k'
  have a' := c.reg_of_alg ((c.alg_perm (g := g⁻¹)).2 ((P.swap a b).alg_gens k'))
  have o' := (O ((P.swap a b).on_gens oB oY k')).2
  have B := Invariant.bdl_perm g⁻¹ b'
  grw [s J' r' p k _ (neutral_van ..).1, l, Square.secs, ← excMod_perm r (Bdl.map b') (neutral_van ..).1 g⁻¹, Hom.map_map,
    ← exc_sections_le_excMod r (c.Reg.map a') (Bdl.map B) ((On _).map o') (c.C.perm g⁻¹ (c.σ.vanLaws.const k' J')) (O (On.inr (c.σ.vanLaws.on k' J'))).2 k,
    ← (perm g⁻¹).excess_hom_eq, ← excess_reindex (e := Equiv.prodComm (Fin k') (Fin k)), add_le_add_iff_right]
  refine excess_mono₃ (le_trans ?_ ((c.σ.map_Γ_le (out k' P.f) (c.σ.dom_sheaf a' o')).trans (c.σ.Γ_mono (c.σ.Dom.map (c.σ.dom_sheaf a' o'))
    (c.σ.dom_sheaf (c.Reg.map a') ((On _).map o')) (le_sheaf (Bdl.map B) (by rw [Hom.map_map, sat_sheaf B])))))
    (sup_le (fun x m => ?_) fun x m => ?_)
  · rw [P.Γ_gens b (On.fixed oB fix) k k' (O (Set.union_comm .. ▸ c.σ.on_Γ (lies_sheaf oY))).1,
      (P.swap a b).Γ_gens P.bdl (On.fixed oY fix') k' k (O (Set.union_comm .. ▸ c.σ.on_Γ (lies_sheaf oB))).2]
    simp only [Hom.map_map, Hom.map_inf, Hom.map_comap, Lax.map_right, perm_inv_perm]
    intro x m
    obtain ⟨u, m, e⟩ := Lin.Sub.mem_map.1 (mem_reindex.1 m)
    exact Lin.Sub.mem_map.2 ⟨fun p => u (p.2.1, p.1, p.2.2), by simpa [and_comm] using m, funext fun p => by simpa [out] using congrFun e p.swap⟩
  all_goals rw [Hom.map_sup, mem_reindex]
  · exact SetLike.le_def.1 le_sup_right (by simpa using m)
  · exact SetLike.le_def.1 le_sup_left (by simpa using m)

theorem Approach.exchange [MovingDivisors c] {P : ℕ → Square c} {D D' : c.Div} (h : Approach P D) (a : ∀ n, c.Alg (P n).Y) (b : ∀ n, Bdl (P n).B)
    (h' : Approach (fun n => (P n).swap (a n) (b n)) D') :
    ∀ᶠ y : c.Point in c.generic, ∀ J' J, c.Regular J' → c.Regular J → IsPure y J' → boxLen D J' J ≤ boxLen D' J J' := by
  filter_upwards [eventually_countable_forall.2 fun n => (P n).exchange (a n) (b n)] with y e J' J r' r p
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε : 0 < ε / 3 := by positivity
  obtain ⟨n, l, u⟩ := ((h.lower r' hε J).and (h'.upper r r' hε)).exists
  obtain ⟨k, l⟩ := l.exists
  obtain ⟨k', e⟩ := (e n J' J r' r p k _ hε).exists
  linarith [u k']

end GaussianFoundations.Boxes
end
end

-- Graphs/Boxes/SliceFormulas.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} {ι κ κ' : Type} [Finite ι] [Finite κ] [Finite κ']

theorem map_prod_sup (X : L.Sub κ) (X' : L.Sub κ') (f : Mat κ ι) (f' : Mat κ' ι) :
    (X.prod X' ⊓ ker (0 : Mat _ ι)).map (f.comp .fst + f'.comp .snd) = X.map f ⊔ X'.map f' := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map]; constructor
  · rintro ⟨u, m, rfl⟩; exact ⟨_, ⟨_, (Lin.Sub.mem_prod.1 m.1).1, rfl⟩, _, ⟨_, (Lin.Sub.mem_prod.1 m.1).2, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨a, m, rfl⟩, _, ⟨b, m', rfl⟩, rfl⟩; exact ⟨Sum.elim a b, by simp [m, m']⟩

theorem map_prod_inf (X : L.Sub κ) (X' : L.Sub κ') (f : Mat κ ι) (f' : Mat κ' ι) :
    (X.prod X' ⊓ ker (f.comp .fst - f'.comp .snd)).map (f.comp .fst) = X.map f ⊓ X'.map f' := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_map, Lin.Sub.mem_prod]; constructor
  · rintro ⟨u, m, rfl⟩; exact ⟨⟨_, m.1.1, by simp⟩, _, m.1.2, .symm (by simpa [sub_eq_zero] using m.2)⟩
  · rintro ⟨⟨a, m, e⟩, b, m', e'⟩; exact ⟨Sum.elim a b, by simp [*]⟩

variable [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {F F' H H' : c.Point → L.Sheaf Unit} {G K : ∀ k, L.Sheaf (Fin k)}

variable (c) in
def Letter : Class L := c.Expr ⊓ On c.σ.sitesᶜ

theorem Letter.dom {X : L.Sub ι} (h : Letter c X) : c.σ.Dom (sheaf X) := c.σ.dom_sheaf (c.reg_of_alg (c.alg_of_expr h.1)) h.2
theorem Letter.isBundle_of_letter {X : L.Sub ι} (h : Letter c X) : Bdl X := c.isBundle_of_expr h.1

theorem gens_le {Y B : L.Sub κ} {Y' B' : L.Sub κ'} (hY : Letter c Y) (hY' : Letter c Y') (b : Bdl B') {p : Mat κ κ'} (l : Y ≤ Y'.comap p) (l' : B ≤ B'.comap p) (k) :
    sheaf (c.σ.Γ k (sheaf Y) ⊓ B.right (Fin k)) ≤ (sheaf (c.σ.Γ k (sheaf Y') ⊓ B'.right (Fin k))).comap (p.right (Fin k)) := by
  have b := Bdl.inf (c.finiteHeight_of_const (c.σ.const_Γ k (sheaf Y'))) (Bdl.right b)
  rw [← sheaf_comap _ b]
  refine sheaf_mono (Bdl.comap b) ?_
  rw [Lin.Sub.comap_inf, ← c.σ.Γ_comap k p (Letter.dom hY'), ← right_comap, ← sheaf_comap _ (Letter.isBundle_of_letter hY')]
  have h := (Letter c).comap (f := p) hY'
  exact inf_le_inf (c.σ.Γ_mono (Letter.dom hY) (Letter.dom h) (sheaf_mono (Letter.isBundle_of_letter h) l)) (Lin.Sub.right_mono l')

def Presents (F F' : c.Point → L.Sheaf Unit) (G : ∀ k, L.Sheaf (Fin k)) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : Mat κ Unit) (Y B : L.Sub κ), Letter c Y ∧ Letter c B ∧
    (∀ᶠ y in c.generic, F y = (sheaf (Y ⊓ y B)).map f ∧ F' y = (sheaf (B ⊓ y Y)).map f) ∧
    ∀ k, (sheaf (c.σ.Γ k (sheaf Y) ⊓ B.right (Fin k))).map (out k f) ≤ G k

namespace Presents

theorem term {Y B : L.Sub Unit} (h : Letter c Y) (h' : Letter c B) : Presents (c := c) (fun y => sheaf (Y ⊓ y B)) (fun y => sheaf (B ⊓ y Y))
    fun k => (sheaf (c.σ.Γ k (sheaf Y) ⊓ B.right (Fin k))).map (out k 1) := ⟨Unit, inferInstance, 1, Y, B, h, h', by simp⟩

theorem first {X : L.Sub Unit} (h : Letter c X) : Presents (c := c) (fun y => sheaf (y X)) (fun _ => sheaf X) fun k => (sheaf X).pow (Fin k) :=
  ⟨Unit, inferInstance, 1, ⊤, X, (Letter c).top, h, by simp, fun k => map_le_iff.2 fun x m => by
    have := sheaf_mono (Bdl.right (Letter.isBundle_of_letter h)) inf_le_right m
    simpa [sheaf_right (Letter.isBundle_of_letter h), out] using this⟩

theorem second {X : L.Sub Unit} (h : Letter c X) :
    Presents (c := c) (fun _ => sheaf X) (fun y => sheaf (y X)) fun k => sheaf ((c.σ.Γ k (sheaf X)).map (out k 1)) :=
  ⟨Unit, inferInstance, 1, X, ⊤, h, (Letter c).top, by simp, fun k => by simp [sheaf_map _ (c.C.neutral (c.σ.const_Γ k (sheaf X)))]⟩

theorem sup_inf : Presents F F' G → Presents H H' K → Presents (F ⊔ H) (F' ⊔ H') (G ⊔ K) ∧ Presents (F ⊓ H) (F' ⊓ H') (G ⊓ K) := by
  rintro ⟨κ, _, f, Y, B, hY, hB, e, l⟩ ⟨κ', _, f', Y', B', hY', hB', e', l'⟩
  have hP (p : Mat _ Unit) : Letter c (Y.prod Y' ⊓ ker p) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have main (p o : Mat (κ ⊕ κ') Unit) (op : L.Sheaf Unit → L.Sheaf Unit → L.Sheaf Unit) (M : ∀ k, L.Sheaf (Fin k))
      (E : ∀ X X', (Lin.Sub.prod X X' ⊓ ker p).map o = op (X.map f) (X'.map f'))
      (h : ∀ k x, (out k f).app ((Mat.fst.right _).app x) ∈ G k → (out k f').app ((Mat.snd.right _).app x) ∈ K k → (p.right _).app x = 0 → (out k o).app x ∈ M k) :
      Presents (fun y => op (F y) (H y)) (fun y => op (F' y) (H' y)) M := by
    refine ⟨_, inferInstance, o, _, _, hP p, (Letter c).prod hB hB', ?_, fun k => map_le_iff.2 fun x m => h k x
      (map_le_iff.1 (l k) (gens_le (hP p) hY (Letter.isBundle_of_letter hB) (inf_le_of_left_le inf_le_left) inf_le_left k m))
      (map_le_iff.1 (l' k) (gens_le (hP p) hY' (Letter.isBundle_of_letter hB') (inf_le_of_left_le inf_le_right) inf_le_right k m))
      (by simpa using gens_le (hP p) (Letter c).bot Bdl.top inf_le_right le_top k m)⟩
    have d {ι : Type} [Finite ι] {X : L.Sub ι} (h : Letter c X) := c.eventually_dom (c.alg_of_expr h.1)
    have S {X X'} (b : Bdl X) (b' : Bdl X') : op ((sheaf X).map f) ((sheaf X').map f') = (sheaf (Lin.Sub.prod X X' ⊓ ker p : L.Sub _)).map o := by
      rw [sheaf_inf (Bdl.prod b b') (Bdl.comap Bdl.bot), sheaf_prod b b', sheaf_ker, E]
    filter_upwards [e, e', d hY, d hB, d hY', d hB'] with y e e' dY dB dY' dB'
    rw [e.1, e'.1, e.2, e'.2, S (Bdl.inf (Letter.isBundle_of_letter hY) (y.isBundle_point_apply _)) (Bdl.inf (Letter.isBundle_of_letter hY') (y.isBundle_point_apply _)),
      S (Bdl.inf (Letter.isBundle_of_letter hB) (y.isBundle_point_apply _)) (Bdl.inf (Letter.isBundle_of_letter hB') (y.isBundle_point_apply _)), y.emb.map_inf (y.Dom.prod dY dY') (y.Dom.comap y.Dom.bot),
      y.emb.map_prod dY dY', y.emb.map_prod dB dB', y.emb.map_comap _ y.Dom.bot, y.emb.map_bot, Lin.Sub.prod_inf, Lin.Sub.prod_inf]
    exact ⟨by rw [inf_right_comm], by rw [inf_assoc]⟩
  refine ⟨main _ _ (· ⊔ ·) _ (map_prod_sup · · f f') fun k x m m' _ => Lin.Sub.mem_sup.2 ⟨_, m, _, m', by ext; simp [out]⟩,
    main _ _ (· ⊓ ·) _ (map_prod_inf · · f f') fun k x m m' z => Lin.Sub.mem_inf.2 ⟨by simpa [out] using m, ?_⟩⟩
  convert m' using 1; ext a; simpa [out, sub_eq_zero] using congrFun z (a, ())

theorem finsetSup {α : Type*} {s : Finset α} {F F' : α → c.Point → L.Sheaf Unit} {G : α → ∀ k, L.Sheaf (Fin k)} (h : ∀ i ∈ s, Presents (F i) (F' i) (G i)) :
    Presents (fun y => s.sup (F · y)) (fun y => s.sup (F' · y)) fun k => s.sup (G · k) := by
  induction s using Finset.cons_induction with
  | empty => simpa using first (Letter c).bot
  | cons i s _ ih => simp only [Finset.sup_cons]; exact ((h i (by simp)).sup_inf (ih fun j m => h j (by simp [m]))).1

protected theorem sorted {F F' : ℕ → c.Point → L.Sheaf Unit} {G : ℕ → ∀ k, L.Sheaf (Fin k)} (h : ∀ i, Presents (F i) (F' i) (G i)) :
    ∀ m r, Presents (fun y => sorted (F · y) m r) (fun y => sorted (F' · y) m r) fun k => sorted (G · k) m r
  | _, 0 => by simpa using first (Letter c).top
  | 0, _ + 1 => by simpa using first (Letter c).bot
  | m + 1, r + 1 => ((Presents.sorted h m (r + 1)).sup_inf ((Presents.sorted h m r).sup_inf (h m)).2).1

variable [RegularDivisors L] [MovingDivisors c] {I I' : ℕ → c.Point → L.Sheaf Unit} {G : ℕ → ∀ k, L.Sheaf (Fin k)} {D D' : c.Div}
  (h : ∀ n, Presents (I n) (I' n) (G n)) (t : ∀ᶠ y in c.generic, TendsTo (I · y) (D y))

omit h t in
theorem exists_square {G} : Presents F F' G → ∃ (P : Square c) (a : c.Alg P.Y) (b : Bdl P.B), (∀ᶠ y in c.generic, F y = P.slice y ∧ F' y = (P.swap a b).slice y) ∧
    ∀ k, (sheaf (P.gens k)).map (out k P.f) ≤ G k := fun ⟨κ, _, f, Y, B, hY, hB, e⟩ =>
  ⟨⟨κ, f, Y, B, c.reg_of_alg (c.alg_of_expr hY.1), Letter.isBundle_of_letter hY, c.alg_of_expr hB.1, hY.2, hB.2⟩, c.alg_of_expr hY.1, Letter.isBundle_of_letter hB, e⟩

theorem lower {α : Type*} [Countable α] {I I' : α → c.Point → L.Sheaf Unit} {G : α → ∀ k, L.Sheaf (Fin k)} (h : ∀ n, Presents (I n) (I' n) (G n)) :
    ∀ᶠ y : c.Point in c.generic, ∀ (i : ℕ → α) (D : c.Div), (∀ᶠ y in c.generic, TendsTo (fun n => I (i n) y) (D y)) → ∀ J' J, c.Regular J' → IsPure y J' →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ k in atTop, boxLen D J' J ≤ lenMod J' (G (i n) k ⊔ sheaf (c.σ.van k J)) - rk (c.σ.van k J) * (∫ v, J' v) + ε := by
  choose P a b e l using fun n => (h n).exists_square
  filter_upwards [eventually_countable_forall.2 fun n => (P n).excessMod_sections_le (b n)] with y s i D t J' J r p ε hε
  have : Approach (fun n => P (i n)) D := (t.and (eventually_countable_forall.2 e)).mono fun y h => by simpa only [h.2] using h.1
  refine (this.lower r hε J).mono fun n h => h.mono fun k h => ?_
  linarith [s (i n) J' r p k _ (neutral_van (c := c) k J).1, lenMod_mono r.integrable (sup_le_sup_right (l (i n) k) (sheaf (c.σ.van k J)))]

include h t in
theorem exchange (t' : ∀ᶠ y in c.generic, TendsTo (I' · y) (D' y)) :
    ∀ᶠ y : c.Point in c.generic, ∀ J' J, c.Regular J' → c.Regular J → IsPure y J' → boxLen D J' J ≤ boxLen D' J J' := by
  choose P a b e _ using fun n => (h n).exists_square
  refine Approach.exchange (P := P) ?_ a b ?_ <;> filter_upwards [t, t', eventually_countable_forall.2 e] with y t t' e
  exacts [by simpa only [e] using t, by simpa only [e] using t']

end Presents
end GaussianFoundations.Boxes
end
end

-- Graphs/Boxes/ChineseRemainder.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {J J' : L.Place → ℝ} {ε μ : ℝ} {G : ∀ k, L.Sub (Fin k)}

variable (c) in
def Cuts (G : ∀ k, L.Sub (Fin k)) (μ : ℝ) : Prop :=
  ∀ k, ∀ᶠ y : c.Point in c.generic, y.Dom (G k) ∧ ∃ J, c.Regular J ∧ ∫ v, J v = μ ∧ y (G k) = c.σ.van k J

def Misses (y : c.Point) (G : ∀ k, L.Sub (Fin k)) (μ : ℝ) (J' J : L.Place → ℝ) : Prop :=
  ∀ᵐ v, J' v ≠ 0 → ∃ s J₂, y.Pure v s ∧ c.Regular J₂ ∧ ∫ v, (J ⊔ J₂) v = (∫ v, J v) + μ ∧ ∀ k, val v (G k) = val v (c.σ.van k J₂)

variable [RegularDivisors L]

theorem cuts_van (r : c.Regular J) : Cuts c (c.σ.van · J) (∫ v, J v) := fun k =>
  (c.eventually_dom (c.alg_of_const (c.σ.vanLaws.const k J))).mono fun y d => ⟨d, J, r, rfl, y.map_const (c.σ.vanLaws.const k J)⟩

variable [MovingDivisors c]

theorem Square.exists_rk (P : Square c) : ∃ r, (∀ᶠ y : c.Point in c.generic, rk (P.Y ⊓ y P.B) = r) ∧
    ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧ ∀ᶠ y : c.Point in c.generic, ∀ k : ℕ, H1 ⊥ (sheaf (P.Y ⊓ y P.B)) k = h k := by
  have m : c.MovingIn c.Alg fun y => sheaf (P.Y ⊓ y P.B) := ⟨_, inferInstance, 1, P.Y, P.B, P.reg, P.bdl, P.alg, by simp⟩
  obtain ⟨r, a⟩ := m.exists_rk
  obtain ⟨h, b⟩ := m.exists_height
  obtain ⟨y₀, a₀, b₀, e₀⟩ := (a.and (b.and P.apply_gens)).exists
  refine ⟨r, a.mono fun y h => by rwa [sat_sheaf (Bdl.inf P.bdl (y.isBundle_point_apply _))] at h, _,
    (tendsto_H1 (bot_le (a := sheaf (P.Y ⊓ y₀ P.B)))).comp tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [a, b, P.apply_gens] with y a b e k
  have := (y.emb.rk_eq (e k).1).trans (y₀.emb.rk_eq (e₀ k).1).symm
  rw [(e k).2, (e₀ k).2, c.σ.rk_Γ_eq (P.dom y), c.σ.rk_Γ_eq (P.dom y₀), a, b, a₀, b₀] at this
  exact add_left_cancel this

theorem Square.split (P : Square c) : ∀ᶠ y in c.generic, ∀ G μ J' J, Cuts c G μ → c.Regular J' → c.Regular J → Misses y G μ J' J → ∀ ε > 0,
    ∀ᶠ k in atTop, excMod J' (P.secs k) (c.σ.van k J) ≤ excMod J' (P.secs k ⊓ G k) (c.σ.van k J) + ε * ∫ v, J' v := by
  obtain ⟨r, hr, h, t, hh⟩ := P.exists_rk
  have up {G μ} (g : Cuts c G μ) k : exc (P.gens k) ((G k).left P.κ) ≤ r * μ := by
    obtain ⟨y, rfl, e, d, J, R, rfl, E⟩ := (hr.and (P.apply_gens.and (g k))).exists
    rw [← y.emb.exc_apply_apply (e k).1 (y.Dom.left d), y.emb.map_left d, E, (e k).2, ← lenMod_sheaf R.nonneg (Bdl.inf P.bdl (y.isBundle_point_apply _))]
    exact c.σ.vanLaws.excess_le_lenMod (P.dom y) R k
  filter_upwards [c.eventually_smul hr, c.eventually_smul hh, c.eventually_smul P.apply_gens] with y hr hh e G μ J' J g R' R m ε hε
  obtain ⟨j, small⟩ := (t.eventually_le_const hε).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (j + ((∫ v, J v) + μ))] with k hk
  have l (N : L.Sub (Fin k)) : (P.gens k ⊓ N.left P.κ).map (out k P.f) ≤ P.secs k ⊓ N :=
    le_inf (map_mono _ inf_le_left) (map_le_iff.2 (inf_le_of_right_le (left_le_comap_out ..)))
  refine excMod_le_of_span R'.integrable R'.nonneg (neutral_van k J).1 inf_le_left inf_le_left inf_le_right (m.mono fun v m z => ?_)
  obtain ⟨s, J₂, p, R₂, d, E⟩ := m z
  have dom : y.Dom (P.gens k) := (e s k).1
  have V : val v (P.gens k) = val v (c.σ.Γ k (sheaf (P.Y ⊓ (s • y) P.B))) := (e s k).2 ▸ p.val_eq dom
  have sat : val v (P.secs k) = (val v (P.gens k)).map (out k P.f) := by
    rw [Square.secs, p.val_eq dom, p.val_eq (y.Dom.map dom), ← val_map _ _ (y.neutral _)]
    exact congrArg _ ((s • y).emb.map_map _ dom)
  grw [sat, excess_mono₃ le_rfl (sup_le_sup ((Lax.map_le ..).trans ((val v).mono (l _))) ((Lax.map_le ..).trans ((val v).mono (l _)))), ← Lin.Sub.map_sup, excess_map_le₃]
  have R₃ := c.C.regularLaws.sup R R₂
  have low := c.σ.vanLaws.lenMod_le (P.dom (s • y)) R₃ k
  grw [lenMod_sheaf R₃.nonneg (Bdl.inf P.bdl ((s • y).isBundle_point_apply _)), hr, d, H1_anti bot_le (le_sub_iff_add_le.2 hk), hh, small] at low
  set X₁ := P.gens k ⊓ (c.σ.van k J).left P.κ
  set X₂ := P.gens k ⊓ (G k).left P.κ
  have i : val v X₁ ⊓ val v X₂ ≤ val v (c.σ.Γ k (sheaf (P.Y ⊓ (s • y) P.B)) ⊓ (c.σ.van k (J ⊔ J₂)).left P.κ) := by
    rw [val_inf v (c.C.neutral (c.σ.const_Γ ..)) (Neutral.left (neutral_van ..)), ← V, c.σ.vanLaws.sup R R₂, Lax.map_left,
      val_inf v (neutral_van ..) (neutral_van ..), ← E, left_inf, inf_inf_distrib_left, ← Lax.map_left, ← Lax.map_left]
    exact inf_le_inf (Lax.inf_le ..) (Lax.inf_le ..)
  have i := rk_mono i
  have a := rk_sup_add_inf (val v X₁) (val v X₂)
  have u₁ := up (cuts_van R) k
  have u₂ := up g k
  rw [excess_of_ge₂ (sup_le (Lax.mono _ inf_le_left) (Lax.mono _ inf_le_left))]
  have V := congrArg rk V
  simp only [Spec.rk_eq, excess_eq_rank_sub_rank_inf₂] at i a u₁ u₂ low V ⊢
  linarith

theorem split (D : c.Div) : ∀ᶠ y in c.generic, ∀ G μ J' J, Cuts c G μ → c.Regular J' → c.Regular J → Misses y G μ J' J → ∀ ε > 0,
    ∀ᶠ k in atTop, boxLen D J' J ≤ excMod J' (D.K k ⊓ G k) (c.σ.van k J) + ε := by
  obtain ⟨P, h⟩ := exists_approach D
  filter_upwards [eventually_countable_forall.2 fun n => (P n).split] with y s G μ J' J g R' R m ε hε
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (2 * (∫ v, J' v) + 1)
  obtain ⟨n, a, b⟩ := ((h.eventually_excess_sections_le hδ).and (h.lower R' hδ J)).exists
  have := deg_nonneg R'
  filter_upwards [b, s n G μ J' J g R' R m δ hδ] with k b s
  grw [b, s, excMod_le R'.integrable R'.nonneg ((P n).secs k ⊓ G k) _ (D.K k ⊓ G k) (c.σ.van k J), excess_inf_right_le, a, excess_self₃]
  linarith

theorem monotone_excMod_K (D : c.Div) (r' : c.Regular J') (J) : Monotone fun k => excMod J' (D.K k) (c.σ.van k J) := fun j k l => by
  obtain ⟨y, g⟩ := D.good.exists
  have : D.K j ≤ (D.K k).comap (.widen l) := by
    rw [← y.emb.le_iff (g.dom j) (y.Dom.comap (g.dom k)), y.emb.map_comap _ (g.dom k), g.apply_K, g.apply_K, c.σ.vanLaws.comap_widen]
  dsimp only
  grw [← c.σ.vanLaws.comap_widen l, excMod_comap_le r'.integrable r'.nonneg _ (neutral_van ..)]
  exact excMod_mono r'.integrable r'.nonneg (map_le_iff.2 this) le_rfl

theorem tendsto_boxLen (D : c.Div) (r' : c.Regular J') (r : c.Regular J) :
    Tendsto (fun k => excMod J' (D.K k) (c.σ.van k J)) atTop (𝓝 (boxLen D J' J)) :=
  tendsto_atTop_ciSup (monotone_excMod_K D r' J) ⟨_, Set.forall_mem_range.2 (le_boxLen r' r D)⟩

theorem boxLen_sup (D : c.Div) : ∀ᶠ y in c.generic, ∀ J' J J₂, c.Regular J' → c.Regular J → c.Regular J₂ → (∀ᵐ v, J' v ≠ 0 → ∃ s, y.Pure v s) →
    ∫ v, (J ⊔ J₂) v = (∫ v, J v) + ∫ v, J₂ v → boxLen D J' (J ⊔ J₂) = boxLen D J' J + boxLen D J' J₂ := by
  filter_upwards [split D] with y s J' J J₂ R' R R₂ p d
  refine le_antisymm (ciSup_le fun k => ?_) (le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((tendsto_boxLen D R' R₂).const_add _) ?_)
  · grw [c.σ.vanLaws.sup R R₂, excMod_inf_le R'.integrable R'.nonneg (neutral_van ..) (neutral_van ..), le_boxLen R' R, le_boxLen R' R₂]
  filter_upwards [s _ _ J' J (cuts_van R₂) R' R (p.mono fun v p z => (p z).imp fun s p => ⟨J₂, p, R₂, d, fun _ => rfl⟩) ε hε] with k l
  grw [l, ← le_boxLen R' (c.C.regularLaws.sup R R₂) D k, c.σ.vanLaws.sup R R₂, inf_comm (c.σ.van k J),
    ← le_excMod_inf R'.integrable R'.nonneg (neutral_van ..).1 (neutral_van ..).1]
  linarith

end GaussianFoundations.Boxes
end
end

-- Graphs/Boxes/BoxSymmetries.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology Function
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {y : c.Point}
  {ψ χ φ' φ : Z → ℝ}

theorem sup_eq_add (p : IsProfile φ) (q : IsProfile χ) (d : Disjoint (support φ) (support χ)) : φ ⊔ χ = φ + χ := by
  ext σ
  by_cases z : φ σ = 0
  exacts [by simp [z, q.1], by simp [notMem_support.1 (Set.disjoint_left.1 d z), p.1]]

theorem pure_of_graph {v} (z : y.graph φ v ≠ 0) : y.Pure v (y.offset v) :=
  Curve.Point.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul z))

theorem isPure_graph (y : c.Point) (φ) : IsPure y (y.graph φ) := .of_forall fun _ z => ⟨_, pure_of_graph z⟩

section
variable (f : y.Fine)
include f

theorem deg_graph (p : IsProfile φ) : ∫ v, y.graph φ v = ∫ σ, φ σ := f.integral_graph p.2.1

theorem deg_sup (p : IsProfile φ) (q : IsProfile χ) (d : Disjoint (support φ) (support χ)) :
    ∫ v, (y.graph φ ⊔ y.graph χ) v = (∫ v, y.graph φ v) + ∫ σ, χ σ := by
  rw [← y.graph_sup, deg_graph f (p.sup q), deg_graph f p, sup_eq_add p q d, integral_add' p.2 q.2]

theorem Λ_eq_boxLen (p : IsProfile φ) : y.Λ ψ φ' φ = boxLen (c.graph ψ) (y.graph φ') (y.graph φ) := by
  simp only [Curve.Point.Λ, f.apply_K p]; rfl

theorem le_Λ (p' : IsProfile φ') (p : IsProfile φ) (ψ k) : excMod (y.graph φ') (c.K k ψ) (y (c.K k φ)) ≤ y.Λ ψ φ' φ := by
  rw [Λ_eq_boxLen f p, f.apply_K p]; exact le_boxLen (f.regular p') (f.regular p) _ k

theorem tendsto_Λ (p' : IsProfile φ') (p : IsProfile φ) (ψ) :
    Tendsto (fun k => excMod (y.graph φ') (c.K k ψ) (y (c.K k φ))) atTop (𝓝 (y.Λ ψ φ' φ)) := by
  simp only [Λ_eq_boxLen f p, f.apply_K p]; exact tendsto_boxLen _ (f.regular p') (f.regular p)

theorem bounds : Bounds y.Λ where
  zero {φ' φ} p' p := tendsto_nhds_unique (tendsto_Λ f p' p 0) <| tendsto_nhds_of_eventually_eq <| by
    have r := f.regular p'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ σ, φ σ)] with k l
    rw [c.K_zero, excMod_eq r.integrable r.nonneg Bdl.top (y.isBundle_point_apply _), sheaf_top, top_sup_eq, lenMod_top r.nonneg, y.emb.rk_eq (f.dom_K p k),
      c.rk_K p, deg_graph f p', max_eq_left (sub_nonneg.2 l), Nat.card_fin]; ring
  lipschitz {ψ χ φ' φ} h h' p' p := ciSup_le fun k => by
    have r := f.regular p'
    have := p'.integral_nonneg
    grw [excMod_le r.integrable r.nonneg _ _ (c.K k χ) (y (c.K k φ)), le_Λ f p' p, excess_self₃, deg_graph f p', excess_le_dist₂, c.dist_K_le h h']; linarith
  mono {ψ φ' φ χ' χ} _ p' p q' q l' l := by
    have r := f.regular p'
    have r' := f.regular q'
    have le k := y.emb.mono (f.dom_K q k) (f.dom_K p k) (c.K_anti p q l k)
    refine ⟨ciSup_le fun k => (excMod_mono_left r'.integrable (.of_forall (y.graph_mono l')) ..).trans
      ((excMod_mono r'.integrable r'.nonneg le_rfl (le k)).trans (le_Λ f q' q ψ k)), le_sub_comm.1 (ciSup_le fun k => ?_)⟩
    have a := excMod_le r'.integrable r'.nonneg (c.K k ψ) (y (c.K k χ)) (c.K k ψ) (y (c.K k φ))
    have b := excMod_sub_le r.integrable r.nonneg r'.integrable (y.graph_mono l') (c.K k ψ) (y (c.K k φ))
    have e := f.apply_K p k ▸ exc_van_le_integral (f.regular p) (c.K k ψ)
    have := q'.integral_nonneg
    have := sub_nonneg.2 (integral_mono p'.2 q'.2 l')
    grw [excess_self₃, deg_graph f q', y.emb.exc_apply_apply (f.dom_K p k) (f.dom_K q k), excess_le_dist₂, c.dist_K_le p q, Flow.dist₁_eq p.2 q.2,
      sup_eq_right.2 l, inf_eq_left.2 l] at a
    grw [deg_graph f q', deg_graph f p', e, deg_graph f p] at b
    linarith [le_Λ f p' p ψ k]

end

structure Settled (y : c.Point) : Prop where
  fine : y.Fine
  eq : ∀ᶠ y' in c.generic, ∀ ψ φ' φ, IsProfile ψ → IsProfile φ' → IsProfile φ → y'.Λ ψ φ' φ = y.Λ ψ φ' φ

variable (c) in
theorem eventually_generic_settled : ∀ᶠ y in c.generic, Settled y := by
  obtain ⟨s, m, h⟩ := Bounds.eventually (c.fine.mono fun _ => bounds) fun ψ φ' φ _ p' _ => by
    choose r h using fun k => c.exists_excMod (c.alg_K k ψ) (c.alg_K k φ) p'
    exact ⟨⨆ k, r k, (eventually_countable_forall.2 h).mono fun _ => iSup_congr⟩
  filter_upwards [m, c.fine] with y k f using ⟨f, eventually_of_mem m (h y k)⟩

theorem Λ_le_sup (h : IsProfile ψ) (q : IsProfile χ) (p' : IsProfile φ') (p : IsProfile φ) (d : ∀ θ ∈ support φ', ∀ ρ ∈ support φ, χ (ρ * θ⁻¹) = 0) :
    ∀ᶠ y in c.generic, y.Λ ψ φ' φ ≤ y.Λ (ψ ⊔ χ) φ' φ := by
  filter_upwards [split (c.graph ψ), c.fine] with y s f
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, l⟩ := (s (c.K · χ) (∫ σ, χ σ) _ _ (fun k => c.fine.mono fun y f => ⟨f.dom_K q k, _, f.regular q, deg_graph f q, f.apply_K q k⟩)
    (f.regular p') (f.regular p) (.of_forall fun v z => ⟨_, _, pure_of_graph z, f.regular (q.shift (y.offset v)),
      by rw [deg_sup f p (q.shift _) (Set.disjoint_left.2 fun ρ m => not_not.2 (d _ (right_ne_zero_of_mul z) ρ m)), Flow.integral_shift],
      fun k => by rw [(pure_of_graph z).val_eq (f.dom_K q k), ← c.K_shift q, f.apply_K (q.shift _)]⟩) ε hε).exists
  grw [Λ_eq_boxLen (ψ := ψ) f p, l, ← le_Λ f p' p _ k, c.K_sup h q, f.apply_K p]; rfl

theorem Settled.rules (s : Settled y) : Rules y.Λ where
  toBounds := bounds s.1
  add {ψ φ χ φ'} h p q p' d := by
    have f := s.1
    constructor
    · refine tendsto_nhds_unique (tendsto_Λ f (p.add q) p' ψ) (((tendsto_Λ f p p' ψ).add (tendsto_Λ f q p' ψ)).congr fun k => ?_)
      rw [y.graph_add, excMod_add (f.regular p).integrable (f.regular q).integrable fun v => or_iff_not_and_not.2 fun z =>
        Set.disjoint_left.1 d (right_ne_zero_of_mul z.1) (right_ne_zero_of_mul z.2)]
    obtain ⟨y', e, f, a⟩ := (s.2.and (c.fine.and (boxLen_sup (c.graph ψ)))).exists
    rw [← e _ _ _ h p' p, ← e _ _ _ h p' q, ← e _ _ _ h p' (p.add q), Λ_eq_boxLen f p, Λ_eq_boxLen f q, Λ_eq_boxLen f (p.add q), ← sup_eq_add p q d, y'.graph_sup]
    exact a _ _ _ (f.regular p') (f.regular p) (f.regular q) (isPure_graph ..) (by rw [deg_sup f p q d, deg_graph f q])
  shift {ψ φ' φ} u h p' p := by
    obtain ⟨y', e, f, e'⟩ := (s.2.and (c.fine.and (c.eventually_smul s.2))).exists
    rw [← e _ _ _ h (p'.shift u) (p.shift u), ← e' u _ _ _ h p' p]
    exact iSup_congr fun k => by rw [excMod_congr (f.graph_shift u φ'), c.K_shift p]; rfl
  pullback {ψ φ' φ} u h p' p := by
    refine tendsto_nhds_unique (tendsto_Λ s.1 (p'.pullback u) p _) (((tendsto_Λ s.1 p' p ψ).const_mul _).congr fun k => ?_)
    rw [← s.1.excMod_pullback (c.alg_K k ψ) (c.alg_of_const (y.const _)) p', c.K_shift h, c.tr_const (y.const _)]
  anti {ψ χ φ' φ S} h q p' p k m l := by
    have E := h.indicator k.measurableSet.compl
    obtain ⟨y', e, a⟩ := (s.2.and (Λ_le_sup q E p' p fun θ a ρ b => by simp [m θ a ρ b])).exists
    rw [e _ _ _ q p' p, e _ _ _ (q.sup E) p' p] at a
    have r := s.1.regular p'
    exact a.trans (ciSup_le fun k => (excMod_mono r.integrable r.nonneg
      (c.K_anti h (q.sup E) (fun σ => by by_cases z : σ ∈ S <;> simp [z, l]) k) le_rfl).trans (le_Λ s.1 p' p ψ k))

end GaussianFoundations.Boxes
end
end

-- Graphs/Heights/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Sheaf Places Filter Topology MeasureTheory Set Heights
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

def Heights.CutsOut (I : ℕ → L.Sheaf Unit) (t : ℝ) (J : L.Place → ℝ) : Prop :=
  ∀ (m k : ℕ → ℕ) (g : ℕ → ℕ → Equiv.Perm Site), Tendsto m atTop atTop → Tendsto (fun n => (k n : ℝ) / m n) atTop (𝓝 (1 - t)) →
    (∀ n, Separate (fun i => move (g n i) (I (m n))) (m n)) → TendsTo (fun n => words (fun i => move (g n i) (I (m n))) (m n) (k n)) J

theorem Heights.tendsto_level {t : ℝ} (h : t ≤ 1) : Tendsto (fun m : ℕ => (⌈(1 - t) * m⌉₊ : ℝ) / m) atTop (𝓝 (1 - t)) :=
  (tendsto_nat_ceil_mul_div_atTop (sub_nonneg.2 h)).comp tendsto_natCast_atTop_atTop

def Heights.low (z : Z) (m : ℕ) : Z := z * Z.real (-Real.log m)

theorem Heights.exp_low (z : Z) {m : ℕ} (h : 0 < m) : Z.exp (low z m) = Z.exp z / m := by
  simp [low, Real.exp_neg, Real.exp_log (Nat.cast_pos.2 h), div_eq_mul_inv]

namespace Curve.Point.Fine
variable {c : Curve L Z} [MovingDivisors c] [Graphs c] {y : c.Point} (F : y.Fine) {t h : ℝ} (ht : c.S.t₁ < t)
include F ht

theorem area_meet (z z' : Z) : area (y.meet z z') t =ᵐ[volume] y.graph fun σ => Z.exp z * c.S.bump t (z * σ * z'⁻¹) := by
  filter_upwards [F.ae_unit_pos, ae_tail_zero (y.meet z z')] with v p s
  obtain u | u := (y.unit_nonneg v).eq_or_lt
  · have e a : tail (y.meet z z') v a ≤ t :=
      ((le_total a 0).elim (fun l => (tail_of_nonpos l).le) fun l => antitone_tail _ _ l).trans
        (s.trans_le ((F.share_meet_le (fun m => (p m).ne u) z z').trans ht.le))
    simp [area, Point.graph, ← u, e]
  · have e := Z.exp_pos z
    have := integral_comp_mul_left_Ioi (fun a => max (tail (y.meet z z') v a - t) 0) 0 (mul_pos u e)
    simp only [mul_assoc (y.unit v), F.tail_meet u, mul_zero, smul_eq_mul] at this
    rw [Point.graph, Agreement.bump, this, area]; field_simp

theorem cutsOut (z z' : Z) : CutsOut (fun m => y.meet (low z m) (low z' m)) t (y.graph fun σ => Z.exp z * c.S.bump t (z * σ * z'⁻¹)) := by
  intro m k g hm hk s
  have A {m : ℕ} (p : 0 < m) :
      (fun v => m * area (y.meet (low z m) (low z' m)) t v) =ᵐ[volume] y.graph fun σ => Z.exp z * c.S.bump t (z * σ * z'⁻¹) := by
    have e σ : low z m * σ * (low z' m)⁻¹ = z * σ * z'⁻¹ := by rw [low, low, mul_assoc z, Z.real_comm]; group
    filter_upwards [F.area_meet ht (low z m) (low z' m)] with v h
    simp only [h, Point.graph, e, exp_low z p]; field_simp
  obtain ⟨a, b, d⟩ := words_tend (I := fun n => y.meet (low z (m n)) (low z' (m n))) (g := g) (C := c.S.C₀ * Z.exp z) hm hk c.S.t₁_pos.le ht <|
    (hm.eventually_gt_atTop 0).mono fun n p => ⟨s n, F.corank_meet_le .., by
      rw [← le_div_iff₀' (by positivity), mul_div_assoc, ← exp_low z p]
      refine (height_sup_le ..).trans ?_
      rw [height_neutral (y.neutral _), height_sheaf (c.isBundle_of_expr (c.expr_tr _ c.expr_B)), add_zero]; exact c.ht_B _, A p⟩
  exact ⟨((integrable_area ((F.corank_meet_le ..).trans ht.le)).const_mul _).congr (A one_pos),
    .of_forall fun v => mul_nonneg (y.unit_nonneg v) (mul_nonneg (Z.exp_pos z).le (c.S.bump_nonneg ..)), a, b, d⟩

theorem cutsOut_shift (p : 0 < h) (z : Z) :
    CutsOut (fun m => y.meet (low (Z.real h.log) m) (low (z * Z.real h.log) m)) t (y.graph (h • Z.shift z (c.S.bump t))) := by
  convert F.cutsOut ht (Z.real h.log) (z * Z.real h.log) using 2
  ext σ; simp [Flow.shift, Real.exp_log p, Z.real_comm _ σ, mul_assoc]

theorem cutsOut_pullback (p : 0 < h) (z : Z) :
    CutsOut (fun m => y.meet (low (z * Z.real h.log) m) (low (Z.real h.log) m)) t (y.graph (h • Z.pullback z (c.S.bump t))) := by
  convert F.cutsOut ht (z * Z.real h.log) (Z.real h.log) using 2
  ext σ; simp [Flow.pullback, Real.exp_log p, Z.real_comm _ σ, mul_assoc, mul_left_comm]

end Curve.Point.Fine
end GaussianFoundations
end
end

-- Motives/Reductions/Symmetry.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places Local
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι : Type} [Finite ι] (v : L.Place) (a : ℝ) (τ : Aut L)

namespace Aut

def onLoc : Aut L →* (Loc v a).Map Unit Unit :=
  ⟨⟨fun τ => mapAt v a τ.1.1, PHom.onMap_one _⟩, fun σ τ => PHom.onMap_comp _ (neutral σ) (neutral τ)⟩

def locEmb : Emb (Loc v a) (Loc v a) := ⟨diagHom ((onLoc v a).toHomUnits τ), fun {ι} _ X =>
  have h (u) (X : (Loc v a).Sub ι) : rk (diagHom u X) ≤ rk X := by rw [diagHom_eq]; apply Lin.Map.rk_image_le
  (h _ X).antisymm (le_of_eq_of_le (by rw [← diagHom_mul, inv_mul_cancel, diagHom_one]) (h ((onLoc v a).toHomUnits τ)⁻¹ _))⟩

@[simp] theorem locEmb_unit (Z : (Loc v a).Sub Unit) : locEmb v a τ Z = τ • Z := (diagHom_eq ..).trans (by rw [diagMap_unit]; rfl)

@[simp] theorem locEmb_redAt (X : L.Sub ι) : locEmb v a τ (redAt v a X) = redAt v a (emb τ X) := by
  refine eq_of_le_of_rk_le ((diagHom_eq ..).trans_le ?_) (by simp)
  have n := neutral τ
  rw [emb_eq]; convert mapAt_redAt (v := v) (a := a) (hasMap_diagMap (ι := ι) n) X
  rw [mapAt, diagMap, diagMap, PHom.onMap_comp _ (.ofMat _) (n.right.comp (.ofMat _)), PHom.onMap_comp _ n.right (.ofMat _), PHom.onMap_right _ n,
    PHom.onMap_ofMat, PHom.onMap_ofMat]; rfl

theorem smul_imAt (F : L.Sheaf Unit) : τ • imAt v a F = imAt v a (onSheaf τ F) := by
  have h (τ : Aut L) (F : L.Sheaf Unit) : τ • imAt v a F ≤ imAt v a (onSheaf τ F) := by
    rw [onSheaf_eq]
    refine Local.image_le (imAt v a) ((Lax.mono _ inf_le_left).trans_eq ?_) ?_ (graph_inf_le _ F)
    · rw [graph_sheafMap, diagMap_unit, imAt_sheaf _ _ (Neutral.bdl (neutral τ)), graph_mapAt (neutral τ)]
    · rw [← imAt_map, map_inf_comap, Lin.Map.graph_total, top_inf_eq]
  exact (h τ F).antisymm ((loc_smul_le τ⁻¹).1 ((h ..).trans_eq (by simp)))

@[simp] theorem locVol_emb (t : ι → ℝ) (X : L.Sub ι) : locVol v t (emb τ X) = locVol v t X := by
  obtain ⟨N, p, m⟩ := exists_range t t
  simp only [locVol_eq _ (by positivity) fun i => (m i).1]
  rw [← (locEmb v _ τ).rk_eq (redAt v _ X ⊓ _), Hom.map_inf]; simp

end Aut

variable {a} {s b : ℝ} (h : IsLayer a s b)

theorem Aut.smul_liftAt (Y : (Loc v b).Sub Unit) : τ • liftAt v h Y = liftAt v h (τ • Y) := by
  obtain ⟨Z, rfl⟩ := layerAt_surjective v h Y; simp [Aut.smul_layerAt, liftAt_layerAt]

theorem perm_liftAt (g) (Y : (Loc v b).Sub ι) : perm g (liftAt v h Y) = liftAt v h (perm g Y) := by
  obtain ⟨Z, rfl⟩ := layerAt_surjective v h Y; simp [← layerAt_perm, liftAt_layerAt]

end GaussianFoundations.Motives
end
end

