import Conjectures.Bsd.PortErStripZeroFree.L084
import Conjectures.Bsd.PortErStripZeroFree.L087
import Conjectures.Bsd.PortErStripZeroFree.L094

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Integers/BoxFunction/PurePlaces.lean
section
namespace GaussianFoundations.Integers.Box
open Lin.Sub Places Filter Topology Galois MeasureTheory TopologicalSpace GaussianFoundations.Flow
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')
  {ι : Type} [Finite ι] {B : L.Sub ι}

theorem base_le : R.base.Alg ≤ R.curve.Alg := R.base.alg_le R.curve.closed_alg (fun _ _ _ => R.curve.alg_of_const) (by simp [Realisation.base, R.alg_theta])

theorem tr_base {X : L'.Sub ι} (h : R.base.Alg X) (u) : R.base.tr (Z.toLine u) X = R.curve.tr u X :=
  R.base.alg_ext _ ((R.curve.tr u).restrict (base_le R)) (fun _ k => (R.base.tr_const k).trans (R.curve.tr_const k).symm)
    (fun g t => by rw [Curve.tr_perm, Curve.tr_code]; change perm g (R.base.A (t * Z.toLine u)) = R.curve.tr u (perm g (R.base.A t)); simp [Realisation.base, R.tr_theta]) h

theorem base_alg (h : Θ.field B) : R.base.Alg (R.ext B) :=
  (fieldOf_le (F := .preimage R.ext.toFieldEmbedding ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩)).2
    ⟨fun _ _ _ n => R.base.alg_of_const (R.const n), fun t => R.base.alg_code (line.real t)⟩ h

variable {R} in
structure Restricts (y : R.curve.Point) (y' : R.base.Point) : Prop where
  dom : y'.Dom ≤ y.Dom
  apply {ι : Type} [Finite ι] (X : L'.Sub ι) : y' X = y X

theorem eventually_restricts {p : R.base.Point → Prop} (h : ∀ᶠ y in R.base.generic, p y) : ∀ᶠ y in R.curve.generic, ∃ y', Restricts y y' ∧ p y' := by
  obtain ⟨P, a, n, h⟩ := h
  obtain ⟨D, G, l, d, g, one, m⟩ := R.base.exists_over a n
  obtain ⟨Y, gen, ne⟩ := R.base.exists_generic D G l d g
  obtain ⟨v, s, pure⟩ := nonempty_of_measure_ne_zero ne
  obtain ⟨y₀, dom, -⟩ := R.base.exists_point l one gen pure
  have := g.to_subtype
  filter_upwards [R.curve.eventually_iff.2 ⟨D, fun _ _ _ h => R.curve.alg_of_const (l h), d, fun _ => id⟩,
    eventually_countable_forall.2 fun g : G => R.curve.eventually_dom ((R.curve.alg_perm (g := g)).2 (R.alg_theta 0))] with y const code
  have le : y₀.Dom ≤ y.Dom := dom ▸ y.closed.span_le.2
    ⟨const, fun p => by simpa [Realisation.base, R.tr_theta] using y.dom_tr (Z.real (line.pos p.2)) (code p.1)⟩
  exact ⟨{ y₀ with emb := y.emb.restrict le, const := y.const, map_const := y.map_const, map_perm := y.map_perm }, ⟨le, fun _ => rfl⟩,
    h _ (m.trans dom.ge)⟩

variable {R} in
theorem Restricts.pure {y : R.curve.Point} {y' v s} (r : Restricts y y') (p : y.Pure v s) : y'.Pure v (Z.toLine s) := fun t => by
  rw [p.val_eq (r.dom (y'.dom_code t)), ← tr_base R (R.base.alg_code t), Curve.tr_code, r.apply]

theorem exists_test (h : N.field B) {ε : ℝ} (e : 0 < ε) : ∃ (κ : Type) (_ : Finite κ) (C : L'.Sub κ), R.base.Alg C ∧
    ∀ᶠ y : R.curve.Point in R.curve.generic, ∀ v, val v C = val v (y C) →
      ∃ g : Z.ker, dist (val v (R.ext B)) (val v (y (R.curve.tr g (R.ext B)))) < ε := by
  classical
  obtain ⟨B, rfl⟩ := N.field.exists_incl h
  obtain ⟨δ, pos, κ, _, C, fixed, roots⟩ := N.galExt.action.continuous_roots B e
  refine ⟨κ, ‹_›, R.ext (N.field.incl C), base_alg R (N.galExt.fixed_action.le fixed), ?_⟩
  by_contra! bad
  choose y k dom using fun s : Finset R.curve.Alg.Members =>
    (bad.and_eventually ((eventually_all_finset s).2 fun X _ => R.curve.eventually_dom X.2.2)).exists
  choose v same far using k
  let 𝒰 : Ultrafilter (Finset R.curve.Alg.Members) := .of atTop
  have d {ι : Type} [Finite ι] {X : L'.Sub ι} (a : R.curve.Alg X) : ∀ᶠ s in 𝒰, (y s).Dom X := Ultrafilter.of_le _ <|
    (eventually_ge_atTop {⟨_, X.reindex (Finite.equivFin ι), R.curve.Alg.reindex a⟩}).mono fun s m =>
      (Class.reindex_iff _).1 (dom s _ (Finset.singleton_subset_iff.1 m))
  obtain ⟨Ω, _, Λ, _⟩ := UltraOn.exists_tensor 𝒰 (.supported fun s => Fib (v s))
  have a {ι : Type} [Finite ι] (X : L'.Sub ι) : Families.supported _ fun s => val (v s) X :=
    (exists_on X).imp fun _ o => ⟨o.1, fun _ => on_val _ o.2⟩
  have b {ι : Type} [Finite ι] (X : L'.Sub ι) : Families.supported _ fun s => val (v s) (y s X) :=
    (exists_on X).imp fun _ o => ⟨o.1, fun s => on_val _ ((y s).on o.2)⟩
  let φ : PartialFieldEmb R.field Ω := {
    toFun X := Λ.lim fun s => val (v s) (y s X)
    map_inf h h' := (Λ.lim_congr (b _) (Families.inf _ (b _) (b _)) (by
      filter_upwards [d h, d h'] with s h h' using by simp [h, h', val_inf])).trans (Λ.lim_inf (b _) (b _))
    map_map f _ h := (Λ.lim_congr (b _) (Families.map _ (b _)) ((d h).mono fun s h => by simp [h, val_map])).trans (Λ.lim_map f (b _))
    map_comap f _ h := (Λ.lim_congr (b _) (Families.comap _ (b _)) ((d h).mono fun s h => by simp [h, val_comap])).trans (Λ.lim_comap f (b _))
    rk_eq h := tendsto_nhds_unique (Λ.tendsto_rk (b _)) (tendsto_nhds_of_eventually_eq ((d h).mono fun s h => by simp [h]))
    map_perm g X _ := by simp [Curve.Point.map_perm, val_perm, b] }
  let i := R.ext.toFieldEmbedding.comp N.field.incl
  obtain ⟨g, near⟩ := roots (φ.comp (R.ext.toFieldEmbedding.toPartialFieldEmb N.field) fun _ _ _ => R.alg).toSitedFieldEmbedding.toPoint
    (Point.after ⟨Λ.limSpec (fun s => val (v s)) a, by simp [val_perm, a]⟩ i)
    ((dist_eq_zero.2 (congrArg Λ.lim (funext same))).trans_le pos.le)
  refine near.not_ge (ge_of_tendsto' (Λ.tendsto_dist (a (i B)) (b (i (N.galExt.action g B)))) fun s => ?_)
  simpa [i, R.tr_ext h] using far s g

def Agrees (y : R.curve.Point) (v : L'.Place) : Prop := ∀ t, val v (R.base.A t) = val v (y (R.base.A t))

theorem eventually_conjugate (h : N.field B) :
    ∀ᶠ y in R.curve.generic, ∀ v, Agrees R y v → ∃ g : Z.ker, val v (y (R.curve.tr g (R.ext B))) = val v (R.ext B) := by
  choose κ _ C alg near using fun n : ℕ => exists_test R h (n.one_div_pos_of_nat (α := ℝ))
  filter_upwards [eventually_countable_forall.2 near, R.curve.eventually_dom (R.alg h),
    eventually_restricts R (eventually_countable_forall.2 fun n => R.base.eventually_dom (alg n))] with y near d ⟨y', r, dom⟩ v a
  have p : y'.Pure v 1 := fun t => by rw [a t, r.apply, mul_one]
  have c : Continuous fun g : Z.ker => val v (y (R.curve.tr g (R.ext B))) := (val v).continuous.comp ((y.continuous_tr d).comp continuous_subtype_val)
  exact (isCompact_range c).isClosed.closure_subset (Metric.mem_closure_range_iff_nat.2 fun n =>
    near n v (by rw [p.val_eq (dom n), Curve.tr_one, r.apply]))

theorem eventually_agrees : ∀ᶠ y in R.curve.generic, ∀ v, Agrees R y v → ∃ g, y.Pure v g := by
  obtain ⟨A, m, e⟩ := R.code
  filter_upwards [eventually_countable_forall.2 fun s : Finset ℕ =>
    eventually_conjugate R (N.field.pi fun n : s => N.act.mem (denseSeq Z n) m)] with y h v a
  have c := (val v).continuous.comp y.continuous_code
  obtain ⟨g, k⟩ := CompactSpace.iInter_nonempty (t := fun n => {g : Z.ker | val v (y (R.curve.A (denseSeq Z n * g))) = val v (R.curve.A (denseSeq Z n))})
    (fun n => isClosed_eq (c.comp (by fun_prop)) continuous_const) fun s => (h s v a).imp fun g k => by
      simpa [← e, funext_iff] using k
  exact ⟨g, fun z => (denseRange_denseSeq Z).induction_on z (isClosed_eq ((val v).continuous.comp R.curve.uniformContinuous.continuous) (c.comp (by fun_prop))) fun n => (Set.mem_iInter.1 k n).symm⟩

theorem eventually_Ω : ∀ᶠ y in R.curve.generic, ∀ y', Restricts y y' → y'.Ω .univ = y.Ω .univ := by
  filter_upwards [R.curve.eventually_smul (eventually_agrees R)] with y h y' r
  refine Set.ext fun v => ⟨fun ⟨s, _, p⟩ => ?_, fun ⟨s, _, p⟩ => ⟨_, trivial, r.pure p⟩⟩
  obtain ⟨u, rfl⟩ := Z.toLine.surjective s
  obtain ⟨g, p⟩ := h u v fun t => by rw [p t, r.apply, Curve.Point.smul_apply, ← tr_base R (R.base.alg_code t), Curve.tr_code]
  exact ⟨_, trivial, Curve.Point.pure_smul.1 p⟩

end GaussianFoundations.Integers.Box
end

-- Integers/BoxFunction/Main.lean
section
namespace GaussianFoundations.Integers.Box
open Lin.Sub Places Filter Topology MeasureTheory Graphs Curve.Point
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')

theorem van_eq {J} (r : R.base.Regular J) (k) : R.curve.σ.van k J = R.base.σ.van k J := by
  obtain ⟨I, d, t, -⟩ := Vanishing.exists_dom R.base.σ r Set.countable_empty
  exact tendsto_nhds_unique (Vanishing.tendsto_van (σ := R.curve.σ)
    (fun n => ⟨R.curve.C.sheaves_mono (fun _ => R.curve.reg_of_alg (R.alg_theta _)) (d n).1, (d n).2⟩) t k) (Vanishing.tendsto_van d t k)

variable [MovingDivisors R.curve] [Graphs R.curve] [MovingDivisors R.base] [Graphs R.base]

theorem ratio_le : ∀ᶠ y in R.curve.generic, ∀ y', Restricts y y' →
    (∀ v, 0 < y'.unit v → ∀ a, excessAtDepth R.base.B (y' (R.base.tr (y'.offset v) R.base.B)) v (y'.unit v * a) = R.base.drift R.base.B R.base.B a) →
    ∀ v w, 0 < y.unit v → 0 < y'.unit v → 0 < y.unit w → 0 < y'.unit w → y.unit v / y'.unit v ≤ y.unit w / y'.unit w := by
  have alg := R.base.alg_of_expr R.base.expr_B
  filter_upwards [R.curve.excessAt_eq_drift (base_le R alg) (base_le R alg)] with y e y' r e' v w p p' q q'
  have key {v} (p : 0 < y.unit v) (p' : 0 < y'.unit v) a :
      R.base.S.s 1 (y.unit v / y'.unit v * a) = R.base.S.γ - R.curve.drift R.base.B R.base.B a := by
    rw [R.base.s_eq, inv_one, Curve.tr_one, ← e' v p', r.apply, (r.pure (pure_of_unit p)).offset_eq, tr_base R alg, ← mul_assoc,
      mul_div_cancel₀ _ p'.ne']
    simpa using e v p 1 (y.offset v) a
  obtain ⟨t, l, l'⟩ := exists_between R.base.S.t₁_lt
  have pos := R.base.S.q_one_pos l l'
  have h := R.base.S.s_q_le l 1
  rw [← mul_div_cancel₀ (R.base.S.q t 1) (div_pos p p').ne', key p p', ← key q q'] at h
  exact le_of_mul_le_mul_right ((mul_div_cancel₀ _ (div_pos p p').ne').trans_le (R.base.S.q_le (by positivity) h)) (by positivity)

theorem eventually_graph {p : R.base.Point → Prop} (h : ∀ᶠ y in R.base.generic, p y) :
    ∀ᶠ y in R.curve.generic, ∃ y', Restricts y y' ∧ p y' ∧ ∀ φ, y.graph (φ ∘ Z.toLine) =ᵐ[volume] y'.graph φ := by
  have alg := R.base.alg_of_expr R.base.expr_B
  filter_upwards [ratio_le R, eventually_Ω R, R.curve.normal, eventually_restricts R (h.and (R.base.normal.and (R.base.excessAt_eq_drift alg alg)))]
    with y le same n ⟨y', r, h, n', e⟩
  replace le := le y' r fun v p a => by simpa using e v p 1 (y'.offset v) a
  have pos := same y' r ▸ n'.ae_unit_pos
  obtain ⟨w, q, q'⟩ := n.exists_place pos
  replace q' := q' ⟨_, trivial, pure_of_unit q⟩
  have key φ : y.graph (φ ∘ Z.toLine) =ᵐ[volume] fun v => y.unit w / y'.unit w * y'.graph φ v := by
    filter_upwards [n.ae_unit_pos, pos] with v p p'
    by_cases m : v ∈ y.Ω .univ
    · rw [← (le v w (p m) (p' m) q q').antisymm (le w v q q' (p m) (p' m))]
      simp [graph, (r.pure (pure_offset m)).offset_eq, ← mul_assoc, (p' m).ne']
    · simp [graph, y.unit_eq_zero m, y'.unit_eq_zero (same y' r ▸ m)]
  obtain ⟨t, l, l'⟩ := exists_between R.base.S.t₁_lt
  have b := R.base.S.isProfile_bump l
  have one := integral_congr_ae (key (R.base.S.bump t)).symm
  rw [integral_const_mul, n'.integral_graph b.integrable.1, n.integral_graph (isProfile_comp _ b).integrable.1,
    integral_comp Z.toLine.measurePreserving b.integrable, mul_eq_right₀ (R.base.S.integral_bump_pos l l').ne'] at one
  exact ⟨y', r, h, by simpa [one] using key⟩

theorem K_eq {φ} (p : IsProfile φ) (k) : R.curve.K k (φ ∘ Z.toLine) = R.base.K k φ := by
  obtain ⟨y, f, y', r, f', e⟩ := (R.curve.fine.and (eventually_graph R R.base.fine)).exists
  have q := isProfile_comp Z.toLine p
  rw [← y.emb.eq_iff (f.dom_K q k) (r.dom (f'.dom_K p k)), f.apply_K q, ← r.apply, f'.apply_K p, ← van_eq R (f'.regular p)]
  exact Vanishing.van_congr _ (e φ) k

theorem boxIntegral_eq [GraphBoxes R.curve] [GraphBoxes R.base] (ψ φ' φ : Flow.line → ℝ) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) :
    boxIntegral (GraphBoxes.ℓ R.curve) ψ φ' φ = boxIntegral (GraphBoxes.ℓ R.base) ψ φ' φ := by
  obtain ⟨y, f, y', r, f', e⟩ := ((GraphBoxes.Λ_eq (isProfile_comp Z.toLine h) (isProfile_comp Z.toLine p') (isProfile_comp Z.toLine p)).and
    (eventually_graph R (GraphBoxes.Λ_eq h p' p))).exists
  rw [← boxIntegral_comp Z.toLine GraphBoxes.isEven.toIsForm h p' p, ← f, ← f']
  simp only [Λ, K_eq R h, K_eq R p, r.apply, excMod_congr (e φ')]

instance sameBoxes : SameBoxes where
  out R _ _ _ _ _ _ _ _ _ _ _ _ m a b := by
    have F := (GraphBoxes.isEven (c := R.curve)).toIsForm
    have F' := (GraphBoxes.isEven (c := R.base)).toIsForm
    exact (le_of_boxIntegral F F' (fun ψ φ' φ h p' p => (boxIntegral_eq R ψ φ' φ h p' p).symm) m a b).antisymm
      (le_of_boxIntegral F' F (boxIntegral_eq R) m a b)

end GaussianFoundations.Integers.Box
end

-- Integers/Interpolation/Main.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology MeasureTheory Places Galois GaussianFoundations.Flow Set

namespace Interpolation
variable {L L' : Lin} [World L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {F : Above Θ .line} {φ : Ext L L'} {c : Curve L' .line}
  {ψ : PartialFieldEmb F.field L'} (low : IsLow F φ c.C ψ)
include low

theorem IsLow.val_eq {v σ} (h : ∀ t, val v (φ (Θ.A t)) = val v (ψ (F.act σ (Θ.A t)))) {D : L.Sub Unit} (m : Θ.field D) :
    val v (φ D) = val v (ψ (F.act σ D)) := by
  let τ := ψ.comp (F.act σ) fun _ _ _ => F.act.mem σ
  let e := φ.toPartialRankEmbedding F.field.toClass
  have inv {ι : Type} [Finite ι] {X : L.Sub ι} (m : F.field X) : e.symm (φ X) = X := e.symm_apply_apply m
  let A := (PartialRankEmbedding.id _).agree (τ.toPartialRankEmbedding.comp e.symm fun _ _ _ => e.symm_mem) v fun m => c.C.neutral (low.const (F.act.mem σ (e.symm_mem m)))
  have iff {ι : Type} [Finite ι] {X : L.Sub ι} (m : F.field X) : A (φ X) ↔ val v (φ X) = val v (τ X) :=
    (and_iff_right ⟨X, m, rfl⟩).trans (by simp [inv m])
  suffices Θ.field.toClass ≤ A.preimage φ.toHom from (iff (F.le m)).1 (this m)
  rw [Theta.field, fieldOf_toClass, ((PartialRankEmbedding.closed_agree _ _ v _ (e.closed_range F.field.closed)).preimage φ.toEmb).span_le]
  refine ⟨fun _ _ X n => (iff (F.act.constants_le n)).2 ?_, fun p => (iff (F.field.perm_mem _ (F.le (Θ.mem _)))).2 ?_⟩
  · simp [τ, n, low.fix n]
  · simp only [τ.map_perm _ (F.le (Θ.mem _)), φ.map_perm, val_perm, h]; rfl

theorem IsLow.values {S : L.Sub Unit} (m : F.field S) (s : line) :
    (Continuous fun σ => ψ (F.act (σ * s) S)) ∧ ∀ σ, c.C (ψ (F.act (σ * s) S)) ∧ rk (ψ (F.act (σ * s) S)) ≤ rk S :=
  ⟨ψ.continuous (fun _ => F.act.mem _ m) ((F.act.continuous m).comp (continuous_mul_const s)), fun _ => ⟨low.const (F.act.mem _ m), by simp [m]⟩⟩

variable [MovingDivisors c] [Graphs c] (theta : ∀ z, c.A z = φ (Θ.A (line.pos z))) {y : c.Point} {s : line} (f : y.Fine)
  (point : ∀ z, y (c.A z) = ψ (Θ.A (line.pos (z * s))))
include theta f point

theorem IsLow.takes_self : ∀ᶠ π in 𝓝[>] 0, ∀ X, F.field X → Takes y (φ X) (rk X) 0 π := by
  have pure {v} (m : v ∈ givenSet F φ ψ) : ∃ σ, y.Pure v σ ∧ ∀ X : L.Sub Unit, F.field X → val v (φ X) = val v (ψ (F.act (σ * s) X)) := by
    obtain ⟨σ, e, h⟩ := pure_of_given m
    exact ⟨σ * s⁻¹, fun z => by rw [point, theta, e]; simp [add_assoc], by simpa using h⟩
  have o : IsOpen (givenSet F φ ψ) := isOpen_interior
  obtain ⟨n, pos⟩ : ∃ n : ℕ, 0 < volume ((y.graph ((Metric.ball 1 n).indicator fun _ => 1)).support ∩ givenSet F φ ψ) := by
    refine exists_measure_pos_of_not_measure_iUnion_null fun z => o.measure_ne_zero volume low.nonempty (measure_mono_null_ae ?_ z)
    filter_upwards [f.ae_unit_pos] with v u m
    obtain ⟨n, l⟩ := exists_nat_gt (dist (y.offset v) 1)
    exact mem_iUnion.2 ⟨n, mul_ne_zero (u ((pure m).imp fun _ h => ⟨trivial, h.1⟩)).ne' (by simpa using l), m⟩
  have p := IsProfile.const (Metric.isOpen_ball (x := (1 : line)) (ε := n)).measurableSet Metric.isBounded_ball zero_le_one
  generalize (Metric.ball (1 : line) n).indicator (fun _ => (1 : ℝ)) = χ at *
  rw [← setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (y.graph_nonneg p)) (f.integrable_graph p.2).integrableOn] at pos
  have mass := pos.trans_le ((setIntegral_le_integral (f.integrable_graph p.2) (y.ae_graph_nonneg p)).trans_eq (f.integral_graph p.2.1))
  filter_upwards [Ioo_mem_nhdsGT (div_pos pos mass)] with π l X x
  refine ⟨χ, _, p, mass, o.measurableSet, ((lt_div_iff₀ mass).1 l.2).le, _, (low.values x s).1, (low.values x s).2, fun v m σ u => ?_⟩
  obtain ⟨τ, u', e⟩ := pure m
  simp [u.unique u', e X x]

theorem IsLow.takes {D Y X S δ ε} (h : Controls D Y X S δ ε) (pos : 0 ≤ δ) (d : Θ.field D) (hY : F.field Y) (hX : F.field X) (hS : F.field S) :
    Takes y (φ X) (rk S) ε 1 := by
  have p := IsProfile.const (Metric.isOpen_ball (x := (1 : line)) (ε := 1)).measurableSet Metric.isBounded_ball zero_le_one
  refine ⟨_, univ, p, ?_, .univ, by rw [one_mul, setIntegral_univ, f.integral_graph p.2.1], _, (low.values hS s).1, (low.values hS s).2, fun v _ σ u => ?_⟩
  · rw [integral_indicator_const _ measurableSet_ball]
    exact smul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_ne_top) one_pos
  let τ := ψ.comp (F.act (σ * s)) fun _ _ _ => F.act.mem _
  let w : PartialRankEmbedding (Neutral (L := L')) (Fib v) := ⟨⟨fun X => val v X, val_inf v, fun f _ => val_map v f, fun f _ => val_comap v f⟩, fun _ => (val v).rk_eq _⟩
  refine h (Fib v) ⟨⟨(val v).toLax.comp φ.toLax, by simp⟩, by simp [φ.map_perm, val_perm]⟩ _
    (w.comp τ.toPartialRankEmbedding fun _ _ _ m => c.C.neutral (low.const (F.act.mem _ m)))
    (fun g _ m => ⟨F.field.perm_mem g m, by simp [w, τ.map_perm g m, val_perm]⟩) (F.le d) hY hX hS
    ((dist_eq_zero.2 (low.val_eq (fun t => ?_) d)).trans_le pos)
  have := u (line.real t)
  rw [point, theta] at this
  simpa [F.act_theta, add_assoc] using this

end Interpolation
open Interpolation

class CurveGraphs : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L .line) : c.Reg ≤ c.Alg ∧ ∃ (_ : MovingDivisors c) (_ : Graphs c), PurePlaces c

instance interpolation [ThetaIsCurve] [CurveGraphs] : Interpolation where
  out {L _ _ _ _ Θ} F θ code := by
    obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
    obtain ⟨j, keeps, -, diag⟩ := Λ.exists_ext
    obtain ⟨L', _, _, _, φ, c, keeps', swaps, theta, const⟩ := ThetaIsCurve.out (Θ.map j.weak) (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
    obtain ⟨reg, _, _, _⟩ := CurveGraphs.out c
    have low := (frequently_low Λ F code j φ @diag c theta const).and_eventually c.fine
    have above : c.Alg ≤ (φ.comp j).above Θ.field.toClass := c.alg_le (Ext.closed_above _ Θ.field.closed)
      (fun _ _ _ h => Ext.neutral_le_above _ Θ.constants_le (c.C.neutral h)) fun g z => by
        simpa [theta, Theta.map, j.map_perm, φ.map_perm] using (φ.comp j).above_self (Θ.field.perm_mem g (Θ.mem (line.pos z)))
    have copy {X : L.Sub Unit} {r ρ} : (∃ U, c.Reg U ∧ rk U ≤ r ∧ exc (φ.comp j X) U ≤ ρ) → ∃ U, Θ.field U ∧ rk U ≤ r ∧ exc X U ≤ ρ :=
      fun ⟨U, m, l, l'⟩ => ((φ.comp j).exists_near (keeps'.comp keeps) swaps (above (reg m)) X).imp fun _ h => ⟨h.1, h.2.1.trans_le l, h.2.2.1.trans_le l'⟩
    refine ⟨?_, fun ε e => ?_⟩
    · obtain ⟨π, p, h⟩ := exists_frequently (low.mono fun y ⟨⟨ψ, s, low, point⟩, f⟩ => low.takes_self theta f point)
      exact ⟨2 / π, fun X x η o => copy (interpolate (h.mono fun _ h => h X x) le_rfl (half_pos p) (half_lt_self p)
        (by field_simp; nlinarith) (by nlinarith))⟩
    obtain ⟨t, p, small, l⟩ : ∃ t > 0, t < 1 ∧ t < (1 - t) * ε :=
      ((eventually_lt_nhds one_pos).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
    exact ⟨t * ε / 2, by positivity, fun D Y X S d y x s δ o h => copy (interpolate (τ := 1 - t)
      (low.mono fun _ ⟨⟨ψ, _, low, point⟩, f⟩ => low.takes theta f point h o.le d y x s) (by positivity) (by linarith) (by linarith)
      (by nlinarith [rk_le_one S]) (by nlinarith))⟩

end GaussianFoundations.Integers
end
end

-- Motives/GaloisCurves/PrimeParts.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology Set Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] {J E : L.Place → ℝ} {ι : Type} [Finite ι] {Z : Flow}

theorem tendsTo_unique {I} (h : TendsTo I J) (k : TendsTo I E) : J =ᵐ[volume] E := by
  have m : TendsTo I (J ⊓ E) := by simpa using h.sup k
  exact ((integral_eq_iff_of_ae_le m.integrable h.integrable (.of_forall fun _ => inf_le_left)).1 (tendsto_nhds_unique m.height h.height)).symm.trans
    ((integral_eq_iff_of_ae_le m.integrable k.integrable (.of_forall fun _ => inf_le_right)).1 (tendsto_nhds_unique m.height k.height))

variable (L) in
class Saturated : Prop where
  out {J : L.Place → ℝ} : Divisible J → ∃ V, 0 ≤ V ∧ order V =ᵐ[volume] J

theorem CopiesDivisors.saturated (c : CopiesDivisors L) (s : (Neutral : Class L).HasSwaps) : Saturated L := ⟨fun {J} j => by
  wlog p : 0 ≤ J generalizing J
  · have e : J =ᵐ[volume] J ⊔ 0 := j.regular.nonneg.mono fun _ h => (max_eq_left h).symm
    exact (this (j.congr e) le_sup_right).imp fun _ h => ⟨h.1, h.2.trans e.symm⟩
  obtain ⟨L', _, φ, u, k, s', -, h⟩ := exists_divisors L
  obtain ⟨pos, deg, h, -⟩ := h J j
  obtain ⟨I, t⟩ := j.regular
  choose q e using fun n => exists_pres (I n)
  obtain ⟨V, H⟩ := c φ k (s' s) (-u J j) (α := ℕ) fun
    | 0 => ⟨Unit, ⊤, fun _ => none⟩
    | 1 => ⟨Unit ⊕ Unit, ker (.fst - .snd), Sum.elim (fun _ => none) fun _ => some 0⟩
    | n + 2 => ⟨_, (q n).X.map (.pair (1 : Mat (q n).κ (q n).κ) (q n).f), Sum.elim (fun i => some (-(q n).V i)) fun _ => none⟩
  have el {α β γ δ : Type} (f : α → γ) (g : β → γ) (F : γ → δ) : (fun i => F (Sum.elim f g i)) = Sum.elim (fun a => F (f a)) fun b => F (g b) := Sum.comp_elim ..
  have a : ddeg V = -∫ v, J v := by simpa [deg] using H 0
  have b : ddeg (V ⊓ 0) = -∫ v, J v := by
    have := H 1
    simp only [el _ _ (Option.elim · V id), el _ _ (Option.elim · (-u J j) φ.div), Hom.map_comap, Lax.map_bot, Degrees.vol_diagonal] at this
    exact this.trans (show ddeg _ = _ by simp [inf_of_le_left (neg_nonpos.2 (pos p)), deg])
  have same : GaussianFoundations.Large.Same V (V ⊓ 0) := by simp [GaussianFoundations.Large.Same, abs_of_nonneg (sub_nonneg.2 (inf_le_left : V ⊓ 0 ≤ V)), a, b]
  have n : 0 ≤ -(V ⊓ 0) := neg_nonneg.2 inf_le_right
  refine ⟨_, n, tendsTo_unique ⟨integrable_order _, .of_forall (order_nonneg _), t.cork, squeeze_zero (by simp) (fun m => ?_) t.lenMod,
    by simpa [integral_order n, b] using t.height⟩ t⟩
  have := H (m + 2)
  simp only [el _ _ (Option.elim · V id), el _ _ (Option.elim · (-u J j) φ.div)] at this
  rw [← e, lenMod_pres n, sub_le_comm]
  exact (h _).trans (this.symm.trans (GaussianFoundations.Large.Same.vol_eq (by simpa) _)).le⟩

theorem Regular.of_dominated {F : ℕ → L.Place → ℝ} (h : ∀ n, Regular (F n)) (i : Integrable J) (l : ∀ n, F n ≤ᵐ[volume] J)
    (t : ∀ᵐ v, Tendsto (F · v) atTop (𝓝 (J v))) : Regular J := by
  refine .of_tendsto h i ((h 0).nonneg.trans (l 0)) ?_
  rw [← integral_zero L.Place ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence J (fun n => (i.sub (h n).integrable).abs.1) i (fun n => ?_)
    (t.mono fun v t => by simpa using (t.const_sub (J v)).abs)
  filter_upwards [l n, (h n).nonneg] with v a b using by simpa [abs_of_nonneg (sub_nonneg.2 a)]

variable [Saturated L] (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes)

abbrev parts : MeasurableSpace L.Place where
  MeasurableSet' S := MeasurableSet S ∧ Divisible (S.indicator (order (D.div p)))
  measurableSet_empty := ⟨.empty, by rw [indicator_empty]; exact .zero⟩
  measurableSet_compl S h := by
    obtain ⟨V, n, e⟩ := Saturated.out h.2
    have d := D.div_nonneg p
    have q := sub_nonneg.2 (inf_le_left : D.div p ⊓ V ≤ _)
    refine ⟨h.1.compl, (divisible_order q).congr ?_⟩
    filter_upwards [e, order_inf d n, order_add q (le_inf d n)] with v a b c
    rw [sub_add_cancel, b, a, min_eq_right (indicator_le_self' (s := S) (fun v _ => order_nonneg (D.div p) v) v)] at c
    rw [indicator_compl, Pi.sub_apply]; linarith
  measurableSet_iUnion S h := by
    have m := MeasurableSet.iUnion fun n => (h n).1
    refine ⟨m, fun c q => .of_dominated (F := partialSups fun n => c • (S n).indicator (order (D.div p))) (fun n => ?_)
      (((integrable_order _).indicator m).smul c) (fun n => .of_forall ?_) (.of_forall fun v => ?_)⟩
    · exact Finset.sup'_induction Finset.nonempty_Iic _ (fun _ a _ b => a.sup b) fun n _ => (h n).2 c q
    all_goals have le n : partialSups (fun n => c • (S n).indicator (order (D.div p))) n ≤ c • (⋃ n, S n).indicator (order (D.div p)) :=
      partialSups_le _ _ _ fun k _ => smul_le_smul_of_nonneg_left (indicator_le_indicator_of_subset (subset_iUnion S k) (order_nonneg _)) q
    · exact le n
    obtain ⟨k, e⟩ : ∃ k, (⋃ n, S n).indicator (order (D.div p)) v = (S k).indicator (order (D.div p)) v := by
      by_cases! e : ∃ k, v ∈ S k
      exacts [e.imp fun k h => by simp [h, e], by simp [e]]
    exact tendsto_atTop_of_eventually_const (i₀ := k) fun n l => (le n v).antisymm
      ((congrArg (c * ·) e).trans_le (le_partialSups_of_le (fun n => c • (S n).indicator (order (D.div p))) l v))

variable {D p} in
theorem parts_congr {S T : Set L.Place} (h : MeasurableSet[parts D p] S) (m : MeasurableSet T) (e : S =ᵐ[placesOver D p] T) : MeasurableSet[parts D p] T := by
  refine ⟨m, h.2.congr (((ae_withDensity_iff (measurable_order _).ennreal_ofReal).1 e.mem_iff).mono fun v h => ?_)⟩
  classical
  obtain z | z := (order_nonneg (D.div p) v).eq_or_lt
  exacts [by simp [indicator, ← z], if_congr (h (by simpa)) rfl rfl]

theorem parts_tail (F : L.Sheaf ι) : Measurable[parts D p] (share F) := by
  have lt {t} (l : sheafCorank F < t) : MeasurableSet[parts D p] {v | t < share F v} := by
    have m : MeasurableSet {v | t < share F v} := measurableSet_lt measurable_const (continuous_share F).measurable
    refine ⟨m, fun c q => ?_⟩
    have e : ∀ᵐ v, (c • {v | t < share F v}.indicator (order (D.div p))) v = if 0 < quantile F t v then c * order (D.div p) v else 0 := by
      filter_upwards [ae_tail_zero F, ae_lt_quantile_iff F] with v a b using by simp [indicator, b t l 0 le_rfl, a]
    refine .of_dominated (fun n => (divisible_order (D.div_nonneg p) c q).inf ((regular_quantile l).nsmul n)) (((integrable_order _).indicator m).smul c)
      (fun n => e.mono fun v e => ?_) (e.mono fun v e => ?_) <;> rw [e] <;> obtain z | z := (quantile_nonneg F t v).eq_or_lt
    · simp [← z]
    · simp [z]
    · simp [← z, mul_nonneg q (order_nonneg _ v)]
    · exact tendsto_nhds_of_eventually_eq (((tendsto_natCast_atTop_atTop.atTop_mul_const z).eventually_ge_atTop (c * order (D.div p) v)).mono (by simp [z]))
  refine measurable_of_Ioi fun t => ?_
  obtain l | l := lt_or_ge t (sheafCorank F)
  · rw [eq_univ_of_forall (s := share F ⁻¹' Ioi t) fun v => l.trans_le (cork_le_share_apply F v)]; exact .univ
  convert MeasurableSet.iUnion fun q : {q : ℚ // t < q} => lt (l.trans_lt q.2)
  ext v; simpa using ⟨exists_rat_btwn, fun ⟨_, a, b⟩ => a.trans b⟩

theorem parts_dist (X Y : L.Sub ι) : Measurable[parts D p] fun v : L.Place => dist (val v X) (val v Y) := by
  obtain ⟨B, b, t⟩ := mem_closure_iff_seq_limit.1 (Degrees.dense.prod Degrees.dense (X, Y))
  refine @measurable_of_tendsto_metrizable _ _ (parts D p) _ _ _ _ (fun n v => dist (val v (B n).1) (val v (B n).2)) _ (fun n => ?_)
    (tendsto_pi_nhds.2 fun v => .dist (((val v).continuous.tendsto X).comp t.fst_nhds) (((val v).continuous.tendsto Y).comp t.snd_nhds))
  convert (((parts_tail D p (sheaf (B n).1 ⊔ sheaf (B n).2)).const_sub (Nat.card ι)).const_mul 2).sub_const (rk (B n).1 + rk (B n).2) using 2
  rw [share_sup _ (b n).1 (b n).2]; ring

theorem parts_iUnion {I : Type*} [Nonempty I] {U : I → Set L.Place} (o : ∀ i, IsOpen (U i)) (m : ∀ i, MeasurableSet[parts D p] (U i)) :
    MeasurableSet[parts D p] (⋃ i, U i) := by
  classical
  obtain ⟨S, s, c, h⟩ := (placesOver D p).exists_ae_subset_biUnion_countable (C := range U) (forall_mem_range.2 fun i => (m i).1)
  have k : MeasurableSet[parts D p] (⋃₀ S) := .sUnion c fun _ t => by obtain ⟨i, rfl⟩ := s t; exact m i
  refine parts_congr k (isOpen_iUnion o).measurableSet (ae_eq_of_subset_of_measure_ge (sUnion_mono s) ?_ k.1.nullMeasurableSet (measure_ne_top _ _))
  rw [iUnion_eq_iUnion_finset]
  exact placesOver_iUnion_le D p (U := fun t : Finset I => ⋃ i ∈ t, U i) (fun _ => isOpen_biUnion fun i _ => o i) (Monotone.directed_le fun _ _ l => biUnion_subset_biUnion_left l) fun t =>
    measure_mono_ae (((eventually_all_finset t).2 fun i _ => h _ ⟨i, rfl⟩).mono fun v h m => let ⟨i, a, b⟩ := mem_iUnion₂.1 m; h i a b)

theorem parts_periods {F : Galois.SubField L} (ρ : Acts Z F) {S : Set Z} (s : IsCompact S) : MeasurableSet[parts D p] {v | ∃ u ∈ S, u ∈ ρ.periods v} := by
  have one {ι : Type} [Finite ι] {B : L.Sub ι} (b : F B) : MeasurableSet[parts D p] {v : L.Place | ∃ u ∈ S, val v (ρ u B) = val v B} := by
    obtain ⟨C, l, c, d⟩ := s.isSeparable.exists_countable_dense_subset
    convert MeasurableSet.iInter fun q : {q : ℚ // (0 : ℝ) < q} => .biUnion c fun u _ => parts_dist D p (ρ u B) B (measurableSet_Iio (a := (q.1 : ℝ))) using 1
    ext v
    have k : Continuous fun u => dist (val v (ρ u B)) (val v B) := ((val v).continuous.comp (ρ.continuous b)).dist continuous_const
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    refine ⟨fun ⟨u, m, e⟩ q => (mem_closure_iff.1 (d m) _ (isOpen_lt k (continuous_const (y := (q.1 : ℝ)))) (by simpa [e] using q.2)).imp fun _ => And.symm, fun h => ?_⟩
    by_contra! n
    obtain ⟨a, a0, n⟩ := s.exists_forall_le' k.continuousOn fun u m => dist_pos.2 (n u m)
    obtain ⟨q, q0, q1⟩ := exists_rat_btwn a0
    obtain ⟨u, m, h⟩ := h ⟨q, q0⟩
    exact (n u (l m)).not_gt (lt_trans h q1)
  let I := Σ n, {B : L.Sub (Fin n) // F B}
  have mem (t : Finset I) : F (sigma fun i : t => i.1.2.1) := F.sigma fun i => i.1.2.2
  have iff (t : Finset I) (v : L.Place) u : val v (ρ u (sigma fun i : t => i.1.2.1)) = val v (sigma fun i : t => i.1.2.1) → ∀ i ∈ t, val v (ρ u i.2.1) = val v i.2.1 := by
    rw [PHom.map_sigma _ fun i : t => i.1.2.2, Lax.map_sigma, Lax.map_sigma, ← dist_eq_zero, dist_sigma, Finset.sum_eq_zero_iff_of_nonneg (by simp)]
    exact fun h i m => dist_eq_zero.1 (h ⟨i, m⟩ (by simp))
  convert (parts_iUnion D p (fun t => (isClosed_exists_val s (ρ.continuous (mem t)) (sigma fun i : t => i.1.2.1)).isOpen_compl) fun t => (one (mem t)).compl).compl using 1
  ext v
  simp only [compl_iUnion, compl_compl, mem_iInter]
  refine ⟨fun ⟨u, m, h⟩ t => ⟨u, m, h _ _ (mem t)⟩, fun h => ?_⟩
  obtain ⟨u, m, h⟩ := s.inter_iInter_nonempty (fun i : I => {u | val v (ρ u i.2.1) = val v i.2.1})
    (fun i => isClosed_eq ((val v).continuous.comp (ρ.continuous i.2.2)) continuous_const) fun t => (h t).imp fun u h => ⟨h.1, mem_iInter₂.2 (iff t v u h.2)⟩
  refine ⟨u, m, fun ι _ B b => ?_⟩
  have : val v (ρ u (B.reindex (Finite.equivFin ι))) = val v (B.reindex _) := mem_iInter.1 h ⟨_, _, F.reindex b⟩
  rwa [PHom.map_reindex _ _ b, Lax.map_reindex, Lax.map_reindex, ← dist_eq_zero, dist_reindex, dist_eq_zero] at this

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/NumberFields/Embedding/ChargedBits.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open Equiv Finsupp Lin.Sub Statement TestsBoundedBy
variable {L : Lin} [World L] {C : ℝ}

theorem mem_of_indep {ι : Type} [Finite ι] {G : Graph L} {a} {X : L.Sub ι} (g : IsGraph G a) (h : Indep G X) {x} (m : x ∈ X) : (fun i => a (x i)) ∈ X := by
  obtain ⟨y, k, e⟩ := (map_tens h .fst).le (show (fun p => x p.2) ∈ _ from mem_tens.2 ⟨by simp [g.map_fst], fun _ => m⟩)
  convert (mem_tens.1 k).2 (.inr ()) using 2 with i
  rw [← (g _).1 ((mem_tens.1 k).1 i)]
  simpa using congr(a ($e ((), i))).symm

variable (L) in
structure Raw extends Steps L where
  gate : Perm (Site → Bool) → AddMonoid.End L.M
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  graph : Perm (Site → Bool) → Graph L
  isGraph (γ) : IsGraph (graph γ) (gate γ)
  const_graph {I : Finset Site} {γ} : IsGate ↑I γ → On I (graph γ) ∧ Neutral (graph γ)
  perm_graph {I : Finset Site} {γ δ} (g : Perm Site) : IsGate ↑I γ → (∀ x, δ x ∘ g = γ (x ∘ g)) → perm g (graph γ) = graph δ
  perm_Y (g : Perm Site) (ξ t) : perm g (Y ξ t) = Y (ξ.equivMapDomain g) t
  graph_gate_sends_self {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → Sends (graph γ) (Y ξ t) (Y ξ t)
  move_Y {I : Finset Site} {g : Perm Site} (ξ t) : (∀ s ∉ I, g s = s) → Sends (graph (bits g)) (Y ξ t) (Y (ξ.equivMapDomain g) t)

theorem Raw.exists_bits (S : Raw L) : ∃ (B : BitPermutationGraphs L) (C : ℝ), ∀ ξ, HasKurtosisBound C (B.q ξ) := by
  obtain ⟨v, p, pair⟩ := S.exists_pair
  have move (g : Perm Site) (ξ : Site →₀ ℝ) : (√v)⁻¹ • ξ.equivMapDomain g = ((√v)⁻¹ • ξ).equivMapDomain g := by ext; rfl
  have maps {I : Finset Site} {γ ξ η} (h : IsGate ↑I γ) (k : ∀ t, Sends (S.graph γ) (S.Y ξ t) (S.Y η t))
      (r : ∀ t, rk (S.Y η t) ≤ rk (S.Y ξ t)) t : ∀ x ∈ S.flag ξ t, (fun i => S.gate γ (x i)) ∈ S.flag η t :=
    have h' := isGate_inv h
    let u : Auto L := ⟨⟨_, _, S.isGraph γ, (S.const_graph h).2⟩, ⟨_, _, S.isGraph γ⁻¹, (S.const_graph h').2⟩,
      Subtype.ext (by simp [← S.gate_mul h h', S.gate_one]), Subtype.ext (by simp [← S.gate_mul h' h, S.gate_one])⟩
    u.emb_le.1 (S.emb_flag _ (fun t => u.emb_eq ((S.isGraph γ).sends.1 (k t)) (r t)) t).le
  exact ⟨{ S with
    mem_graph := S.isGraph
    gatePreservesOfSupportedCompl h o _ := mem_of_indep (S.isGraph _) ⟨_, (S.const_graph h).1, o⟩
    q ξ := S.flag ((√v)⁻¹ • ξ)
    const_q ξ t := ⟨On.mono (S.on_flag _ t) (Finset.coe_subset.2 support_smul), S.neutral_flag _ t⟩
    perm_q g ξ := S.emb_flag _ fun t => by rw [move, S.perm_Y]
    q_add ξ η := by rw [smul_add, S.additive]
    mean_q _ := S.mean_flag _
    pair_q ξ η := by
      rw [pair, sum_smul_index (by simp), mul_sum]
      exact sum_congr fun s _ => by have := Real.sqrt_pos.2 p; simp only [Finsupp.smul_apply, smul_eq_mul]; field_simp; rw [Real.sq_sqrt p.le]
    gate_q t h k := maps h (S.graph_gate_sends_self · h fun a i b j => by simp [k a i b j]) (fun _ => le_rfl) t
    move_q {I g γ} ξ t h k := by
      obtain rfl : bits g = γ := Equiv.ext fun x => (g.comp_symm_eq _ _).2 (k x).symm
      rw [move]
      exact maps (isGate_bits h) (S.move_Y _ · h) (fun t => by simp [← S.perm_Y]) t }, S.exists_hasKurtosisBound.imp fun _ h _ => h _⟩

def Raw.ofAction {K : Type} [Field K] [NumberField K] {Γ : Rules} (ρ : Action Γ L) (O : Operators K Γ) (S : Steps L)
    (e : S.Y = fun ξ t => ρ.fixed (O.e ξ t)) : Raw L where
  toSteps := S
  gate γ := ρ.op (O.gate γ)
  gate_one := by simp [O.gate_one]
  gate_mul h h' := by simp [O.gate_mul h h']
  graph γ := ρ.graph (O.gate γ)
  isGraph _ := ρ.isGraph _
  const_graph h := ⟨ρ.on_graph (O.const_gate h).1, ρ.neutral (O.const_gate h)⟩
  perm_graph := ρ.perm_graph O
  perm_Y := by rw [e]; exact ρ.perm_fixed O
  graph_gate_sends_self t h k := by rw [e]; exact (ρ.isGraph _).sends.2 (ρ.maps_fixed (O.gateAbsorption t h k))
  move_Y {I _} _ t h := by rw [e]; exact (ρ.isGraph _).sends.2 (ρ.maps_fixed (O.move_e t ⟨I, h⟩ (by simp)))

theorem exists_chargedBits_fourthMomentBound [h : FirstChargedBitModelsExist] (K : Type) [Field K] [NumberField K] :
    ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L), (Neutral : Class L).HasSwaps ∧ ∃ (B : BitPermutationGraphs L) (C : ℝ), ∀ ξ, HasKurtosisBound C (B.q ξ) := by
  obtain ⟨_, _, _, _, ⟨W⟩⟩ := h.out K
  obtain ⟨Γ, O, A, good, err, lt⟩ := exists_operators W
  obtain ⟨L, _, ρ, c, sum, le⟩ := exists_tensorDegreeStructure_hasSum_le A good err O.hasUnits
  obtain ⟨S, e⟩ := ρ.exists_steps O sum (le.trans_lt lt)
  exact ⟨L, ‹_›, ρ.large O, ρ.hasSwaps O _ fun _ => id, (Raw.ofAction ρ O S e).exists_bits⟩

theorem sends_bits (B : BitPermutationGraphs L) {I : Finset Site} {g : Perm Site} (ξ t) (h : ∀ s ∉ I, g s = s) :
    ∀ x ∈ B.q ξ t, (fun i => B.gate (bits g) (x i)) ∈ B.q (ξ.equivMapDomain g) t := B.move_q ξ t h fun x => by ext; simp

theorem hasCharges (B : BitPermutationGraphs L) (kurt : ∀ ξ, HasKurtosisBound C (B.q ξ)) : Theta.Marks.HasCharges L C := fun β _ site inj => by
  classical
  obtain ⟨w, w₁, w₀⟩ := exists_wide inj
  obtain ⟨f, f₁, f₀⟩ : ∃ f : (β → ℝ) → Site →₀ ℝ, (∀ ξ b, f ξ (site b) = ξ b) ∧ ∀ ξ, ∀ s ∉ Set.range site, f ξ s = 0 :=
    ⟨fun ξ => mapDomain site (equivFunOnFinite.symm ξ), fun _ => mapDomain_apply_of_injective inj _, fun _ => mapDomain_of_notMem_range _⟩
  have wide {I γ} (h : IsGate I γ) : IsGate ↑(site '' I).toFinset (w γ) := by
    rw [Set.coe_toFinset]
    refine ⟨fun x s m => ?_, fun x y e => Set.forall_mem_image.2 fun b m => by rw [w₁, w₁]; exact h.reads _ _ (fun a m => e _ ⟨a, m, rfl⟩) b m⟩
    obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [(w₁ ..).trans (h.writes _ _ fun i => m ⟨b, i, rfl⟩), w₀ _ _ _ n]
  have all γ := wide (I := .univ) (γ := γ) ⟨by simp, fun x y e b _ => by rw [show x = y from funext (e · trivial)]⟩
  let u : Perm (β → Bool) →* Auto L := MonoidHom.toHomUnits ⟨⟨fun γ => ⟨B.gate (w γ), _, B.mem_graph _, (B.const_graph (all γ)).2⟩,
    Subtype.ext (by simp [B.gate_one])⟩, fun γ δ => Subtype.ext (by simp [B.gate_mul (all γ) (all δ)])⟩
  have dot ξ η : (B.q (f ξ)).pair (B.q (f η)) = ∑ b, ξ b * η b := by
    rw [B.pair_q, sum_of_support_subset _ (s := Finset.univ.image site) (fun s m => by simpa using not_imp_comm.1 (f₀ ξ s) (mem_support_iff.1 m)) _ (by simp),
      Finset.sum_image inj.injOn]
    simp only [f₁]
  exact ⟨{
    gate γ := (u γ).emb
    gate_one X := by rw [u.map_one, Auto.emb_one]
    gate_mul γ δ X := by rw [map_mul, Auto.emb_mul]
    isBundle_gate γ _ := (u γ).isBundle_emb
    height_gate γ _ h := by simpa using (u γ).deg_emb 0 h
    gate_fix h o := Auto.emb_eq _ (B.gatePreservesOfSupportedCompl (wide h) (by rwa [Set.coe_toFinset])) le_rfl
    on_gate h l := Auto.class_emb _ ⟨_, B.mem_graph _, On.mono (B.const_graph (wide h)).1 (by rwa [Set.coe_toFinset])⟩
    q ξ := B.q (f ξ)
    on_q ξ t := On.mono (B.const_q _ t).1 fun s m => by
      obtain ⟨b, rfl⟩ := not_imp_comm.1 (f₀ ξ s) (mem_support_iff.1 m); exact ⟨b, fun z => by simp [f₁, z] at m, rfl⟩
    isBundle_family _ t := (B.const_q _ t).2.1
    ht_q _ t := (B.const_q _ t).2.2
    mean_q _ := B.mean_q _
    pair_q := dot
    integrable_q _ := (kurt _).1
    fourth_q ξ := (kurt _).2.trans_eq (by rw [← Flag.pair_self, dot]; simp only [sq])
    gate_q t h k := Auto.emb_eq _ (B.gate_q t (wide h) (by simpa only [Set.mem_toFinset, Set.forall_mem_image, f₁])) le_rfl
    move_q {γ} σ ξ t h := by
      obtain ⟨τ, a, b⟩ : ∃ τ : Perm Site, (∀ b, τ (site b) = site (σ b)) ∧ ∀ s ∉ Set.range site, τ s = s :=
        ⟨σ.viaEmbedding ⟨site, inj⟩, σ.viaEmbedding_apply ⟨site, inj⟩, σ.viaEmbedding_apply_of_notMem ⟨site, inj⟩⟩
      have e : bits τ.symm = w γ := by
        ext x s; show x (τ s) = _; obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [by simp [a, w₁, h], by simp [b s n, w₀ _ _ s n]]
      have e' : f (ξ ∘ σ) = (f ξ).equivMapDomain τ.symm := by
        ext s; obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [by simp [a, f₁], by simp [b s n, f₀ _ s n]]
      have := sends_bits B (I := (Set.range site).toFinset) (g := τ.symm) (f ξ) t fun s m => τ.symm_apply_eq.2 (b s (by simpa using m)).symm
      rw [e] at this; rw [e']
      exact Auto.emb_eq _ this (by simp [← B.perm_q]) }⟩

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
end
end

-- Motives/NumberFields/Embedding/GroupedBits.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open Equiv Finsupp Lin.Sub Statement TestsBoundedBy MeasureTheory
open GaussianFoundations.Flag (joint_eq_prod pair_eq_mul integral_law_add)
variable {L : Lin} [World L] {C : ℝ} {ι κ : Type} [Finite ι] [Fintype κ] (e : Site ≃ Site × κ)

theorem fourth_add {y z : Flag (L.Sub Unit)} (h : HasKurtosisBound C y) (h' : HasKurtosisBound C z) (m : y.mean = 0) (m' : z.mean = 0)
    (i : ∀ s t, rk (y s ⊓ z t) = rk (y s) * rk (z t)) :
    ∫ x, x ^ 4 ∂(y + z).law = ∫ x, x ^ 4 ∂y.law + ∫ x, x ^ 4 ∂z.law + 6 * ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
  have p {y : Flag (L.Sub Unit)} (h : HasKurtosisBound C y) {k} (l : k ≤ 4) : Integrable (fun x => x ^ k) y.law := (integrable_norm_iff (by fun_prop)).1 <| by
    simpa using integrable_norm_pow_of_le (f := fun x : ℝ => x) (by fun_prop) l (by simpa using h.1.norm)
  rw [integral_law_add y z _, joint_eq_prod i]
  simp only [add_pow _ _ 4]
  rw [integral_finsetSum _ fun k m => ((p h (Finset.mem_range_succ_iff.1 m)).mul_prod (p h' (Nat.sub_le 4 k))).mul_const (Nat.choose 4 k : ℝ)]
  simp only [integral_mul_const, fun k => integral_prod_mul (μ := y.law) (ν := z.law) (fun x => x ^ k) fun x => x ^ (4 - k)]
  rw [Flag.mean] at m m'
  simp [Finset.sum_range_succ, m, m', ← norm_sq_eq, Nat.choose]; ring

theorem fourth_le (B : BitPermutationGraphs L) (k : ∀ ξ, HasKurtosisBound C (B.q ξ)) (ξ) :
    ∫ x, x ^ 4 ∂(B.q ξ).law ≤ 3 * (‖B.q ξ‖ ^ 2) ^ 2 + C * ξ.sum fun _ x => x ^ 4 := by
  induction ξ using Finsupp.induction with
  | zero => simpa [← Flag.pair_self, B.pair_q] using (k 0).2
  | single_add b c ξ m z h =>
    have i s t := (On.indep (B.const_q (single b c) s).1 (B.const_q ξ t).1 (by simpa [support_single _ z] using m)).rk_inf
    have n : ‖B.q (single b c)‖ ^ 2 = c * c := by simp [← Flag.pair_self, B.pair_q]
    have := (k (single b c)).2
    rw [B.q_add, fourth_add (k _) (k _) (B.mean_q _) (B.mean_q _) i, Flag.norm_add_sq, pair_eq_mul i, B.mean_q,
      sum_add_index_of_disjoint (by simpa [support_single _ z] using m), sum_single_index (by simp)]
    rw [n] at this ⊢; linear_combination h + this + 3 * sq_nonneg (c * c)

def Regroup (L : Lin) (_ : Site ≃ Site × κ) : Lin := L

def inner : Perm Site →* Perm Site := .mk' (fun g => e.symm.permCongr (g.prodCongr (.refl κ))) fun _ _ => by ext; simp [Prod.map]

omit [Fintype κ] in
@[simp] theorem inner_apply (g u) : inner e g u = e.symm (g (e u).1, (e u).2) := rfl
omit [Fintype κ] in
@[simp] theorem inner_symm_apply (g u) : (inner e g).symm u = e.symm (g.symm (e u).1, (e u).2) := rfl

omit [Fintype κ] in
theorem inner_fix {g : Perm Site} {u} (h : g (e u).1 = (e u).1) : inner e g u = u := by simp [h]

instance : Sited (Regroup L e) where
  toRanked := (inferInstance : Ranked L)
  perm g := perm (L := L) (inner e g)
  perm_one X := by rw [map_one (inner e)]; exact perm_one (L := L) X
  perm_mul g h X := by rw [map_mul (inner e)]; exact perm_mul (L := L) _ _ X
  exists_fixed X := let ⟨_, c, o⟩ := exists_on (L := L) X
    ⟨_, c.image fun u => (e u).1, fun _ h => On.fixed (L := L) o fun u m => inner_fix e (h _ ⟨u, m, rfl⟩)⟩

omit [Fintype κ] in
theorem on_regroup {S : Set Site} (X : L.Sub ι) : On (L := Regroup L e) S X ↔ On {u | (e u).1 ∈ S} X := by
  refine ⟨fun ⟨T, l, c, h⟩ => ?_, fun ⟨T, l, c, h⟩ => ⟨_, Set.image_subset_iff.2 l, c.image fun u => (e u).1,
    fun _ k => h _ fun u m => inner_fix e (k _ ⟨u, m, rfl⟩)⟩⟩
  obtain ⟨A, a, o⟩ := exists_on X
  replace a := a.image fun u => (e u).1
  obtain ⟨g, fix, d⟩ := exists_copy c (a.mono Set.sdiff_subset) a Set.disjoint_sdiff_right
  have o' := On.image o (inner e g)
  rw [show perm (inner e g) X = X from h g fix] at o'
  refine On.mono (On.inter o o') ?_
  rintro _ ⟨m, u, k, rfl⟩
  by_cases t : (e u).1 ∈ T
  · rw [inner_fix e (fix _ t)]; exact l t
  · exact (Set.disjoint_left.1 d ⟨_, m, rfl⟩ ⟨_, ⟨⟨u, k, rfl⟩, t⟩, by simp⟩).elim

instance : World (Regroup L e) where
  toSited := inferInstance
  rk_tens x y := Tensor.rk_tens (L := L) ((on_regroup e _).1 x) ((on_regroup e _).1 y)
  complete := Complete.complete (L := L)
  toDegrees := (inferInstance : Degrees L)
  bdl_perm g := Invariant.bdl_perm (L := L) (inner e g)
  ht_perm g := ht_perm (L := L) (inner e g)
  vol_perm g := vol_perm (L := L) (inner e g)
  exists_packing := World.exists_packing (L := L)
  deg_tens D E _ _ _ x y := World.deg_tens (L := L) D E ((on_regroup e _).1 x) ((on_regroup e _).1 y)
  slopes_tens D E _ _ _ _ _ a b c d :=
    World.slopes_tens (L := L) D E ((on_regroup e _).1 a) ((on_regroup e _).1 b) ((on_regroup e _).1 c) ((on_regroup e _).1 d)

theorem hasSwaps_regroup (h : (Neutral : Class L).HasSwaps) : (Neutral : Class (Regroup L e)).HasSwaps := fun g R c fix _ _ X ε p =>
  let ⟨θ, G, Y, n, o, k⟩ := h (inner e g) {u | (e u).1 ∈ R} (((c.prod Set.countable_univ).preimage e.injective).mono fun _ => by simp)
    (fun _ m => inner_fix e (fix _ m)) X ε p
  ⟨θ, G, Y, n, (on_regroup e _).2 o, k⟩

def parallel : Perm (Site → Bool) →* Perm (Site → Bool) := MonoidHom.toHomPerm
  ⟨⟨fun γ x u => γ (fun s => x (e.symm (s, (e u).2))) (e u).1, by funext x u; exact congrArg x (e.symm_apply_apply u)⟩,
    fun γ δ => by funext x u; show _ = γ (fun s => δ _ _) _; simp⟩

omit [Fintype κ] in
@[simp] theorem parallel_apply (γ x u) : parallel e γ x u = γ (fun s => x (e.symm (s, (e u).2))) (e u).1 := rfl

def copies (I : Finset Site) : Finset Site := (I ×ˢ .univ).map e.symm.toEmbedding

@[simp] theorem mem_copies {I u} : u ∈ copies e I ↔ (e u).1 ∈ I := by simp [copies]

theorem on_copies {I : Finset Site} {X : L.Sub ι} (h : On (copies e I) X) : On (L := Regroup L e) I X :=
  (on_regroup e X).2 (On.mono h fun _ => (mem_copies e).1)

theorem isGate_copies_parallel {I : Finset Site} {γ} (h : IsGate ↑I γ) : IsGate ↑(copies e I) (parallel e γ) :=
  ⟨fun x u m => by simp [h.writes _ (e u).1 (by simpa using m)], fun x y k u m => h.reads _ _ (fun s i => k _ (by simpa)) _ (by simpa using m)⟩

variable [Nonempty κ]

def spread (ξ : Site →₀ ℝ) : Site →₀ ℝ := ⟨copies e ξ.support, fun u => ξ (e u).1 / √(Fintype.card κ), by simp⟩

@[simp] theorem spread_apply (ξ u) : spread e ξ u = ξ (e u).1 / √(Fintype.card κ) := rfl

theorem spread_move (ξ : Site →₀ ℝ) (g : Perm Site) : spread e (ξ.equivMapDomain g) = (spread e ξ).equivMapDomain (inner e g) := by ext; simp

theorem sum_spread (ξ : Site →₀ ℝ) (f : Site → ℝ → ℝ) :
    ((spread e ξ).sum fun u => f (e u).1) = ξ.sum fun s x => Fintype.card κ * f s (x / √(Fintype.card κ)) := by
  simp [Finsupp.sum, spread, copies, Finset.sum_product]

def regroup (B : BitPermutationGraphs L) : BitPermutationGraphs (Regroup L e) where
  gate γ := B.gate (parallel e γ)
  gate_one := by rw [(parallel e).map_one]; exact B.gate_one
  gate_mul h h' := by rw [map_mul]; exact B.gate_mul (isGate_copies_parallel e h) (isGate_copies_parallel e h')
  graph γ := B.graph (parallel e γ)
  mem_graph _ := B.mem_graph _
  const_graph h := (B.const_graph (isGate_copies_parallel e h)).imp_left (on_copies e)
  gatePreservesOfSupportedCompl h o := B.gatePreservesOfSupportedCompl (isGate_copies_parallel e h) (On.mono ((on_regroup e _).1 o) fun _ => by simp)
  perm_graph {I γ δ} g h k := B.perm_graph (inner e g) (isGate_copies_parallel e h) fun x => funext fun u => by
    simpa [Function.comp_def] using congrFun (k fun s => x (e.symm (s, (e u).2))) (e u).1
  q ξ := B.q (spread e ξ)
  const_q ξ t := (B.const_q (spread e ξ) t).imp_left (on_copies e)
  perm_q g ξ t := by rw [spread_move]; exact B.perm_q ..
  q_add ξ η := (congrArg B.q (by ext; simp [add_div])).trans (B.q_add (spread e ξ) (spread e η))
  mean_q _ := B.mean_q _
  pair_q ξ η := (B.pair_q _ _).trans ((sum_spread e ξ fun s x => x * (η s / √(Fintype.card κ))).trans
    (sum_congr fun _ _ => by simp [div_mul_div_comm, mul_div_cancel₀]))
  gate_q t h k := B.gate_q t (isGate_copies_parallel e h) fun a i b j => congrArg (· / _) (k _ ((mem_copies e).1 i) _ ((mem_copies e).1 j))
  move_q {I g γ} ξ t h k := by
    rw [spread_move]
    exact B.move_q (I := copies e I) _ t (fun u m => inner_fix e (h _ (by simpa using m))) fun x => funext fun u => by
      simpa using congrFun (k fun s => x (e.symm (s, (e u).2))) (e u).1

theorem hasKurtosisBound_spread (B : BitPermutationGraphs L) (k : ∀ ξ, HasKurtosisBound C (B.q ξ)) (l : C ≤ Fintype.card κ) (ξ) : HasKurtosisBound 4 (B.q (spread e ξ)) := by
  refine ⟨(k _).1, (fourth_le B k _).trans ?_⟩
  have p : (0 : ℝ) < Fintype.card κ := by positivity
  suffices C * ((spread e ξ).sum fun _ x => x ^ 4) ≤ (‖B.q (spread e ξ)‖ ^ 2) ^ 2 by linarith
  rw [← Flag.pair_self, show (B.q (spread e ξ)).pair (B.q (spread e ξ)) = _ from (regroup e B).pair_q ξ ξ, sum_spread e ξ fun _ x => x ^ 4, mul_sum]
  refine (Finset.sum_le_sum fun s _ => ?_).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => mul_self_nonneg _)
  dsimp only
  grw [l, div_pow, pow_mul (√_) 2 2, Real.sq_sqrt p.le]; apply le_of_eq; field

theorem exists_uniform [FirstChargedBitModelsExist] (K : Type) [Field K] [NumberField K] :
    ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (B : BitPermutationGraphs L), (Neutral : Class L).HasSwaps ∧ ∀ ξ, HasKurtosisBound 4 (B.q ξ) := by
  obtain ⟨L, _, 𝓜, swaps, B, C, k⟩ := exists_chargedBits_fourthMomentBound K
  obtain ⟨n, l⟩ := exists_nat_ge C
  obtain ⟨e⟩ : Nonempty (Site ≃ Site × Fin (n + 1)) := Cardinal.eq.1 <| by
    rw [← Cardinal.mul_def, Cardinal.mul_eq_left (Cardinal.aleph0_le_mk _) (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)) (Cardinal.mk_ne_zero _)]
  exact ⟨Regroup L e, inferInstance, ⟨𝓜.toPrimeDivisors, (e 𝓜.site).1, 𝓜.act, 𝓜.graph, 𝓜.mem_graph,
    fun a => (on_regroup e _).2 (On.mono (𝓜.on_graph a) (by simp)), 𝓜.bdl_graph, 𝓜.act_congr, 𝓜.deg_graph⟩,
    regroup e B, hasSwaps_regroup e swaps, hasKurtosisBound_spread e B k (l.trans (by simp))⟩

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
end
end

-- Motives/NumberFields/Embedding/Limit.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open Equiv Finsupp Lin.Sub Statement TestsBoundedBy Filter Topology MeasureTheory

section
variable {L : Lin} {G H : Graph L} {a b : AddMonoid.End L.M}

theorem eq_of_isGraph (g : IsGraph G a) (h : IsGraph G b) : a = b :=
  AddMonoidHom.ext fun u => (g (Sum.elim (fun _ => u) fun _ => b u)).1 ((h _).2 rfl)

theorem isGraph_one : IsGraph (ker (.fst - .snd) : Graph L) 1 := fun x => by simp [funext_iff, Unique.forall_iff, sub_eq_zero]

variable [World L] {C : ℝ} (B : BitPermutationGraphs L)

theorem q_smul {c : ℝ} (p : 0 ≤ c) (ξ) : B.q (c • ξ) = c • B.q ξ := by
  rw [← Flag.d2_eq_zero, ← sq_eq_zero_iff, Flag.d2_sq]
  simp only [← Flag.pair_self, Flag.pair_smul_right _ _ p, Flag.pair_comm (c • B.q ξ) (B.q ξ), B.pair_q]
  rw [sum_smul_index (by simp), sum_smul_index (by simp)]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ c, ← mul_sum]; ring

theorem sum_tail_le {y : Flag (L.Sub Unit)} (k : HasKurtosisBound C y) (one : y.pair y = 1) (N) : ∑ k ∈ Finset.range N, (1 - rk (y (-√√k))) ≤ C + 1 := by
  have e t : 1 - rk (y t) = ∫ x, (Set.Iio t).indicator 1 x ∂y.law := by
    rw [integral_indicator_one measurableSet_Iio, ← Set.compl_Ici, measureReal_compl measurableSet_Ici]; simp
  have i t : Integrable ((Set.Iio t).indicator (1 : ℝ → ℝ)) y.law := (integrable_const 1).indicator measurableSet_Iio
  simp only [e]; rw [← integral_finsetSum _ fun _ _ => i _]
  refine (integral_mono (integrable_finsetSum _ fun _ _ => i _) (k.1.fun_add (integrable_const 1)) fun x => ?_).trans ?_
  · simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    refine le_trans (Nat.cast_le.2 ((Finset.card_le_card fun k m => ?_).trans_eq (Finset.card_range _))) (Nat.ceil_lt_add_one (by positivity)).le
    have l : √√k < -x := lt_neg.1 (Finset.mem_filter.1 m).2
    rw [Finset.mem_range, Nat.lt_ceil]; linarith [Real.lt_sq_of_sqrt_lt (Real.lt_sq_of_sqrt_lt l)]
  · rw [integral_add k.1 (integrable_const 1)]; simpa [← Flag.pair_self, one] using k.2

theorem exists_tail (C : ℝ) : ∃ t > 0, ∃ r > 0, ∀ {L : Lin} [World L] {y : Flag (L.Sub Unit)}, HasKurtosisBound C y → y.mean = 0 → y.pair y = 2 → r ≤ rk (y t) := by
  obtain ⟨a, one, l⟩ := exists_ge_ge 1 (C + 1)
  let P (x : ℝ) := 2 * a ^ 3 * x + 3 * a ^ 2 * x ^ 2 - x ^ 4
  obtain ⟨t, p, small⟩ := Metric.eventually_nhds_iff.1 (((by fun_prop : Continuous P).tendsto 0).eventually_le_const (u := 1) (by simp [P]))
  refine ⟨t, p, 1 / a ^ 4, by positivity, fun {L _ y} k m v => ?_⟩
  have i := (integrable_const (μ := y.law) (5 * a ^ 4)).indicator (measurableSet_Ici (a := t))
  have j := (y.integrable.const_mul (2 * a ^ 3)).fun_add (y.integrable_sq.const_mul (3 * a ^ 2))
  have := integral_mono (j.sub' k.1) (i.fun_add (integrable_const 1)) fun x => by
    simp only [Set.indicator_apply, Set.mem_Ici]; split_ifs with h
    · linarith [sq_nonneg (x ^ 2 - 2 * a ^ 2), sq_nonneg (a * (a - x))]
    obtain s | s := le_total 0 x
    · exact (small (by simpa [abs_of_nonneg s] using h)).trans (by simp)
    · have := neg_nonneg.2 s; linarith [(by positivity : 0 ≤ (x + a) ^ 2 * -x * (-x + 2 * a))]
  rw [integral_sub j k.1, integral_add (y.integrable.const_mul _) (y.integrable_sq.const_mul _), integral_add i (integrable_const 1),
    integral_const_mul, integral_const_mul, ← norm_sq_eq, integral_indicator_const _ measurableSet_Ici, ← Flag.mean] at this
  replace k := k.2
  simp only [← Flag.pair_self, v, m, Flag.law_Ici, integral_const, Flag.law_univ, rk_top, Nat.card_unique, Nat.cast_one, smul_eq_mul] at this k
  rw [div_le_iff₀ (by positivity)]; linarith [le_self_pow₀ one two_ne_zero]

end

variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} {c : ℕ → ℝ} {L' : Lin} [∀ n, World (L n)] [World L'] (Λ : ModelUltralimit 𝒰 L c L')

def MapsTo (a : ∀ n, AddMonoid.End (L n).M) (b : AddMonoid.End L'.M) : Prop := ∃ G H, (∀ n, IsGraph (G n) (a n)) ∧ IsGraph H b ∧ Λ.To G H

theorem exists_graph {G : ∀ n, Graph (L n)} {a : ∀ n, AddMonoid.End (L n).M} (g : ∀ n, IsGraph (G n) (a n)) (h : Tame 𝒰 c G) :
    ∃ H b, IsGraph H b ∧ Λ.To G H := by
  obtain ⟨H, t⟩ := Λ.exists_lim h
  obtain ⟨f, rfl⟩ : ∃ f : L'.Map Unit Unit, f.graph = H := ⟨.ofGraph H ((t.map _).unique (by simpa only [(g _).map_fst] using Λ.to_top))
    (le_bot_iff.1 ((t.comap _).le Λ.to_bot fun n x m => funext fun _ => by simpa using ((g n _).1 m).symm)), by simp⟩
  exact ⟨_, AddMonoidHom.mk' (fun u => f (fun _ => u) ()) fun _ _ => congrFun (map_add f _ _) (),
    fun x => Lin.Map.mem_graph.trans (funext_iff.trans Unique.forall_iff), t⟩

namespace MapsTo
variable {Λ} {a a' : ∀ n, AddMonoid.End (L n).M} {b b' : AddMonoid.End L'.M}

theorem unique (h : MapsTo Λ a b) (h' : MapsTo Λ a' b') (e : ∀ᶠ n in 𝒰, a n = a' n) : b = b' := by
  obtain ⟨⟨G, H, g, h, t⟩, G', H', g', h', t'⟩ := And.intro h h'
  exact eq_of_isGraph h ((t.congr (e.mono fun n e => (g n).unique (e ▸ g' n))).unique t' ▸ h')

theorem one : MapsTo Λ (fun _ => 1) 1 := ⟨_, _, fun _ => isGraph_one, isGraph_one, Λ.to_bot.comap _⟩

private def co (i : Fin 3) : Mat (Fin 3) Unit := .pull fun _ => i

theorem add : MapsTo Λ a b → MapsTo Λ a' b' → MapsTo Λ (fun n => a n + a' n) (b + b') := by
  have k {L : Lin} {G H : Graph L} {a b} (g : IsGraph G a) (h : IsGraph H b) :
      IsGraph ((G.comap (.pair (co 0) (co 1)) ⊓ H.comap (.pair (co 0) (co 2))).map (.pair (co 0) (co 1 + co 2))) (a + b) := fun x =>
    show _ ↔ a _ + b _ = _ from ⟨by rintro ⟨y, m, rfl⟩; simp [g _, h _, co] at m; simp [co, m], fun e =>
      ⟨![x (.inl ()), a (x (.inl ())), b (x (.inl ()))], by simp [g _, h _, co], by simpa [co, funext_iff, Unique.forall_iff]⟩⟩
  exact fun ⟨_, _, g, h, t⟩ ⟨_, _, g', h', t'⟩ => ⟨_, _, fun n => k (g n) (g' n), k h h', ((t.comap _).inf (t'.comap _)).map _⟩

theorem mul : MapsTo Λ a b → MapsTo Λ a' b' → MapsTo Λ (fun n => a n * a' n) (b * b') := by
  have k {L : Lin} {G H : Graph L} {a b} (g : IsGraph G a) (h : IsGraph H b) :
      IsGraph ((H.comap (.pair (co 0) (co 1)) ⊓ G.comap (.pair (co 1) (co 2))).map (.pair (co 0) (co 2))) (a * b) := fun x =>
    ⟨by rintro ⟨y, m, rfl⟩; simp [g _, h _, co] at m; simp [co, m], fun e =>
      ⟨![x (.inl ()), b (x (.inl ())), x (.inr ())], by simpa [g _, h _, co], by simp [co, funext_iff]⟩⟩
  exact fun ⟨_, _, g, h, t⟩ ⟨_, _, g', h', t'⟩ => ⟨_, _, fun n => k (g n) (g' n), k h h', ((t'.comap _).inf (t.comap _)).map _⟩

end MapsTo

theorem to_sends {G X Y G'} {X' Y' : L'.Sub Unit} (g : Λ.To G G') (x : Λ.To X X') (y : Λ.To Y Y') (h : ∀ n, Sends (G n) (X n) (Y n)) : Sends G' X' Y' :=
  ((g.left _).inf (x.comap _)).le (y.comap _) h

include Λ in
theorem limit_bits {C : ℝ} (B : ∀ n, BitPermutationGraphs (L n)) (k : ∀ n ξ, HasKurtosisBound C ((B n).q ξ)) : ∃ (B : BitPermutationGraphs L') (C : ℝ), ∀ ξ, HasKurtosisBound C (B.q ξ) := by
  have tame {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι} (h : ∀ n, Neutral (X n)) : Tame 𝒰 c X :=
    .of_ht_le (C := 0) (.of_forall fun n => ⟨(h n).1, by simp [(h n).2]⟩)
  choose Y y using fun ξ t => Λ.exists_lim (tame fun n => ((B n).const_q ξ t).2)
  have ex γ : ∃ H b, IsGraph H b ∧ ∀ {I : Finset Site}, IsGate ↑I γ → Λ.To (fun n => (B n).graph γ) H := by
    obtain ⟨I, h⟩ | h := em (∃ I : Finset Site, IsGate ↑I γ)
    · obtain ⟨H, b, g, t⟩ := exists_graph Λ (fun n => (B n).mem_graph γ) (tame fun n => ((B n).const_graph h).2)
      exact ⟨H, b, g, fun _ => t⟩
    · exact ⟨_, _, isGraph_one, fun k => (h ⟨_, k⟩).elim⟩
  choose G a g t using ex
  have m {I : Finset Site} {γ} (h : IsGate ↑I γ) : MapsTo Λ (fun n => (B n).gate γ) (a γ) := ⟨_, _, fun n => (B n).mem_graph γ, g γ, t γ h⟩
  have add n : Flag.Additive (B n).q := (B n).q_add
  obtain ⟨u, v, ne⟩ := exists_pair_ne Site
  exact Raw.exists_bits {
    Y, gate := a, graph := G, isGraph := g
    neutral ξ t := Λ.strict_le ⟨_, y ξ t, fun n => ((B n).const_q ξ t).2⟩
    on ξ t := Λ.on_of_to (y ξ t) fun n => ((B n).const_q ξ t).1
    anti ξ _ _ l := (y ..).le (y ..) fun n => ((B n).q ξ).antitone l
    inf ξ η s t := ((y ..).inf (y ..)).le (y ..) fun n => (B n).q_add ξ η ▸ Flag.inf_le_add _ _ le_rfl
    zero p := le_bot_iff.1 ((y ..).le Λ.to_bot fun n => by simp [(add n).zero, Flag.zero_apply, p.not_ge])
    sup ξ t := top_le_iff.1 (Λ.to_top.le ((y ..).sup (y ..)) fun n => le_trans (by simp [(add n).add_neg, Flag.zero_apply]) (Flag.add_le_sup _ _ le_rfl))
    smul ξ t _ p := (y ..).unique (by simpa only [q_smul _ p.le, Flag.smul_apply _ p] using y ..)
    same a b c t := tendsto_nhds_unique (y ..).tendsto_rk ((y ..).tendsto_rk.congr fun n => by
      simpa using congrArg rk ((B n).perm_q (swap a b) (single b c) t))
    fourth := ⟨u, summable_of_sum_range_le (c := C + 1 + (C + 1)) (fun _ => sub_nonneg.2 (rk_le_one _)) fun N =>
      le_of_tendsto' (tendsto_finsetSum _ fun _ _ => ((y ..).inf (y ..)).tendsto_rk.const_sub 1) fun n => by
        refine le_trans ?_ (add_le_add (sum_tail_le (k n (single u 1)) (by rw [BitPermutationGraphs.pair_q]; simp) N)
          (sum_tail_le (k n (-single u 1)) (by rw [← single_neg, BitPermutationGraphs.pair_q, sum_single_index] <;> simp) N))
        have l (X Y : (L n).Sub Unit) : 1 - rk (X ⊓ Y) ≤ 1 - rk X + (1 - rk Y) := by linarith [rk_sup_add_inf X Y, rk_le_one (X ⊔ Y)]
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ => l ..⟩
    ne := by
      obtain ⟨t, p, r, q, h⟩ := exists_tail C
      refine ⟨u, v, t, p, fun e => q.not_ge ((ge_of_tendsto' (y ..).tendsto_rk fun n => h (k ..) ((B n).mean_q _) ?_).trans (rk_eq_zero.2 e).le)⟩
      rw [BitPermutationGraphs.pair_q, ← single_neg, sum_single_add_single _ _ _ _ _ ne (by simp)]; norm_num [ne, ne.symm]
    gate_one := (m (I := ∅) ⟨by simp, by simp⟩).unique .one (.of_forall fun n => (B n).gate_one)
    gate_mul h h' := (m (isGate_mul h h')).unique ((m h).mul (m h')) (.of_forall fun n => (B n).gate_mul h h')
    const_graph h := ⟨Λ.on_of_to (t _ h) fun n => ((B n).const_graph h).1, Λ.strict_le ⟨_, t _ h, fun n => ((B n).const_graph h).2⟩⟩
    perm_graph {I γ δ} σ h e := (Λ.to_perm σ (t _ h)).unique <| by
      simp only [(B _).perm_graph σ h e]
      obtain rfl : bits σ * γ * bits σ⁻¹ = δ := Equiv.ext fun x => (σ.comp_symm_eq _ _).2 (e x).symm
      exact t _ (I := I.image σ) (by simpa using isGate_conj_bits h σ)
    perm_Y σ ξ t := (Λ.to_perm σ (y ..)).unique (by simpa only [(B _).perm_q] using y ..)
    graph_gate_sends_self s h e := to_sends Λ (t _ h) (y ..) (y ..) fun n => (IsGraph.sends ((B n).mem_graph _)).2 ((B n).gate_q s h e)
    move_Y ξ s h := to_sends Λ (t _ (isGate_bits h)) (y ..) (y ..) fun n => (IsGraph.sends ((B n).mem_graph _)).2 (sends_bits _ ξ s h) }

theorem exists_rescale {c' : ℕ → ℝ} {L₀ : Lin} [World L₀] (Λ₀ : ModelUltralimit 𝒰 L c' L₀) (l : c ≤ c') : ∃ φ : Emb L' L₀, ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι),
    (Bdl Y → Bdl (φ Y) ∧ ht (φ Y) ≤ ht Y) ∧ ∃ X, Λ.To X Y ∧ Λ₀.To X (φ Y) := by
  have le {ι : Type} [Finite ι] {n} {Z : (L n).Sub ι} (b : Bdl Z) : ht Z / c' n ≤ ht Z / c n := div_le_div_of_nonneg_left (ht_nonneg b) (Λ.pos n) (l n)
  have ex (ι : Type) [Finite ι] (Y : L'.Sub ι) : ∃ X Y', Λ.To X Y ∧ ∀ {X}, Λ.To X Y → Λ₀.To X Y' := by
    obtain ⟨X, t⟩ := Λ.exists_to Y
    obtain ⟨Y', t'⟩ := Λ₀.exists_lim (X := X) fun ε e => (t.tame ε e).imp fun C h => h.mono fun n ⟨Z, b, d, h⟩ => ⟨Z, b, d, (le b).trans h⟩
    exact ⟨X, Y', t, fun s => t'.congr_dist (s.dist_zero t)⟩
  choose X φ x t using ex
  refine ⟨⟨.mk' (φ _) (fun Y Z => (t _ _ ((x _ Y).inf (x _ Z))).unique ((t _ _ (x _ Y)).inf (t _ _ (x _ Z))))
    (fun f Y => (t _ _ ((x _ Y).map f)).unique ((t _ _ (x _ Y)).map f)) fun f Y => (t _ _ ((x _ Y).comap f)).unique ((t _ _ (x _ Y)).comap f),
    fun Y => tendsto_nhds_unique (t _ _ (x _ Y)).tendsto_rk (x _ Y).tendsto_rk⟩, fun Y => ⟨fun b => ?_, _, x _ Y, t _ _ (x _ Y)⟩⟩
  exact (Λ₀.ht_le_iff (t _ _ (x _ Y))).2 fun ε e => ((Λ.ht_le_iff (x _ Y)).1 ⟨b, le_rfl⟩ ε e).mono fun n ⟨Z, b, d, h⟩ => ⟨Z, b, d, (le b).trans h⟩

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
end
end

-- Motives/Readings/Splitting/GaussianFlags.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology MeasureTheory ProbabilityTheory GaussianFoundations.Flag Finsupp
variable {L L' : Lin} [World L] [World L'] {I : Type}

variable (L I) in
structure Gauss where
  q : (I →₀ ℝ) → L.SubspaceFlag
  neutral (c) : (q c).In (Neutral ·)
  additive : Flag.Additive q
  smul {a : ℝ} (c) : 0 ≤ a → q (a • c) = a • q c
  law (i) : (q (single i 1)).law = gaussianReal 0 1
  digit : Site → I
  on_q (c) : (q c).In (On (digit ⁻¹' c.support) ·)

theorem moments_of_law {y : L.SubspaceFlag} {v} (h : y.law = gaussianReal 0 v) : y.mean = 0 ∧ ‖y‖ ^ 2 = v := by
  refine ⟨by simp [mean, h], (Real.sq_sqrt (by positivity)).trans ?_⟩
  rw [h, ← variance_fun_id_gaussianReal (μ := 0), variance_eq_integral (by fun_prop)]; simp

theorem exists_line {y z : L.SubspaceFlag} (o : y + z = 0) (h : y.law = gaussianReal 0 1) : ∃ f : ℝ → L.SubspaceFlag, f 0 = 0 ∧ f 1 = y ∧ (∀ a, (f a).mean = 0) ∧
    (∀ a b, pair (f a) (f b) = a * b) ∧ ∀ P : Class L, y.In (P ·) → z.In (P ·) → ∀ a, (f a).In (P ·) := by
  obtain ⟨m, n⟩ := moments_of_law h
  have k {a : ℝ} (h : ¬0 ≤ a) : 0 ≤ -a := by linarith
  refine ⟨fun a => if 0 ≤ a then a • y else (-a) • z, by simp, by simp, fun a => ?_, fun a b => ?_, fun P p q a => ?_⟩ <;> dsimp only
  · split_ifs with h; simp [mean_smul _ h, m]; simp [mean_smul _ (k h), mean_opposite o, m]
  · split_ifs <;> rw [pair_smul_left _ _ (by linarith), pair_smul_right _ _ (by linarith)] <;>
      simp [Flag.pair_self, Flag.pair_comm z y, pair_opposite o, norm_opposite o, n]
  · split; exacts [p.smul (isLat_class P) _, q.smul (isLat_class P) _]

theorem exists_gauss {y z : ℕ → L.SubspaceFlag} (d : Site → ℕ) (o : ∀ i, y i + z i = 0) (h : ∀ i, (y i).law = gaussianReal 0 1) (ny : ∀ i, (y i).In (Neutral ·))
    (nz : ∀ i, (z i).In (Neutral ·)) (oy : ∀ i, (y i).In (On (d ⁻¹' {i}) ·)) (oz : ∀ i, (z i).In (On (d ⁻¹' {i}) ·)) :
    ∃ G : Gauss L ℕ, ∀ i, G.q (single i 1) = y i := by
  choose f zero one mean pair cls using fun i => exists_line (o i) (h i)
  obtain ⟨s, s₀, s₁⟩ : ∃ s : (ℕ →₀ ℝ) → ℕ → L.SubspaceFlag, (∀ c, s c 0 = 0) ∧ ∀ c n, s c (n + 1) = s c n + f n (c n) :=
    ⟨fun c => Nat.rec 0 fun n w => w + f n (c n), fun _ => rfl, fun _ _ => rfl⟩
  have mem (P : Class L) (k : P.Closed) (c : ℕ →₀ ℝ) n (h : ∀ i < n, (f i (c i)).In (P ·)) : (s c n).In (P ·) := by
    induction n with
    | zero => exact s₀ c ▸ (isLat_class P).zero
    | succ n ih => exact s₁ c n ▸ (ih (h · <| Nat.lt_succ_of_lt ·)).add (h n (by simp)) (isLat_class P) (k _)
  have lies {T : Set ℕ} {i} (m : i ∈ T) a : (f i a).In (On (d ⁻¹' T) ·) := fun t => On.mono (cls i _ (oy i) (oz i) a t) (by grind)
  have m c n : (s c n).mean = 0 := by induction n <;> simp [*]
  have p c c' n : (s c n).pair (s c' n) = ∑ i ∈ .range n, c i * c' i := by
    induction n with
    | zero => simp [s₀]
    | succ n ih =>
      have a c := mem _ (On.closed (d ⁻¹' Set.Iio n)) c n fun i l => lies (Set.mem_Iio.2 l) _
      have b := lies (Set.mem_singleton n)
      rw [s₁, s₁, (factors_on (T := d ⁻¹' {n}) (.preimage _ (by simp))).pair_add (a c) (b _) (a c') (b _)]
      simp [ih, pair, m, Finset.sum_range_succ]
  have ex (c : ℕ →₀ ℝ) : ∃ N, ∀ᶠ n in atTop, s c N = s c n ∧ c.support ⊆ .range n := by
    obtain ⟨N, l⟩ := c.support.exists_nat_subset_range
    refine ⟨N, (eventually_ge_atTop N).mono fun n k => ⟨?_, l.trans (by simpa)⟩⟩
    induction n, k using Nat.le_induction with
    | base => rfl
    | succ n k ih => simp [s₁, notMem_support_iff.1 (mt (@l n) (by simpa)), zero, ih]
  choose N ev using ex
  have lin := linear_of_pair (q := fun c => s c (N c)) (linearCombination ℝ lapply) fun c c' => by
    obtain ⟨n, ⟨a, l⟩, b, -⟩ := ((ev c).and (ev c')).exists
    simp [a, b, p, linearCombination_apply, sum_of_support_subset _ l]
  have e i : s (single i 1) (N (single i 1)) = y i := by
    have k n : s (single i 1) n = if i < n then y i else 0 := by
      induction n with
      | zero => simp [s₀]
      | succ n ih => rw [s₁, ih, single_apply]; split_ifs <;> first | omega | simp [*]
    obtain ⟨n, a, l⟩ := (ev (single i 1)).exists
    simp at l; simp [a, k, l]
  refine ⟨⟨_, fun c => mem _ closed_neutral c _ fun i _ => cls i _ (ny i) (nz i) _, lin.1, fun c p => lin.2 _ p c, fun i => by rw [e, h], d,
    fun c => mem _ (On.closed _) c _ fun i _ => ?_⟩, e⟩
  by_cases k : c i = 0; exacts [k ▸ zero i ▸ (isLat_class _).zero, lies (by simpa) _]

theorem exists_proj {A B : L.Sub Unit} (c : IsCompl A B) (a : Neutral A) (b : Neutral B) :
    ∃ e : End L, Neutral.HasMap e ∧ ∀ u v, e u = v ↔ v ∈ A ∧ u - v ∈ B := by
  have ex u : ∃ v ∈ A, u - v ∈ B := Lin.Sub.mem_sup_iff_sub.1 (c.sup_eq_top.ge (Lin.Sub.mem_top (x := u)))
  choose f h k using ex
  have e u v : f u = v ↔ v ∈ A ∧ u - v ∈ B := ⟨(· ▸ ⟨h u, k u⟩), fun m =>
    sub_eq_zero.1 (c.inf_eq_bot.le (Lin.Sub.mem_inf.2 ⟨sub_mem (h u) m.1, by simpa using sub_mem m.2 (k u)⟩))⟩
  let F : End L := ⟨f, A.comap .snd ⊓ B.comap (.fst - .snd), by simp [Lin.Sub.Rel, e]⟩
  refine ⟨F, ?_, e⟩
  rw [Class.HasMap, show F.graph = A.comap .snd ⊓ B.comap (.fst - .snd) from Lin.Sub.ext fun x => Lin.Map.mem_graph.trans ((e ..).trans (by simp))]
  (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))

namespace Gauss
variable (G : Gauss L I) (c c' : I →₀ ℝ) (s t : ℝ) {u v : Unit → L.M}

theorem law_single (i) (a : ℝ) : (G.q (single i a)).law = gaussianReal 0 (a ^ 2).toNNReal := by
  wlog p : 0 ≤ a generalizing a
  · rw [law_opposite (y := G.q (single i (-a))) (by simpa using G.additive.add_neg (single i (-a))), this _ (by linarith), gaussianReal_map_neg]; simp
  rw [← smul_single_one, G.smul _ p, Flag.smul_eq _ p, law_comp, G.law, gaussianReal_map_const_mul]
  congr 1; simp; ext; simp [sq_nonneg]

variable {c c'} in
theorem indep (d : Disjoint c.support c'.support) (s t) : GaussianFoundations.Indep (G.q c s) (G.q c' t) := On.indep (G.on_q c s) (G.on_q c' t) (.preimage _ (by simpa))

theorem law_q : (G.q c).law = gaussianReal 0 (c.sum fun _ a => a ^ 2).toNNReal := by
  induction c using Finsupp.induction with
  | zero => simpa using G.law_single (G.digit (Classical.arbitrary _)) 0
  | single_add i a c m z h =>
    have d : Disjoint (single i a).support c.support := by simpa [support_single _ z] using m
    rw [G.additive, law_add, joint_eq_prod fun s t => (G.indep d s t).rk_inf, h, law_single, sum_add_index_of_disjoint d, sum_single_index (by simp),
      Real.toNNReal_add (sq_nonneg _) (show 0 ≤ c.sum fun _ a => a ^ 2 from sum_nonneg' fun _ => sq_nonneg _)]
    exact gaussianReal_conv_gaussianReal.trans (by simp)

theorem norm_q : ‖G.q c‖ ^ 2 = c.sum fun _ a => a ^ 2 := (moments_of_law (G.law_q c)).2.trans (Real.coe_toNNReal _ (sum_nonneg' fun _ => sq_nonneg _))

theorem pair_q : pair (G.q c) (G.q c') = c.sum fun i a => a * c' i := by
  classical
  have := G.norm_q (c + c')
  rw [G.additive, Flag.norm_add_sq, norm_q, norm_q, sum_of_support_subset _ support_add _ (by simp),
    sum_of_support_subset c (Finset.subset_union_left (s₂ := c'.support)) _ (by simp),
    sum_of_support_subset c' (Finset.subset_union_right (s₁ := c.support)) _ (by simp)] at this
  rw [sum_of_support_subset c (Finset.subset_union_left (s₂ := c'.support)) _ (by simp)]
  simpa [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] using this

def map (φ : Ext L L') : Gauss L' I :=
  have e := Flag.Map.isEmb_ofEmb (ι := Unit) φ.toEmb
  ⟨fun c => (G.q c).map (.ofEmb φ.toEmb), fun c t => φ.neutral_iff.2 (G.neutral c t), fun c c' => by simp only [G.additive c c', e.map_add],
    fun c p => by simp [G.smul c p], fun i => (e.law _).trans (G.law i), G.digit, fun c t => φ.on_iff.2 (G.on_q c t)⟩

theorem exists_proj : ∃ e : End L, Neutral.HasMap e ∧ ∀ u v, e u = v ↔ v ∈ G.q c t ∧ u - v ∈ (G.q (-c)).above (-t) :=
  Split.exists_proj (isCompl_above (G.additive.add_neg c) t) (G.neutral c t) ((G.neutral _).above (closed_neutral _) _)

def proj : End L := (G.exists_proj c t).choose

theorem neutral_proj : Neutral.HasMap (G.proj c t) := (G.exists_proj c t).choose_spec.1
theorem proj_eq : G.proj c t u = v ↔ v ∈ G.q c t ∧ u - v ∈ (G.q (-c)).above (-t) := (G.exists_proj c t).choose_spec.2 ..
theorem proj_mem (u) : G.proj c t u ∈ G.q c t := ((G.proj_eq c t).1 rfl).1
theorem sub_mem (u) : u - G.proj c t u ∈ (G.q (-c)).above (-t) := ((G.proj_eq c t).1 rfl).2
theorem proj_fix (h : u ∈ G.q c t) : G.proj c t u = u := (G.proj_eq c t).2 ⟨h, by simp⟩
theorem proj_mul {a : End L} (h : ∀ u, a u ∈ G.q c t) : G.proj c t * a = a := Lin.Map.ext fun u => G.proj_fix c t (h u)

theorem proj_keeps (m : u ∈ G.q c' s) : G.proj c t u ∈ G.q c' s := by
  obtain ⟨v, a, b⟩ := Lin.Sub.mem_sup_iff_sub.1 ((split_of_pair (G.additive.add_neg c)
    (by simp [Flag.pair_comm _ (G.q c'), G.additive.pair_neg]) t s).le m)
  exact (G.proj_eq c t).2 ⟨a.2, b.2⟩ ▸ a.1

variable {c c'}

theorem mem_above {a : End L} (h : ∀ t, ∀ u ∈ G.q c t, a u ∈ G.q c' t) (m : u ∈ (G.q c).above t) : a u ∈ (G.q c').above t :=
  Lin.Map.mem_preimage.1 <| le_of_tendsto_of_tendsto' (tendsto_above ..) ((a.continuous_preimage.tendsto _).comp (tendsto_above ..))
    (fun t u m => Lin.Map.mem_preimage.2 (h t u m)) m

theorem commute_proj {a : End L} (h : ∀ t, ∀ u ∈ G.q c t, a u ∈ G.q c t) (h' : ∀ t, ∀ u ∈ G.q (-c) t, a u ∈ G.q (-c) t) : Commute (G.proj c t) a :=
  Lin.Map.ext fun u => (G.proj_eq c t).2 ⟨h t _ (G.proj_mem c t u), by simpa using G.mem_above _ h' (G.sub_mem c t u)⟩

end Gauss
end GaussianFoundations.Motives.Split
end
end

-- Motives/Readings/Splitting/DigitPlacements.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology Lin.Sub Lin.Map Function Equiv
open TestsBoundedBy (move even odd)

abbrev Placement := Site → ℕ

def apart : Filter Placement := ⨅ F : Finset Site, 𝓟 {p | Set.InjOn p F}

theorem eventually_apart {P : Placement → Prop} : (∀ᶠ p in apart, P p) ↔ ∃ F : Finset Site, ∀ p, Set.InjOn p F → P p :=
  (hasBasis_iInf_principal (s := fun F : Finset Site => {p : Placement | Set.InjOn p F})
    (Antitone.directed_ge fun _ _ l _ h => Set.InjOn.mono (Finset.coe_subset.2 l) h)).eventually_iff.trans (by simp)

theorem eventually_injOn (F : Finset Site) : ∀ᶠ p in apart, Set.InjOn p F := eventually_apart.2 ⟨F, fun _ => id⟩

variable (L : Lin) [World L]

theorem exists_units (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : ∃ U : ι → ι → End L, (∀ i j, Size (U i j) 0) ∧ ∑ i, U i i = 1 ∧
    (∀ i j k l, U i j * U k l = if j = k then U i l else 0) ∧ ∀ i, rk (U i i).range ≤ (Fintype.card ι : ℝ)⁻¹ := by
  obtain ⟨Φ, P, n⟩ := World.exists_packing (L := L) ι
  choose f h using P.packs.target
  let u : L.Map Unit ι := ⟨f, Φ.relSymm, fun y x => Iff.trans (b := Sum.elim x y ∈ Φ) (by simp [Lin.Sub.Rel, relSymm])
    ⟨fun m => (P.packs.eq_iff (h y) m).2 rfl, (· ▸ h y)⟩⟩
  have mem {x y} : u y = x ↔ Sum.elim x y ∈ Φ := ⟨(· ▸ h y), fun m => (P.packs.eq_iff (h y) m).2 rfl⟩
  clear_value u
  have inj : Injective u := fun x y e => (P.packs.eq_iff (mem.1 e) (mem.1 rfl)).1 rfl
  have k : Neutral.HasMap u := by rw [Class.HasMap, show u.graph = Φ.relSymm by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Lin.Map.mem_graph, mem, relSymm]]; exact Neutral.comap n
  have base y := mem_pow.1 ((P.packs.source (u y)).1 ⟨y, mem.1 rfl⟩)
  have ex (i j : ι) : ∃ U : End L, Neutral.HasMap U ∧ ∀ y, u (U y) = fun l => if l = i then u y j else 0 := by
    choose g e using fun y => (P.packs.source fun l => if l = i then u y j else 0).2 (mem_pow.2 fun l => by split <;> simp [base])
    let m : Mat ι ι := .of fun x l => if l = i then x j else 0
    let R := (u.prod u).preimage (relOfMat m)
    have r x y : Sum.elim x y ∈ R ↔ g x = y := by rw [← inj.eq_iff, mem.2 (e x)]; simp [R, relOfMat, sub_eq_zero, m]
    refine ⟨⟨g, R, r⟩, ?_, fun y => mem.2 (e y)⟩
    rw [Class.HasMap, show Lin.Map.graph ⟨g, R, r⟩ = R from Lin.Sub.ext fun x =>
      Lin.Map.mem_graph.trans ((r ..).symm.trans (by congr! 1; exact Sum.elim_comp_inl_inr x))]
    exact (k.prod k).preimage (Neutral.comap Neutral.bot)
  choose U n e using ex
  refine ⟨U, fun i j => size_zero.2 (n i j), Lin.Map.ext fun y => inj (by ext; simp [e]),
    fun i j k l => Lin.Map.ext fun y => inj (by ext; split <;> simp [e, *]), fun i => ?_⟩
  rw [← Nat.card_eq_fintype_card, ← P.rk_base, ← rk_image_eq u _ inj]
  refine le_trans (rk_mono ?_) (rk_map_le (.of fun x l => if l = i then x () else 0) _)
  rw [image_le_iff, image_le_iff]
  exact fun y _ => mem_preimage.2 (mem_preimage.2 ⟨_, base y i, by simp [e]⟩)

theorem exists_matrices (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : ∃ Φ : Matrix ι ι (End L) →+* End L,
    (∀ a D, (∀ i j, Size (a i j) D) → Size (Φ a) D) ∧ ∀ a r, (∀ i, rk (Lin.Map.range (a i)) ≤ r) → rk (Φ (.diagonal a)).range ≤ r := by
  obtain ⟨U, n, one, mul, le⟩ := exists_units L ι
  let μ := (move (L := L) even).onEnd Unit
  let ν := (move (L := L) odd).onEnd Unit
  have ind {ι : Type} [Finite ι] (X Y : L.Sub ι) : Indep (move even X) (move odd Y) := On.indep (on_move ..) (on_move ..) (by simp [Set.disjoint_left])
  have comm a b : Commute (μ a) (ν b) := commute_of_indep (by simpa [μ, ν] using ind a.graph b.graph)
  refine ⟨.mk' ⟨⟨fun a => ∑ i, ∑ j, ν (a i j) * μ (U i j), ?_⟩, fun a b => ?_⟩ (fun a b => show ∑ i, _ = ∑ i, _ + ∑ i, _ by
    simp [add_mul, Finset.sum_add_distrib]),
    fun a D h => .sum fun i _ => .sum fun j _ => (size_move _ (h i j)).mul (size_move _ (n i j)), fun a r h => ?_⟩
  · simp [Matrix.one_apply, ← map_sum, one]
  · simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, (comm _ _).mul_mul_mul_comm, ← μ.map_mul, mul, Matrix.mul_apply, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; simp [apply_ite μ]
  have k i : rk (ν (a i) * μ (U i i)).range ≤ (Fintype.card ι : ℝ)⁻¹ * r := by
    refine (rk_mono (b := move even (U i i).range ⊓ move odd (a i).range) (le_inf ?_ ?_)).trans ?_
    · rw [← (comm ..).eq, mul_eq_comp, Lin.Map.range, image_comp]; simpa [μ] using image_mono (μ (U i i)) le_top
    · rw [mul_eq_comp, Lin.Map.range, image_comp]; simpa [ν] using image_mono (ν (a i)) le_top
    · rw [(ind ..).rk_inf, Emb.rk_eq, Emb.rk_eq]; exact mul_le_mul (le i) (h i) (by simp) (by simp)
  have sum (f : ι → End L) (s : Finset ι) : rk (∑ i ∈ s, f i).range ≤ ∑ i ∈ s, rk (f i).range :=
    Finset.le_sum_of_subadditive (fun f : End L => rk f.range) (by simp) (fun _ _ => rk_image_add_le ..) s f
  simpa [Matrix.diagonal_apply, apply_ite ν, RingHom.mk'] using (sum _ .univ).trans (Finset.sum_le_sum fun i _ => k i)

theorem exists_induced (F : Finset Site) : ∃ (d : (Placement → End L) →+* End L) (θ : Perm Site → End L),
    (∀ a D, (∀ p, Size (a p) D) → Size (d a) D) ∧ (∀ (a : Placement → End L) r, (∀ p, Set.InjOn p F → rk (a p).range ≤ r) → rk (d a).range ≤ r) ∧
      (∀ σ, Size (θ σ) 0) ∧ θ 1 = 1 ∧ (∀ σ τ : Perm Site, (∀ s ∉ F, σ s = s) → θ (σ * τ) = θ σ * θ τ) ∧
        ∀ σ a, θ σ * d a = d (fun p => a (p ∘ σ)) * θ σ := by
  classical
  let G := {σ : Perm Site // ∀ s ∉ F, σ s = s}
  have : Fintype G := .ofEquiv _ (Perm.subtypeEquivSubtypePerm (· ∈ F))
  have : Nonempty G := ⟨1, by simp⟩
  obtain ⟨Φ, size, rank⟩ := exists_matrices L G
  obtain ⟨p, inj⟩ := Set.countable_iff_exists_injOn.1 F.countable_toSet
  refine ⟨Φ.comp ((Matrix.diagonalRingHom G _).comp (RingHom.pi fun σ => Pi.evalRingHom _ (p ∘ σ.1))),
    fun σ => Φ (.of fun i j => if i.1 * σ = j.1 then 1 else 0), fun a D h => size _ _ fun i j => ?_,
    fun a r h => rank _ _ fun σ => h _ (inj.comp σ.1.injective.injOn fun s m => by_contra fun n => n ?_), fun σ => size _ _ fun i j => ?_, ?_,
    fun σ τ h => ?_, fun σ a => ?_⟩
  · show Size (if _ then _ else _) _; split; exacts [h _, .zero]
  · rwa [σ.1.injective (σ.2 _ n)]
  · show Size (if _ then _ else _) _; split; exacts [.one (by simp), .zero]
  · refine (congrArg Φ (Matrix.ext fun i j => ?_)).trans Φ.map_one; simp [Matrix.one_apply, Subtype.ext_iff, G]
  · rw [← Φ.map_mul]; refine congrArg Φ (Matrix.ext fun i j => ?_)
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1 * σ, fun s m => by simp [h s m, i.2 s m]⟩ (fun k _ n => by
      exact mul_eq_zero_of_left (ite_eq_right_iff.2 fun e => (n (Subtype.ext e.symm)).elim) _) (by simp)]
    simp [mul_assoc]
  · simp only [RingHom.comp_apply, ← Φ.map_mul]; refine congrArg Φ (Matrix.ext fun i j => ?_)
    by_cases e : i.1 * σ = j.1; simp [← e, Function.comp_assoc]; simp [e]

structure Link (K : Lin) where
  To : (Placement → End L) → End K → Prop
  one : To (fun _ => 1) 1
  mul {a b f g} : To a f → To b g → To (fun p => a p * b p) (f * g)
  sub {a b f g} : To a f → To b g → To (fun p => a p - b p) (f - g)
  eq {a b f g} : To a f → To b g → (∀ᶠ p in apart, a p = b p) → f = g

structure DivHom (L K : Lin) [Ranked L] [Degrees L] [Ranked K] [Degrees K] where
  div : L.Div →ₗ[ℝ] K.Div
  div_inf (D E) : div (D ⊓ E) = div D ⊓ div E
  divisorDegree_div (D) : ddeg (div D) = ddeg D

structure Hidden (K : Lin) [Ranked K] [Degrees K] extends Link L K, DivHom L K where
  exists_to {a : Placement → End L} {D} : (∀ p, Size (a p) D) → ∃ f, To a f ∧ Size f (div D)
  rank {a f r} : To a f → (∀ᶠ p in apart, rk (a p).range ≤ r) → rk f.range ≤ r
  θ : Perm Site → End K
  size_θ (σ) : Size (θ σ) 0
  θ_one : θ 1 = 1
  θ_mul {σ : Perm Site} (τ) {F : Finset Site} : (∀ s ∉ F, σ s = s) → θ (σ * τ) = θ σ * θ τ
  conj {σ : Perm Site} {a f g} : To a f → To (fun p => a (p ∘ σ)) g → θ σ * f = g * θ σ

set_option maxHeartbeats 1200000 in
theorem exists_hidden : ∃ (K : Lin) (_ : Ranked K) (_ : Degrees K), Nonempty (Hidden L K) := by
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset Site))
  obtain ⟨K, _, _, Λ, lim, -⟩ := Limit.exists 𝒰 (fun _ => L) fun _ => one_pos
  choose d θ size rank sθ one mul conj using exists_induced L
  choose v term using fun D : L.Div => Λ.exists_div (fun _ => D) (.of_forall fun _ => le_rfl)
  let div : L.Div →ₗ[ℝ] K.Div := ⟨⟨v, fun _ _ => Λ.div_ext (by simp [term])⟩, fun _ _ => Λ.div_ext (by simp [term])⟩
  have ex {a : Finset Site → End L} {D} (h : ∀ F, Size (a F) D) : ∃ f, ToMap Λ a f ∧ Size f (div D) := by
    simp only [size_iff, deg, sub_nonneg] at h ⊢
    obtain ⟨G, t⟩ := lim (X := fun F => (a F).graph) (.of_ht_le (C := ddeg |D|) (.of_forall fun F => ⟨(h F).1, by
      simpa [vol_zero] using (h F).2.trans (le_of_abs_le (by
        simpa [vol_zero] using abs_vol_sub_vol_le_sum (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => D) (a F).graph))⟩))
    obtain ⟨f, t⟩ := exists_toMap t
    refine ⟨f, t, Limit.To.ht_le_of_tendsto t (.of_forall fun F => ?_) (Λ.tendsto_vol _ t)⟩
    rw [div_one, div_one]; convert h F with (_ | _) <;> simp [div, term]
  choose Θ t s using fun σ => ex (sθ · σ)
  have ev {P : Placement → Prop} (h : ∀ᶠ p in apart, P p) : ∀ᶠ F : Finset Site in 𝒰, ∀ p, Set.InjOn p F → P p :=
    let ⟨F, h⟩ := eventually_apart.1 h; ((eventually_ge_atTop F).filter_mono le).mono fun _ l p i => h p (i.mono l)
  exact ⟨K, ‹_›, ‹_›, ⟨{
    To a := ToMap Λ (d · a)
    one := by simpa [← Pi.one_def] using ToMap.one
    mul h k := by convert h.comp k; exact map_mul (d _) _ _
    sub h k := by convert h.sub k; exact map_sub (d _) _ _
    eq {a b _ _} h k e := h.eq k ((ev e).mono fun F e => graph_injective (dist_le_zero.1 (by
      rw [dist_graph, ← map_sub]; linarith [rank F (a - b) 0 fun p i => by simp [e p i]])))
    div
    div_inf D E := show v (D ⊓ E) = v D ⊓ v E from Λ.div_ext fun n => by rw [Λ.term_inf, term, term, term]
    divisorDegree_div D := tendsto_nhds_unique (Λ.tendsto_divisorDegree (div D)) (by simp [div, term])
    exists_to h := ex (size · _ _ h)
    rank h e := le_of_tendsto (h.image Λ.to_top).tendsto_rk ((ev e).mono (rank · _ _))
    θ := Θ
    size_θ σ := map_zero div ▸ s σ
    θ_one := (t 1).eq .one (.of_forall one)
    θ_mul τ F h := (t _).eq ((t _).comp (t τ)) (((eventually_ge_atTop F).filter_mono le).mono fun _ l => mul _ _ _ fun s m => h s (mt (@l s) m))
    conj h k := ((t _).comp h).eq (k.comp (t _)) (.of_forall (conj · _ _)) }⟩⟩

end GaussianFoundations.Motives.Split
end
end

-- Motives/Readings/Splitting/Conditioning.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology Equiv TestsBoundedBy
variable {L K : Lin} {R : Type} [Ring R]

def toEnd : End L →+* AddMonoid.End L.M :=
  ⟨⟨⟨fun f => AddMonoidHom.mk' (fun u => f (fun _ => u) ()) fun _ _ => congrFun (map_add f _ _) (), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem isGraph_toEnd (f : End L) : IsGraph f.graph (toEnd f) := fun _ => Lin.Map.mem_graph.trans ⟨(congrFun · ()), fun h => funext fun _ => h⟩

theorem exists_ofEnd (op : R →+* AddMonoid.End L.M) {G : R → Graph L} (h : ∀ a, IsGraph (G a) (op a)) : ∃ f : R →+* End L, ∀ a, (f a).graph = G a :=
  ⟨.mk' ⟨⟨fun a => ⟨fun x i => op a (x i), G a, fun _ _ => (h a _).trans ⟨fun h => funext fun _ => h, (congrFun · ())⟩⟩,
    Lin.Map.ext fun x => funext fun i => (let hCongr1 := op.map_one; congr(($hCongr1) (x i)))⟩, fun a b => Lin.Map.ext fun x => funext fun i => (let hCongr1 := op.map_mul a b; congr(($hCongr1) (x i)))⟩
    fun a b => Lin.Map.ext fun x => funext fun i => (let hCongr1 := op.map_add a b; congr(($hCongr1) (x i))), fun a => (isGraph_toEnd _).unique (h a)⟩

theorem mor_toEnd [Ranked L] [Degrees L] {f : End L} {D} (h : Size f D) : Mor (toEnd f) D := ⟨_, isGraph_toEnd f, size_iff.1 h⟩

theorem hasSwaps [World L] {Γ : Rules} (ρ : Action Γ L) (c : ∀ s t, Γ.Const {s, t} (Γ.swap s t)) (sq : ∀ s t, Γ.swap s t * Γ.swap s t = 1) :
    (Neutral : Class L).HasSwaps := fun g R _ fix ι _ X ε p => by
  obtain ⟨Y, ⟨I, o⟩, d⟩ := ρ.dense.exists_dist_lt X (half_pos p)
  obtain ⟨h, ⟨u, m, e⟩, k⟩ := exists_swaps g (fun h => ∃ u : Auto L, u.1.1 ∈ ends (On Rᶜ) ∧ u.emb X = perm h X) ⟨1, one_mem _, by simp⟩
    (fun s t h a b ⟨u, m, e⟩ => ⟨ρ.auto (c s t) (c s t) (sq s t) (sq s t) * u,
      mul_mem ⟨_, ρ.isGraph _, On.mono (ρ.on_graph (c s t).1) (by grind)⟩ m, by
        rw [Auto.emb_mul, e, perm_mul]; exact Auto.emb_eq _ ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)⟩) I
  obtain ⟨G, x, n⟩ := u.1.2
  refine ⟨u.equiv, G, u.emb X, n, x.of_ends m, fun _ => (x _).trans eq_comm, fun _ => u.mem_emb.symm, ?_⟩
  grw [e, dist_triangle_right _ _ (perm h Y), Emb.dist_eq, On.congr o fun s m => k s (.inl m), Emb.dist_eq]; linarith

theorem exists_action [Ranked K] [Degrees K] (W : Germ K) (units : (W.rules 0 0).HasUnits) (t : ℕ → W.ring) {b : ℕ → ℝ} (p : ∀ k, 0 < b k)
    (h : ∀ k, ∃ f, toEnd f = (t k).1 ∧ rk f.range ≤ b k) : ∃ (L : Lin) (_ : World L) (d : DivHom K L) (ρ : W.ring →+* End L) (C : ℝ),
      (Neutral : Class L).HasSwaps ∧ (∀ I a, a.1 ∈ W.gen I → On I (ρ a).graph) ∧ (∀ a D, Mor a.1 D → Size (ρ a) (d.div D)) ∧
        (∀ s t a b, (W.rules 0 0).swap s t * a = b * (W.rules 0 0).swap s t → perm (swap s t) (ρ a).graph = (ρ b).graph) ∧
          ∀ k, rk (ρ (t k)).range ≤ C * ((k + 1) ^ 2 * b k) := by
  have q (k : ℕ) : 0 < (k + 1) ^ 2 * b k := mul_pos (by positivity) (p k)
  obtain ⟨A, err, mor, ker⟩ := W.exists_approx t fun k => ⟨((k + 1) ^ 2 * b k)⁻¹, inv_nonneg.2 (q k).le⟩
  have le (k : ℕ) : A.fine k ≤ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    obtain ⟨f, e, l⟩ := h k
    refine (inv_mul_le_iff₀ (q k)).2 ?_
    have := ker (t k) f.ker fun x m => e ▸ congrFun (Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 m)) ()
    have r := f.rk_ker_add_range
    rw [Nat.cast_succ, mul_comm, inv_mul_cancel_left₀ (by positivity)]; simp at r; exact (sub_le_sub_left this _).trans (by linarith)
  obtain ⟨L, w, ρ, C, sum, -⟩ := exists_tensorDegreeStructure_hasSum_le A
    ⟨mor, ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).of_nonneg_of_le A.fine_nonneg le⟩ err units
  have sq s t : (W.rules 0 0).swap s t * (W.rules 0 0).swap s t = 1 := Subtype.ext (congrArg (·.1.1)
    (map_mul_eq_one W.θ (a := ⟨swap s t, _, swap_fix s t⟩) (b := ⟨swap s t, _, swap_fix s t⟩) (Subtype.ext (swap_mul_self s t))))
  obtain ⟨f, e⟩ := exists_ofEnd ρ.op ρ.isGraph
  refine ⟨L, w, ⟨ρ.div, ρ.div_inf, ρ.divisorDegree_div⟩, f, C, hasSwaps ρ (fun s t => ⟨W.θ_mem (swap_fix s t), mor_zero.2 (W.θ _).1.2⟩) sq,
    fun I a m => e a ▸ ρ.on_graph (Subring.subset_closure m), fun a D m => size_iff.2 (e a ▸ ⟨ρ.bdl_graph a, (ρ.deg_graph m).ge⟩), fun s t a b h => ?_, fun k => ?_⟩
  · have c : (W.rules 0 0).Const {s, t} ((W.rules 0 0).swap s t) := ⟨W.θ_mem (swap_fix s t), mor_zero.2 (W.θ _).1.2⟩
    let u := ρ.auto c c (sq s t) (sq s t)
    rw [← u.emb_eq ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)]
    refine u.emb_eq (fun x m => ?_) (by simp)
    rw [e, ρ.isGraph] at m ⊢; rw [← m]
    exact (let hCongr1 := show ρ.op _ * ρ.op a = ρ.op b * ρ.op _ from SemiconjBy.map h ρ.op; congr(($hCongr1) _)).symm
  refine le_trans (le_of_eq ?_) ((inv_mul_le_iff₀' (q k)).1 (le_hasSum sum k fun _ _ => mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (rk_le_one _))))
  rw [← e, show Lin.Sub.comap _ _ = (f (t k)).ker by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Lin.Map.mem_graph]; rfl, eq_sub_iff_add_eq', Lin.Map.rk_ker_add_range]; simp

theorem le_of_pow_le {x r C : ℝ} (p : 0 ≤ r) (h : ∀ᶠ n : ℕ in atTop, x ^ n ≤ C * (n ^ 4 * r ^ n)) : x ≤ r := not_lt.1 fun l => by
  have q := p.trans_lt l
  obtain ⟨n, a, b⟩ := (h.and (((tendsto_pow_const_mul_const_pow_of_lt_one 4 (div_nonneg p q.le) ((div_lt_one q).2 l)).const_mul C).eventually_lt_const
    (u := 1) (by simp))).exists
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at b; linarith

variable [World L] (gen : Set ℕ → Set (End L)) (tests : Set (ℕ → Placement → End L))

structure Lies (I : Finset Site) (a : Placement → End L) : Prop where
  mem : ∀ᶠ p in apart, a p ∈ gen (p '' I)
  fixed {σ : Perm Site} : (∀ s ∈ I, σ s = s) → ∀ᶠ p in apart, a (p ∘ σ) = a p

theorem tendsto_place (σ : Perm Site) : Tendsto (· ∘ σ) apart apart := tendsto_iff_eventually.2 fun _ h =>
  let ⟨F, h⟩ := eventually_apart.1 h
  eventually_apart.2 ⟨F.image σ, fun _ i => h _ (i.comp σ.injective.injOn fun _ => Finset.mem_image_of_mem _)⟩

variable {gen} in
theorem Lies.comp {I a} (l : Lies gen I a) (σ : Perm Site) : Lies gen (I.image σ) fun p => a (p ∘ σ) :=
  ⟨by simpa [Set.image_image] using (tendsto_place σ).eventually l.mem, fun {τ} k => by
    simpa [Function.comp_def] using (tendsto_place σ).eventually (l.fixed (σ := σ⁻¹ * τ * σ) fun s m => by simp [k _ (Finset.mem_image_of_mem σ m)])⟩

structure Transfer (K : Lin) [World K] extends Link L K, DivHom L K where
  exists_to {I a D} : Lies gen I a → (∀ p, Size (a p) D) → ∃ f, To a f ∧ On I f.graph ∧ Size f (div D)
  test {a} {x r : ℝ} : a ∈ tests → 0 ≤ r → (∀ n, ∀ᶠ p in apart, rk (a n p).range ≤ r ^ n) → (∀ n, ∃ f, To (a n) f ∧ x ^ n ≤ rk f.range) → x ≤ r
  swap {a f g} (s t : Site) : To a f → To (fun p => a (p ∘ swap s t)) g → perm (swap s t) f.graph = g.graph

variable {gen tests}

theorem Transfer.perm_eq [World K] (T : Transfer gen tests K) {I a b D f f'} {g : Perm Site} (l : Lies gen I a) (z : ∀ p, Size (a p) D) (t : T.To a f)
    (u : T.To b f') (e : ∀ᶠ p in apart, a (p ∘ g) = b p) : perm g f.graph = f'.graph := by
  choose F v o _ using fun σ => T.exists_to (l.comp σ) fun p => z _
  obtain rfl := T.eq (v 1) t (by simp)
  obtain ⟨h, x, k⟩ := exists_swaps g (fun h => perm h (F 1).graph = (F h).graph) (perm_one _) (fun s t h _ _ e => by
    rw [perm_mul, e]; exact T.swap s t (v h) (v (Equiv.swap s t * h))) I
  rw [← On.congr (o 1) (g := h) fun s m => k s (.inl (by simpa using m)), x, ← T.eq (v g) u e, T.eq (v h) (v g)]
  simpa [Function.comp_def] using (tendsto_place g).eventually (l.fixed (σ := g⁻¹ * h) fun s m => by simp [k s (.inl m)])

variable (mono : Monotone gen) (comm : ∀ {S T a b}, Disjoint S T → a ∈ gen S → b ∈ gen T → Commute a b)
include mono comm

theorem Hidden.exists_germ [Ranked K] [Degrees K] (H : Hidden L K) :
    ∃ W : Germ K, (∀ s t, ((W.rules 0 0).swap s t).1 = toEnd (H.θ (swap s t))) ∧
      ∀ {I a D f}, Lies gen I a → (∀ p, Size (a p) D) → H.To a f → toEnd f ∈ W.gen I := by
  let P I f := ∃ a D, Lies gen I a ∧ (∀ p, Size (a p) D) ∧ H.To a f
  let θ : finitary →* ends (Neutral : Class K) := ⟨⟨fun σ => ⟨toEnd (H.θ σ), mor_zero.1 (mor_toEnd (H.size_θ _))⟩, Subtype.ext (by simp [H.θ_one])⟩,
    fun σ τ => Subtype.ext (by simp [H.θ_mul _ σ.2.choose_spec])⟩
  have far {I J f} {σ : Perm Site} (d : Disjoint I J) (k : ∀ s ∉ J, σ s = s) : P I f → Commute (H.θ σ) f := fun ⟨a, D, l, s, t⟩ => by
    obtain ⟨g, u, -⟩ := H.exists_to fun p => s (p ∘ σ)
    exact H.conj t (H.eq u t (l.fixed fun s m => k s (Finset.disjoint_left.1 d m)) ▸ u)
  refine ⟨⟨fun I => toEnd '' {f | P I f ∨ ∃ σ : Perm Site, (∀ s ∉ I, σ s = s) ∧ H.θ σ = f}, fun I J le => Set.image_mono fun f => Or.imp ?_ ?_, ?_, ?_,
    θ.toHomUnits, fun h => Subring.subset_closure ⟨_, .inr ⟨_, h, rfl⟩, rfl⟩, ?_⟩, fun _ _ => rfl, fun l s t => ⟨_, .inl ⟨_, _, l, s, t⟩, rfl⟩⟩
  · exact fun ⟨a, D, l, r⟩ => ⟨a, D, ⟨l.mem.mono fun p m => mono (Set.image_mono le) m, fun h => l.fixed fun s m => h s (le m)⟩, r⟩
  · exact .imp fun σ => .imp_left fun h s m => h s (mt (@le s) m)
  · rintro I J _ _ d ⟨f, h, rfl⟩ ⟨g, k, rfl⟩
    refine Commute.map ?_ toEnd
    obtain h | ⟨σ, h, rfl⟩ := h <;> obtain k | ⟨τ, k, rfl⟩ := k
    · obtain ⟨⟨a, -, l, -, t⟩, b, -, m, -, u⟩ := And.intro h k
      refine H.eq (H.mul t u) (H.mul u t) ?_
      filter_upwards [l.mem, m.mem, eventually_injOn (I ∪ J)] with p x y i
      exact comm ((Finset.disjoint_coe.2 d).image i (by simp) (by simp)) x y
    · exact (far d k h).symm
    · exact far d.symm h k
    · have := Finset.disjoint_left.1 d
      rw [commute_iff_eq, ← H.θ_mul _ h, (Perm.Disjoint.commute fun s => by grind).eq, H.θ_mul _ k]
  · rintro I _ ⟨f, ⟨a, D, -, s, t⟩ | ⟨σ, -, rfl⟩, rfl⟩
    · obtain ⟨g, u, s⟩ := H.exists_to s; exact ⟨_, mor_toEnd (H.eq u t (by simp) ▸ s)⟩
    · exact ⟨_, mor_toEnd (H.size_θ σ)⟩
  · rintro I _ ⟨σ, F, fin⟩ ⟨f, ⟨a, D, l, s, t⟩ | ⟨τ, h, rfl⟩, rfl⟩
    · obtain ⟨g, u, -⟩ := H.exists_to fun p => s (p ∘ σ)
      exact ⟨_, ⟨g, .inl ⟨_, D, l.comp σ, fun p => s _, u⟩, rfl⟩, congrArg toEnd (H.conj t u)⟩
    · have k s (m : s ∉ I.image σ) : (σ * τ * σ⁻¹) s = s := by simp [h (σ.symm s) fun h => m (Finset.mem_image.2 ⟨_, h, by simp⟩)]
      exact ⟨_, ⟨_, .inr ⟨_, k, rfl⟩, rfl⟩, congrArg toEnd (show H.θ σ * H.θ τ = H.θ _ * H.θ σ by rw [← H.θ_mul _ fin, ← H.θ_mul _ k]; simp)⟩

theorem exists_transfer (count : tests.Countable) (copy : End L →+* Placement → End L) {I} (lies : ∀ a, Lies gen I (copy a))
    (size : ∀ a p, Size a 0 → Size (copy a p) 0) : ∃ (K : Lin) (_ : World K), (Neutral : Class K).HasSwaps ∧ Nonempty (Transfer gen tests K) := by
  obtain ⟨K, _, _, ⟨H⟩⟩ := exists_hidden L
  obtain ⟨W, θ, mem⟩ := H.exists_germ mono @comm
  have units : (W.rules 0 0).HasUnits := fun ι _ _ _ => by
    choose f t s using fun a : Neutral.subring (L := L) Unit => H.exists_to (size a.1 · (size_zero.2 a.2))
    have sub a b : f (a - b) = f a - f b := H.eq (t _) (H.sub (t a) (t b)) (by simp)
    let g : _ →+* W.ring := (toEnd.comp (.mk' ⟨⟨f, H.eq (t 1) H.one (by simp)⟩, fun a b => H.eq (t _) (H.mul (t a) (t b)) (by simp)⟩
      (AddMonoidHom.ofMapSub f sub).map_add)).codRestrict _ fun a => W.gen_mem (mem (lies _) (size a.1 · (size_zero.2 a.2)) (t a))
    obtain ⟨U, n, one, mul, -⟩ := exists_units L ι
    refine ⟨fun i j => g ⟨U i j, size_zero.1 (n i j)⟩, fun i j => mor_toEnd (map_zero H.div ▸ s _), ?_, fun i j k l => ?_⟩
    · rw [← map_sum, ← g.map_one]; exact congrArg g (Subtype.ext (by simpa))
    · rw [← map_mul, ← g.map_zero, ← apply_ite]; exact congrArg g (Subtype.ext ((mul ..).trans (by split <;> rfl)))
  obtain ⟨u, all⟩ := Set.countable_iff_exists_subset_range.1 (count.prod (Set.countable_univ (α := {r : ℚ // 0 < r})))
  let b (k : ℕ) : ℝ := (u k.unpair.1).2.1 ^ k.unpair.2
  have pos k : 0 < b k := pow_pos (Rat.cast_pos.2 (u _).2.2) _
  have ex (k : ℕ) : ∃ t : W.ring, (∃ f, toEnd f = t.1 ∧ rk f.range ≤ b k) ∧
      ∀ f (r : W.ring), H.To ((u k.unpair.1).1 k.unpair.2) f → toEnd f = r.1 → rk f.range ≤ b k → r = t := by
    by_cases h : ∃ f, ∃ r : W.ring, H.To ((u k.unpair.1).1 k.unpair.2) f ∧ toEnd f = r.1 ∧ rk f.range ≤ b k
    · obtain ⟨f, r, t, e⟩ := h; exact ⟨r, ⟨f, e⟩, fun g s v x _ => Subtype.ext (by rw [← x, ← e.1, H.eq v t (by simp)])⟩
    · exact ⟨0, ⟨0, rfl, by simpa using (pos k).le⟩, fun f r x y z => (h ⟨f, r, x, y, z⟩).elim⟩
  choose t le unique using ex
  obtain ⟨M, w, d, ρ, C, swaps, o, mor, conj, rank⟩ := exists_action W units t pos le
  refine ⟨M, w, swaps, ⟨{
    To a g := ∃ f, ∃ m : toEnd f ∈ W.ring, H.To a f ∧ ρ ⟨_, m⟩ = g
    one := ⟨1, one_mem _, H.one, ρ.map_one⟩
    mul := fun ⟨f, m, t, e⟩ ⟨g, n, u, k⟩ => ⟨f * g, mul_mem m n, H.mul t u, e ▸ k ▸ ρ.map_mul ⟨_, m⟩ ⟨_, n⟩⟩
    sub := fun ⟨f, m, t, e⟩ ⟨g, n, u, k⟩ => ⟨f - g, sub_mem m n, H.sub t u, e ▸ k ▸ ρ.map_sub ⟨_, m⟩ ⟨_, n⟩⟩
    eq := by rintro a b _ _ ⟨f, m, t, rfl⟩ ⟨g, n, u, rfl⟩ e; cases H.eq t u e; rfl
    div := d.div ∘ₗ H.div
    div_inf := by simp [H.div_inf, d.div_inf]
    divisorDegree_div := by simp [H.divisorDegree_div, d.divisorDegree_div]
    exists_to l s := let ⟨f, t, z⟩ := H.exists_to s; ⟨_, ⟨f, W.gen_mem (mem l s t), t, rfl⟩, o _ _ (mem l s t), mor _ _ (mor_toEnd z)⟩
    swap s t := by rintro ⟨f, m, x, rfl⟩ ⟨g, n, y, rfl⟩; exact conj s t _ _ (Subtype.ext (by
      rw [Subring.coe_mul, Subring.coe_mul, θ]; exact congrArg toEnd (H.conj x y)))
    test {a x r} m p h k := le_of_forall_lt_rat_imp_le fun q l => ?_ }⟩⟩
  obtain ⟨j, e⟩ := @all (a, ⟨q, Rat.cast_pos.1 (p.trans_lt l)⟩) ⟨m, trivial⟩
  have := p.trans_lt l
  refine le_of_pow_le (C := |C| * 16) this.le ((eventually_gt_atTop j).mono fun n g => ?_)
  obtain ⟨_, ⟨f, m, v, rfl⟩, x⟩ := k n
  have B : b (j.pair n) = q ^ n := by simp [b, e]
  rw [unique (j.pair n) f ⟨_, m⟩ (by simpa [e]) rfl ((H.rank v (h n)).trans (by rw [B]; gcongr))] at x
  have lt : (j.pair n + 1 : ℝ) ≤ (2 * n) ^ 2 := mod_cast (Nat.pair_lt_max_add_one_sq j n).trans_le (by gcongr; omega)
  grw [x, rank, B, le_abs_self C, lt]; exact le_of_eq (by ring)

end GaussianFoundations.Motives.Split
end
end

-- Motives/Readings/Values/ValueCharge.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function Equiv GaussianFoundations.Flag Filter Topology
variable {L : Lin} [World L] {S T : Finset Site} {γ : Gate Site Bool} {g : Perm Site} {y z : L.SubspaceFlag}

structure Moves (γ : Gate Site Bool) (g : Perm Site) : Prop where
  finite : ∃ U : Finset Site, ∀ s ∉ U, g s = s
  eq (x) : γ.1 x ∘ g = x

theorem exists_moves (g : Perm Site) (T : Finset Site) : ∃ γ σ, Moves γ σ ∧ ∀ s ∈ T, σ s = g s := by
  obtain ⟨σ, U, f, e⟩ : ∃ (σ : Perm Site) (U : Finset Site), (∀ s ∉ U, σ s = s) ∧ ∀ s ∈ T, σ s = g s := by
    induction T using Finset.induction with
    | empty => exact ⟨1, ∅, by simp⟩
    | insert a T _ ih =>
      obtain ⟨σ, U, f, e⟩ := ih
      exact ⟨Equiv.swap (σ a) (g a) * σ, U ∪ {σ a, g a}, by simp; grind, by simp; grind [σ.injective, g.injective]⟩
  refine ⟨⟨σ.arrowCongr (.refl _), U, U.finite_toSet, fun x b m => congrArg x (σ.symm_apply_eq.2 (f b m).symm), fun e b m => e ?_⟩,
    σ, ⟨⟨U, f⟩, fun x => by ext; simp⟩, e⟩
  exact by_contra fun n => n (by rwa [← f _ n, apply_symm_apply])

theorem ones_eq (s) : ones T s = if s ∈ T then 1 else 0 := by simp [ones]

namespace Bits
variable (B : Bits L)

def total (T : Finset Site) : L.SubspaceFlag := B.q (ones T)

theorem centred_total : Centred T (B.total T) := (B.centred _).mono fun s => by simp [ones_eq]

theorem norm_total : ‖B.total T‖ ^ 2 = T.card := by
  rw [← pair_self, total, B.pair_q, Finsupp.sum_of_support_subset (s := T)] <;> simp [ones_eq, Finset.subset_iff]

inductive MidpointHull (T : Finset Site) : L.SubspaceFlag → Prop
  | gate {γ : Gate Site Bool} : (∀ x, EqOn (γ.1 x) x T) → MidpointHull T (B.gate γ • B.total T)
  | mid {y z : L.SubspaceFlag} : MidpointHull T y → MidpointHull T z → MidpointHull T (mid y z)

variable {B} in
theorem MidpointHull.centred (h : B.MidpointHull T z) : ∃ U : Finset Site, Centred U z := by
  induction h with
  | @gate γ => exact let ⟨U, h⟩ := Gate.exists_finset γ; ⟨T ∪ U, B.centred_gate_smul (h.mono (by simp)) (B.centred_total.mono (by simp))⟩
  | mid _ _ h k => exact let ⟨U, h⟩ := h; let ⟨V, k⟩ := k; ⟨U ∪ V, ((h.mono (by simp)).add (k.mono (by simp))).smul _⟩

variable {B} in
theorem MidpointHull.copy_eq (h : B.MidpointHull T z) (m : Moves γ g) : copy g z = B.gate γ • z := by
  induction h with
  | @gate δ =>
    obtain ⟨U, f⟩ := m.finite
    rw [B.copy_gate_smul (δ := γ * δ * γ⁻¹) (γ.1.surjective.forall.2 (by simp [m.eq])), total, B.copy_q, ← B.move_q _ f m.eq]; simp [mul_smul]
  | mid _ _ h k => rw [aut_mid, ← h, ← k]; exact (isEmb_copy g).map_mid ..

theorem midpointHull_of_carries (h : ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) : B.MidpointHull T (B.gate γ • B.total S) := by
  have r : Reads (S.restrict : (Site → Bool) → _) T.card := .of_iff_gate_eqOn fun x y => restrict_eq_iff_eqOn.trans (h x y)
  obtain ⟨g, e⟩ := Perm.exists_map_finset_eq S T (((Reads.digits S).le r .rfl).antisymm (r.le (.digits S) .rfl))
  obtain ⟨δ, σ, ⟨⟨U, f⟩, m⟩, k⟩ := exists_moves g S
  replace e : σ '' S = T := by rw [image_congr k, ← e]; simp
  have key x y : EqOn x y T ↔ EqOn ((γ * δ⁻¹).1 x) ((γ * δ⁻¹).1 y) T := by
    obtain ⟨x, rfl⟩ := δ.1.surjective x; obtain ⟨y, rfl⟩ := δ.1.surjective y
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, Perm.coe_inv, symm_apply_apply, ← h]
    rw [← e, ← eqOn_comp_right_iff, m, m]
  let F (a : T → Bool) := T.restrict ((γ * δ⁻¹).1 (updateFinset default T a))
  have app x : F (T.restrict x) = T.restrict ((γ * δ⁻¹).1 x) := by rw [restrict_eq_iff_eqOn, ← key, ← restrict_eq_iff_eqOn, restrict_update]
  have inj : Injective F := fun a b q => by rwa [restrict_eq_iff_eqOn, ← key, ← restrict_eq_iff_eqOn, restrict_update, restrict_update] at q
  let ρ := Gate.ofPerm T (.ofBijective F inj.bijective_of_finite)
  have : B.gate ρ • B.gate δ • B.total S = B.total T := by
    rw [total, B.move_q _ f m, show (ones S).equivMapDomain σ = ones T by ext s; simp [ones_eq, show s ∈ T ↔ _ from (Set.ext_iff.1 e s).symm]]
    exact B.gate_q (Gate.ofPerm_on _) (by simp +contextual [ones_eq])
  simpa [← this, mul_smul] using MidpointHull.gate (B := B) (T := T) (γ := γ * δ⁻¹ * ρ⁻¹) <| ρ.1.surjective.forall.2 fun x => by
    simp [← restrict_eq_iff_eqOn, ρ, app]

theorem exists_shortest (T) : ∃ v : L.SubspaceFlag, (∃ z : ℕ → L.SubspaceFlag, (∀ n, B.MidpointHull T (z n)) ∧ Converges z atTop v) ∧ ∀ z, B.MidpointHull T z → ‖v‖ ^ 2 ≤ pair z v := by
  obtain ⟨v, m, l⟩ := Curved.Strong.exists_min (F := fun a : Sq (L.Sub Unit) => d2 0 a.1 ^ 2) (C := closure {a | B.MidpointHull T a.1})
    (fun _ _ => d2_mid_sq_le ..) (((continuous_const (y := Sq.mk 0)).dist continuous_id).pow 2) (fun _ => sq_nonneg _)
    (fun a h b k => map_mem_closure₂ (f := Curved.Nonpos.mid) (Sq.continuous_smul.comp ((continuous_const (y := 2⁻¹)).prodMk Sq.continuous_add)) h k
      fun _ h _ k => MidpointHull.mid h k) isClosed_closure ⟨⟨_⟩, subset_closure (MidpointHull.gate (γ := 1) fun _ _ _ => rfl)⟩
  obtain ⟨z, h, t⟩ := mem_closure_iff_seq_limit.1 m
  refine ⟨v.1, ⟨_, h, converges_iff.2 t⟩, fun z h => ?_⟩
  have := l ⟨z⟩ (subset_closure h)
  simp [d2_sq] at this; linarith [Flag.pair_comm z v.1]

def value (T : Finset Site) : L.SubspaceFlag := (B.exists_shortest T).choose

theorem exists_converges (T) : ∃ z : ℕ → L.SubspaceFlag, (∀ n, B.MidpointHull T (z n)) ∧ Converges z atTop (B.value T) := (B.exists_shortest T).choose_spec.1

variable {B} in
theorem MidpointHull.le_pair (h : B.MidpointHull T z) : ‖B.value T‖ ^ 2 ≤ pair z (B.value T) := (B.exists_shortest T).choose_spec.2 z h

theorem le_pair_value {c} (τ : Aut L) (h : ∀ γ : Gate Site Bool, (∀ x, EqOn (γ.1 x) x T) → c ≤ pair (τ • B.gate γ • B.total T) y) :
    c ≤ pair (τ • B.value T) y := by
  obtain ⟨z, m, t⟩ := B.exists_converges T
  refine ge_of_tendsto' ((t.aut τ).pair (.const y)) fun n => (m n).rec (motive := fun z _ => c ≤ pair (τ • z) y) (h _) fun _ _ h k => ?_
  grw [aut_mid, ← le_pair_mid]; linarith

theorem gate_smul_value_of_eqOn_iff (h : ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) : B.gate γ • B.value S = B.value T := by
  have key {S T : Finset Site} {γ : Gate Site Bool} (h : ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) :
      ‖B.value T‖ ^ 2 ≤ pair (B.gate γ • B.value S) (B.value T) := B.le_pair_value _ fun δ k => by
    rw [← mul_smul, ← map_mul]
    refine (B.midpointHull_of_carries (S := S) (T := T) (γ := γ * δ) fun x y => Iff.trans ?_ (h (δ.1 x) (δ.1 y))).le_pair
    exact forall₂_congr fun _ m => by rw [k x m, k y m]
  have := key (S := T) (T := S) (γ := γ⁻¹) (by simp [h])
  rw [← pair_aut (B.gate γ), map_inv, smul_inv_smul, Flag.pair_comm] at this
  exact eq_of_le_pair (by rw [norm_aut]; linarith [key h])

theorem gate_smul_value_eq_self (k : ∀ x, EqOn (γ.1 x) x T) : B.gate γ • B.value T = B.value T :=
  B.gate_smul_value_of_eqOn_iff fun x y => forall₂_congr fun _ m => by rw [k x m, k y m]

theorem centred_value (T : Finset Site) : Centred T (B.value T) := by
  obtain ⟨z, m, t⟩ := B.exists_converges T
  choose U c using fun n => (m n).centred
  refine ⟨fun a => (on_iff T.countable_toSet).2 fun g f => ?_, t.isIn (closed_neutral _) (.of_forall fun n => (c n).neutral),
    tendsto_nhds_unique t.mean (by simp [(c _).mean])⟩
  refine DFunLike.congr_fun ((t.map (isEmb_copy g).toIsSpec).unique (Tendsto.congr (fun n => ?_) t)) a
  obtain ⟨γ, σ, k, e⟩ := exists_moves g (T ∪ U n)
  have : copy σ (z n) = copy g (z n) := Flag.ext fun a => On.congr ((c n).lies a) fun s h => e s (by simp_all)
  rw [← d2_aut (B.gate γ), ← (m n).copy_eq k, this, B.gate_smul_value_eq_self fun x s h => ?_]
  simpa [e s (by simp_all), f s h] using congrFun (k.eq x) s

theorem norm_le_pair (l : S ⊆ T) : ‖B.value S‖ ^ 2 ≤ pair (B.value T) (B.value S) := by
  rw [← one_smul (Aut L) (B.value T)]; refine B.le_pair_value _ fun γ k => ?_
  have e : B.total T = B.total S + B.total (T \ S) := .trans (congrArg B.q (by ext; simp [ones_eq]; grind)) (B.q_add ..)
  conv_rhs => rw [one_smul, ← B.gate_smul_value_eq_self fun x => (k x).mono l, pair_aut, e]
  grw [← le_pair_add_left, B.centred_total.pair (S := (T \ S : Finset Site)) (B.centred_value S) (by simp [disjoint_sdiff_left])]
  simpa using (MidpointHull.gate (B := B) (T := S) (γ := 1) fun _ _ _ => rfl).le_pair

def var (n : ℕ) : ℝ := ‖B.value (Infinite.exists_subset_card_eq Site n).choose‖ ^ 2

theorem law_value (c : S.card = T.card) : (B.value S).law = (B.value T).law := by
  obtain ⟨g, e⟩ := Perm.exists_map_finset_eq S T c
  obtain ⟨γ, σ, m, k⟩ := exists_moves g S
  rw [← B.gate_smul_value_of_eqOn_iff (γ := γ) (S := S) (T := T) fun x y => ?_, law_aut]
  rw [← e, Finset.coe_map, coe_toEmbedding, ← image_congr k, ← eqOn_comp_right_iff, m.eq, m.eq]

theorem norm_value (T) : ‖B.value T‖ ^ 2 = B.var T.card := by
  rw [var, Flag.norm_sq, Flag.norm_sq, B.law_value (Infinite.exists_subset_card_eq Site T.card).choose_spec]

theorem var_le (n) : B.var n ≤ n := by
  obtain ⟨T, rfl⟩ := Infinite.exists_subset_card_eq Site n
  have := (MidpointHull.gate (B := B) (T := T) (γ := 1) fun _ _ _ => rfl).le_pair
  rw [map_one, one_smul] at this
  linarith [sq_nonneg (d2 (B.total T) (B.value T)), d2_sq (B.total T) (B.value T), B.norm_value T, B.norm_total (T := T)]

theorem d2_value (l : S ⊆ T) : d2 (B.value S) (B.value T) ^ 2 ≤ B.var T.card - B.var S.card := by
  rw [d2_comm, d2_sq, ← norm_value, ← norm_value]; linarith [B.norm_le_pair l]

theorem d2_add_value (d : Disjoint S T) :
    d2 (B.value S + B.value T) (B.value (S ∪ T)) ^ 2 ≤ B.var (S.card + T.card) - B.var S.card - B.var T.card := by
  rw [d2_comm, d2_sq, Flag.norm_add_sq, (B.centred_value S).pair (B.centred_value T) (by simpa), ← Finset.card_union_of_disjoint d]
  grw [← le_pair_add_right, ← B.norm_le_pair Finset.subset_union_left, ← B.norm_le_pair Finset.subset_union_right]
  simp only [norm_value]; linarith

end Bits
end GaussianFoundations.Motives.Readings.Values
end
end

-- Motives/Readings/Values/CentralLimit.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function GaussianFoundations.Flag Filter Topology MeasureTheory ProbabilityTheory
variable {L : Lin} [World L] {s s' : Site} {e f e' f' : ℕ → Site} {k : ℕ} {α κ : ℝ}

def Apart (s : Site) (e f : ℕ → Site) : Prop := ∀ i j, (e i = e j ↔ i = j) ∧ (f i = f j ↔ i = j) ∧ e i ≠ f j ∧ e i ≠ s ∧ f i ≠ s

namespace Bits
variable (B : Bits L)

def tree (s : Site) : ℕ → (ℕ → Site) → L.SubspaceFlag
  | 0, e => B.added (e 0) s
  | k + 1, e => mid (tree s k fun i => e (2 * i)) (tree s k fun i => e (2 * i + 1))

theorem tree_induction (p : L.SubspaceFlag → Prop) (m : ∀ y z, p y → p z → p (mid y z)) (h : ∀ i < 2 ^ k, p (B.added (e i) s)) : p (B.tree s k e) := by
  induction k generalizing e with
  | zero => exact h 0 one_pos
  | succ k ih => exact m _ _ (ih fun i l => h _ (by lia)) (ih fun i l => h _ (by lia))

theorem copy_tree (g) : copy g (B.tree s k e) = B.tree (g s) k fun i => g (e i) := by
  induction k generalizing e with
  | zero => exact B.copy_added g
  | succ k ih => simp only [tree, (isEmb_copy g).map_mid, ih]

theorem d2_tree_eq (h : Apart s e f) (h' : Apart s' e' f') : d2 (B.tree s k e) (B.tree s k f) = d2 (B.tree s' k e') (B.tree s' k f') := by
  obtain ⟨g, q⟩ := Site.exists_perm (u := Option.elim' s (Sum.elim e f)) (v := Option.elim' s' (Sum.elim e' f')) <| by
    rintro (_ | i | i) (_ | j | j) <;> simp only [Option.elim', Sum.elim_inl, Sum.elim_inr]
    exacts [by grind [h j j, h' j j], by grind [h j j, h' j j], by simp [h i i, h' i i], by simp [h i j, h' i j], by simp [h i j, h' i j],
      by simp [h i i, h' i i], by grind [h j i, h' j i], by simp [h i j, h' i j]]
  simp [Option.forall] at q
  simp only [← (isEmb_copy g).d2 (B.tree s k e), copy_tree, q]

variable {B} (cost : ∀ i s, i ≠ s → d2 (B.added i s) (B.bit s) = α)

include cost in
theorem d2_added {i j} (n : i ≠ j) (hi : i ≠ s) (hj : j ≠ s) : d2 (B.added i s) (B.added j s) = α := by
  have fix : B.gate (addBit j i) • B.bit s = B.bit s := B.gate_smul_eq_self_of_disjoint (addBit_on j i) B.centred_bit (by simp [hi.symm, hj.symm])
  have : addBit j s * addBit j i * addBit i s = addBit i s * addBit j i := gate_ext fun x t => by
    by_cases e : t = s <;> simp [addBit_apply, e, n.symm, hi, hj, hi.symm]
  rw [← cost i s hi, ← d2_aut (B.gate (addBit j s * addBit j i)) _ (B.bit s)]; unfold added
  rw [← mul_smul, ← map_mul, this]; simp only [map_mul, mul_smul, fix]

include cost in
theorem d2_tree (h : Apart s e f) : d2 (B.tree s k e) (B.tree s k f) ^ 2 ≤ α ^ 2 / 2 ^ k := by
  induction k generalizing e f with
  | zero => obtain ⟨-, -, n, a, b⟩ := h 0 0; simp [tree, d2_added cost n a b]
  | succ k ih =>
    have halve {a a' b b' : L.SubspaceFlag} {D} (h₁ : d2 a b = D) (h₂ : d2 a b' = D) (h₃ : d2 a' b = D) (h₄ : d2 a' b' = D) (h₅ : d2 a a' = D) (h₆ : d2 b b' = D) :
        d2 (mid a a') (mid b b') ^ 2 ≤ D ^ 2 / 2 := by
      grw [d2_mid_sq_le, d2_comm _ b, d2_comm _ b', d2_mid_sq_le, d2_mid_sq_le]
      simp only [d2_comm b a, d2_comm b a', d2_comm b', *]; linarith
    refine (halve (D := d2 (B.tree s k e) (B.tree s k f)) ?_ ?_ ?_ ?_ ?_ ?_).trans (by grw [ih h, div_div, pow_succ 2]) <;>
      refine B.d2_tree_eq (fun i j => ?_) h <;> simp [fun i j => (h i j).1, fun i j => (h i j).2.1, fun i j => (h i j).2.2.1, fun i => (h i i).2.2.2] <;> lia

include cost in
theorem norm_tree (h : Injective e) (n : ∀ i, e i ≠ s) : ‖B.tree s (k + 1) e‖ ≤ 1 - α ^ 2 / 8 := by
  induction k generalizing e with
  | zero =>
    have u := d2_sq (B.added (e 0) s) (B.added (e 1) s)
    have v := norm_mid_sq (B.added (e 0) s) (B.added (e 1) s)
    have w i : ‖B.added i s‖ = 1 := by simp [added]
    simp only [d2_added cost (h.ne zero_ne_one) (n 0) (n 1), w] at u v
    show ‖mid (B.added (e 0) s) (B.added (e 1) s)‖ ≤ _; linarith [sq_nonneg (‖mid (B.added (e 0) s) (B.added (e 1) s)‖ - 1)]
  | succ k ih => grw [tree, norm_mid_le, ih (by simp [Injective, h.eq_iff]) fun _ => n _, ih (by simp [Injective, h.eq_iff]) fun _ => n _]; simp

include cost in
theorem pair_tree (h : Injective e) (n : ∀ i, e i ≠ s) {T : Finset Site} (m : ∀ i < 2 ^ (k + 1), e i ∈ T) (o : s ∉ T) :
    α ^ 2 / 8 ≤ pair (B.tree s (k + 1) e) (B.total T) := by
  let ξ := ones T + .single s 1
  have all : 1 ≤ pair (B.tree s (k + 1) e) (B.q ξ) := B.tree_induction (1 ≤ pair · (B.q ξ)) (fun y z _ _ => by linarith [le_pair_mid (B.q ξ) y z]) fun i l => by
    rw [← B.gate_q (addBit_on (e i) s) (by simp [ξ, ones_eq, m i l, o, n i]), added, pair_aut, pair_bit]; simp [ξ, ones_eq, o]
  have one := (abs_le.1 (abs_pair_le (B.tree s (k + 1) e) (B.neg.bit s))).1
  rw [norm_bit] at one
  grw [show B.total T = B.q ξ + B.neg.bit s from .trans (congrArg B.q (by simp [ξ])) (B.q_add ..), ← le_pair_add_right]
  linarith [norm_tree (k := k) cost h n]

include cost in
theorem le_var (k : ℕ) : α ^ 2 / 8 ≤ √(α ^ 2 / 2 ^ (k + 1)) * √(B.var (2 ^ (k + 1))) := by
  let E := Infinite.natEmbedding Site
  have inj : Injective fun i => E (2 * i) := by simp [Injective]
  let T := (Finset.range (2 ^ (k + 1))).map ⟨_, inj⟩
  have mem i (l : i < 2 ^ (k + 1)) : E (2 * i) ∈ T := by simpa [T]
  let y s := B.tree s (k + 1) fun i => E (2 * i)
  have lower {z} (m : B.MidpointHull T z) : ∀ᶠ s in cofinite, (∀ i, E i ≠ s) → α ^ 2 / 8 ≤ pair z (y s) := by
    induction m with
    | @gate γ keep =>
      obtain ⟨U, g⟩ := Gate.exists_finset γ
      filter_upwards [U.eventually_cofinite_notMem] with s o n
      have : B.gate γ • y s = y s := B.tree_induction (fun y => B.gate γ • y = y) (by simp +contextual [aut_mid]) fun i l => by
        have : γ * addBit (E (2 * i)) s = addBit (E (2 * i)) s * γ := gate_ext fun x t => by
          have := keep x (mem i l)
          have := @g.reads ((addBit (E (2 * i)) s).1 x) x (fun t m => by simp [addBit_apply]; grind) t
          by_cases m : t ∈ U <;> simp_all [addBit_apply, g.writes]; grind
        rw [added, ← mul_smul, ← map_mul, this, map_mul, mul_smul, B.gate_smul_eq_self_of_disjoint g B.centred_bit (by simpa)]
      rw [← this, pair_aut, Flag.pair_comm]; exact pair_tree cost inj (fun _ => n _) mem (by simp [T, n])
    | mid _ _ h k => filter_upwards [h, k] with s h k n; grw [← le_pair_mid]; linarith [h n, k n]
  obtain ⟨z, m, t⟩ := B.exists_converges T
  rw [show √(B.var (2 ^ (k + 1))) = ‖B.value T‖ by rw [← Real.sqrt_sq (Flag.norm_nonneg _), norm_value]; simp [T]]
  rw [← zero_add (_ * ‖B.value T‖)]; refine ge_of_tendsto' (t.add_const _) fun j => ?_
  obtain ⟨u, -, o⟩ := Site.exists_new Unit ((countable_range E).union (lower (m j)).countable)
  replace o := o (); generalize u () = s at o
  have n i : E i ≠ s := fun e => o (.inl ⟨i, e⟩)
  have l : α ^ 2 / 8 ≤ pair (z j) (y s) := by_contra fun h => o (.inr fun k => h (k n))
  let y' := B.tree s (k + 1) fun i => E (2 * i + 1)
  have c : Centred (↑T)ᶜ y' := B.tree_induction _ (fun _ _ h k => (Centred.add h k).smul _) fun i _ =>
    (B.centred_gate_smul (addBit_on _ s) (B.centred_bit.mono (by simp))).mono (by simp [insert_subset_iff, T, n]; lia)
  have a := (abs_le.1 (abs_pair_sub_le (z j) (B.value T) (y s))).2
  have b := (abs_le.1 (abs_pair_sub_le (y s) y' (B.value T))).2
  grw [c.pair (B.centred_value T) disjoint_compl_left, Real.le_sqrt_of_sq_le (d2_tree cost fun i j => by simp [n]; lia)] at b
  · grw [(norm_tree cost inj fun _ => n _).trans (sub_le_self 1 (by positivity))] at a
    exacts [by linarith [Flag.pair_comm (y s) (B.value T)], d2_nonneg ..]
  · simp

variable (B) in
include B in
theorem exists_rate : ∃ B : Bits L, ∃ κ ∈ Ioc 0 1, Tendsto (fun n => B.var n / n) atTop (𝓝 κ) := by
  obtain ⟨B, α, l, cost⟩ := B.exists_sign
  have pos : 0 < α := lt_of_lt_of_le (by positivity) l
  have sub : Subadditive (-B.var ·) := fun a b => by
    obtain ⟨T, e⟩ := Infinite.exists_subset_card_eq Site (a + b)
    obtain ⟨S, l, rfl⟩ := T.exists_subset_card_eq (n := a) (by lia)
    have := (sq_nonneg _).trans (B.d2_add_value (Finset.disjoint_sdiff (s := S) (t := T)))
    simp [Finset.card_sdiff_of_subset l, e] at this ⊢; linarith
  have le n : B.var n / n ≤ 1 := div_le_one_of_le₀ (B.var_le n) n.cast_nonneg
  have t := (sub.tendsto_lim ⟨-1, forall_mem_range.2 fun n => by simp [neg_div, le]⟩).neg
  simp only [neg_div, neg_neg] at t
  refine ⟨B, _, ⟨?_, le_of_tendsto' t le⟩, t⟩
  have : α ^ 2 / 8 ≤ _ := ge_of_tendsto' ((t.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))).const_mul (α ^ 2)).sqrt
    fun k => (le_var cost k).trans_eq (by rw [← Real.sqrt_mul (by positivity)]; congr 1; simp; ring)
  exact pos_of_mul_pos_right (Real.sqrt_pos.1 (this.trans_lt' (by positivity))) (sq_nonneg α)

theorem exists_blocks (U : Finset Site) (m : ℕ) (T : Finset Site) (l : m * U.card ≤ T.card) : ∃ z : L.SubspaceFlag, Centred T z ∧ ‖z‖ ^ 2 = m * B.var U.card ∧
    (∀ t, charFun z.law t = charFun (B.value U).law t ^ m) ∧ ∀ T' ⊇ T, m * B.var U.card ≤ pair (B.value T') z := by
  induction m generalizing T with
  | zero => exact ⟨0, .zero, by simp, fun t => by simpa using charFun_smul (0 : L.SubspaceFlag) le_rfl t, by simp⟩
  | succ m ih =>
    obtain ⟨S, s, e⟩ := T.exists_subset_card_eq (n := U.card) (by nlinarith)
    obtain ⟨z, c, n, f, p⟩ := ih (T \ S) (by rw [Finset.card_sdiff_of_subset s]; lia)
    have d : Disjoint ((T \ S : Finset Site) : Set Site) S := by simp [disjoint_sdiff_left]
    have k := B.centred_value S
    refine ⟨z + B.value S, (c.mono (by simp)).add (k.mono s), ?_, fun t => ?_, fun T' h => ?_⟩
    · simp [Flag.norm_add_sq, n, c.pair k d, norm_value, e, add_mul]
    · rw [charFun_add c.lies k.lies d, f, B.law_value e, pow_succ]
    · grw [← le_pair_add_right, ← p T' (Finset.sdiff_subset.trans h), ← B.norm_le_pair (s.trans h)]; simp [norm_value, e, add_mul]

theorem gaussian (pos : 0 < κ) (rate : Tendsto (fun n => B.var n / n) atTop (𝓝 κ)) {T : ℕ → Finset Site} (big : Tendsto (T · |>.card) atTop atTop)
    {f : ℝ → ℝ} (C : ℝ) : Continuous f → (∀ x, |f x| ≤ C * (x ^ 2 + 1)) →
    Tendsto (fun n => ∫ x, f x ∂((√(κ * (T n).card))⁻¹ • B.value (T n)).law) atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  have nn (x : ℝ) : 0 ≤ (√x)⁻¹ := by positivity
  replace rate := rate.div_const κ; rw [div_self pos.ne'] at rate
  have v : Tendsto (fun n => ‖(√(κ * (T n).card))⁻¹ • B.value (T n)‖ ^ 2) atTop (𝓝 1) := (rate.comp big).congr fun n => by
    rw [Flag.norm_smul _ (nn _), mul_pow, norm_value, inv_pow, Real.sq_sqrt (by positivity)]; simp; ring
  refine tendsto_gaussian (fun t => Metric.tendsto_nhds.2 fun ε p => ?_) v C
  obtain ⟨b, l, h⟩ := ((((rate.sqrt.const_mul 2).const_sub 1).add_const 1).sqrt.const_mul |t| |>.eventually_lt_const (u := ε) (by norm_num [p])
    |>.and (rate.eventually_const_lt one_pos)).exists
  obtain ⟨U, rfl⟩ := Infinite.exists_subset_card_eq Site b
  have b : 0 < U.card := Nat.pos_of_ne_zero fun e => by simp [e] at h
  replace h : 0 < B.var U.card := by rwa [div_pos_iff_of_pos_right pos, div_pos_iff_of_pos_right (by positivity)] at h
  have := isProbability (B.value U)
  have many := (Nat.tendsto_div_const_atTop b.ne').comp big
  have clt := (tendsto_charFun_inv_sqrt_mul_pow (P := (B.value U).law) (X := ((√(B.var U.card))⁻¹ * ·)) (by fun_prop)
    ((integral_const_mul _ id).trans (mul_eq_zero_of_right _ (B.centred_value U).mean))
    (by simp [mul_pow, integral_const_mul, ← Flag.norm_sq, norm_value, h.le, h.ne']) t).comp many
  have share := (tendsto_nat_floor_mul_div_atTop (a := (U.card : ℝ)⁻¹) (by positivity)).comp (tendsto_natCast_atTop_atTop.comp big)
  have lim := (((v.sub (((share.const_mul (B.var U.card)).div_const κ).sqrt.const_mul 2)).add_const 1).sqrt.const_mul |t|).add
    (tendsto_iff_dist_tendsto_zero.1 clt)
  filter_upwards [lim.eventually_lt_const ((add_zero _).trans_lt l), many.eventually_gt_atTop 0] with n l m
  simp only [Function.comp_apply, inv_mul_eq_div (U.card : ℝ), Nat.floor_div_eq_div, charFun_map_mul] at l m
  obtain ⟨z, -, s, c, q⟩ := B.exists_blocks U _ (T n) (Nat.div_mul_le_self ..)
  generalize (T n).card / U.card = k at *
  refine (dist_triangle _ (charFun ((√(k * B.var U.card))⁻¹ • z).law t) _).trans_lt (l.trans_le' (add_le_add ?_ (le_of_eq ?_)))
  · grw [dist_charFun, d2_eq]; gcongr
    · grw [pair_smul_left _ _ (nn _), pair_smul_right _ _ (nn _), ← q _ subset_rfl, inv_mul_eq_div, inv_mul_eq_div, Real.div_sqrt, ← Real.sqrt_div (by positivity)]
      exact le_of_eq (by congr 1; ring)
    · rw [Flag.norm_smul _ (nn _), mul_pow, s, inv_pow, Real.sq_sqrt (by positivity)]; exact inv_mul_le_one
  · rw [charFun_smul _ (nn _), c]; simp [mul_assoc]

end Bits
end GaussianFoundations.Motives.Readings.Values
end
end

-- Integers/Interpolation/Curves.lean
section
namespace GaussianFoundations.Integers

instance curveGraphs : CurveGraphs := ⟨fun c => ⟨c.reg_le_alg, inferInstance, inferInstance, inferInstance⟩⟩

end GaussianFoundations.Integers
end

-- SlidingFunctions/FunctionSpace/RemoteFilter.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {Z : Flow} {f : Z → ℝ} {a : ℝ}

def remote (Z : Flow) : Filter Z := comk (fun S => Tendsto (fun ξ => volume.restrict (unitBand Z ξ) S) atTop (𝓝 0)) (by simp)
  (fun _ h _ l => tendsto_nhds_bot_mono' h fun _ => measure_mono l)
  fun _ h _ k => tendsto_nhds_bot_mono' (by simpa using h.add k) fun _ => measure_union_le ..

theorem mem_remote {S : Set Z} : S ∈ remote Z ↔ Tendsto (fun ξ => volume (Sᶜ ∩ unitBand Z ξ)) atTop (𝓝 0) := by
  simp [remote, Measure.restrict_apply' (band_measurableSet ..)]

instance : (remote Z).NeBot := ⟨fun h => by simpa [mem_remote] using empty_mem_iff_bot.2 h⟩

theorem tendsto_pos_remote : Tendsto Z.pos (remote Z) atTop := tendsto_atTop.2 fun b => mem_remote.2 <| tendsto_nhds_of_eventually_eq <|
  (eventually_ge_atTop b).mono fun _ l => measure_mono_null (fun _ h => h.1 (l.trans h.2.1)) measure_empty

theorem tendsto_mul_remote (u : Z) : Tendsto (u * ·) (remote Z) (remote Z) := fun S h =>
  mem_remote.2 <| ((mem_remote.1 h).comp (tendsto_atTop_add_const_left _ (Z.pos u) tendsto_id)).congr fun ξ => by
    rw [Function.comp, ← measure_preimage_mul _ u]; congr 1; ext; simp [unitBand, add_assoc]

theorem tendsto_remote (h : BddReal f) (t : Tendsto (fun ξ => ∫ z in unitBand Z ξ, |f z - a|) atTop (𝓝 0)) : Tendsto f (remote Z) (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun ε p => (ENNReal.tendsto_toReal_zero_iff).1 (squeeze_zero (by simp) (fun ξ => ?_) (zero_div ε ▸ t.div_const ε))
  rw [le_div_iff₀' p]
  convert mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (unitBand Z ξ)) (f := (|f · - a|)) (.of_forall fun _ => abs_nonneg _)
    (h.sub (.const a)).abs.integrable ε
  simp [Measure.real, compl_ofPred, dist_eq]

theorem Tower.total_remote {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) (h : Confined f) :
    Tendsto (T.total f) (remote Z) (𝓝 (∫ ζ, f ζ)) := tendsto_remote (T.bddReal_total h measurable_id) (T.tendsto_mean_total h)

end GaussianFoundations.SlidingFunctions
end
end

