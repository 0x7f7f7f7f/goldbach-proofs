import Conjectures.Bsd.PortErStripZeroFree.L045
import Conjectures.Bsd.PortErStripZeroFree.L046
import Conjectures.Bsd.PortErStripZeroFree.L048
import Conjectures.Bsd.PortErStripZeroFree.L051
import Conjectures.Bsd.PortErStripZeroFree.L052

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Orbits/Congruence.lean
section
noncomputable section
namespace GaussianFoundations.Orbits
end GaussianFoundations.Orbits
section
open GaussianFoundations GaussianFoundations.Orbits
open Lin.Sub Filter Topology MeasureTheory Places
variable {Z : Flow} {π : Primes Z} {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {d : PrimeDivisors L π.P} {B : Z → L.Sub ι} {ε δ : ℝ}

structure GaussianFoundations.Orbits.Lipschitz (d : PrimeDivisors L π.P) (B : Z → L.Sub ι) : Prop where
  bdl (z) : Bdl (B z)
  ht_le : ∃ C, ∀ z, ht (B z) ≤ C * Z.exp z
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j ≥ (1 : ℕ),
    distAt ((h * Z.exp z * Z.pos (π.cls p)) • d.div p) (B (z * π.cls p ^ j)) (B z) ≤ C * h

theorem GaussianFoundations.Code.Lipschitz.family {c : Code L π} (h : c.Lipschitz) : Orbits.Lipschitz c.toPrimeDivisors c.A := ⟨c.bdl, c.ht_le, h⟩

theorem GaussianFoundations.Orbits.posDiv_depth (d : PrimeDivisors L π.P) {h : ℝ} (pos : 0 < h) (z p) : PosDiv ((h * Z.exp z * Z.pos (π.cls p)) • d.div p) :=
  Reduction.posDiv_prime d p (mul_pos (mul_pos pos (Z.exp_pos z)) (π.pos_pos p))

theorem GaussianFoundations.Orbits.Lipschitz.small (l : Lipschitz d B) {h : ℝ} (pos : 0 < h) (ε₀ : 0 < ε) :
    ∀ᶠ p in cofinite, ∀ z, ht (B z) ≤ ddeg ((h * Z.exp z * Z.pos (π.cls p)) • d.div p) * ε := by
  obtain ⟨C, b⟩ := l.ht_le
  filter_upwards [(π.tendsto_pos.const_mul_atTop (mul_pos pos ε₀)).eventually_ge_atTop C] with p k z
  rw [map_smul, d.divisorDegree_div, smul_eq_mul]
  linarith [b z, mul_le_mul_of_nonneg_right k (Z.exp_pos z).le]

variable [Sheaves L]

namespace GaussianFoundations.Orbits.Lipschitz
end GaussianFoundations.Orbits.Lipschitz
section
open GaussianFoundations GaussianFoundations.Orbits GaussianFoundations.Orbits.Lipschitz

theorem GaussianFoundations.Orbits.Lipschitz.const {X : L.Sub ι} (n : Neutral X) : Lipschitz d fun _ => X :=
  ⟨fun _ => n.1, ⟨0, by simp [n.2]⟩, 0, fun h pos => .of_forall fun p z _ _ => by simp [distAt_self (posDiv_depth d pos z p)]⟩

variable (l : Lipschitz d B)
include l

omit [Sheaves L] in
theorem GaussianFoundations.Orbits.Lipschitz.perm (g) : Lipschitz d fun z => perm g (B z) :=
  ⟨fun z => Invariant.bdl_perm g (l.bdl z), by simpa only [Invariant.ht_perm g (l.bdl _)] using l.ht_le, by simpa only [distAt_perm] using l.congruent⟩

theorem GaussianFoundations.Orbits.Lipschitz.prod {B' : Z → L.Sub κ} (l' : Lipschitz d B') : Lipschitz d fun z => (B z).prod (B' z) := by
  obtain ⟨b, ⟨C, t⟩, D, c⟩ := l
  obtain ⟨b', ⟨C', t'⟩, D', c'⟩ := l'
  refine ⟨fun z => Bdl.prod (b z) (b' z), ⟨C + C', fun z => by linarith [ht_prod (b z) (b' z), t z, t' z]⟩, D + D', fun h pos => ?_⟩
  filter_upwards [c h pos, c' h pos] with p c c' z j k
  rw [distAt_prod (posDiv_depth d pos z p)]; linarith [c z j k, c' z j k]

theorem GaussianFoundations.Orbits.Lipschitz.step {B' : Z → L.Sub κ} (b : ∀ z, Bdl (B' z)) (t : ∀ z, ht (B' z) ≤ ht (B z))
    (le : ∀ {V} (_ : PosDiv V) (z' z ε), ht (B z) ≤ ddeg V * ε →
      dist (red V (B' z')) (red V (B' z)) ≤ 2 * (dist (red V (B z')) (red V (B z)) + ε)) : Lipschitz d B' := by
  obtain ⟨C, c⟩ := l.congruent
  refine ⟨b, l.ht_le.imp fun _ k z => (t z).trans (k z), 2 * (C + 1), fun h pos => ?_⟩
  filter_upwards [c h pos, l.small pos pos] with p c s z j k
  have v := posDiv_depth d pos z p
  have := le v (z * π.cls p ^ j) z h (s z)
  simp only [← distAt_eq v] at this
  linarith [c z j k]

theorem GaussianFoundations.Orbits.Lipschitz.map (f : Mat ι κ) {r} (e : ∀ z, rk ((B z).map f) = r) : Lipschitz d fun z => (B z).map f := by
  refine l.step (fun z => Bdl.map (l.bdl z)) (fun z => ht_map_le f (l.bdl z)) fun {V} v z' z ε s => ?_
  have b := l.bdl z
  have : exc (red V ((B z).map f)) ((red V (B z)).map f) ≤ ε := by
    rw [excess_of_ge₂ ((red V).map_le ..), Spec.rk_eq, ← mul_le_mul_iff_right₀ v.pos, mul_sub, mul_rk_map_red v.nonneg]
    linarith [lenAt_liouville f V b, ht_nonneg (X := B z ⊓ ker f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), ht_nonneg (Bdl.map (f := f) b)]
  rw [dist_comm, dist_comm (red V (B z')), dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, e, e]
  linarith [excess_triangle₄ (red V ((B z).map f)) ((red V (B z)).map f) (red V ((B z').map f)),
    (excess_mono₃ le_rfl ((red V).map_le (B z') f)).trans ((excess_map_le₃ f (red V (B z)) _).trans (excess_le_dist₂ ..))]

theorem GaussianFoundations.Orbits.Lipschitz.comap (f : Mat κ ι) {r} (e : ∀ z, rk ((B z).comap f) = r) : Lipschitz d fun z => (B z).comap f := by
  refine l.step (fun z => Bdl.comap (l.bdl z)) (fun z => ht_comap_le f (l.bdl z)) fun {V} v z' z ε s => ?_
  have n : Neutral (Lin.Sub.map f ⊤ : L.Sub ι) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have : exc ((red V (B z)).comap f) (red V ((B z).comap f)) ≤ ε := by
    rw [excess_of_ge₂ ((red V).comap_le ..), Spec.rk_eq, rk_comap, rk_comap, ← (red V).map_top, ← red_map f Neutral.top, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
      rk_inf_red v, Spec.rk_eq, ← mul_le_mul_iff_right₀ v.pos]
    linarith [distAt_liouville v.nonneg n.1 (l.bdl z), n.2]
  rw [dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, e, e]
  linarith [excess_triangle₄ (red V ((B z').comap f)) ((red V (B z)).comap f) (red V ((B z).comap f)),
    (excess_mono₃ ((red V).comap_le (B z') f) le_rfl).trans ((excess_comap_le₄ f _ (red V (B z))).trans (excess_le_dist₂ ..))]

end

variable [Places L] {c : Curve L Z} {X Y : L.Sub ι}

theorem GaussianFoundations.Orbits.Lipschitz.tr (l : Lipschitz d c.A) (h : c.Expr X) : Lipschitz d fun z => c.tr z X := by
  refine Class.adjoin_induction (p := fun X => Lipschitz d fun z => c.tr z X) h (fun X h => ?_) (fun g => ?_) (fun X Y h h' a b => ?_)
    (fun f X h a => ?_) fun f X h a => ?_
  · simpa only [c.tr_const h] using const (c.C.neutral h)
  · simp only [c.tr_perm, c.tr_code]
    obtain ⟨b, ⟨C, t⟩, D, k⟩ := l
    refine perm ⟨fun _ => b _, ⟨C * Z.exp g.2, fun z => by simpa [mul_assoc] using t (g.2 * z)⟩, D / Z.exp g.2, fun h pos => ?_⟩ _
    have := Z.exp_pos g.2
    filter_upwards [k (h / Z.exp g.2) (by positivity)] with p k z j i
    convert k (g.2 * z) j i using 1
    · rw [mul_assoc g.2, Z.exp_mul]; congr 2; field_simp
    · ring
  · have e z := ((c.tr z).map_inf (c.alg_of_expr h) (c.alg_of_expr h')).trans (inf_eq_comap ..)
    simpa only [e] using (a.prod b).comap (.pair 1 1) (r := rk (X ⊓ Y)) fun z => by rw [← e, c.rk_tr]
  · have e z := (c.tr z).map_map f (c.alg_of_expr h)
    simpa only [e] using a.map f (r := rk (X.map f)) fun z => by rw [← e, c.rk_tr]
  · have e z := (c.tr z).map_comap f (c.alg_of_expr h)
    simpa only [e] using a.comap f (r := rk (X.comap f)) fun z => by rw [← e, c.rk_tr]

variable (d) (p : π.P)

def GaussianFoundations.Orbits.above : Measure L.Place := volume.withDensity fun v => .ofReal (order (d.div p) v)

theorem GaussianFoundations.Orbits.integral_above (g : L.Place → ℝ) : ∫ v, g v ∂above d p = ∫ v, order (d.div p) v * g v := by
  rw [above, integral_withDensity_eq_integral_toReal_smul (measurable_order _).ennreal_ofReal (by simp)]; simp [order_nonneg]

instance : IsProbabilityMeasure (above d p) := isProbabilityMeasure_iff_real.2 <| by
  simpa [integral_order (d.div_nonneg p), d.divisorDegree_div] using integral_above d p 1

theorem GaussianFoundations.Orbits.integrable_dist (X Y : L.Sub ι) : Integrable (fun v => dist (val v X) (val v Y)) (above d p) :=
  .of_bound (continuous_dist_val X Y).aestronglyMeasurable (dist X Y) (.of_forall fun v => by simpa using (val v).dist_le X Y)

theorem GaussianFoundations.Orbits.integral_dist_le {t : ℝ} (pos : 0 < t) (X Y : L.Sub ι) : ∫ v, dist (val v X) (val v Y) ∂above d p ≤ distAt (t • d.div p) X Y := by
  have := Places.integral_dist_le (Reduction.prime_nonneg d p pos.le) X Y
  rwa [integral_congr_ae (g := fun v => t * (order (d.div p) v * dist (val v X) (val v Y)))
    ((order_smul (d.div_nonneg p) pos.le).mono fun v e => by simp only [e, mul_assoc]), integral_const_mul, map_smul, d.divisorDegree_div, smul_eq_mul, mul_one,
    mul_le_mul_iff_right₀ pos, ← integral_above] at this

variable {d p}

theorem GaussianFoundations.Orbits.markov {g : L.Place → ℝ} (i : Integrable g (above d p)) (n : ∀ v, 0 ≤ g v) (pos : 0 < δ) (l : ∫ v, g v ∂above d p ≤ δ * ε) :
    above d p {v | δ ≤ g v} ≤ .ofReal ε := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (.of_forall n) i δ).trans l) pos)

namespace GaussianFoundations.Orbits.Lipschitz
end GaussianFoundations.Orbits.Lipschitz
section
open GaussianFoundations GaussianFoundations.Orbits GaussianFoundations.Orbits.Lipschitz
variable (l : Lipschitz d c.A)
include l

theorem GaussianFoundations.Orbits.Lipschitz.mean_le (h : c.Expr X) (pos : 0 < ε) : ∀ᶠ p in cofinite, ∀ j ≥ (1 : ℕ), ∫ v, dist (val v (c.tr (π.cls p ^ j) X)) (val v X) ∂above d p ≤ ε := by
  obtain ⟨C, k⟩ := (l.tr h).congruent
  obtain ⟨t, t₀, lt⟩ := exists_pos_mul_lt pos C
  filter_upwards [k t t₀] with p k j i
  exact (integral_dist_le d p (mul_pos t₀ (π.pos_pos p)) ..).trans (by simpa using (k 1 j i).trans lt.le)

theorem GaussianFoundations.Orbits.Lipschitz.le_mean (h : c.Expr X) (h' : c.Expr Y) (pos : 0 < ε) : ∀ᶠ p in cofinite, dist X Y - ε ≤ ∫ v, dist (val v X) (val v Y) ∂above d p := by
  obtain ⟨C, k⟩ := (l.tr h).congruent
  obtain ⟨C', k'⟩ := (l.tr h').congruent
  obtain ⟨t, t₀, lt⟩ := exists_pos_mul_lt pos (C + C' + 4)
  filter_upwards [k t t₀, k' t t₀, (l.tr h).small t₀ t₀, (l.tr h').small t₀ t₀] with p k k' s s'
  have lim : Tendsto (fun j : ℕ => t * Z.exp (π.cls p ^ j)⁻¹ * Z.pos (π.cls p)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun j => mul_pos (mul_pos t₀ (Z.exp_pos _)) (π.pos_pos p)⟩
    simpa [Flow.exp] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (π.pos_pos p))).const_mul t).mul_const _
  rw [integral_above]
  refine ge_of_tendsto ((tendsto_distAt (d.div_nonneg p) X Y).comp lim) ((eventually_ge_atTop 1).mono fun j i => ?_)
  simp only [Function.comp, d.divisorDegree_div, one_mul]
  have e := inv_mul_cancel (π.cls p ^ j)
  generalize (π.cls p ^ j)⁻¹ = z at e
  have v := posDiv_depth d t₀ z p
  specialize k z j i; specialize k' z j i; specialize s z; specialize s' z
  generalize (t * Z.exp z * Z.pos (π.cls p)) • d.div p = V at *
  rw [e, c.tr_one] at k k'
  have a := distAt_liouville v.nonneg ((l.tr h).bdl z) ((l.tr h').bdl z)
  rw [(c.tr z).dist_eq (c.alg_of_expr h) (c.alg_of_expr h')] at a
  have : dist X Y - distAt V (c.tr z X) (c.tr z Y) ≤ 4 * t := le_of_mul_le_mul_left (by linarith) v.pos
  linarith [distAt_triangle v (c.tr z X) X (c.tr z Y), distAt_triangle v X Y (c.tr z Y), distAt_comm v X (c.tr z X)]

theorem GaussianFoundations.Orbits.Lipschitz.tendsto_dist (h : c.Alg X) (h' : c.Alg Y) (lt : δ < dist X Y) :
    Tendsto (above d · {v | dist (val v X) (val v Y) ≤ δ}) cofinite (𝓝 0) := by
  obtain ⟨η, η₀, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) 5
  obtain ⟨X', h, a⟩ := Class.closure_iff.1 h η η₀
  obtain ⟨Y', h', b⟩ := Class.closure_iff.1 h' η η₀
  refine ENNReal.tendsto_nhds_zero.2 fun _ pos => ?_
  obtain ⟨ε, _, pos, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 pos
  filter_upwards [l.le_mean h h' (mul_pos η₀ (ENNReal.ofReal_pos.1 pos))] with p k
  refine le_trans (measure_mono fun v m => ?_) <| (markov (g := fun v => dist X' Y' - dist (val v X') (val v Y'))
    ((integrable_const _).sub (integrable_dist ..)) (fun v => sub_nonneg.2 ((val v).dist_le ..)) η₀ ?_).trans le.le
  · rw [Set.mem_ofPred_eq] at m ⊢
    linarith [dist_triangle4 X X' Y' Y, dist_triangle4 (val v X') (val v X) (val v Y) (val v Y'), (val v).dist_le X' X, (val v).dist_le Y Y',
      dist_comm X X', dist_comm Y Y']
  · rw [integral_sub (integrable_const _) (integrable_dist ..), integral_const, probReal_univ, one_smul]; linarith

end
end
end
end

-- Orbits/Primes.lean
section
namespace GaussianFoundations.Orbits.Lipschitz
open Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [IsMulCommutative Z] {π : Primes Z} {d : PrimeDivisors L π.P} {c : Curve L Z}
  [MovingDivisors c] [Fibres c] (l : Lipschitz d c.A) (lie : Z.Lie)
include l lie

theorem tendsto_periodic (M : ℝ) :
    Tendsto (fun p => above d p {v | ¬∃ τ, M < Z.pos τ ∧ c.stab v = .zpowers τ ∧ π.cls p ∈ c.stab v}) cofinite (𝓝 0) := by
  refine Orbits.tendsto_periodic lie (fun p e => by simpa [e] using π.pos_pos p) (fun u ne => ?_) (fun r r₀ _ pos => ?_) M
  · have p := dist_pos.2 (c.injective.ne ne)
    refine ⟨_, c.continuous.tendsto u (Metric.closedBall_mem_nhds _ (half_pos p)),
      tendsto_nhds_bot_mono' (l.tendsto_dist (c.alg_code u) (c.alg_code 1) (half_lt_self p)) fun _ => measure_mono ?_⟩
    intro v ⟨z, m, s⟩
    rw [Set.mem_ofPred_eq, ← c.mem_stab.1 s _ (c.alg_code 1), c.tr_code, one_mul, dist_comm]
    exact ((val v).dist_le ..).trans m
  · obtain ⟨K, δ, e, _, δ₀, near, _⟩ := c.exists_near_recurrence r₀
    obtain ⟨ε, _, pos, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 pos
    filter_upwards [l.mean_le e (mul_pos δ₀ (ENNReal.ofReal_pos.1 pos))] with p k j
    refine le_trans (measure_mono fun v n => ?_) ((markov (integrable_dist ..) (fun _ => dist_nonneg) δ₀ (k (j + 1) (by simp))).trans le.le)
    exact le_of_not_ge (α := ℝ) fun h => n (by simpa [dist_comm] using near v 1 (π.cls p ^ (j + 1)) (by rwa [c.tr_one, dist_comm]))

theorem exists_periodic (M : ℝ) : ∀ᶠ p in cofinite, ∃ v : c.Periodic, M < Z.pos v.period ∧ π.cls p ∈ Subgroup.zpowers v.period := by
  filter_upwards [(l.tendsto_periodic lie (max M 0)).eventually_ne zero_ne_one] with p n
  by_contra no
  refine n (.trans (congrArg _ (Set.eq_univ_of_forall ?_)) measure_univ)
  exact fun v ⟨τ, a, b, m⟩ => no ⟨⟨v, τ, (max_lt_iff.1 a).2, b⟩, (max_lt_iff.1 a).1, b ▸ m⟩

end GaussianFoundations.Orbits.Lipschitz
end

-- Orbits/Theorems.lean
section
namespace GaussianFoundations.Curve
open Filter Topology Orbits
variable {Z : Flow} [IsMulCommutative Z] {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Fibres c]
  {ψ : Z → ℝ} {π : Primes Z} {d : PrimeDivisors L π.P}

theorem exists_orbit (l : Orbits.Lipschitz d c.A) (lie : Z.Lie) :
    ∀ᶠ p in cofinite, ∃ γ : c.Orbit, 1 < Z.pos γ.period ∧ ∃ k : ℕ, π.cls p = γ.period ^ k :=
  (l.exists_periodic lie 1).mono fun p ⟨v, a, m⟩ => ⟨⟦v⟧, by rw [v.period_mk]; exact ⟨a, exists_pow (π.pos_pos p) v.pos m⟩⟩

variable [RegularDivisors L] [Graphs c] [GraphBoxes c]

theorem IsBump.orbits_le (b : c.IsBump ψ) (lip : c.Lipschitz) : ∃ C, ∀ᶠ z in comap Z.pos atTop,
    ∃ t ≤ (∫ σ, ψ σ) ^ 2 * Z.exp z + C * √(Z.exp z), HasSum (fun γ : c.Orbit => Z.pos γ.period * corr ψ (γ.period * z⁻¹)) t :=
  (b.crossings lip).sum_le.imp fun _ h => h.mono fun z h =>
    have n (γ : c.Orbit) : 0 ≤ Z.pos γ.period * corr ψ (γ.period * z⁻¹) := mul_nonneg γ.out.pos.le (corr_nonneg_of_nonneg b.nonneg _)
    ⟨_, Real.tsum_le_of_sum_le n h, (summable_of_sum_le n h).hasSum⟩

theorem IsBump.weil (b : c.IsBump ψ) (lip : c.Lipschitz) (l : Orbits.Lipschitz d c.A) (lie : Z.Lie) (i : π.Independent) : π.Weil ψ :=
  (b.crossings lip).primes_le i (exists_orbit l lie)

variable [GraphHeights c]

omit [IsMulCommutative Z] [Fibres c] in
variable (c) in
theorem exists_isBump {V : Set Z} (v : V ∈ 𝓝 1) : ∃ ψ, c.IsBump ψ ∧ tsupport ψ ⊆ V :=
  (c.exists_bump v).imp fun _ ⟨p, k, s, pos, e, t⟩ => ⟨⟨p, k, pos, e, _, t⟩, s⟩

variable (lip : c.Lipschitz) (l : Orbits.Lipschitz d c.A) (lie : Z.Lie) (i : π.Independent)
include lip l lie i

theorem weilInequality : π.WeilInequality := fun _ v =>
  (c.exists_isBump v).imp fun _ ⟨b, s⟩ => ⟨b.continuous, b.compact, b.nonneg, s, b.pos, b.balanced, b.weil lip l lie i⟩

theorem good_primes (rh : π.Riemann) : Sparse (Z.pos <| π.cls ·) {p | ¬∃ γ : c.Orbit, Good Orbit.period p γ} ∧
    Sparse (Z.pos <| Orbit.period ·) {γ : c.Orbit | 1 < Z.pos γ.period ∧ ¬∃ p : π.P, Good Orbit.period p γ} :=
  let ⟨_, b, _⟩ := c.exists_isBump univ_mem
  (b.crossings lip).good (by rw [integral_exp_mul_corr b.continuous b.compact, b.balanced, sq]) rh i (exists_orbit l lie)

end GaussianFoundations.Curve
end

-- Orbits/Main.lean
section
namespace GaussianFoundations

class CurvesHaveGraphs : Prop where
  out {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L Z) :
    ∃ (_ : MovingDivisors c) (_ : Graphs c) (_ : GraphBoxes c), RegularDivisors L ∧ Fibres c ∧ GraphHeights c

instance codesGiveWeil [CodesGiveCurves] [CurvesHaveGraphs] : CodesGiveWeil where
  out code lie i lip f := by
    obtain ⟨L, _, _, _, code', c, e, h⟩ := CodesGiveCurves.out code f.injective
    obtain ⟨_, _, _, _, _, _⟩ := CurvesHaveGraphs.out c
    exact c.weilInequality (h lip).2 (e ▸ (h lip).1.family) lie i

end GaussianFoundations
end

-- RiemannRoch/Values.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {ε δ : ℝ} (Ω : Tower)

def err {n} (X G : (Ω.L n).Sub ι) : ℝ := (Ω.P n).price / Ω.u n * exc X ((Ω.P n).R.pow ι ⊔ G)

theorem rate_pos (n) : 0 < (Ω.P n).price / Ω.u n := div_pos (Ω.P n).price_pos (Ω.u_pos n)
theorem err_nonneg {n} (X G : (Ω.L n).Sub ι) : 0 ≤ Ω.err X G := mul_nonneg (Ω.rate_pos n).le (by simp)

theorem negl_err_of_eventually_le {X G : Ω.Seq Unit} (h : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.M n ^ n * (Ω.P n).price * exc (X n) ((Ω.P n).R ⊔ G n) ≤ Ω.u n) :
    Ω.IsNegligibleSequence fun n => Ω.err (X n) (G n) :=
  .of_slow tendsto_index <| h.mono fun n h => by convert (div_le_one (Ω.u_pos n)).2 h using 1; rw [err, pow_unit]; ring

structure Val (X G : Ω.Seq ι) : Prop where
  neutral (n) : Neutral (X n)
  off (n) : On (Ω.P n).baseᶜ (G n)
  negl : Ω.IsNegligibleSequence fun n => Ω.err (X n) (G n)

theorem val_K₀ : Ω.Val (fun n => (Ω.P n).K₀) fun _ => ⊥ :=
  ⟨fun n => (Ω.P n).neutral_K₀, by simp, Ω.negl_err_of_eventually_le (.of_forall fun n => by simpa using (Ω.P n).mul_excess_K0_le)⟩

theorem val_K (i : ℕ → ℕ) : Ω.Val (fun n => (Ω.P n).K (i n)) fun n => (Ω.P n).I (i n) :=
  ⟨fun n => (Ω.P n).neutral_K _, fun n => Ω.off_I n _, Ω.negl_err_of_eventually_le (.of_forall fun n => (Ω.P n).exc_K _)⟩

theorem le_cod {n} {X Y : (Ω.L n).Sub ι} {Q : (Ω.L n).Sub Unit} {H : ℝ} (h : Neutral X) (i : Indep Y ((Ω.P n).R ⊔ Q))
    (l : Ω.u n * H ≤ hull (Ω.P n).price ((Ω.P n).R ⊔ Q)) : (Nat.card ι - rk Y) * H ≤ Ω.cod X + Ω.err X (Y ⊔ Q.pow ι) := by
  have p := (Ω.P n).price_pos.le
  have := ((mul_le_mul_of_nonneg_left l (sub_nonneg.2 (rk_le_card Y))).trans (hull_pow_sup p i)).trans (hull_le p h)
  rw [pow_sup, sup_assoc, sup_comm _ Y] at this
  rw [cod, err, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (Ω.u_pos n)]; linarith

variable {Ω} {X X' G G' : Ω.Seq ι}

namespace Val

theorem indep (h : Ω.Val X G) (n) : Indep (G n) (Ω.P n).R := (On.indep_compl (Ω.P n).on_R (h.off n)).symm

theorem of_le (h : ∀ n, Neutral (X n)) (o : ∀ n, On (Ω.P n).baseᶜ (G n)) (l : ∀ n, X n ≤ G n) : Ω.Val X G :=
  ⟨h, o, fun k => .of_forall fun n => by simp [err, excess_eq_zero₂.2 (le_sup_of_le_right (l n))]⟩

theorem value_of_excess_le (h : Ω.Val X G) {X' G' : Ω.Seq κ} (c : ∀ n, Neutral (X' n)) (o : ∀ n, On (Ω.P n).baseᶜ (G' n))
    (l : ∀ n, exc (X' n) ((Ω.P n).R.pow κ ⊔ G' n) ≤ exc (X n) ((Ω.P n).R.pow ι ⊔ G n)) : Ω.Val X' G' :=
  ⟨c, o, h.negl.of_le fun n => mul_le_mul_of_nonneg_left (l n) (Ω.rate_pos n).le⟩

theorem mono (h : Ω.Val X G) (o : ∀ n, On (Ω.P n).baseᶜ (G' n)) (l : ∀ n, G n ≤ G' n) : Ω.Val X G' :=
  h.value_of_excess_le h.neutral o fun n => excess_mono₃ le_rfl (sup_le_sup le_rfl (l n))

theorem anti (h : Ω.Val X G) (c : ∀ n, Neutral (X' n)) (l : ∀ n, X' n ≤ X n) : Ω.Val X' G := h.value_of_excess_le c h.off fun n => excess_mono₃ (l n) le_rfl

theorem sup (h : Ω.Val X G) (h' : Ω.Val X' G') : Ω.Val (fun n => X n ⊔ X' n) fun n => G n ⊔ G' n :=
  ⟨fun n => Neutral.sup (h.neutral n) (h'.neutral n), fun n => Class.sup _ (h.off n) (h'.off n), (h.negl.add h'.negl).of_le fun n => by
    simp only [err, ← mul_add]; rw [sup_sup_distrib_left]; exact mul_le_mul_of_nonneg_left (excess_sup_sup ..) (Ω.rate_pos n).le⟩

theorem inf (h : Ω.Val X G) (h' : Ω.Val X' G') : Ω.Val (fun n => X n ⊓ X' n) fun n => G n ⊓ G' n :=
  ⟨fun n => Neutral.inf (h.neutral n) (h'.neutral n), fun n => Class.inf _ (h.off n) (h'.off n), (h.negl.add h'.negl).of_le fun n => by
    simp only [err, ← mul_add, sup_comm ((Ω.P n).R.pow ι), inf_sup_pow (h.indep n) (h'.indep n)]
    exact mul_le_mul_of_nonneg_left (excess_inf_inf ..) (Ω.rate_pos n).le⟩

theorem map (h : Ω.Val X G) (f : Mat ι κ) : Ω.Val (fun n => (X n).map f) fun n => (G n).map f :=
  h.value_of_excess_le (fun n => Neutral.map (h.neutral n)) (fun n => Class.map _ (h.off n)) fun n => by
    grw [← excess_map_le₃ f (X n), Lin.Sub.map_sup]
    exact excess_mono₃ le_rfl (sup_le_sup (map_le_iff.2 (pow_le_comap _ f)) le_rfl)

theorem comap (h : Ω.Val X G) (f : Mat κ ι) : Ω.Val (fun n => (X n).comap f) fun n => (G n).comap f :=
  h.value_of_excess_le (fun n => Neutral.comap (h.neutral n)) (fun n => Class.comap _ (h.off n)) fun n => by
    rw [sup_comm, ← comap_sup_pow (h.indep n), sup_comm]; exact excess_comap_le₄ ..

theorem pow {X G : Ω.Seq Unit} (h : Ω.Val X G) (ι : Type) [Finite ι] : Ω.Val (fun n => (X n).pow ι) fun n => (G n).pow ι :=
  ⟨fun n => Neutral.pow (h.neutral n), fun n => Class.pow _ (h.off n), h.negl.of_mul 1 <|
    (Ω.tendsto_M.eventually_ge_atTop (Nat.card ι)).mono fun n l => by
      have := mul_le_mul_of_nonneg_right l (Ω.err_nonneg (X n) (G n))
      simp only [err, ← pow_sup, excess_pow, pow_unit] at *; linarith⟩

protected theorem perm (h : Ω.Val X G) {g : ℕ → Equiv.Perm Site} (e : ∀ n, ∀ s ∈ (Ω.P n).base, g n s = s) :
    Ω.Val (fun n => perm (g n) (X n)) fun n => perm (g n) (G n) :=
  h.value_of_excess_le (by simpa using h.neutral) (fun n => by
    simpa only [Set.image_compl_eq (g n).bijective, Site.image_of_fix (e n)] using On.image (h.off n) (g n)) fun n => by
    rw [← (perm (g n)).excess_hom_eq (X n), Hom.map_sup, Lax.map_pow, On.fixed (Ω.P n).on_R (e n)]

theorem finsetInf {X G : ∀ n, ℕ → (Ω.L n).Sub ι} {d : ℕ → Finset ℕ} (h : ∀ i : ℕ → ℕ, Ω.Val (fun n => X n (i n)) fun n => G n (i n))
    (l : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), (d n).card * Ω.D n ≤ 2 * Ω.s n) : Ω.Val (fun n => (d n).inf (X n)) fun n => (d n).inf (G n) := by
  obtain ⟨i, w⟩ := exists_worst (fun n j => Ω.err (X n j) (G n j)) d
  refine ⟨fun n => Neutral.finsetInf fun j _ => (h fun _ => j).neutral n, fun n => Class.finsetInf _ fun j _ => (h fun _ => j).off n,
    (h i).negl.of_mul 2 ?_⟩
  filter_upwards [l, Ω.tendsto_M.eventually_ge_atTop 2] with n l m
  refine le_trans ?_ ((w n).trans (mul_le_mul_of_nonneg_right ?_ (Ω.err_nonneg ..)))
  · simp only [err, ← Finset.mul_sum, sup_comm ((Ω.P n).R.pow ι)]
    rw [finsetInf_sup_pow fun j => (h fun _ => j).indep n]
    exact mul_le_mul_of_nonneg_left (exc_finsetInf_le_sum₂ ..) (Ω.rate_pos n).le
  · rw [← le_div_iff₀ (Ω.D_pos n), mul_div_assoc] at l
    nlinarith [(Ω.P n).le_M]

theorem of_slopes (h : Ω.Val X G) (q : ∀ n, IsSubbundlePair (G' n) (G n)) (o : ∀ n, On (Ω.P n).baseᶜ (G' n)) (p : 0 < δ)
    (a : ∀ n, SlopesLe 0 (G n) ⊤ (Ω.c n * (2 * Ω.M n))) (b : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), SlopesLe 0 (G' n) (G n) (Ω.c n * (-Ω.s n - δ))) : Ω.Val X G' := by
  refine ⟨h.neutral, o, h.negl.of_mul 2 ?_⟩
  filter_upwards [b, Ω.tendsto_M.eventually_ge_atTop ((δ + 3) / δ)] with n b m
  have k := excess_le_of_slopes₃ (δ := Ω.c n * δ) (h.neutral n) (Ω.P n).isBundle_R (q n) (On.indep_compl (Ω.P n).on_R (o n)).symm (h.indep n)
    (Ω.P n).slopes_R (a n) (b.mono (by linarith))
  have c := Ω.c_pos n
  rw [div_le_iff₀ p] at m
  have m : δ + Ω.s n + 2 * Ω.M n ≤ δ * Ω.M n ^ 2 := by nlinarith [Ω.s_le_M n, Ω.one_le_M n]
  rw [err, err, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (k.trans ?_) (mul_pos c p)) (Ω.rate_pos n).le
  rw [← mul_assoc _ (Ω.M n ^ 2)]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by simp)

theorem drop {J : Ω.Seq Unit} (h : Ω.Val X fun n => G n ⊔ (J n).pow ι) (o : ∀ n, On (Ω.P n).baseᶜ (G n))
    (i : ∀ n, Indep ((Ω.P n).R.pow ι ⊔ G n) (J n)) (r : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.s n * rk (J n) ≤ stageTolerance n) : ∃ X', Ω.Val X' G ∧ Ω.Near X X' := by
  obtain ⟨X', k, c, t, e⟩ := diag (T := fun n => (Ω.L n).Sub ι) (q := fun _ K => Neutral K)
    (p := fun k n K => Ω.M n ^ k * Ω.err K (G n) ≤ 1 ∧ Ω.gap (X n) K ≤ 2 * stageTolerance k + 3 * Nat.card ι * stageTolerance n) (fun _ => ⟨⊥, Neutral.bot⟩) fun k => by
    filter_upwards [r, h.negl.small (k + 2) (tolerance_pos₂ k), tendsto_index.eventually_ge_atTop (k + 2),
      Ω.tendsto_M.eventually_ge_atTop (3 * Nat.card ι + 1)] with n r ρ l m
    have u := Ω.u_pos n
    have M := Ω.M_pos n
    have pr := (Ω.P n).price_pos
    have s := Ω.one_le_s n
    have N : (0 : ℝ) ≤ Nat.card ι := by simp
    set a := Ω.M n ^ (k + 2) * (Ω.P n).price
    have p : 0 ≤ a := by positivity
    have ea (K G : (Ω.L n).Sub ι) : a * exc K ((Ω.P n).R.pow ι ⊔ G) = Ω.u n * (Ω.M n ^ (k + 2) * Ω.err K G) := by unfold err a; field_simp
    set R := (Ω.P n).R.pow ι ⊔ G n
    have H : hull a R ≤ Nat.card ι * (Ω.u n * (3 * Ω.s n)) := by
      have : a * exc (Ω.P n).K₀ (Ω.P n).R ≤ Ω.u n :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Ω.one_le_M n) l) pr.le) (by simp)) (Ω.P n).mul_excess_K0_le
      grw [hull_le p (Neutral.pow (κ := ι) (Ω.P n).neutral_K₀), excess_mono₃ le_rfl (le_sup_left : _ ≤ R), excess_pow, rk_pow]
      linear_combination (Nat.card ι : ℝ) * (this + (Ω.P n).rk_K₀ + Ω.u n * (tolerance_le₂ n + 2 * s))
    obtain ⟨K, c, near⟩ : ∃ K, Neutral K ∧ Nat.card ι - rk K + a * exc K R < hull a R + Ω.u n * stageTolerance k := by
      by_contra! b; linarith [le_hull b, mul_pos u (tolerance_pos₂ k)]
    refine ⟨K, c, ?_, ?_⟩
    · rw [ea] at near
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < Ω.u n * Ω.M n ^ 2)
      linear_combination near.le + H + rk_le_card K + Ω.u n * (tolerance_le₂ k + Ω.one_le_M n + (3 * Nat.card ι : ℝ) * Ω.s_le_M n + Ω.M n * m)
    have b := (hull_sup_pow p (i n)).trans (hull_le p (Neutral.sup (h.neutral n) c))
    grw [excess_sup_le₂, excess_mono₃ (le_refl K) (le_sup_left : R ≤ _), mul_add, sup_assoc, ea] at b
    rw [gap, div_le_iff₀ u, exc]
    have := mul_le_mul_of_nonneg_left H (rk_nonneg (J n))
    linear_combination b + near.le + this + Ω.u n * (ρ + (3 * Nat.card ι : ℝ) * r)
  exact ⟨X', ⟨c, o, .of_slow t (e.mono fun _ => And.left)⟩, squeeze_zero' (.of_forall fun _ => Ω.gap_nonneg ..) (e.mono fun _ => And.right)
    (by simpa using ((tendsto_tolerance_atTop.comp t).const_mul 2).add (tendsto_tolerance.const_mul (3 * Nat.card ι : ℝ)))⟩

end Val
end GaussianFoundations.RiemannRochFamily.Tower
end
end

-- RiemannRoch/Representatives.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {ε : ℝ} (Ω : Tower)

structure Rep (G : Ω.Seq ι) (Y : Ω.L'.Sub ι) : Prop where
  lim : Ω.Λ.To G Y
  bdl (n) : Bdl (G n)
  off (n) : On Ω.Sᶜ (G n)
  small : Tendsto (fun n => ht (G n) / Ω.c n / Ω.s n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0)

structure Locus where
  J : Ω.Seq Unit
  on_S (n) : On Ω.S (J n)
  off (n) : On (Ω.P n).baseᶜ (J n)

def all : Ω.Locus := ⟨fun _ => ⊥, by simp, by simp⟩

def along (d : ℕ → Finset ℕ) : Ω.Locus :=
  ⟨fun n => (d n).inf (Ω.P n).I, fun n => Class.finsetInf _ fun i _ => Ω.on_I n i, fun n => Class.finsetInf _ fun i _ => Ω.off_I n i⟩

def point (i : ℕ → ℕ) : Ω.Locus := ⟨fun n => (Ω.P n).I (i n), fun n => Ω.on_I n _, fun n => Ω.off_I n _⟩

def Has (V : Ω.Locus) (X : Ω.Seq ι) (Y : Ω.L'.Sub ι) : Prop := ∃ G, Ω.Rep G Y ∧ Ω.Val X fun n => G n ⊔ (V.J n).pow ι

variable {Ω} {X X' G G' : Ω.Seq ι} {Y Y' : Ω.L'.Sub ι} {V V' V'' : Ω.Locus} {g : Equiv.Perm Site}

theorem exists_move (h : Ω.Λ.To G Y) (o : On Ω.Sᶜ Y) :
    ∃ g : ℕ → Equiv.Perm Site, Ω.Λ.To (fun n => perm (g n) (G n)) Y ∧ ∀ n, On Ω.Sᶜ (perm (g n) (G n)) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  refine Ω.Λ.exists_move h o l fun f => Set.not_countable_univ (((Ω.countable.union t).union f.countable).mono fun _ _ => ?_)
  grind

theorem exists_rep (o : On Ω.Sᶜ Y) : ∃ G, Ω.Rep G Y := by
  obtain ⟨G, t, b, s⟩ := Ω.Λ.exists_small Y Ω.tendsto_s
  obtain ⟨g, t, o⟩ := exists_move t o
  exact ⟨_, t, by simpa using b, o, by simpa only [ht_perm _ (b _)] using s⟩

theorem exists_best (b : Bdl Y) (o : On Ω.Sᶜ Y) : ∃ G, Ω.Λ.Best G Y ∧ Ω.Rep G Y := by
  obtain ⟨G, h⟩ := Ω.Λ.exists_best b
  obtain ⟨g, t, o⟩ := exists_move h.lim o
  have h : Ω.Λ.Best _ Y := ⟨t, by simpa using h.bdl, by simpa only [ht_perm _ (h.bdl _)] using h.tendsto_ht⟩
  exact ⟨_, h, t, h.bdl, o, h.tendsto_ht.div_atTop Ω.tendsto_s⟩

theorem exists_neutral (s : Ω.Λ.Strict Y) (o : On Ω.Sᶜ Y) : ∃ G, Ω.Rep G Y ∧ ∀ n, Neutral (G n) := by
  obtain ⟨G, t, c⟩ := s
  obtain ⟨g, t, o⟩ := exists_move t o
  have c n := (neutral_perm (g n)).2 (c n)
  exact ⟨_, ⟨t, fun n => (c n).1, o, by simp [(c _).2]⟩, c⟩

theorem off_perm {L : Lin} [World L] {X : L.Sub ι} (o : On Ω.Sᶜ X) (e : ∀ s ∈ Ω.S, g s = s) : On Ω.Sᶜ (perm g X) := by
  simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix e] using On.image o g

namespace Rep

theorem on_lim (h : Ω.Rep G Y) : On Ω.Sᶜ Y := Ω.Λ.on_of_to h.lim h.off
theorem top : Ω.Rep (ι := ι) (fun _ => ⊤) ⊤ := ⟨Ω.Λ.to_top, by simp, by simp, by simp⟩
theorem bot : Ω.Rep (ι := ι) (fun _ => ⊥) ⊥ := ⟨Ω.Λ.to_bot, by simp, by simp, by simp⟩

theorem of_add (h : Ω.Rep G Y) (h' : Ω.Rep G' Y') {H : Ω.Seq κ} {Z} (t : Ω.Λ.To H Z) (b : ∀ n, Bdl (H n)) (o : ∀ n, On Ω.Sᶜ (H n))
    (l : ∀ n, ht (H n) ≤ ht (G n) + ht (G' n)) : Ω.Rep H Z :=
  ⟨t, b, o, squeeze_zero (fun n => div_nonneg (div_nonneg (ht_nonneg (b n)) (Ω.c_pos n).le) (Ω.s_pos n).le)
    (fun n => by have := Ω.c_pos n; have := Ω.s_pos n; grw [l n, add_div, add_div]) (by simpa using h.small.add h'.small)⟩

theorem of_le (h : Ω.Rep G Y) {H : Ω.Seq κ} {Z} (t : Ω.Λ.To H Z) (b : ∀ n, Bdl (H n)) (o : ∀ n, On Ω.Sᶜ (H n))
    (l : ∀ n, ht (H n) ≤ ht (G n)) : Ω.Rep H Z := h.of_add bot t b o (by simpa using l)

theorem sup (h : Ω.Rep G Y) (h' : Ω.Rep G' Y') : Ω.Rep (fun n => G n ⊔ G' n) (Y ⊔ Y') :=
  h.of_add h' (h.lim.sup h'.lim) (fun n => Bdl.sup (h.bdl n) (h'.bdl n)) (fun n => Class.sup _ (h.off n) (h'.off n))
    fun n => ht_sup_le (h.bdl n) (h'.bdl n)

theorem inf (h : Ω.Rep G Y) (h' : Ω.Rep G' Y') : Ω.Rep (fun n => G n ⊓ G' n) (Y ⊓ Y') :=
  h.of_add h' (h.lim.inf h'.lim) (fun n => Bdl.inf (h.bdl n) (h'.bdl n)) (fun n => Class.inf _ (h.off n) (h'.off n))
    fun n => ht_inf_le (h.bdl n) (h'.bdl n)

theorem map (h : Ω.Rep G Y) (f : Mat ι κ) : Ω.Rep (fun n => (G n).map f) (Y.map f) :=
  h.of_le (h.lim.map f) (fun n => Bdl.map (h.bdl n)) (fun n => Class.map _ (h.off n)) fun n => ht_map_le f (h.bdl n)

theorem comap (h : Ω.Rep G Y) (f : Mat κ ι) : Ω.Rep (fun n => (G n).comap f) (Y.comap f) :=
  h.of_le (h.lim.comap f) (fun n => Bdl.comap (h.bdl n)) (fun n => Class.comap _ (h.off n)) fun n => ht_comap_le f (h.bdl n)

protected theorem perm (h : Ω.Rep G Y) (e : ∀ s ∈ Ω.S, g s = s) : Ω.Rep (fun n => perm g (G n)) (perm g Y) :=
  h.of_le (Ω.Λ.to_perm g h.lim) (by simpa using h.bdl) (fun n => off_perm (h.off n) e) fun n => (ht_perm g (h.bdl n)).le

theorem indep (h : Ω.Rep G Y) (V : Ω.Locus) (n) : Indep (G n) (V.J n) := (On.indep_compl (V.on_S n) (h.off n)).symm

theorem has (h : Ω.Rep G Y) (v : Ω.Val X G') (l : ∀ n, G' n ≤ G n ⊔ (V.J n).pow ι) : Ω.Has V X Y :=
  ⟨G, h, v.mono (fun n => Class.sup _ (Ω.off_base (h.off n)) (Class.pow _ (V.off n))) l⟩

end Rep

theorem has_all : Ω.Has Ω.all X Y ↔ ∃ G, Ω.Rep G Y ∧ Ω.Val X G := by simp [Has, all]

theorem has_K₀ (o : On Ω.Sᶜ Y) : Ω.Has V (fun n => (Ω.P n).K₀.pow ι) Y := (exists_rep o).elim fun _ r => r.has (Ω.val_K₀.pow ι) (by simp)
theorem has_top : Ω.Has (ι := ι) V (fun _ => ⊤) ⊤ := Rep.top.has (G' := fun _ => ⊤) (.of_le (by simp) (by simp) (by simp)) (by simp)

namespace Has

theorem neutral : Ω.Has V X Y → ∀ n, Neutral (X n) := fun ⟨_, _, v⟩ => v.neutral
theorem on_lim : Ω.Has V X Y → On Ω.Sᶜ Y := fun ⟨_, r, _⟩ => r.on_lim

theorem anti (h : Ω.Has V X Y) (c : ∀ n, Neutral (X' n)) (l : ∀ n, X' n ≤ X n) : Ω.Has V X' Y := h.imp fun _ h => ⟨h.1, h.2.anti c l⟩

theorem locus (l : ∀ n, V.J n ≤ V'.J n) : Ω.Has V X Y → Ω.Has V' X Y := fun ⟨_, r, v⟩ => r.has v fun n => sup_le_sup_left (Lin.Sub.pow_mono (l n)) _

theorem sup : Ω.Has V X Y → Ω.Has V X' Y' → Ω.Has V (fun n => X n ⊔ X' n) (Y ⊔ Y') := fun ⟨_, r, v⟩ ⟨_, r', v'⟩ =>
  (r.sup r').has (v.sup v') fun n => by order

theorem inf : Ω.Has V X Y → Ω.Has V X' Y' → Ω.Has V (fun n => X n ⊓ X' n) (Y ⊓ Y') := fun ⟨_, r, v⟩ ⟨_, r', v'⟩ =>
  (r.inf r').has (v.inf v') fun n => (inf_sup_pow (r.indep V n) (r'.indep V n)).ge

theorem map (f : Mat ι κ) : Ω.Has V X Y → Ω.Has V (fun n => (X n).map f) (Y.map f) := fun ⟨_, r, v⟩ =>
  (r.map f).has (v.map f) fun n => by grw [Lin.Sub.map_sup, map_le_iff.2 (pow_le_comap _ f)]

theorem comap (f : Mat κ ι) : Ω.Has V X Y → Ω.Has V (fun n => (X n).comap f) (Y.comap f) := fun ⟨_, r, v⟩ =>
  (r.comap f).has (v.comap f) fun n => (comap_sup_pow (r.indep V n) f).le

theorem mono (h : Ω.Has V X Y) (o : On Ω.Sᶜ Y') (l : Y ≤ Y') : Ω.Has V X Y' :=
  (sup_eq_right.2 l ▸ h.sup (has_K₀ o)).anti h.neutral fun _ => le_sup_left

theorem union (l : ∀ n, V.J n ⊓ V'.J n ≤ V''.J n) : Ω.Has V X Y → Ω.Has V' X' Y → Ω.Has V'' (fun n => X n ⊓ X' n) Y := by
  rintro ⟨G, r, v⟩ ⟨G', r', v'⟩
  have r := sup_idem Y ▸ r.sup r'
  refine r.has (v.inf v') fun n => ?_
  grw [← Lin.Sub.pow_mono (κ := ι) (l n), sup_pow_inf (r.indep V n) (r.indep V' n)]; order

protected theorem perm (e : ∀ s ∈ Ω.S, g s = s) : Ω.Has V X Y → Ω.Has V (fun n => perm g (X n)) (perm g Y) := fun ⟨_, r, v⟩ =>
  (r.perm e).has (v.perm (g := fun _ => g) fun n s m => e s (Ω.base_subset n m)) fun n => by simp [On.fixed (V.on_S n) e]

end Has

theorem has_of_approx (f : ∀ n, (Ω.L n).Sub ι → ℝ) (h : ∀ ε > 0, ∃ X Y', dist Y' Y < ε ∧ Ω.Has V X Y' ∧ ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), f n (X n) ≤ ε) :
    ∃ X, Ω.Has V X Y ∧ ∀ ε > 0, ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), f n (X n) ≤ ε := by
  obtain ⟨H, lim⟩ := Ω.Λ.exists_to Y
  obtain ⟨x, k, q, t, e⟩ := diag (T := fun n => (Ω.L n).Sub ι × (Ω.L n).Sub ι) (q := fun _ x => Neutral x.1 ∧ Bdl x.2 ∧ On Ω.Sᶜ x.2)
    (p := fun k n x => dist x.2 (H n) ≤ stageTolerance k ∧ ht x.2 / Ω.c n / Ω.s n ≤ stageTolerance k ∧ Ω.M n ^ k * Ω.err x.1 (x.2 ⊔ (V.J n).pow ι) ≤ 1 ∧ f n x.1 ≤ stageTolerance k)
    (fun _ => ⟨(⊥, ⊥), by simp⟩) fun k => by
    obtain ⟨X, Y', d, ⟨G, r, v⟩, l⟩ := h _ (tolerance_pos₂ k)
    filter_upwards [(r.lim.tendsto_dist lim).eventually_le_const d, r.small.eventually_le_const (tolerance_pos₂ k), v.negl k, l] with n a b c d
    exact ⟨(X n, G n), ⟨v.neutral n, r.bdl n, r.off n⟩, a, b, c, d⟩
  simp only [eventually_and, forall_and] at e q
  have z := tendsto_tolerance_atTop.comp t
  exact ⟨fun n => (x n).1, ⟨fun n => (x n).2, ⟨lim.congr_dist (squeeze_zero' (by simp) e.1 z), q.2.1, q.2.2,
    squeeze_zero' (.of_forall fun n => div_nonneg (div_nonneg (ht_nonneg (q.2.1 n)) (Ω.c_pos n).le) (Ω.s_pos n).le) e.2.1 z⟩,
    q.1, fun n => Class.sup _ (Ω.off_base (q.2.2 n)) (Class.pow _ (V.off n)), .of_slow t e.2.2.1⟩,
    fun ε p => (e.2.2.2.and (z.eventually_le_const p)).mono fun _ h => h.1.trans h.2⟩

end GaussianFoundations.RiemannRochFamily.Tower
end
end

-- RiemannRoch/Resolutions.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {r v : ℝ} (Ω : Tower)

@[simp] theorem point_J (i : ℕ → ℕ) (n : ℕ) : (Ω.point i).J n = (Ω.P n).I (i n) := rfl
@[simp] theorem along_J (d : ℕ → Finset ℕ) (n : ℕ) : (Ω.along d).J n = (d n).inf (Ω.P n).I := rfl

def ranks (Y : Ω.L'.Sub ι) : Set ℝ := {r | ∃ i X, Ω.Has (Ω.point i) X Y ∧ ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.cod (X n) ≤ (Nat.card ι - r) * Ω.D n}

def res (Y : Ω.L'.Sub ι) : ℝ := sSup (Ω.ranks Y)

variable {Ω} {X G : Ω.Seq ι} {Y B : Ω.L'.Sub ι} {i : ℕ → ℕ} {d : ℕ → Finset ℕ}

theorem exists_swap {n} (i j) {G : (Ω.L n).Sub ι} (o : On Ω.Sᶜ G) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ (Ω.P n).base, g s = s) ∧ perm g G = G ∧ perm g ((Ω.P n).I i) = (Ω.P n).I j := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  obtain ⟨g, e, e'⟩ := (Ω.P n).alike i j
  have d i : Disjoint ((Ω.P n).base ∪ T) ((Ω.P n).point i) := ((Ω.P n).disjoint i).union_left (disjoint_compl_left.mono l (Ω.point_subset n i))
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ ((Ω.countable.mono (Ω.base_subset n)).union t) (Ω.countable.mono (Ω.point_subset n i)) 1 g (d i)
    (by simpa [e] using d j)
  exact ⟨k, fun s m => a s (.inl m), On.fixed o fun s m => a s (.inr m), (On.congr ((Ω.P n).on_I i) b).trans e'⟩

theorem ranks_le : r ∈ Ω.ranks Y → r ≤ rk Y := by
  rintro ⟨i, X, ⟨G, g, v⟩, l⟩
  refine le_of_forall_pos_le_add fun ε p => ?_
  suffices (Nat.card ι - rk Y) * (1 - 0) ≤ Nat.card ι - r + ε by linarith
  refine le_of_tendsto ((g.lim.tendsto_rk.const_sub _).mul (tendsto_tolerance.const_sub 1)) ?_
  filter_upwards [l, v.negl.le_D p] with n l e
  have := Ω.le_cod (v.neutral n) (On.indep_compl (Class.sup _ (Ω.on_R n) (Ω.on_I n (i n))) (g.off n)).symm
    ((mul_assoc ..).ge.trans ((Ω.P n).le_hull_I (i n)))
  exact le_of_mul_le_mul_left (by rw [point_J] at e; linarith) (Ω.D_pos n)

theorem le_res (h : Ω.Has (Ω.point i) X Y) (l : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.cod (X n) ≤ (Nat.card ι - r) * Ω.D n) : r ≤ Ω.res Y :=
  le_csSup ⟨_, fun _ => ranks_le⟩ ⟨i, X, h, l⟩

theorem Has.lt_cod (h : Ω.Has (Ω.point i) X Y) (l : Ω.res Y < r) : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), (Nat.card ι - r) * Ω.D n < Ω.cod (X n) := by
  simpa using Ultrafilter.eventually_not.2 (mt (le_res h) l.not_ge)

variable (Ω) in
theorem cod_K (n i) : Ω.cod ((Ω.P n).K i) ≤ Ω.D n * (1 + stageTolerance n / Ω.s n) := by
  rw [cod, div_le_iff₀' (Ω.u_pos n), ← mul_assoc]; simpa using (Ω.P n).rk_K i

variable (Ω) in
theorem cod_K_le (n i) : Ω.cod ((Ω.P n).K i) ≤ Ω.D n * (1 + stageTolerance n) := by
  have := Ω.D_pos n
  grw [cod_K, div_le_self (tolerance_pos₂ n).le (Ω.one_le_s n)]

theorem ranks_nonempty (o : On Ω.Sᶜ Y) : (Ω.ranks Y).Nonempty := by
  obtain ⟨G, g⟩ := exists_rep o
  refine ⟨-Nat.card ι, 0, _, g.has ((Ω.val_K 0).pow ι) fun _ => le_sup_right, .of_forall fun n => ?_⟩
  have := Ω.D_pos n
  grw [cod_pow, cod_K_le, tolerance_le₂]; linarith

theorem res_le (o : On Ω.Sᶜ Y) : Ω.res Y ≤ rk Y := csSup_le (ranks_nonempty o) fun _ => ranks_le

theorem exists_of_lt_res (o : On Ω.Sᶜ Y) (l : r < Ω.res Y) : ∃ (G : Ω.Seq ι) (K : ∀ n, ℕ → (Ω.L n).Sub ι), Ω.Rep G Y ∧
    (∀ i : ℕ → ℕ, Ω.Val (fun n => K n (i n)) fun n => G n ⊔ ((Ω.P n).I (i n)).pow ι) ∧ ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ∀ i, Ω.cod (K n i) ≤ (Nat.card ι - r) * Ω.D n := by
  obtain ⟨r', ⟨i, X, ⟨G, h, v⟩, e⟩, l⟩ := exists_lt_of_lt_csSup (ranks_nonempty o) l
  choose g a b c using fun n j => exists_swap (i n) j (h.off n)
  refine ⟨G, fun n j => perm (g n j) (X n), h, fun j => by simpa [b, c] using v.perm fun n => a n (j n), e.mono fun n e j => ?_⟩
  have := Ω.D_pos n
  grw [cod_perm, e, l]

theorem degree_le (t : Tendsto (fun n => (d n).card * Ω.D n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 v)) : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), (d n).card * Ω.D n ≤ 2 * Ω.s n := by
  filter_upwards [t.eventually_le_const (lt_add_one v), Ω.tendsto_s.eventually_ge_atTop ((v + 1) / 2)] with n _ _; linarith

theorem Has.gap_le {K : ∀ n, ℕ → (Ω.L n).Sub ι} {b : ℝ} (h : Ω.Has (Ω.along d) X Y) (k : ∀ i, Ω.Has (Ω.point i) (fun n => K n (i n)) B) (l : B ≤ Y)
    (e : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ∀ i, Ω.cod (K n i) ≤ (Nat.card ι - b) * Ω.D n) (t : Tendsto (fun n => (d n).card * Ω.D n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 v))
    (p : v * (Ω.res Y - b) < r) : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.gap (X n) ((d n).inf (K n)) ≤ r := by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 p) v
  have : ∀ n, ∃ i, (d n).Nonempty → i ∈ d n ∧ ∀ j ∈ d n, Ω.gap (X n) (K n j) ≤ Ω.gap (X n) (K n i) := fun n => by
    by_cases e : (d n).Nonempty
    exacts [((d n).exists_max_image _ e).imp fun _ h _ => h, ⟨0, fun h => (e h).elim⟩]
  choose i w using this
  have worst : Ω.Has (Ω.point i) (fun n => if (d n).Nonempty then X n else ⊥) Y := by
    obtain ⟨G, g, v⟩ := h
    refine g.has ((v.inf (.of_le (X := fun n => if (d n).Nonempty then ⊤ else ⊥) (fun _ => by split <;> simp) (fun _ => by split <;> simp)
      fun _ => le_rfl)).anti (fun n => by split <;> simp [v.neutral]) fun _ => by split <;> simp) fun n => ?_
    split
    · grw [inf_le_left, along_J, point_J]; exact sup_le_sup le_rfl (Lin.Sub.pow_mono (Finset.inf_le (w n ‹_›).1))
    · simp
  filter_upwards [e, (sup_eq_left.2 l ▸ worst.sup (k i)).lt_cod (lt_add_of_pos_right _ p),
    (t.mul_const (Ω.res Y - b + ε)).eventually_le_const (u := r) (by linarith)] with n e a b
  obtain z | z := (d n).eq_empty_or_nonempty
  · simpa [z, gap, exc] using b
  rw [if_pos z] at a
  grw [gap_finsetInf, Finset.sum_le_card_nsmul _ _ _ (w n z).2, ← b, nsmul_eq_mul, mul_assoc, gap_eq_sup]
  gcongr; linarith [e (i n)]

theorem Has.cut (h : Ω.Has (Ω.along d) X Y) (o : On Ω.Sᶜ B) (l : B ≤ Y) (t : Tendsto (fun n => (d n).card * Ω.D n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 v))
    (p : v * (Ω.res Y - Ω.res B) < r) : ∃ X', Ω.Has (Ω.along d) X' B ∧ ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.gap (X n) (X' n) ≤ r := by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (sub_pos.2 p) v
  obtain ⟨G, K, g, k, e⟩ := exists_of_lt_res o (sub_lt_self _ p)
  exact ⟨_, g.has (Val.finsetInf (X := K) (G := fun n j => G n ⊔ ((Ω.P n).I j).pow ι) k (degree_le t))
    fun n => (sup_pow_finsetInf fun j => g.indep (Ω.point fun _ => j) n).ge, h.gap_le (fun i => ⟨G, g, k i⟩) l e t (by linarith)⟩

theorem Has.near_zero (h : Ω.Has (Ω.along d) X ⊥) (t : Tendsto (fun n => (d n).card * Ω.D n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 v)) :
    Ω.Near X fun n => ((d n).inf (Ω.P n).K).pow ι := tendsto_zero (fun _ => Ω.gap_nonneg ..) fun r p => by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p v
  have : 0 ≤ v := ge_of_tendsto' t fun n => mul_nonneg (by simp) (Ω.D_pos n).le
  simp only [pow_finsetInf]
  refine h.gap_le (b := -ε) (fun i => Rep.bot.has ((Ω.val_K i).pow ι) fun _ => le_sup_right) le_rfl ?_ t (by grw [res_le h.on_lim]; simpa)
  filter_upwards [(tendsto_tolerance.const_mul (Nat.card ι : ℝ)).eventually_le_const (u := ε) (by simpa)] with n e i
  grw [cod_pow, cod_K_le]; nlinarith [Ω.D_pos n]

theorem res_fibre (f : Mat ι κ) {Z : Ω.L'.Sub κ} (o : On Ω.Sᶜ Y) (o' : On Ω.Sᶜ Z) :
    Ω.res Y + Ω.res Z ≤ Ω.res (Y ⊓ Z.comap f) + Ω.res (Y.map f ⊔ Z) := le_of_forall_pos_le_add fun ε p => by
  have p : 0 < ε / 4 := by positivity
  obtain ⟨G, K, g, k, e⟩ := exists_of_lt_res o (sub_lt_self _ p)
  obtain ⟨G', K', g', k', e'⟩ := exists_of_lt_res o' (sub_lt_self _ p)
  have h : Ω.Has (Ω.point 0) (K · 0) Y := ⟨G, g, k 0⟩
  have h' : Ω.Has (Ω.point 0) (K' · 0) Z := ⟨G', g', k' 0⟩
  obtain ⟨n, ⟨e, e'⟩, a, b⟩ := ((e.and e').and (((h.inf (h'.comap f)).lt_cod (lt_add_of_pos_right _ p)).and
    (((h.map f).sup h').lt_cod (lt_add_of_pos_right _ p)))).exists
  have : Ω.cod (K n 0 ⊓ (K' n 0).comap f) + Ω.cod ((K n 0).map f ⊔ K' n 0) = Ω.cod (K n 0) + Ω.cod (K' n 0) := by
    unfold cod; linear_combination -rk_fibre f (K n 0) (K' n 0) / Ω.u n
  exact le_of_mul_le_mul_left (by linarith [e 0, e' 0]) (Ω.D_pos n)

theorem rk_le_res {a : ℕ → ℝ} (h : Ω.Has (Ω.point i) X Y) (t : Tendsto a ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 (Nat.card ι - rk Y))) (l : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.cod (X n) ≤ a n * Ω.D n) :
    rk Y ≤ Ω.res Y := le_of_forall_lt_imp_le_of_dense fun r p => le_res h <| by
  filter_upwards [l, t.eventually_le_const (sub_lt_sub_left p _)] with n l e
  exact l.trans (mul_le_mul_of_nonneg_right e (Ω.D_pos n).le)

variable (Ω) in
def Resolved : Class Ω.L' :=
  let Mem {ι : Type} [Finite ι] (Y : Ω.L'.Sub ι) := On Ω.Sᶜ Y ∧ rk Y ≤ Ω.res Y
  have top {ι : Type} [Finite ι] : Mem (⊤ : Ω.L'.Sub ι) := ⟨by simp, le_res (i := 0) has_top (by simp)⟩
  have bot {ι : Type} [Finite ι] : Mem (⊥ : Ω.L'.Sub ι) := ⟨by simp, rk_le_res (i := 0) (Rep.bot.has ((Ω.val_K 0).pow ι) fun _ => le_sup_right)
    (by simpa using (tendsto_tolerance.const_add 1).const_mul (Nat.card ι : ℝ)) (.of_forall fun n => by grw [cod_pow, cod_K_le]; linarith)⟩
  have fibre {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y Z} (h : Mem Y) (h' : Mem Z) : Mem (Y ⊓ Z.comap f) ∧ Mem (Y.map f ⊔ Z) := by
    have o := Class.inf _ h.1 (Class.comap (f := f) _ h'.1)
    have o' := Class.sup _ (Class.map (f := f) _ h.1) h'.1
    refine ⟨⟨o, ?_⟩, o', ?_⟩ <;> linarith [res_le o, res_le o', res_fibre f h.1 h'.1, rk_fibre f Y Z, h.2, h'.2]
  { Mem, top
    inf := fun h h' => by simpa using (fibre 1 h h').1
    map := fun {_ _ _ _ f _} h => by simpa using (fibre f h bot).2
    comap := fun {_ _ _ _ f _} h => by simpa using (fibre f top h).1 }

theorem res_eq (h : Ω.Resolved Y) : Ω.res Y = rk Y := (res_le h.1).antisymm h.2

theorem resolved_of_approx (m : ∀ ε > 0, ∃ Z, On Ω.Sᶜ Z ∧ dist Z Y < ε ∧ rk Y - ε < Ω.res Z) : Ω.Resolved Y := by
  obtain ⟨X, h, e⟩ := has_of_approx (Y := Y) (V := Ω.point 0) (fun n X => Ω.cod X / Ω.D n - (Nat.card ι - rk Y)) fun ε p => by
    obtain ⟨Z, o, d, l⟩ := m ε p
    obtain ⟨G, K, g, k, e⟩ := exists_of_lt_res o l
    exact ⟨(K · 0), Z, d, ⟨G, g, k 0⟩, e.mono fun n e => by linarith [(div_le_iff₀ (Ω.D_pos n)).2 (e 0)]⟩
  exact ⟨h.on_lim, le_of_forall_lt_imp_le_of_dense fun r p => le_res h <| (e _ (sub_pos.2 p)).mono fun n e =>
    (div_le_iff₀ (Ω.D_pos n)).1 (by linarith)⟩

theorem closed_resolved : Ω.Resolved.Closed := fun _ _ => isClosed_of_closure_subset fun Y m => resolved_of_approx fun ε p =>
  (Metric.mem_closure_iff.1 m ε p).imp fun Z ⟨z, d⟩ => ⟨z.1, by rwa [dist_comm], by linarith [z.2, le_of_abs_le (abs_rk_sub_le Y Z)]⟩

theorem resolved_perm {g : Equiv.Perm Site} (f : ∀ s ∈ Ω.S, g s = s) (h : Ω.Resolved Y) : Ω.Resolved (perm g Y) :=
  ⟨off_perm h.1 f, (Emb.rk_eq ..).le.trans <| h.2.trans <| csSup_le (ranks_nonempty h.1) fun _ ⟨_, _, v, e⟩ => le_res (v.perm f) (by simpa using e)⟩

theorem resolved_strict (s : Ω.Λ.Strict Y) (o : On Ω.Sᶜ Y) : Ω.Resolved Y := by
  obtain ⟨G, g, c⟩ := exists_neutral s o
  refine ⟨o, rk_le_res (i := 0) ⟨G, g, (Val.of_le c (fun n => Ω.off_base (g.off n)) fun _ => le_rfl).sup ((Ω.val_K 0).pow ι)⟩
    (by simpa using (g.lim.tendsto_rk.const_sub (Nat.card ι : ℝ)).mul (tendsto_tolerance.const_add 1)) (.of_forall fun n => ?_)⟩
  convert mul_le_mul_of_nonneg_left (Ω.cod_K_le n 0) (sub_nonneg.2 (rk_le_card (G n))) using 1
  · simp [cod, rk_sup_pow (On.indep_compl (Ω.on_K n 0) (g.off n)).symm]; ring
  · ring

theorem resolved_member {A : Ω.Seq Unit} {Y} {g : Equiv.Perm Site} {C : ℝ} (t : Ω.Λ.To A Y) (o : ∀ n, On Ω.Sᶜ (perm g (A n)))
    (l : ∀ n, ht (A n) / Ω.c n ≤ C) (h : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), (Ω.P n).Resolves (A n)) : Ω.Resolved (perm g Y) := by
  have : ∀ n, ∃ B X, Bdl B ∧ On Ω.Sᶜ B ∧ Neutral X ∧ ((Ω.P n).Resolves (A n) → dist B (perm g (A n)) ≤ stageTolerance n ∧ ht B ≤ ht (A n) ∧
      1 - rk X ≤ Ω.u n * Ω.D n * (1 - rk (A n) + stageTolerance n) ∧ Ω.M n ^ n * (Ω.P n).price * exc X ((Ω.P n).R ⊔ ((Ω.P n).I 0 ⊔ B)) ≤ Ω.u n) := fun n => by
    by_cases h : (Ω.P n).Resolves (A n)
    · obtain ⟨B, X, b, on, d, l, c, r, e⟩ := h g (On.mono (o n) (Set.compl_subset_compl.2 (Ω.subset n)))
      exact ⟨B, X, b, on _ (o n), c, fun _ => ⟨d, l, r, by rwa [← sup_assoc]⟩⟩
    · exact ⟨⊥, ⊥, by simp [h]⟩
  choose B X b o c e using this
  replace e := h.mono e
  simp only [eventually_and] at e
  have r : Ω.Rep B (perm g Y) := ⟨(Ω.Λ.to_perm g t).congr_dist (squeeze_zero' (by simp) e.1 tendsto_tolerance), b, o,
    squeeze_zero' (.of_forall fun n => div_nonneg (div_nonneg (ht_nonneg (b n)) (Ω.c_pos n).le) (Ω.s_pos n).le)
      (e.2.1.mono fun n e => by have := Ω.c_pos n; have := Ω.s_pos n; grw [e, l n]) (Ω.tendsto_s.const_div_atTop C)⟩
  have v : Ω.Val X fun n => (Ω.P n).I 0 ⊔ B n := ⟨c, fun n => Class.sup _ (Ω.off_I n 0) (Ω.off_base (o n)), Ω.negl_err_of_eventually_le e.2.2.2⟩
  refine ⟨r.on_lim, rk_le_res (i := 0) (r.has v (by simp)) (by simpa using (t.tendsto_rk.const_sub 1).add tendsto_tolerance) (e.2.2.1.mono fun n e => ?_)⟩
  rw [cod, div_le_iff₀ (Ω.u_pos n), Nat.card_unique]; push_cast; linarith

end GaussianFoundations.RiemannRochFamily.Tower
end
end

-- RiemannRoch/LagrangeInterpolation.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι : Type} [Finite ι] {ε v w x : ℝ} (Ω : Tower) {d : ℕ → Finset ℕ}

def seg (w : ℝ) (n : ℕ) : Finset ℕ := .range ((Ω.P n).count w)

def arc (w x : ℝ) (n : ℕ) : Finset ℕ := .Ico ((Ω.P n).count w) ((Ω.P n).count x)

def Wide (d : ℕ → Finset ℕ) (w : ℝ) : Prop := Tendsto (fun n => Ω.s n - (d n).card * Ω.D n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 w)

theorem count_anti (l : x ≤ w) (n) : (Ω.P n).count w ≤ (Ω.P n).count x := by have := Ω.D_pos n; unfold Stage.count; gcongr
theorem seg_union (l : x ≤ w) (n) : Ω.seg w n ∪ Ω.arc w x n = Ω.seg x n := by have := Ω.count_anti l n; ext; simp [seg, arc]; omega
theorem seg_anti (l : x ≤ w) (n) : Ω.seg w n ⊆ Ω.seg x n := Ω.seg_union l n ▸ Finset.subset_union_left
theorem arc_subset (n) : Ω.arc w x n ⊆ Ω.seg x n := by intro; simp [seg, arc]
theorem seg_disjoint (l : v ≤ w) (n) : Disjoint (Ω.seg w n) (Ω.arc v x n) := by
  have := Ω.count_anti l n; simp [Finset.disjoint_left, seg, arc]; omega

theorem wide_seg (w) : Ω.Wide (Ω.seg w) w := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using Ω.tendsto_D.const_add w) ?_ (.of_forall fun n => ?_)
  · filter_upwards [Ω.tendsto_s.eventually_ge_atTop w] with n l
    rw [seg, Finset.card_range, Stage.count]
    linarith [(le_div_iff₀ (Ω.D_pos n)).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 l) (Ω.D_pos n).le))]
  · rw [seg, Finset.card_range, Stage.count]
    linarith [(div_lt_iff₀ (Ω.D_pos n)).1 (Nat.lt_floor_add_one ((Ω.s n - w) / Ω.D n))]

theorem tendsto_arc (l : x ≤ w) : Tendsto (fun n => (Ω.arc w x n).card * Ω.D n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 (w - x)) :=
  (Tendsto.sub (Ω.wide_seg w) (Ω.wide_seg x)).congr fun n => by simp [seg, arc, Nat.cast_sub (Ω.count_anti l n)]; ring

theorem wide_union (l : x ≤ v) (l' : v ≤ w) : Ω.Wide (fun n => Ω.seg w n ∪ Ω.arc v x n) (w - (v - x)) :=
  (Tendsto.sub (Ω.wide_seg w) (Ω.tendsto_arc l)).congr fun n => by rw [Finset.card_union_of_disjoint (Ω.seg_disjoint l' n)]; push_cast; ring

def cuts (d : ℕ → Finset ℕ) : Ω.Seq Unit := fun n => (d n).inf (Ω.P n).K

def plus (d : ℕ → Finset ℕ) : Ω.Seq Unit := fun n => step ⊥ ((d n).inf (Ω.P n).I) (Ω.c n * (stageTolerance n - (d n).card * Ω.D n))

theorem isBundle_finset_inf (n) (d : Finset ℕ) : Bdl (d.inf (Ω.P n).I) := Bdl.finsetInf fun i _ => (Ω.P n).isBundle_I i
theorem slopes_inf (n) (d : Finset ℕ) : SlopesLe 0 (d.inf (Ω.P n).I) ⊤ (Ω.c n * Ω.M n) := by
  simpa using SlopesLe.finsetInf (s := d) (fun i _ => (Ω.P n).slopes_I i) fun i _ => isSubbundlePair_top ((Ω.P n).isBundle_I i)
theorem slopes_pow (n) (d : Finset ℕ) : SlopesLe 0 ((d.inf (Ω.P n).I).pow ι) ⊤ (Ω.c n * (2 * Ω.M n)) :=
  pow_top (L := Ω.L n) (κ := ι) ▸ (alike_pow ι (isSubbundlePair_top (Ω.isBundle_finset_inf n d))).le ((Ω.slopes_inf n d).mono (by nlinarith [Ω.c_pos n, Ω.M_pos n]))
theorem subq_plus_inf (n) : IsSubbundlePair (Ω.plus d n) ((d n).inf (Ω.P n).I) := subquotient_step_right (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)) _
theorem on_plus {n S} (h : On S ((d n).inf (Ω.P n).I)) : On S (Ω.plus d n) := on_step (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)) (by simp) h _
theorem slopes_plus (n) : SlopesLe 0 (Ω.plus d n) ((d n).inf (Ω.P n).I) (Ω.c n * (stageTolerance n - (d n).card * Ω.D n)) :=
  slopesLe_step (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)) _

theorem neutral_cuts (d n) : Neutral (Ω.cuts d n) := Neutral.finsetInf fun i _ => (Ω.P n).neutral_K i
theorem on_cuts (d n) : On Ω.S (Ω.cuts d n) := Class.finsetInf _ fun i _ => Ω.on_K n i
theorem K₀_le_cuts (d n) : (Ω.P n).K₀ ≤ Ω.cuts d n := Finset.le_inf fun i _ => (Ω.P n).K₀_le i
theorem cod_K₀ (n) : Ω.cod (Ω.P n).K₀ ≤ Ω.s n + stageTolerance n := by rw [cod, div_le_iff₀' (Ω.u_pos n)]; simpa using (Ω.P n).rk_K₀

theorem cod_cuts_le {n} (l : (d n).card * Ω.D n ≤ 2 * Ω.s n) : Ω.cod (Ω.cuts d n) ≤ (d n).card * Ω.D n + 2 * stageTolerance n := by
  grw [← gap_top, cuts, gap_finsetInf, Finset.sum_le_card_nsmul _ _ _ fun i _ => (Ω.gap_top _).le.trans (Ω.cod_K n i), nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right l (div_nonneg (tolerance_pos₂ n).le (Ω.s_pos n).le)
  rw [mul_assoc 2, mul_div_cancel₀ _ (Ω.s_pos n).ne'] at this; linarith

variable {Ω} {X : Ω.Seq ι}

theorem Wide.le (t : Ω.Wide d w) : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), (d n).card * Ω.D n ≤ 2 * Ω.s n := by
  filter_upwards [Tendsto.eventually_const_le (sub_one_lt w) t, Ω.tendsto_s.eventually_ge_atTop (1 - w)] with n _ _; linarith

section
variable (l : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), (d n).card * Ω.D n ≤ 2 * Ω.s n)
include l

theorem val_cuts : Ω.Val (Ω.cuts d) fun n => (d n).inf (Ω.P n).I := Val.finsetInf Ω.val_K l

theorem Val.le_cod (h : Ω.Val X fun n => ((d n).inf (Ω.P n).I).pow ι) (p : 0 < ε) :
    ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Nat.card ι * min ((d n).card * Ω.D n) (Ω.s n) ≤ Ω.cod (X n) + ε := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (8 * Nat.card ι + 1 : ℝ)
  choose e sub card using fun n => Infinite.exists_superset_card_eq (d n) _ (le_max_left _ (Ω.seg (-3 * δ) n).card)
  have ev : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), (e n).card * Ω.D n ≤ 2 * Ω.s n ∧ (e n \ d n).card * Ω.D n ≤ 2 * Ω.s n ∧ stageTolerance n - (e n).card * Ω.D n ≤ -Ω.s n - δ ∧
      (e n \ d n).card * Ω.D n + min ((d n).card * Ω.D n) (Ω.s n) + 4 * stageTolerance n ≤ Ω.s n + 8 * δ := by
    filter_upwards [l, Ω.wide_seg (-3 * δ) (Icc_mem_nhds (a := -4 * δ) (b := -2 * δ) (by linarith) (by linarith)),
      tendsto_tolerance.eventually_le_const p, Ω.tendsto_s.eventually_ge_atTop (4 * δ)] with n l ⟨a, b⟩ t s
    have z : 0 ≤ (d n).card * Ω.D n := mul_nonneg (by simp) (Ω.D_pos n).le
    rw [Finset.cast_card_sdiff (sub n), sub_mul, card, Nat.cast_max, max_mul_of_nonneg _ _ (Ω.D_pos n).le]
    dsimp only at a b
    generalize (d n).card * Ω.D n = x, (Ω.seg (-3 * δ) n).card * Ω.D n = y at *
    clear card sub h small; grind
  simp only [eventually_and] at ev
  have v := (h.inf ((val_cuts ev.2.1).pow ι)).mono (G' := fun n => ((e n).inf (Ω.P n).I).pow ι) (fun n => Class.pow _ ((Ω.along e).off n))
    fun n => by rw [← pow_inf, ← Finset.inf_union, Finset.union_sdiff_of_subset (sub n)]
  have v := v.of_slopes (fun n => (Ω.subq_plus_inf n).pow ι) (fun n => Class.pow _ (Ω.on_plus ((Ω.along e).off n))) p
    (fun n => Ω.slopes_pow n _)
    (ev.2.2.1.mono fun n l => (alike_pow ι (Ω.subq_plus_inf n)).le ((Ω.slopes_plus n).mono (mul_le_mul_of_nonneg_left l (Ω.c_pos n).le)))
  filter_upwards [ev.1, ev.2.1, ev.2.2.2, v.negl.small 0 p] with n a b c ρ
  have k := Ω.le_cod (Q := ⊥) (H := Ω.s n - stageTolerance n) (v.neutral n) (by simpa using v.indep n) (by simpa using (Ω.P n).le_hull)
  simp only [pow_bot, sup_bot_eq, rk_pow] at k
  have g := (Ω.gap_eq_inf (X n) ((Ω.cuts (fun n => e n \ d n) n).pow ι)).symm.trans (Ω.gap_eq_sup ..)
  rw [cod_pow] at g
  have r : Ω.s n * rk (Ω.plus e n) ≤ stageTolerance n := (Ω.P n).block _ a
  linear_combination k + g + ρ + small.le + Ω.cod_nonneg (X n ⊔ (Ω.cuts (fun n => e n \ d n) n).pow ι) + (Nat.card ι : ℝ) *
    (Ω.cod_cuts_le (d := fun n => e n \ d n) b + c + r +
      mul_nonneg (rk_nonneg (Ω.plus e n)) (tolerance_pos₂ n).le)

theorem cod_cuts_le_min : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Ω.cod (Ω.cuts d n) ≤ min ((d n).card * Ω.D n) (Ω.s n) + 2 * stageTolerance n := l.mono fun n l => by
  rw [← min_add_add_right]; exact le_min (Ω.cod_cuts_le l) (by linarith [Ω.cod_anti (Ω.K₀_le_cuts d n), Ω.cod_K₀ n, tolerance_pos₂ n])

theorem tendsto_cod_cuts : Tendsto (fun n => Ω.cod (Ω.cuts d n) - min ((d n).card * Ω.D n) (Ω.s n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  filter_upwards [cod_cuts_le_min l, ((val_cuts l).pow Unit).le_cod l (half_pos p), tendsto_tolerance.eventually_lt_const (half_pos p)] with n a b c
  simp only [Nat.card_unique, Nat.cast_one, pow_unit] at b
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem Val.near_cuts (h : Ω.Val X fun n => ((d n).inf (Ω.P n).I).pow ι) : Ω.Near X fun n => (Ω.cuts d n).pow ι := by
  refine tendsto_zero (fun _ => Ω.gap_nonneg ..) fun ε p => ?_
  filter_upwards [((h.sup ((val_cuts l).pow ι)).mono h.off (by simp)).le_cod l (half_pos p),
    ((tendsto_cod_cuts l).const_mul (Nat.card ι : ℝ)).eventually_le_const (u := ε / 2) (by linarith)] with n a b
  rw [gap_eq_sup, cod_pow]; linarith

end

theorem Wide.cod (t : Ω.Wide d w) : Tendsto (fun n => Ω.s n - Ω.cod (Ω.cuts d n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 (max w 0)) :=
  sub_zero (max w 0) ▸ ((Tendsto.max t (tendsto_const_nhds (x := 0))).sub (tendsto_cod_cuts t.le)).congr fun n => by grind

theorem Wide.gap (t : Ω.Wide d w) : Tendsto (fun n => Ω.gap (Ω.cuts d n) (Ω.P n).K₀) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 (max w 0)) := by
  have : Tendsto (fun n => Ω.s n - Ω.cod (Ω.P n).K₀) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_tolerance.neg) (by simpa using (Ω.wide_seg 0).cod)
      (fun n => by dsimp only; linarith [Ω.cod_K₀ n]) fun n => sub_le_sub_left (Ω.cod_anti (Ω.K₀_le_cuts (Ω.seg 0) n)) _
  simpa [gap_eq_inf, Ω.K₀_le_cuts] using t.cod.sub this

theorem Wide.near (t : Ω.Wide d w) (l : w ≤ 0) : Ω.Near (Ω.cuts d) fun n => (Ω.P n).K₀ := by simpa [Near, l] using t.gap

variable (Ω)

abbrev SegmentCutSequence (w : ℝ) : Ω.Seq Unit := Ω.cuts (Ω.seg w)

theorem Tn_le_Tn_of_le (l : x ≤ w) (n) : Ω.SegmentCutSequence x n ≤ Ω.SegmentCutSequence w n := Finset.inf_mono (Ω.seg_anti l n)

def basis (j : ℕ) : Ω.Seq Unit := Ω.cuts fun n => Ω.seg (j + 1) n ∪ Ω.arc j 0 n

theorem E_eq (n) : (Ω.P n).E = Ω.cuts (Ω.arc 0 (-1)) n := rfl
theorem basis_le (j : ℕ) (n) : Ω.basis j n ≤ Ω.SegmentCutSequence (j + 1) n := by simp only [basis, cuts, Finset.inf_union, inf_le_left]

theorem cod_basis (j) : Tendsto (fun n => Ω.s n - Ω.cod (Ω.basis j n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 1) := by
  simpa [basis] using (Ω.wide_union (w := j + 1) j.cast_nonneg (by simp)).cod

theorem cod_E : Tendsto (fun n => Ω.cod (Ω.P n).E) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 1) := by
  have t := Ω.tendsto_arc (x := -1) (w := 0) (by simp)
  refine Tendsto.congr' ?_ (by simpa using (tendsto_cod_cuts (degree_le t)).add t)
  filter_upwards [t.eventually_le_const (u := 2) (by simp), Ω.tendsto_s.eventually_ge_atTop 2] with n a b
  simp [E_eq, a.trans b]

theorem basis_inf_E (j : ℕ) (n) : Ω.basis j n ⊓ (Ω.P n).E = Ω.cuts (fun n => Ω.seg (j + 1) n ∪ Ω.arc j (-1) n) n := by
  simp only [basis, E_eq, cuts, ← Finset.inf_union, Finset.union_assoc, arc]
  rw [Finset.Ico_union_Ico_eq_Ico (Ω.count_anti (by simp) n) (Ω.count_anti (by simp) n)]

theorem near_inf_E (j) : Ω.Near (fun n => Ω.basis j n ⊓ (Ω.P n).E) fun n => (Ω.P n).K₀ := by
  simp only [basis_inf_E]; exact (Ω.wide_union (le_trans (by simp) j.cast_nonneg) (by simp)).near (by simp)

theorem near_sup_E (j) : Ω.Near (fun _ => ⊤) fun n => Ω.basis j n ⊔ (Ω.P n).E := by
  have := (Ω.cod_E.sub (Ω.cod_basis j)).add (Ω.wide_union (x := -1) (w := j + 1) (le_trans (by simp) j.cast_nonneg) (by simp)).cod
  simp only [← basis_inf_E, sub_neg_eq_add, sub_self, max_self, add_zero] at this
  exact this.congr fun n => by rw [gap_top]; linarith [Ω.gap_eq_sup (Ω.basis j n) (Ω.P n).E, Ω.gap_eq_inf (Ω.basis j n) (Ω.P n).E]

theorem near_span (k : ℕ) : Ω.Near (Ω.SegmentCutSequence k) fun n => (Finset.range k).sup (Ω.basis · n) ⊔ (Ω.P n).K₀ := by
  induction k with
  | zero => simpa using (Ω.wide_seg 0).near le_rfl
  | succ k ih =>
    refine .trans ?_ (((Near.refl (Ω.basis k)).sup ih).mono (fun _ => le_rfl) fun n => by rw [Finset.range_add_one, Finset.sup_insert, sup_assoc])
    have := (((Ω.wide_seg (k + 1)).cod.sub (Ω.wide_seg k).cod).sub (Ω.cod_basis k)).add (Ω.wide_seg 0).cod
    rw [show max (k + 1 : ℝ) 0 - max (k : ℝ) 0 - 1 + max 0 0 = 0 by rw [max_eq_left (by positivity)]; simp] at this
    refine this.congr fun n => ?_
    have e : Ω.basis k n ⊓ Ω.SegmentCutSequence k n = Ω.SegmentCutSequence 0 n := by
      simp only [basis, cuts, ← Finset.inf_union]
      rw [Finset.union_right_comm, Finset.union_eq_right.2 (Ω.seg_anti (by simp) n), Ω.seg_union (by simp)]
    rw [gap_eq_inf, Nat.cast_succ, inf_of_le_right (sup_le (Ω.basis_le k n) (Ω.Tn_le_Tn_of_le (by simp) n))]
    linarith [Ω.gap_eq_sup (Ω.basis k n) (Ω.SegmentCutSequence k n), e ▸ Ω.gap_eq_inf (Ω.basis k n) (Ω.SegmentCutSequence k n)]

end GaussianFoundations.RiemannRochFamily.Tower
end
end

-- RiemannRoch/ConstantLimit.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
open Sheaf (box)
variable {ι κ : Type} [Finite ι] [Finite κ] {w : ℝ} {j k : ℕ} (Ω : Tower)

def down (X : Ω.Seq ι) : Ω.Seq ι := fun n => (Ω.factor n).down (X n)

def bases (k : ℕ) (ι : Type) [Finite ι] : Ω.Seq (Fin k × ι) := fun n => pi fun j : Fin k => (Ω.basis j n).pow ι

def θ (U : Ω.Seq (Fin k × ι)) : Ω.L'.Sub (Fin k × ι) := Ω.Λ.lim (Ω.down fun n => U n ⊓ Ω.bases k ι n)

def ψ (k : ℕ) (X : Ω.Seq ι) : Ω.L'.Sub (Fin k × ι) := Ω.θ fun n => (X n).comap (.sumFst (Fin k))

structure Const (X : Ω.Seq ι) : Prop where
  neutral (n) : Neutral (X n)
  ge (n) : (Ω.P n).K₀.pow ι ≤ X n

theorem const_cuts (d) (ι : Type) [Finite ι] : Ω.Const fun n => (Ω.cuts d n).pow ι :=
  ⟨fun n => Neutral.pow (Ω.neutral_cuts d n), fun n => pow_mono (Ω.K₀_le_cuts d n)⟩

theorem neutral_bases (n) : Neutral (Ω.bases k ι n) := Neutral.pi fun _ => Neutral.pow (Ω.neutral_cuts ..)

variable {Ω} {X Y : Ω.Seq ι} {U V : Ω.Seq (Fin k × ι)} {g : Equiv.Perm Site}

theorem Const.comap (h : Ω.Const X) (f : Mat κ ι) : Ω.Const fun n => (X n).comap f :=
  ⟨fun n => Neutral.comap (h.neutral n), fun n => (pow_le_comap _ f).trans (Lin.Sub.comap_mono f (h.ge n))⟩
theorem Const.inf (h : Ω.Const X) (h' : Ω.Const Y) : Ω.Const fun n => X n ⊓ Y n :=
  ⟨fun n => Neutral.inf (h.neutral n) (h'.neutral n), fun n => le_inf (h.ge n) (h'.ge n)⟩

theorem neutral_down (h : ∀ n, Neutral (X n)) (n) : Neutral (Ω.down X n) :=
  neutral_iff_le.2 (by simpa [(h n).2, down] using (Ω.factor n).ht_down (h n).1)

theorem tendsto_down {x y} (h : Ω.Λ.To (Ω.down X) x) (h' : Ω.Λ.To (Ω.down Y) y) :
    Tendsto (fun n => Ω.gap (X n) (Y n ⊔ (Ω.P n).E.pow ι)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 (exc x y)) := by
  refine Tendsto.congr' ((Ω.cod_E.eventually_ne one_ne_zero).mono fun n e => ?_) (mul_one (exc x y) ▸ (h.tendsto_excess₂ h').mul Ω.cod_E)
  have := (div_ne_zero_iff.1 e).1
  dsimp only
  rw [exc, down, down, ← (Ω.factor n).down_sup _ (by simp)]
  simp only [PreFactor.rk_down, pow_top, inf_top_eq, rk_top, cod, gap, exc, sup_assoc]
  field_simp; ring

theorem le_of_near {x y} (h : Ω.Λ.To (Ω.down X) x) (h' : Ω.Λ.To (Ω.down Y) y) (l : Ω.Near X fun n => Y n ⊔ (Ω.P n).E.pow ι) : x ≤ y :=
  excess_eq_zero₂.1 (tendsto_nhds_unique (tendsto_down h h') l)

theorem to_θ (h : ∀ n, Neutral (U n)) : Ω.Λ.To (Ω.down fun n => U n ⊓ Ω.bases k ι n) (Ω.θ U) :=
  have c := neutral_down fun n => Neutral.inf (h n) (Ω.neutral_bases n)
  Ω.Λ.to_lim (.of_ht_le (C := 0) (.of_forall fun n => ⟨(c n).1, by simp [(c n).2]⟩))

theorem Const.near (h : Ω.Const U) : Ω.Near (fun n => (U n ⊓ Ω.bases k ι n ⊔ (Ω.P n).E.pow _) ⊓ Ω.bases k ι n) fun n => U n ⊓ Ω.bases k ι n := by
  refine ((Near.refl fun n => U n ⊓ Ω.bases k ι n).sup (.pi fun j : Fin k => (Ω.near_inf_E j).pow ι)).mono (fun n => ?_)
    fun n => sup_le le_rfl (le_inf ((pow_right _).le.trans (h.ge n)) (Lin.Sub.pi_mono fun _ => pow_mono (Ω.K₀_le_cuts ..)))
  rw [sup_inf_assoc_of_le _ inf_le_right]
  exact sup_le_sup_left (fun x => by simp +contextual [bases]) _

theorem θ_comap (h : Ω.Const U) (f : Mat (Fin j × κ) (Fin k × ι)) (l : ∀ n, Ω.bases j κ n ≤ (Ω.bases k ι n).comap f) :
    (Ω.θ fun n => (U n).comap f) = (Ω.θ U).comap f := by
  let V n := (U n ⊓ Ω.bases k ι n ⊔ (Ω.P n).E.pow _).comap f
  have t : Ω.Λ.To (Ω.down V) ((Ω.θ U).comap f) := ((to_θ h.neutral).comap f).congr <| .of_forall fun n => by
    rw [down, down, (Ω.factor n).down_comap f le_sup_right, ← (Ω.factor n).down_induced, pow_top, inf_top_eq]
  have t' := to_θ (h.comap f).neutral
  refine le_antisymm (le_of_near t' t (.of_le fun n => le_sup_of_le_left ?_)) (le_of_near t t' ?_)
  · grw [l n, ← Lin.Sub.comap_inf]; exact Lin.Sub.comap_mono f le_sup_left
  refine (((Near.refl V).inf (.pi fun i : Fin j => (Ω.near_sup_E i).pow κ)).mono (by simp) fun n => ?_).trans
    (Near.sup (X := fun n => V n ⊓ Ω.bases j κ n) ?_ (.refl _))
  · have : (Ω.P n).E.pow _ ≤ V n := (pow_le_comap _ f).trans (Lin.Sub.comap_mono f le_sup_right)
    simp only [pow_sup, pi_sup]; rw [inf_sup_assoc_of_le _ this, ← pow_right]; rfl
  · exact ((h.near.comap f).inf (.refl (Ω.bases j κ))).mono (fun n x m => ⟨⟨m.1, l n m.2⟩, m.2⟩) fun n x m => ⟨m.1.1, m.2⟩

theorem to_ψ (h : ∀ n, Neutral (X n)) : Ω.Λ.To (Ω.down fun n => (X n).comap (.sumFst (Fin k)) ⊓ Ω.bases k ι n) (Ω.ψ k X) :=
  to_θ fun n => Neutral.comap (h n)

theorem strict_ψ (h : ∀ n, Neutral (X n)) : Ω.Λ.Strict (Ω.ψ k X) :=
  ⟨_, to_ψ h, neutral_down fun n => Neutral.inf (Neutral.comap (h n)) (Ω.neutral_bases n)⟩

theorem ψ_comap (h : Ω.Const X) (f : Mat κ ι) : (Ω.ψ k fun n => (X n).comap f) = (Ω.ψ k X).comap (f.right (Fin k)) := by
  rw [ψ, ψ, ← θ_comap (h.comap _) (f.right (Fin k)) fun n => (Lin.Sub.pi_mono fun _ => pow_le_comap _ f).trans (Lin.Sub.pi_comap ..).le]
  simp only [Lin.Sub.comap_comap]
  congr! 3; apply GaussianFoundations.Mat.ext; intro x i
  simpa [Finset.sum_fn] using congrFun (map_sum f.app (fun a i => x (a, i)) .univ) i

theorem ψ_widen (h : Ω.Const X) (l : j ≤ k) : (Ω.ψ k X).comap ((Mat.widen l).left ι) = Ω.ψ j X := by
  rw [ψ, ψ, ← θ_comap (h.comap _)]
  · simp only [Lin.Sub.comap_comap]
    congr! 3; apply GaussianFoundations.Mat.ext; intro x i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    simp [Fin.sum_univ_add]
  · intro n x m
    simp only [bases, Lin.Sub.mem_comap, Lin.Sub.mem_pi, Lin.Sub.mem_pow, Mat.left_app, Mat.widen_app] at m ⊢
    intro a i; split
    exacts [m ⟨a, _⟩ i, zero_mem _]

theorem ψ_perm (h : ∀ n, Neutral (X n)) (e : ∀ s ∈ Ω.S, g s = s) : (Ω.ψ k fun n => perm g (X n)) = perm g (Ω.ψ k X) :=
  (to_ψ (by simpa using h)).unique <| (Ω.Λ.to_perm g (to_ψ h)).congr <| .of_forall fun n => by
    simp [down, ← (Ω.factor n).down_perm _ e, bases, basis, On.fixed (Ω.on_cuts _ n) e]

theorem right_le_ψ {x} (r : Ω.Rep X x) (h : ∀ n, Neutral (X n)) : x.right (Fin k) ≤ Ω.ψ k X := by
  refine le_of_near (X := fun n => (X n).right (Fin k)) ((r.lim.right _).congr (.of_forall fun n =>
    ((Ω.factor n).down_off (Class.right _ (r.off n))).symm)) (to_ψ h) ?_
  refine (Near.pi fun j : Fin k => (Near.refl X).inf ((Ω.near_sup_E j).pow ι)).mono (by simp [Lin.Sub.right]) fun n => ?_
  have i d := (On.indep_compl (Ω.on_cuts d n) (r.off n)).symm
  simp only [basis, E_eq, inf_pow_sup (i _) (i _), pi_sup, pi_inf]
  exact sup_le_sup (inf_le_inf_right _ (map_le_iff.1 (by simp [map_sumFst_pi]))) (inf_le_right.trans (pow_right _).le)

theorem tendsto_ψ (h : ∀ n, Neutral (X n)) (h' : Ω.Const Y) :
    Tendsto (fun n => Ω.gap (X n ⊓ ((Finset.range k).sup (Ω.basis · n)).pow ι) (Y n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 (exc (Ω.ψ k X) (Ω.ψ k Y))) := by
  have t := (tendsto_down (to_ψ (k := k) h) (to_ψ h'.neutral)).congr fun n => congrArg (· / Ω.u n) (excess_inf_of_le₃ inf_le_right).symm
  refine (Near.tendsto t (.refl _) (.refl _) (h'.comap _).near (.of_le fun _ => le_inf le_sup_left inf_le_right)).congr fun n => ?_
  rw [gap, excess_inf_of_le₃ inf_le_right, excess_comap_eq, inf_comm, map_inf_comap, bases, map_sumFst_pi, inf_comm, gap, pow_finsetSup,
    ← Finset.image_fin_univ, Finset.sup_image]; rfl

theorem ψ_le_of_near (h : ∀ n, Neutral (X n)) (h' : Ω.Const Y) (l : Ω.Near X Y) : Ω.ψ k X ≤ Ω.ψ k Y :=
  excess_eq_zero₂.1 (tendsto_nhds_unique (tendsto_ψ h h') (l.mono (fun _ => inf_le_left) fun _ => le_rfl))

theorem Const.tendsto (h : Ω.Const X) (h' : Ω.Const Y) (k : ℕ) :
    Tendsto (fun n => Ω.gap (X n ⊓ (Ω.SegmentCutSequence k n).pow ι) (Y n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 (exc (Ω.ψ k X) (Ω.ψ k Y))) := by
  refine Near.tendsto (X := fun n => X n ⊓ ((Finset.range k).sup (Ω.basis · n) ⊔ (Ω.P n).K₀).pow ι) ((tendsto_ψ h.neutral h').congr fun n => ?_)
    (.of_le fun n => ?_) ((Near.refl X).inf ((Ω.near_span k).pow ι)) (.refl _) (.refl _)
  · rw [pow_sup, ← inf_sup_assoc_of_le _ (h.ge n), gap, gap, exc, exc, sup_assoc, sup_of_le_right (h'.ge n)]
  · exact inf_le_inf_left _ (pow_mono (sup_le (Finset.sup_le fun j m => (Ω.basis_le j n).trans
      (Ω.Tn_le_Tn_of_le (by exact_mod_cast Finset.mem_range.1 m) n)) (Ω.K₀_le_cuts ..)))

theorem ψ_inf (h : Ω.Const X) (h' : Ω.Const Y) : (Ω.ψ k fun n => X n ⊓ Y n) = Ω.ψ k X ⊓ Ω.ψ k Y := by
  have c := h.inf h'
  have l := ψ_le_of_near (k := k) c.neutral h (.of_le fun _ => inf_le_left)
  have e := tendsto_nhds_unique (h.tendsto h' k) ((h.tendsto c k).congr fun n => by rw [gap, inf_comm _ (Y n), excess_inf_of_le₃ inf_le_left, gap])
  rw [excess_of_ge₂ l, excess_eq_rank_sub_rank_inf₂] at e
  exact eq_of_le_of_rk_le (le_inf l (ψ_le_of_near c.neutral h' (.of_le fun _ => inf_le_right))) (by linarith)

theorem const_top : Ω.Const (ι := ι) fun _ => ⊤ := ⟨by simp, by simp⟩
theorem ψ_top : (Ω.ψ (ι := ι) k fun _ => ⊤) = ⊤ := by simpa using right_le_ψ (k := k) (Rep.top (Ω := Ω) (ι := ι)) (by simp)

variable (Ω)

def T (k : ℕ) (w : ℝ) : Ω.L'.Sub (Fin k) := (Ω.ψ k fun n => (Ω.SegmentCutSequence w n).pow Unit).reindex (.prodPUnit _)

theorem psi_segmentCutSequence_pow : (Ω.ψ k fun n => (Ω.SegmentCutSequence w n).pow ι) = (Ω.T k w).left ι := by
  have c := Ω.const_cuts (Ω.seg w) Unit
  have key (s : Finset ι) : Ω.Const (fun n => s.inf fun i => ((Ω.SegmentCutSequence w n).pow Unit).comap (.pull fun _ => i)) ∧
      (Ω.ψ k fun n => s.inf fun i => ((Ω.SegmentCutSequence w n).pow Unit).comap (.pull fun _ => i)) = s.inf fun i => (Ω.T k w).comap (.pull (·, i)) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨const_top, ψ_top⟩
    | cons i s _ h =>
      simp only [Finset.inf_cons]
      refine ⟨(c.comap _).inf h.1, ?_⟩
      rw [ψ_inf (c.comap _) h.1, h.2, ψ_comap c]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [T]
  simp only [pow_unit] at key
  exact (key _).2

theorem strict_T (k w) : Ω.Λ.Strict (Ω.T k w) := Class.reindex _ (strict_ψ (Ω.const_cuts ..).neutral)

theorem on_T (k w) : On Ω.S (Ω.T k w) := Class.reindex _ <| (on_iff Ω.countable).2 fun g e => by
  rw [← ψ_perm (Ω.const_cuts ..).neutral e]; simp [On.fixed (Ω.on_cuts _ _) e]

theorem T_mono (k) : Monotone (Ω.T k) := fun _ _ l =>
  reindex_mono (ψ_le_of_near (Ω.const_cuts ..).neutral (Ω.const_cuts ..) (.of_le fun n => pow_mono (Ω.Tn_le_Tn_of_le l n)))

theorem rk_T (p : 0 ≤ w) (l : w ≤ k) : rk (Ω.T k w) = w := by
  have := tendsto_nhds_unique (const_top.tendsto (Ω.const_cuts (Ω.seg w) Unit) k)
    (((Ω.wide_seg k).cod.sub (Ω.wide_seg w).cod).congr fun n => by simp [gap_eq_inf, Ω.Tn_le_Tn_of_le l n])
  rw [ψ_top, psi_segmentCutSequence_pow] at this
  simpa [exc, p] using this

theorem T_eq_bot (l : w ≤ 0) : Ω.T k w = ⊥ := bot_unique ((Ω.T_mono k l).trans (rk_eq_zero.1 (Ω.rk_T le_rfl (by simp))).le)
@[simp] theorem T_self : Ω.T k k = ⊤ := rk_eq_card.1 (by simp [Ω.rk_T])

theorem map_T (h : j ≤ k) (l : w ≤ j) : (Ω.T j w).map (.widen h) = Ω.T k w := by
  obtain p | p := le_total w 0
  · simp [Ω.T_eq_bot p]
  rw [← left_inj (κ := Unit), left_map]
  refine eq_of_le_of_rk_le (map_le_iff.2 ?_) (by simp [Ω.rk_T p l, Ω.rk_T p (l.trans (Nat.cast_le.2 h))])
  rw [← psi_segmentCutSequence_pow, ← psi_segmentCutSequence_pow, ψ_widen (Ω.const_cuts ..)]

end GaussianFoundations.RiemannRochFamily.Tower
end
end

-- RiemannRoch/Sections.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {r x x' : ℝ} {j k : ℕ} (Ω : Tower)

def sec (V : Ω.Locus) (k : ℕ) (Y : Ω.L'.Sub ι) : Ω.L'.Sub (Fin k × ι) := lub (Ω.ψ k '' {X | Ω.Has V X Y})

abbrev Γ (k : ℕ) (Y : Ω.L'.Sub ι) := Ω.sec Ω.all k Y

abbrev Δ (k : ℕ) (x : ℝ) (Y : Ω.L'.Sub ι) := Ω.sec (Ω.along (Ω.seg x)) k Y

variable {Ω} {X X' : Ω.Seq ι} {Y B : Ω.L'.Sub ι} {V V' : Ω.Locus} {U : Ω.L'.Sub (Fin k × ι)} {g : Equiv.Perm Site}

theorem Has.const (h : Ω.Has V X Y) : ∃ X', Ω.Const X' ∧ Ω.Has V X' Y ∧ ∀ n, X n ≤ X' n :=
  have h := sup_idem Y ▸ h.sup (has_K₀ h.on_lim)
  ⟨_, ⟨h.neutral, fun _ => le_sup_right⟩, h, fun _ => le_sup_left⟩

theorem rising (o : On Ω.Sᶜ Y) : Rising (Ω.ψ k '' {X | Ω.Has V X Y}) := by
  refine ⟨⟨_, _, has_K₀ o, rfl⟩, ?_⟩
  rintro _ ⟨X, h, rfl⟩ _ ⟨X', h', rfl⟩
  obtain ⟨Z, c, z, l⟩ := (Has.sup h h').const
  exact ⟨_, ⟨Z, by simpa using z, rfl⟩, ψ_le_of_near (Has.neutral h) c (.of_le fun n => le_sup_left.trans (l n)),
    ψ_le_of_near (Has.neutral h') c (.of_le fun n => le_sup_right.trans (l n))⟩

theorem Has.le_sec (h : Ω.Has V X Y) : Ω.ψ k X ≤ Ω.sec V k Y := (rising h.on_lim).le ⟨X, h, rfl⟩

theorem Has.le_of_near (h : Ω.Has V X Y) (c : ∀ n, Neutral (X' n)) (l : Ω.Near X' X) : Ω.ψ k X' ≤ Ω.sec V k Y :=
  h.const.elim fun _ h => (ψ_le_of_near c h.1 (l.trans (.of_le h.2.2))).trans h.2.1.le_sec

theorem exists_of_approx (h : ∀ ε > 0, ∃ X B, dist B Y < ε ∧ Ω.Has V X B ∧ exc U (Ω.ψ k X) < ε) : ∃ X, Ω.Has V X Y ∧ U ≤ Ω.ψ k X := by
  obtain ⟨H, t⟩ := Ω.Λ.exists_to U
  obtain ⟨X, h, e⟩ := has_of_approx (Y := Y) (V := V) (fun n X => exc (H n) ((Ω.factor n).down (X.comap (.sumFst (Fin k)) ⊓ Ω.bases k ι n)))
    fun ε p => (h ε p).imp fun X => .imp fun B h => ⟨h.1, h.2.1, (t.tendsto_excess₂ (to_ψ h.2.1.neutral)).eventually_le_const h.2.2⟩
  exact ⟨X, h, (t.le_iff (to_ψ h.neutral)).2 (tendsto_zero (by simp) e)⟩

theorem exists_sec (V : Ω.Locus) (k : ℕ) (o : On Ω.Sᶜ Y) : ∃ X, Ω.Const X ∧ Ω.Has V X Y ∧ Ω.sec V k Y = Ω.ψ k X := by
  obtain ⟨X, h, l⟩ := exists_of_approx (Y := Y) (V := V) (U := Ω.sec V k Y) fun ε p => by
    obtain ⟨_, ⟨X, h, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (rising (V := V) (k := k) o).spec.1 ε p
    exact ⟨X, Y, by simpa, h, (excess_le_dist₂ ..).trans_lt d⟩
  obtain ⟨Z, c, z, l'⟩ := h.const
  exact ⟨Z, c, z, (l.trans (ψ_le_of_near h.neutral c (.of_le l'))).antisymm z.le_sec⟩

theorem strict_sec (o : On Ω.Sᶜ Y) : Ω.Λ.Strict (Ω.sec V k Y) := by obtain ⟨X, c, -, e⟩ := exists_sec V k o; exact e ▸ strict_ψ c.neutral

theorem sec_mono (o : On Ω.Sᶜ B) (o' : On Ω.Sᶜ Y) (l : B ≤ Y) : Ω.sec V k B ≤ Ω.sec V k Y := by
  obtain ⟨X, -, h, e⟩ := exists_sec V k o; exact e ▸ (h.mono o' l).le_sec

theorem sec_locus (o : On Ω.Sᶜ Y) (l : ∀ n, V.J n ≤ V'.J n) : Ω.sec V k Y ≤ Ω.sec V' k Y := by
  obtain ⟨X, -, h, e⟩ := exists_sec V k o; exact e ▸ (h.locus l).le_sec

theorem Γ_le (o : On Ω.Sᶜ Y) : Ω.Γ k Y ≤ Ω.sec V k Y := sec_locus o (fun n => (bot_le : (⊥ : (Ω.L n).Sub Unit) ≤ _))

theorem sec_inf (o : On Ω.Sᶜ Y) (o' : On Ω.Sᶜ B) : Ω.sec V k (Y ⊓ B) = Ω.sec V k Y ⊓ Ω.sec V k B := by
  refine le_antisymm (le_inf (sec_mono (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) o inf_le_left) (sec_mono (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) o' inf_le_right)) ?_
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  obtain ⟨X', c', h', e'⟩ := exists_sec V k o'
  rw [e, e', ← ψ_inf c c']; exact (h.inf h').le_sec

theorem map_sec_le (f : Mat ι κ) (o : On Ω.Sᶜ Y) {Z} (o' : On Ω.Sᶜ Z) (l : Y.map f ≤ Z) : (Ω.sec V k Y).map (f.right (Fin k)) ≤ Ω.sec V k Z := by
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  obtain ⟨X', c', h', l⟩ := ((h.map f).mono o' l).const
  refine le_trans ?_ h'.le_sec
  rw [map_le_iff, ← ψ_comap c', e]; exact ψ_le_of_near c.neutral (c'.comap f) (.of_le fun n => map_le_iff.1 (l n))

theorem sec_comap (f : Mat κ ι) (o : On Ω.Sᶜ Y) : Ω.sec V k (Y.comap f) = (Ω.sec V k Y).comap (f.right (Fin k)) := by
  refine le_antisymm (map_le_iff.1 (map_sec_le f (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) o (map_le_iff.2 le_rfl))) ?_
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  rw [e, ← ψ_comap c]; exact (h.comap f).le_sec

theorem perm_sec_le (o : On Ω.Sᶜ Y) (f : ∀ s ∈ Ω.S, g s = s) : perm g (Ω.sec V k Y) ≤ Ω.sec V k (perm g Y) := by
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  rw [e, ← ψ_perm c.neutral f]; exact (h.perm f).le_sec

theorem sec_widen (o : On Ω.Sᶜ Y) (l : j ≤ k) : (Ω.sec V k Y).comap ((Mat.widen l).left ι) = Ω.sec V j Y := by
  obtain ⟨X, c, h, e⟩ := exists_sec V k o
  obtain ⟨X', c', h', e'⟩ := exists_sec V j o
  apply le_antisymm
  · rw [e, ψ_widen c]; exact h.le_sec
  · rw [e', ← ψ_widen c' l]; exact Lin.Sub.comap_mono _ h'.le_sec

theorem right_le_Γ (s : Ω.Λ.Strict Y) (o : On Ω.Sᶜ Y) : Y.right (Fin k) ≤ Ω.Γ k Y := by
  obtain ⟨G, g, c⟩ := exists_neutral s o
  exact (right_le_ψ g c).trans (has_all.2 ⟨G, g, .of_le c (fun n => Ω.off_base (g.off n)) fun _ => le_rfl⟩).le_sec

@[simp] theorem Γ_top : Ω.Γ k (⊤ : Ω.L'.Sub ι) = ⊤ := by simpa using right_le_Γ (k := k) (Y := (⊤ : Ω.L'.Sub ι)) (by simp) (by simp)

theorem Const.psi_inf_segmentCutSequence_pow (c : Ω.Const X) : (Ω.ψ k fun n => X n ⊓ (Ω.SegmentCutSequence k n).pow ι) = Ω.ψ k X := by simp [ψ_inf c (Ω.const_cuts ..), psi_segmentCutSequence_pow]

theorem Δ_bot (l : x ≤ k) : Ω.Δ k x ⊥ = (Ω.T k x).left ι := by
  obtain ⟨X, c, h, e⟩ := exists_sec (Y := (⊥ : Ω.L'.Sub ι)) (Ω.along (Ω.seg x)) k (by simp)
  rw [← psi_segmentCutSequence_pow]
  refine le_antisymm ?_ (Rep.bot.has (V := Ω.along (Ω.seg x)) ((val_cuts (Ω.wide_seg x).le).pow ι) fun _ => le_sup_right).le_sec
  have z := (h.locus (V' := Ω.along (Ω.arc k x)) fun n => Finset.inf_mono (Ω.arc_subset n)).near_zero (Ω.tendsto_arc l)
  rw [Δ, e, ← c.psi_inf_segmentCutSequence_pow]
  refine ψ_le_of_near (c.inf (Ω.const_cuts (Ω.seg k) ι)).neutral (Ω.const_cuts (Ω.seg x) ι)
    ((z.inf (.refl fun n => (Ω.SegmentCutSequence k n).pow ι)).trans (.of_le fun n => ?_))
  simp only [cuts]; rw [← pow_inf, ← Ω.seg_union l n, Finset.inf_union, inf_comm]

theorem exc_delta_inf_le_mul_res_sub (o : On Ω.Sᶜ B) (o' : On Ω.Sᶜ Y) (le : B ≤ Y) (l : x' ≤ x) :
    exc (Ω.Δ k x' Y ⊓ Ω.Δ k x B) (Ω.Δ k x' B) ≤ (x - x') * (Ω.res Y - Ω.res B) := le_of_forall_gt_imp_ge_of_dense fun r p => by
  obtain ⟨X, c, h, e⟩ := exists_sec (Ω.along (Ω.seg x')) k o'
  obtain ⟨X', c', h', e'⟩ := exists_sec (Ω.along (Ω.seg x)) k o
  obtain ⟨K, v, g⟩ := (h.locus (V' := Ω.along (Ω.arc x x')) fun n => Finset.inf_mono (Ω.arc_subset n)).cut o le (Ω.tendsto_arc l) p
  obtain ⟨K', d, v, ge⟩ := v.const
  have u := h'.union (V'' := Ω.along (Ω.seg x')) (fun n => by simp [← Ω.seg_union l n, Finset.inf_union]) v
  refine (excess_mono₃ (by rw [ψ_inf c c', ← e, ← e']) u.le_sec).trans (le_of_tendsto ((c.inf c').tendsto (c'.inf d) k) (g.mono fun n g => ?_))
  refine le_trans (div_le_div_of_nonneg_right ?_ (Ω.u_pos n).le) g
  rw [inf_comm _ (K' n), excess_inf_of_le₃ (by order)]; exact excess_mono₃ (by order) (ge n)

theorem le_sec_of_tendsto {Z : ℕ → Ω.L'.Sub ι} (o : ∀ m, On Ω.Sᶜ (Z m)) (t : Tendsto Z atTop (𝓝 Y)) (l : ∀ m, U ≤ Ω.sec V k (Z m)) :
    U ≤ Ω.sec V k Y := by
  refine (exists_of_approx (Y := Y) (V := V) (U := U) fun ε p => ?_).elim fun _ h => h.2.trans h.1.le_sec
  obtain ⟨m, d⟩ := (Metric.tendsto_nhds.1 t ε p).exists
  obtain ⟨X, -, h, e⟩ := exists_sec V k (o m)
  exact ⟨X, _, d, h, by rwa [← e, excess_eq_zero₂.2 (l m)]⟩

end GaussianFoundations.RiemannRochFamily.Tower
end
end

-- RiemannRoch/ZeroEstimate.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology
variable {ι : Type} [Finite ι] {a u v w x : ℝ} {k : ℕ}

theorem h0_layers {L : Lin} [World L] {B' B Y : L.Sub ι} {I : L.Sub Unit} (q : IsSubbundlePair B' B) (q' : IsSubbundlePair B Y) (b : Bdl I) (i : Indep B' I)
    (j : Indep B I) (k : Indep Y I) (u v : ℝ) :
    h0 B' (Y ⊓ (B ⊔ I.pow ι)) u ≤ h0 B' Y (u - v) + h0 ⊥ I v * (rk Y - rk B') + (h0 B' B u + ht I * (rk B - rk B')) := by
  have r : IsSubbundlePair B' Y := ⟨q.1, q'.2, q.3.trans q'.3⟩
  have ⟨_, _, l⟩ := q
  have ⟨_, _, l'⟩ := q'
  have e : B' ⊔ Y ⊓ I.pow ι = Y ⊓ (B' ⊔ I.pow ι) := by rw [sup_comm, inf_sup_assoc_of_le _ r.3, sup_comm]
  have p₁ := adds_pow_sub r b
  have p₂ := adds_sup_pow q b
  have q₁ : IsSubbundlePair B' (B' ⊔ Y ⊓ I.pow ι) := ⟨q.1, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), le_sup_left⟩
  have q₂ : IsSubbundlePair (B' ⊔ Y ⊓ I.pow ι) (Y ⊓ (B ⊔ I.pow ι)) := ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by order⟩
  refine (h0_subadd q₁ q₂ u).trans (add_le_add ?_ ((h0_le_of_inf q₂ p₂.isSubbundlePair_tensor inf_le_right (by rw [e]; order) u).trans ?_))
  · have := p₁.symm.h0_le_add (-v) u
    have d := p₁.ht_eq
    have d' := (adds_pow_quot r b).ht_eq
    simp only [rk_bot, ht_bot, rk_top, ht_top, Nat.card_unique, Nat.cast_one, neg_neg, neg_add_eq_sub] at this d d'
    rw [(alike_of_sup_inf p₁.isSubbundlePair_tensor q₁ (sup_comm ..) (by order) (by linarith)).h0_eq]
    nlinarith [h0_nonneg r (u - v), rk_le_one I]
  · have := p₂.symm.h0_le_add 0 u
    simp only [neg_zero, h0_top b le_rfl, zero_add, rk_top, Nat.card_unique, Nat.cast_one] at this
    nlinarith [h0_nonneg q u, rk_nonneg I]

namespace Tower
variable {Ω : Tower} {X G G' B' B₀ Y₀ : Ω.Seq ι} {B Y : Ω.L'.Sub ι} {T : Set Site}

theorem tendsto_h0_zero (b : Ω.Λ.Best B' B) (r : Ω.Rep G Y) (l : ∀ n, B' n ≤ G n) (q : IsSubbundlePair B Y) (z : h0 B Y u ≤ 0) :
    Tendsto (fun n => h0 (B' n) (G n) (Ω.c n * u) / Ω.c n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
  have s n : IsSubbundlePair (B' n) (G n) := ⟨b.bdl n, r.bdl n, l n⟩
  refine tendsto_zero (fun n => div_nonneg (h0_nonneg (s n) _) (Ω.c_pos n).le) fun ε p => ?_
  filter_upwards [Ω.Λ.eventually_slopesNear (D := 0) (a := -u) b r.lim ((slopesNear_iff q).2 (by simpa using z)) p] with n h
  rw [div_le_iff₀' (Ω.c_pos n)]
  simp only [slopesNear_iff (s n), Pi.zero_apply, map_zero, mul_neg, neg_neg] at h; exact h

theorem Rep.flatten (r : Ω.Rep G Y) (o : ∀ n, On T (G n)) :
    ∃ H, Ω.Rep H Y ∧ (∀ n, G n ≤ H n) ∧ (∀ n, On T (H n)) ∧ ∀ n, SlopesLe 0 (H n) ⊤ (Ω.c n * Ω.M n) := by
  have q n := isSubbundlePair_top (r.bdl n)
  have p n := mul_pos (Ω.c_pos n) (Ω.s_pos n)
  refine ⟨fun n => step (G n) ⊤ (Ω.c n * Ω.s n), r.of_le (r.lim.congr_dist (squeeze_zero (by simp) (fun n => ?_) r.small)) (fun n => bundle_step (q n) _)
    (fun n => on_step (q n) (r.off n) (by simp) _) fun n => ?_, fun n => le_step (q n) _, fun n => on_step (q n) (o n) (by simp) _,
    fun n => (slopesLe_step (q n) _).mono (mul_le_mul_of_nonneg_left (Ω.s_le_M n) (Ω.c_pos n).le)⟩
  · rw [dist_comm, dist_of_le (le_step (q n) _), div_div, le_div_iff₀' (p n)]; exact mul_step_le_ht (q n) _
  · exact (ht_step_le_left (q n) _).trans (sub_le_self _ (mul_nonneg (p n).le (sub_nonneg.2 (rk_mono (le_step (q n) _)))))

theorem exists_plus {I : Ω.Seq Unit} {C : ℝ} (b : Ω.Λ.Best B' B) (r' : Ω.Rep B' B) (rB : Ω.Rep B₀ B) (rY : Ω.Rep Y₀ Y) (q : IsSubbundlePair B Y)
    (o' : ∀ n, On T (B' n)) (oB : ∀ n, On T (B₀ n)) (oY : ∀ n, On T (Y₀ n)) (bI : ∀ n, Bdl (I n)) (oI : ∀ n, On Tᶜ (I n)) (off : ∀ n, On Ω.Sᶜ (I n))
    (sI : ∀ n, SlopesLe 0 (I n) ⊤ (Ω.c n * Ω.M n)) (hI : ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ht (I n) / Ω.c n ≤ C)
    (tI : Tendsto (fun n => h0 ⊥ (I n) (Ω.c n * v) / Ω.c n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0)) (z : h0 B Y (u - v) ≤ 0) (p : 0 < a + u) :
    ∃ G' G : Ω.Seq ι, Ω.Rep G' B ∧ ∀ n, IsSubbundlePair (G' n) (G n) ∧ On Ω.Sᶜ (G n) ∧ Y₀ n ⊓ (B₀ n ⊔ (I n).pow ι) ≤ G n ∧
      SlopesLe 0 (G n) ⊤ (Ω.c n * (2 * Ω.M n)) ∧ SlopesLe 0 (G' n) (G n) (Ω.c n * a) := by
  obtain ⟨B₁, rB, lB, oB, sB⟩ := (sup_idem B ▸ r'.sup rB).flatten fun n => Class.sup _ (o' n) (oB n)
  obtain ⟨Y₁, rY, lY, oY, sY⟩ := (sup_eq_right.2 q.3 ▸ rB.sup rY).flatten fun n => Class.sup _ (oB n) (oY n)
  simp only [sup_le_iff, forall_and] at lB lY
  let G n := Y₁ n ⊓ (B₁ n ⊔ (I n).pow ι)
  have qG n : IsSubbundlePair (B' n) (G n) :=
    ⟨b.bdl n, Bdl.inf (rY.bdl n) (Bdl.sup (rB.bdl n) (Bdl.pow (bI n))), le_inf ((lB.1 n).trans (lY.1 n)) (le_sup_of_le_left (lB.1 n))⟩
  have oG n : On Ω.Sᶜ (G n) := Class.inf _ (rY.off n) (Class.sup _ (rB.off n) (Class.pow _ (off n)))
  have h : Tendsto (fun n => h0 (B' n) (G n) (Ω.c n * u) / Ω.c n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
    have t := ((tendsto_h0_zero b rY (fun n => (lB.1 n).trans (lY.1 n)) q z).add (tI.mul (rY.lim.tendsto_rk.sub b.lim.tendsto_rk))).add
      ((tendsto_h0_zero b rB lB.1 ⟨q.1, q.1, le_rfl⟩ (h0_self q.1 u).le).add ((rB.lim.tendsto_rk.sub b.lim.tendsto_rk).const_mul C))
    refine squeeze_zero' (.of_forall fun n => div_nonneg (h0_nonneg (qG n) _) (Ω.c_pos n).le) (hI.mono fun n h => ?_) (by simpa using t)
    have c := Ω.c_pos n
    have := sub_nonneg.2 (rk_mono (lB.1 n))
    grw [← h, h0_layers ⟨b.bdl n, rB.bdl n, lB.1 n⟩ ⟨rB.bdl n, rY.bdl n, lY.1 n⟩ (bI n) ⟨T, o' n, oI n⟩ ⟨T, oB n, oI n⟩ ⟨T, oY n, oI n⟩ _ (Ω.c n * v)]
    rw [← mul_sub]; apply le_of_eq; ring
  let G' n := step (B' n) (G n) (Ω.c n * a)
  have d : Tendsto (fun n => rk (G' n) - rk (B' n)) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.2 (rk_mono (le_step (qG n) _))) (fun n => ?_) (by simpa using h.div_const (a + u))
    rw [le_div_iff₀ p, le_div_iff₀ (Ω.c_pos n)]; linarith [mul_step_le (qG n) (Ω.c n * a) (Ω.c n * u)]
  refine ⟨G', G, ⟨b.lim.congr_dist (d.congr fun n => by rw [dist_comm, dist_of_le (le_step (qG n) _)]), fun n => bundle_step (qG n) _,
    fun n => on_step (qG n) (r'.off n) (oG n) _, ?_⟩, fun n => ⟨subquotient_step_right (qG n) _, oG n, by grw [lB.2 n, lY.2 n], ?_, slopesLe_step (qG n) _⟩⟩
  · refine squeeze_zero (fun n => div_nonneg (div_nonneg (ht_nonneg (bundle_step (qG n) _)) (Ω.c_pos n).le) (Ω.s_pos n).le)
      (fun n => div_le_div_of_nonneg_right ?_ (Ω.s_pos n).le) ((b.tendsto_ht.sub (d.const_mul a)).div_atTop Ω.tendsto_s)
    rw [div_le_iff₀ (Ω.c_pos n), sub_mul, div_mul_cancel₀ _ (Ω.c_pos n).ne']; linarith [ht_step_le_left (qG n) (Ω.c n * a)]
  · have i : Indep (B₁ n) (I n) := ⟨T, oB n, oI n⟩
    have := (adds_sup_pow (isSubbundlePair_top (rB.bdl n)) (bI n)).le (sB n) (sI n)
    rw [top_sup_eq, ← mul_add, ← two_mul] at this
    simpa using ((sY n).mono (by nlinarith [Ω.c_pos n, Ω.M_pos n])).inf this (isSubbundlePair_top (rY.bdl n)) (isSubbundlePair_top (Bdl.sup (rB.bdl n) (Bdl.pow (bI n))))

theorem Val.exists_near (h : Ω.Val X G) (h' : Ω.Val X fun n => ((Ω.seg w n).inf (Ω.P n).I).pow ι) (q : ∀ n, IsSubbundlePair (G' n) (G n))
    (o' : ∀ n, On Ω.Sᶜ (G' n)) (o : ∀ n, On Ω.Sᶜ (G n)) (s : ∀ n, SlopesLe 0 (G n) ⊤ (Ω.c n * (2 * Ω.M n)))
    (s' : ∀ n, SlopesLe 0 (G' n) (G n) (Ω.c n * a)) (l : a < -w) : ∃ X', Ω.Val X' G' ∧ Ω.Near X X' := by
  let V := Ω.along (Ω.seg w)
  have p n : Adds (G' n) (G n) (Ω.plus (Ω.seg w) n) (V.J n) _ _ :=
    adds_pow (q n) (Ω.subq_plus_inf n) (On.indep_compl (Class.prod _ (Ω.on_plus (V.on_S n)) (V.on_S n)) (Class.prod _ (o' n) (o n))).symm
  have off n : On (Ω.P n).baseᶜ ((Ω.plus (Ω.seg w) n).pow ι) := Class.pow _ (Ω.on_plus (V.off n))
  have v := ((h.inf h').anti h.neutral (by simp)).of_slopes (δ := (-w - a) / 2) (fun n => (p n).isSubbundlePair_tensor)
    (fun n => Class.sup _ (Class.inf _ (Ω.off_base (o' n)) (h'.off n)) (Class.inf _ (h.off n) (off n))) (by linarith)
    (fun n => by simpa using (s n).inf (Ω.slopes_pow n (Ω.seg w n)) (isSubbundlePair_top (q n).2) (isSubbundlePair_top (Bdl.pow (Ω.isBundle_finset_inf ..)))) <| by
      filter_upwards [(tendsto_tolerance.add (Ω.wide_seg w)).eventually_le_const (u := (w - a) / 2) (by linarith)] with n e
      exact ((p n).le (s' n) (Ω.slopes_plus n)).mono (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (Ω.c_pos n).le)
  refine (v.mono (fun n => Class.sup _ (Ω.off_base (o' n)) (off n)) fun n => sup_le_sup inf_le_left inf_le_right).drop
    (fun n => Ω.off_base (o' n)) (fun n => ?_) ((Ω.wide_seg w).le.mono fun n => (Ω.P n).block _)
  exact (On.indep_compl (Class.pow _ (Ω.P n).on_R) (Ω.on_plus (d := Ω.seg w) (V.off n))).sup_left
    (On.indep_compl (Ω.on_plus (V.on_S n)) (o' n)).symm

theorem tendsto_h0_inf {d : ℕ → Finset ℕ} (t : Tendsto (fun n => (d n).card * Ω.D n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 u)) (l : v < u) :
    Tendsto (fun n => h0 ⊥ ((d n).inf (Ω.P n).I) (Ω.c n * v) / Ω.c n) ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n => div_nonneg (h0_nonneg (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)) _) (Ω.c_pos n).le) ?_
    (by simpa using tendsto_tolerance.const_mul (max v 0))
  filter_upwards [degree_le t, (t.sub tendsto_tolerance).eventually_const_le (u := v) (by simpa)] with n b e
  have c := Ω.c_pos n
  have q := Ω.subq_plus_inf (d := d) n
  have : rk (Ω.plus d n) ≤ stageTolerance n := (le_mul_of_one_le_left (by simp) (Ω.one_le_s n)).trans ((Ω.P n).block _ b)
  grw [h0_subadd (isSubbundlePair_bot q.1) q, (Ω.slopes_plus n).h0_eq q (by nlinarith), h0_le_ht (isSubbundlePair_bot q.1), ← this]
  rw [div_le_iff₀' c, ← mul_assoc, mul_max_of_nonneg _ _ c.le]; simp

theorem zero_estimate (q : IsSubbundlePair B Y) (oB : On Ω.Sᶜ B) (oY : On Ω.Sᶜ Y) (s : SlopesLe 0 B Y a) (lt : a < -x) (l : x ≤ k) :
    Ω.Γ k Y ⊓ Ω.Δ k x B ≤ Ω.Γ k B := by
  obtain ⟨X₁, c₁, h₁, e₁⟩ := exists_sec Ω.all k oY
  obtain ⟨X₂, c₂, h₂, e₂⟩ := exists_sec (Ω.along (Ω.seg x)) k oB
  obtain ⟨Z, c, h, e⟩ := exists_sec Ω.all k oB
  obtain ⟨Y₀, rY, v₁⟩ := has_all.1 h₁
  obtain ⟨B₀, rB, v₂⟩ := h₂.locus (V' := Ω.along (Ω.arc k x)) fun n => Finset.inf_mono (Ω.arc_subset n)
  obtain ⟨H, rH, vZ⟩ := has_all.1 h
  obtain ⟨B', b, r'⟩ := exists_best q.1 oB
  obtain ⟨T, sub, t, o⟩ : ∃ T ⊆ Ω.Sᶜ, T.Countable ∧ ∀ i n, On T (![B', B₀, Y₀, H] i n) := by
    have (i : Fin 4) n : On Ω.Sᶜ (![B', B₀, Y₀, H] i n) := by fin_cases i; exacts [r'.off n, rB.off n, rY.off n, rH.off n]
    choose T sub t o using fun i n => On.exists_countable (this i n)
    exact ⟨⋃ i, ⋃ n, T i n, by simpa using sub, by simpa using t, fun i n => On.mono (o i n) (Set.subset_iUnion₂ (s := T) i n)⟩
  let pts n (d : Finset ℕ) := ⋃ i ∈ d, (Ω.P n).point i
  have pS n d : pts n d ⊆ Ω.S := Set.iUnion₂_subset fun i _ => Ω.point_subset n i
  have pI n d : On (pts n d) (d.inf (Ω.P n).I) := Class.finsetInf _ fun i m => On.mono ((Ω.P n).on_I i) (Set.subset_biUnion_of_mem m)
  have pd n : Disjoint (((Ω.P n).base ∪ pts n (Ω.seg k n)) ∪ T) (pts n (Ω.arc k x n)) := by
    refine .union_left (.union_left (by simp [pts, (Ω.P n).disjoint]) ?_) (disjoint_compl_left.mono sub (pS ..))
    exact Set.disjoint_iUnion₂_left.2 fun i m => Set.disjoint_iUnion₂_right.2 fun j m' =>
      (Ω.P n).pairwise (Finset.disjoint_iff_ne.1 (Ω.seg_disjoint le_rfl n) i m j m')
  choose g fix new using fun n => GaussianFoundations.exists_copy ((Ω.countable.mono (Set.union_subset (Ω.base_subset n) (pS ..))).union t)
    (Ω.countable.mono (pS ..)) (Ω.countable.union t) (pd n)
  have fB n s (m : s ∈ (Ω.P n).base) := fix n s (.inl (.inl m))
  have fT i n := On.fixed (o i n) fun s m => fix n s (.inr m)
  have fI n := On.fixed (pI n _) fun s m => fix n s (.inl (.inr m))
  have deg := Ω.tendsto_arc l
  obtain ⟨G', G, r, p⟩ := exists_plus (I := fun n => perm (g n) ((Ω.arc k x n).inf (Ω.P n).I)) (C := 2 * (k - x + 1)) (u := k + (-x - a) / 2)
    (v := k - x - (-x - a) / 2) (a := -k - (-x - a) / 4) b r' rB rY q (o 0) (o 1) (o 2) (fun n => (subbundle_perm_iff _).2 (Ω.isBundle_finset_inf ..))
    (fun n => On.compl (On.image (pI ..) _) ((new n).mono_left Set.subset_union_right))
    (fun n => On.compl (On.image (pI ..) _) ((new n).mono_left Set.subset_union_left))
    (fun n => by simpa only [Lax.map_top] using (Ω.slopes_inf n _).perm (isSubbundlePair_top (Ω.isBundle_finset_inf ..)) (g n))
    ((deg.eventually_le_const (lt_add_one _)).mono fun n e => by
      rw [ht_perm _ (Ω.isBundle_finset_inf ..), div_le_iff₀ (Ω.c_pos n)]
      grw [ht_finsetInf_le fun i _ => (Ω.P n).isBundle_I i, Finset.sum_le_card_nsmul _ _ _ fun i _ => (Ω.P n).ht_I i, nsmul_eq_mul]
      nlinarith [Ω.c_pos n])
    ((tendsto_h0_inf (v := k - x - (-x - a) / 2) deg (by linarith)).congr fun n => by
      rw [← h0_perm (g n) (isSubbundlePair_bot (Ω.isBundle_finset_inf ..)), Lax.map_bot])
    (s.h0_eq q (by linarith)).le (by linarith)
  simp only [forall_and] at p
  obtain ⟨qG, oG, lG, sG, sG'⟩ := p
  have cX := (c₁.inf c₂).inf (Ω.const_cuts (Ω.seg k) ι)
  have vG := (((v₁.inf v₂).anti cX.neutral fun _ => inf_le_left).perm fB).mono (fun n => Ω.off_base (oG n)) fun n => by
    rw [Hom.map_inf, Hom.map_sup, Lax.map_pow]; erw [fT 2 n, fT 1 n]; exact lG n
  have vT := (((val_cuts (Ω.wide_seg k).le).pow ι).anti cX.neutral fun _ => inf_le_right).perm fB
  simp only [Lax.map_pow, fI] at vT
  obtain ⟨X', v, near⟩ := vG.exists_near vT qG r.off oG sG sG' (by linarith)
  obtain ⟨X'', c', h', ge⟩ := (has_all.2 ⟨_, r, v⟩).const
  have max := c'.tendsto c k
  rw [← e, excess_eq_zero₂.2 h'.le_sec] at max
  have near := (((near.trans (.of_le ge)).inf (vT.near_cuts (Ω.wide_seg k).le)).trans max).perm fun n => (g n)⁻¹
  simp only [inf_idem, perm_inv_perm] at near
  have back := rH.has (V := Ω.all) (vZ.perm (g := fun n => (g n)⁻¹) fun n s m => Equiv.Perm.inv_eq_iff_eq.2 (fB n s m).symm)
    fun n => le_sup_of_le_left (by rw [← (perm (g n)).le_iff, perm_perm_inv]; exact (fT 3 n).ge)
  refine le_trans ?_ (back.le_of_near cX.neutral near)
  rw [(c₁.inf c₂).psi_inf_segmentCutSequence_pow, ψ_inf c₁ c₂, ← e₁, ← e₂]

end Tower
end GaussianFoundations.RiemannRochFamily
end
end

-- RiemannRoch/ResolvedRiemannRoch.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ] {a w x x' : ℝ} {j k : ℕ}

theorem exists_tendsto_of_antitone {L : Lin} [World L] {U : ℕ → L.Sub ι} (h : Antitone U) : ∃ V, Tendsto U atTop (𝓝 V) := by
  have c := (tendsto_atTop_ciInf (f := fun n => rk (U n)) (fun _ _ l => rk_mono (h l)) ⟨0, by simp [lowerBounds]⟩).cauchySeq
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε p => (Metric.cauchySeq_iff'.1 c ε p).imp fun N e n l => ?_)
  rw [dist_of_le (h l)]; linarith [(abs_lt.1 (e n l)).1]

namespace Tower
variable (Ω : Tower)

def g (k : ℕ) (B Y : Ω.L'.Sub ι) (x : ℝ) : ℝ := rk (Ω.Γ k Y ⊓ Ω.Δ k x B)

variable {Ω} {B Y : Ω.L'.Sub ι}

theorem T_le_Δ (o : On Ω.Sᶜ B) (l : x ≤ k) : (Ω.T k x).left ι ≤ Ω.Δ k x B := Δ_bot (ι := ι) l ▸ sec_mono (by simp) o bot_le
theorem Δ_self (o : On Ω.Sᶜ B) : Ω.Δ k k B = ⊤ := by simpa using T_le_Δ (k := k) o le_rfl

theorem map_widen (o : On Ω.Sᶜ Y) (h : j ≤ k) (l : w ≤ j) :
    (Ω.Γ j Y ⊓ (Ω.T j w).left ι).map ((Mat.widen h).left ι) = Ω.Γ k Y ⊓ (Ω.T k w).left ι := by
  rw [Γ, ← sec_widen o h, inf_comm, map_inf_comap, ← left_map, Ω.map_T h l, inf_comm]

theorem exc_delta_inf_T_le_mul_rk (o : On Ω.Sᶜ B) (l : x ≤ w) (l' : w ≤ k) : exc (Ω.Δ k x B ⊓ (Ω.T k w).left ι) ((Ω.T k x).left ι) ≤ (w - x) * rk B := by
  have := sub_nonneg.2 l
  grw [← Δ_bot l', ← Δ_bot (l.trans l'), exc_delta_inf_le_mul_res_sub (by simp) o bot_le l, res_eq Ω.Resolved.bot, res_le o, rk_bot, sub_zero]

@[simp] theorem Γ_bot : Ω.Γ k (⊥ : Ω.L'.Sub ι) = ⊥ :=
  bot_unique ((Γ_le (by simp)).trans ((Δ_bot (x := 0) (by simp)).trans (by simp [Ω.T_eq_bot le_rfl])).le)

section
variable (q : IsSubbundlePair B Y) (oB : On Ω.Sᶜ B) (oY : On Ω.Sᶜ Y)
include q oB oY

theorem le_Γ_step (lt : a < -x) (l : x ≤ k) : Ω.Γ k Y ⊓ Ω.Δ k x B ≤ Ω.Γ k (step B Y a) :=
  have o := on_step q oB oY a
  (inf_le_inf_left _ (sec_mono oB o (le_step q a))).trans (zero_estimate (subquotient_step_right q a) o oY (slopesLe_step q a) lt l)

theorem g_sub_le (lt : a < -x) (l' : x' ≤ x) (l : x ≤ k) : Ω.g k B Y x - Ω.g k B Y x' ≤ (x - x') * (Ω.res (step B Y a) - Ω.res B) := by
  have o := on_step q oB oY a
  refine le_trans ?_ ((excess_mono₃ (le_inf ((le_Γ_step q oB oY lt l).trans (Γ_le o)) inf_le_right) le_rfl).trans (exc_delta_inf_le_mul_res_sub oB o (le_step q a) l'))
  rw [excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (by order)) _

theorem tendsto_g_le {r : ℝ} (h : ∀ᶠ x in atBot, r ≤ Ω.g k B Y x) : r ≤ rk (Ω.Γ k B) := by
  have o := on_step q oB oY
  have m : Antitone fun m : ℕ => Ω.Γ k (step B Y m) := fun _ _ l => sec_mono (o _) (o _) (step_anti q (Nat.cast_le.2 l))
  obtain ⟨U, t⟩ := exists_tendsto_of_antitone m
  refine (ge_of_tendsto' ((continuous_rk.tendsto U).comp t) fun m => ?_).trans
    (rk_mono (le_sec_of_tendsto (fun _ => o _) ((tendsto_step_atTop q).comp tendsto_natCast_atTop_atTop) (m.le_of_tendsto t)))
  obtain ⟨x, h, l, l'⟩ := (h.and ((eventually_le_atBot (k : ℝ)).and (eventually_lt_atBot (-m : ℝ)))).exists
  exact h.trans (rk_mono (le_Γ_step q oB oY (by linarith) l))

end

section
variable (q : IsSubbundlePair B Y) (r : Ω.Resolved B) (o : On Ω.Sᶜ Y)
include q r o

theorem g_mono (l' : x' ≤ x) (l : x ≤ k) : Ω.g k B Y x - h0 B Y x ≤ Ω.g k B Y x' - h0 B Y x' := by
  obtain rfl | l' := l'.eq_or_lt
  · rfl
  have key {δ : ℝ} (p : 0 < δ) (m : ℕ) : Ω.g k B Y x - h0 B Y (x + 2 * δ) ≤ Ω.g k B Y (x - m * δ) - h0 B Y (x - m * δ + 2 * δ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have l : x - m * δ ≤ k := (sub_le_self _ (by positivity)).trans l
      rw [Nat.cast_succ, add_one_mul, ← sub_sub]
      generalize x - m * δ = y at ih l
      have a := g_sub_le (a := -(y - δ + 2 * δ)) q r.1 o (by linarith) (sub_le_self y p.le) l
      have b := h0_add_le q (y - δ + 2 * δ) (y + 2 * δ)
      rw [res_eq r] at a
      linear_combination ih + a + b + δ * res_le (on_step q r.1 o (-(y - δ + 2 * δ)))
  have t y : Tendsto (fun m => h0 B Y (y + 2 * ((x - x') * stageTolerance m))) atTop (𝓝 (h0 B Y y)) :=
    ((continuous_h0 q).tendsto y).comp (by simpa using ((tendsto_tolerance_atTop.const_mul (x - x')).const_mul 2).const_add y)
  refine le_of_tendsto_of_tendsto' ((t x).const_sub _) ((t x').const_sub _) fun m => ?_
  have := key (mul_pos (sub_pos.2 l') (tolerance_pos₂ m)) (m + 1)
  rwa [show x - (m + 1 : ℕ) * ((x - x') * stageTolerance m) = x' by unfold stageTolerance; push_cast; field_simp; ring] at this

theorem le_g (l : x ≤ k) : rk (Ω.Γ k Y) - h0 B Y k ≤ Ω.g k B Y x - h0 B Y x := by simpa [g, Δ_self r.1] using g_mono q r o l le_rfl

theorem g_le (l : x ≤ k) : Ω.g k B Y x - h0 B Y x ≤ rk (Ω.Γ k B) :=
  tendsto_g_le q r.1 o ((eventually_le_atBot x).mono fun y l' => (g_mono q r o l' l).trans (sub_le_self _ (h0_nonneg q y)))

end

theorem rk_Γ_inf (r : Ω.Resolved B) (b : Bdl B) (l : w ≤ k) : rk (Ω.Γ k B ⊓ (Ω.T k w).left ι) = h0 ⊥ B w := by
  have q := isSubbundlePair_bot b
  refine le_antisymm (by simpa [g, Δ_bot l] using g_le q Ω.Resolved.bot r.1 l) (sub_nonpos.1 ?_)
  refine ge_of_tendsto ((tendsto_h1 q).comp tendsto_natCast_atTop_atTop) ((eventually_ge_atTop k).mono fun m h => ?_)
  have l' := l.trans (Nat.cast_le.2 h)
  have deficiency := le_g q Ω.Resolved.bot r.1 l'
  rw [g, Δ_bot l', ← map_widen r.1 h l, rk_map_widen] at deficiency
  have riemann := (le_g (isSubbundlePair_top b) r (by simp) l').trans (g_le (isSubbundlePair_top b) r (by simp) l')
  have := h0_sub_h1 ⊥ B m
  simp [h0_top b m.cast_nonneg] at riemann this ⊢; linarith

theorem rk_Γ (r : Ω.Resolved B) (b : Bdl B) : rk (Ω.Γ k B) = h0 ⊥ B k := by simpa using rk_Γ_inf (k := k) r b le_rfl

theorem tendsto_g (q : IsSubbundlePair B Y) (r : Ω.Resolved B) (r' : Ω.Resolved Y) (x : ℝ) :
    Tendsto (fun k => Ω.g k B Y x - rk (Ω.Γ k B)) atTop (𝓝 (h0 B Y x)) := by
  have e := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x
  have t := (((tendsto_h1 (isSubbundlePair_bot q.1)).add (tendsto_h1 q)).const_sub (h0 B Y x)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using t) tendsto_const_nhds (e.mono fun k l => ?_)
    (e.mono fun k l => by linarith [g_le q r r'.1 l])
  rw [Function.comp]
  linarith [le_g q r r'.1 l, rk_Γ (k := k) r q.1, rk_Γ (k := k) r' q.2, h0_sub_h1 ⊥ B k, h0_sub_h1 ⊥ Y k, h0_sub_h1 B Y k, h1_nonneg (isSubbundlePair_bot q.2) k]

theorem hasSteps_resolved : Ω.Resolved.HasSteps := fun ι _ B Y q r r' a => resolved_of_approx fun ε p => by
  obtain ⟨b, d, l : b < a⟩ := ((Metric.tendsto_nhds.1 ((tendsto_step q a).mono_left (nhdsWithin_mono a Set.Iio_subset_Iic_self)) ε p).and
    self_mem_nhdsWithin).exists
  refine ⟨_, on_step q r.1 r'.1 b, d, ?_⟩
  obtain ⟨x, l, l'⟩ := exists_between (neg_lt_neg l)
  have : h0 B Y x - h0 B Y (-a) ≤ (x - -a) * (Ω.res (step B Y b) - Ω.res B) :=
    le_of_tendsto ((tendsto_g q r r' x).sub (tendsto_g q r r' (-a))) <| ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x).mono
      fun k h => by linarith [g_sub_le (a := b) q r.1 r'.1 (by linarith) l.le h]
  have h := h0_add_le q (-a) x
  rw [neg_neg, ← res_eq r] at h
  nlinarith

end Tower
end GaussianFoundations.RiemannRochFamily
end
end

-- Hecke/LaplaceTransforms.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Ideles Statement Filter Topology MeasureTheory Set Complex
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {χ : Ideles.Class K →ₜ* Circle} {ψ : Hecke K} {s : ℂ}

def Matches (χ : Ideles.Class K →ₜ* Circle) (ψ : Hecke K) : Prop :=
  ∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → pull χ (atFin v ϖ) = ψ.χ v.asIdeal

theorem exists_matches (χ : Ideles.Class K →ₜ* Circle) : ∃ ψ, Matches χ ψ := ((sameCharacters K).1 χ).imp fun _ h => h.1

theorem exists_matches' (ψ : Hecke K) : ∃ χ, Matches χ ψ := ((sameCharacters K).2.1 ψ).exists

theorem Matches.prime (h : Matches χ ψ) {v : Place K} (c : IsCoprime v.asIdeal ψ.𝔪) : χ (primeClass v) = ψ.χ v.asIdeal :=
  h v _ c ((valued_algebraMap v _).trans ((v.valuation_of_algebraMap _).trans (intValuation_uniformiser v)))

theorem Matches.ext (h : Matches χ ψ) {η : Ideles.Class K →ₜ* Circle} (n : ℕ) (k : ∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 →
    Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → pull η (atFin v ϖ) = ψ.χ v.asIdeal ^ n) : ∀ z, χ z ^ n = η z :=
  QuotientGroup.mk_surjective.forall.2 fun x => (χ.pow_apply ..).symm.trans <| ext_uniformizer (pull_diag (χ ^ n)) (pull_diag η) ψ.ne_bot
    (fun v ϖ c e => (χ.pow_apply ..).trans (Circle.ext (by rw [k v ϖ c e, ← h v ϖ c e]; rfl))) x

variable (K) in
def normChar (τ : ℝ) : Ideles.Class K →ₜ* Circle :=
  ⟨.mk' (fun z => Circle.exp (τ * pos z)) (by simp [mul_add]), Circle.exp.continuous.comp (continuous_pos.const_mul τ)⟩

theorem normChar_apply (τ : ℝ) (z : Ideles.Class K) : (normChar K τ z : ℂ) = exp (τ * I * pos z) :=
  (Circle.coe_exp _).trans (by simp [mul_right_comm])

theorem pos_atFin {v : Place K} {ϖ} (e : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) : pos (atFin v ϖ : Ideles.Class K) = Real.log (pnorm v) := by
  have e := e.trans ((valued_algebraMap v _).trans ((v.valuation_of_algebraMap _).trans (intValuation_uniformiser v))).symm
  have : ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹ :=
    (le_antisymm (Valued.toNormedField.norm_le_iff.2 e.le) (Valued.toNormedField.norm_le_iff.2 e.ge)).trans (norm_uniformiser v)
  rw [pos_mk, inorm_apply, finprod_eq_single _ v fun w n => by simp [fin_ne n]]
  simp [this]

theorem Matches.isPower_iff (h : Matches χ ψ) : ψ.IsPower s ↔ ∀ z, χ z = exp (s * pos z) := by
  have e (v : Place K) (s : ℂ) : (pnorm v : ℂ) ^ s = exp (s * Real.log (pnorm v)) := by
    rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (one_lt_pnorm v).ne_bot), natCast_log, mul_comm]
  refine ⟨fun p z => ?_, fun k 𝔞 => ?_⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ : ℝ, s = τ * I := ⟨s.im, by simpa [p.re] using s.re_add_im.symm⟩
    rw [← normChar_apply, ← h.ext (η := normChar K τ) 1 fun v ϖ c u => ?_, pow_one]
    rw [pow_one, p _ v.ne_bot c, e, ← pos_atFin u]; exact normChar_apply ..
  induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ 𝔞 u => simp [Ideal.isUnit_iff.1 u]
  | h₃ 𝔞 𝔭 n p ih =>
    intro _ c
    let v : Place K := .ofPrime p
    have := h.prime (v := v) c.of_mul_left_left
    rw [k, pos_primeClass, ← e] at this
    rw [map_mul, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow, ih n c.of_mul_left_right]
    exact congrArg (· * _) this.symm

theorem finite_pnorm_eq (p : ℕ) : {v : DegOne K | pnorm v.1 = p}.Finite := (finite_pnorm_le K p).subset fun _ e => (Nat.cast_le (α := ℝ)).2 e.le

def coef (F : Ideles.Class K → ℂ) (p : ℕ) : ℂ := ∑ v ∈ (finite_pnorm_eq (K := K) p).toFinset, F (primeClass v.1)

theorem Matches.coef_eq (h : Matches χ ψ) (F : ℂ → ℂ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → coef (fun z => F (χ z)) p = ∑ 𝔞 ∈ Hecke.ofNorm K p, F (ψ.χ 𝔞) := by
  filter_upwards [ψ.eventually_coprime] with p c hp
  refine Finset.sum_nbij (·.1.asIdeal) (by simp) (fun v _ w _ e => by ext1; ext1; exact e) (fun 𝔞 m => ?_)
    fun v m => congrArg F (h.prime (c hp _ (by simpa using m)))
  obtain rfl := Hecke.mem_ofNorm.1 m
  exact ⟨⟨⟨𝔞, Ideal.isPrime_of_irreducible_absNorm hp, mt Ideal.absNorm_eq_zero_iff.2 hp.ne_zero⟩, hp⟩, by simp, rfl⟩

variable (χ)

def res : ℂ → ℂ := (exists_matches χ).choose.residue

theorem poles_coef : Poles (coef (χ ·)) (res χ) :=
  (Hecke.poles _).congr (((exists_matches χ).choose_spec.coef_eq id).mono fun _ e p => (e p).symm)

variable {χ} in
theorem Matches.res_eq (h : Matches χ ψ) (l : 1 / 2 < s.re) : res χ s = ψ.residue s := (poles_coef χ).unique ψ.poles (h.coef_eq id) l

def polar (s : ℂ) : ℂ := if ∀ z, χ z = exp (s * pos z) then 1 else 0

theorem res_eq_polar (l : 1 ≤ s.re) : res χ s = polar χ (s - 1) := by
  simp only [res, Hecke.res_eq _ l, (exists_matches χ).choose_spec.isPower_iff, polar]

theorem polar_eq_zero (n : s.re ≠ 0) : polar χ s = 0 := ite_eq_right fun h => n ((exists_matches χ).choose_spec.isPower_iff.2 h).re

theorem poles_value (ψ : Hecke K) {n : ℕ} (n₀ : 0 < n) (order : ∀ v : Place K, IsCoprime v.asIdeal ψ.𝔪 → ψ.χ v.asIdeal ^ n = 1)
    {ω : ℂ} (root : ω ^ n = 1) : ∃ χ : Ideles.Class K →ₜ* Circle, (∀ z, (χ z : ℂ) ^ n = 1) ∧
      (∀ z, ∑ k ∈ .range n, ω⁻¹ ^ k * (χ ^ k) z = if χ z = ω then (n : ℂ) else 0) ∧
      Poles (fun p => ∑ 𝔞 ∈ Hecke.ofNorm K p, if ψ.χ 𝔞 = ω then n else 0) fun s => ∑ k ∈ .range n, ω⁻¹ ^ k * res (χ ^ k) s := by
  obtain ⟨χ, m⟩ := exists_matches' ψ
  have one (z) : (χ z : ℂ) ^ n = 1 := (let hCongr1 := m.ext (η := 1) n (fun v _ c _ => (order v c).symm) z; congr(($hCongr1).1))
  have ω₀ : ω ≠ 0 := ne_zero_pow n₀.ne' (by simp [root])
  have sum (z) : ∑ k ∈ .range n, ω⁻¹ ^ k * (χ ^ k) z = if χ z = ω then (n : ℂ) else 0 := by
    simp only [χ.pow_apply, Circle.coe_pow, ← mul_pow]
    split_ifs with e
    · simp [e, ω₀]
    rw [geom_sum_eq (by rwa [Ne, inv_mul_eq_one₀ ω₀, eq_comm])]; simp [mul_pow, one, root]
  refine ⟨χ, one, sum, (Poles.sum (fun k => (poles_coef (χ ^ k)).const_mul _) _).congr
    ((m.coef_eq fun x => if x = ω then n else 0).mono fun p e hp => ?_)⟩
  simp only [← e hp, coef, ← sum, Finset.mul_sum]
  exact Finset.sum_comm

variable [Facts K]

theorem Tame.converges_char {μ : Measure (Ideles.Class K)} (h : Tame μ pos) : Converges μ pos (χ ·) 0 :=
  h.converges (Continuous.measurable (by fun_prop)) (by simp)

theorem hasSum_laplace (l : 1 < s.re) :
    HasSum (fun v : DegOne K => Real.log (pnorm v.1) * exp (-s * Real.log (pnorm v.1)) * χ (primeClass v.1)) (laplace (primes K) pos (χ ·) (s - 1)) :=
  (hasSum_primes ((tame_primes K).converges_char χ (s - 1) (by simpa))).congr_fun fun v => by
    have : (pnorm v.1 : ℂ) ≠ 0 := mod_cast v.2.ne_zero
    rw [pos_primeClass, neg_sub, sub_eq_add_neg, add_mul, exp_add, one_mul, real_smul]; push_cast
    rw [exp_log this]; field_simp

theorem residues_primes : Residues (fun s => laplace (primes K) pos (χ ·) (s - 1)) (res χ) := by
  refine (poles_coef χ).2.congr (fun s l => .trans (tsum_congr fun p => ?_) ((hasSum_laplace χ l).tsum_fiberwise (pnorm ·.1)).tsum_eq) fun _ _ => rfl
  rw [show (fun v : DegOne K => pnorm v.1) ⁻¹' {p} = (finite_pnorm_eq (K := K) p).toFinset by ext; simp,
    Finset.tsum_subtype' _ fun v : DegOne K => Real.log (pnorm v.1) * exp (-s * Real.log (pnorm v.1)) * χ (primeClass v.1),
    LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re l), primed, ← ite_zero_mul, coef, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v m => ?_
  obtain rfl : pnorm v.1 = p := by simpa using m
  rw [ite_eq_left v.2, cpow_def_of_ne_zero (mod_cast v.2.ne_zero), neg_mul, exp_neg, natCast_log]; ring_nf

theorem exists_eq_normChar (h : ∀ z, pos z = 0 → χ z = 1) : ∃ τ, χ = normChar K τ := by
  obtain ⟨l, e⟩ := exists_linear ⟨fun t => χ (real K t), by simp, by simp [real_add]⟩ (χ.continuous.comp continuous_real)
  refine ⟨l 1, ContinuousMonoidHom.ext fun z => ?_⟩
  have := h (z / real K (pos z)) (by simp)
  rw [map_div, div_eq_one] at this
  exact this.trans ((e _).trans (congrArg _ (by simpa [mul_comm] using l.map_smul (pos z) 1)))

theorem residues_half {c : ℂ} (le : c.re ≤ 1) : Residues (fun s => laplace (half K) pos (χ ·) (s - c)) fun s => polar χ (s - c) := by
  by_cases! h : ∀ z, pos z = 0 → χ z = 1
  · obtain ⟨τ, rfl⟩ := exists_eq_normChar χ h
    obtain ⟨ψ, m⟩ := exists_matches (normChar K τ)
    refine (Residues.pole (τ * I + c)).congr (fun s l => ?_) fun s _ => ?_
    · have p := (Facts.measurePreserving_pos (K := K)).restrict_preimage (measurableSet_Ioi (a := 0))
      simp only [laplace, normChar_apply, ← exp_add, ← add_mul]
      rw [half, ← integral_map (f := fun x : ℝ => exp ((-(s - c) + τ * I) * x)) p.aemeasurable (by fun_prop), p.map_eq,
        integral_exp_mul_complex_Ioi (by simp; linarith), neg_div, ← div_neg]
      simp; ring
    · simp only [polar, ← sub_eq_iff_eq_add]; congr 1
      exact propext ⟨fun e => e ▸ normChar_apply τ, fun e => (m.isPower_iff.2 e).unique (m.isPower_iff.2 (normChar_apply τ))⟩
  obtain ⟨u, z, n⟩ := h
  have n : (χ u : ℂ) ≠ 1 := mt Circle.coe_eq_one.1 n
  refine (Residues.of_analytic (F := fun _ => 0) fun _ _ => analyticAt_const).congr (fun s _ => .symm ?_)
    fun s _ => (ite_eq_right fun e => n (by simp [e, z])).symm
  rw [laplace, half, ← integral_indicator (continuous_pos.measurable measurableSet_Ioi)]
  refine eq_zero_of_mul_eq_self_left n (.trans ?_ (integral_mul_left_eq_self _ u))
  simp [← integral_const_mul, indicator, z, mul_left_comm]

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/Zeta.lean
section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Complex Filter Topology Ideles
open Statement hiding RiemannHypothesis

theorem idelic (rh : Statement.RiemannHypothesis) : IdelicRiemannHypothesis := fun K _ _ χ ϖ hϖ => by
  obtain ⟨ψ, same, unram⟩ := exists_hecke _ (pull_diag χ)
  obtain ⟨m, τ, E, h⟩ := ψ.exists_E
  refine ⟨E, m, τ, h.mild.1, h.le, h.riemannHypothesis_iff_ne_zero.1 (rh K ψ), fun s l => ?_⟩
  rw [h.eq l, mul_div_cancel_left₀ _ (Hecke.den_ne l.ne')]
  refine ((hasProd_subtype_iff_of_mulSupport_subset fun v n => ?_).2 (ψ.hasProd l)).congr_fun fun v => ?_
  · exact (unram v).2 (by_contra fun k => n (by simp [ψ.term_apply, ψ.eq_zero _ k]))
  · rw [Function.comp_apply, ψ.term_apply, ← same v _ ((unram v).1 v.2) (hϖ v)]
    rfl

theorem series_rat {s : ℂ} (h : 1 < s.re) : (1 : Hecke ℚ).series s = riemannZeta s := by
  have norm (n : ℕ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap, RingOfIntegers.rank]; simp
  rw [zeta_eq_tsum_one_div_nat_cpow h, Hecke.series, ← (Function.LeftInverse.injective norm).tsum_eq fun 𝔞 _ => ?_]
  · refine tsum_congr fun n => ?_
    rw [Hecke.term_apply, norm]
    rcases eq_or_ne n 0 with rfl | z
    · simp [zero_cpow (ne_zero_of_one_lt_re h)]
    · rw [Hecke.one_χ (by simpa)]
  · let e := Rat.ringOfIntegersEquiv.symm
    refine ⟨(𝔞.comap e).absNorm, .trans ?_ (Ideal.map_comap_of_surjective e e.surjective 𝔞)⟩
    conv_rhs => rw [← Int.ideal_span_absNorm_eq_self (𝔞.comap e), Ideal.map_span, Set.image_singleton, map_natCast]

theorem zeta (rh : (1 : Hecke ℚ).RiemannHypothesisForCharacter) : RiemannHypothesis := by
  obtain ⟨m, τ, E, h⟩ := (1 : Hecke ℚ).exists_E
  have right (s : ℂ) (n : s ≠ 1) (z : riemannZeta s = 0) : s.re ≤ 1 / 2 := not_lt.1 fun l => h.riemannHypothesis_iff_ne_zero.1 rh s l <| by
    have d : DifferentiableOn ℂ (fun s => (s - τ * I - 1) ^ m * riemannZeta s) {1}ᶜ :=
      .mul (by fun_prop) fun _ n => (differentiableAt_riemannZeta n).differentiableWithinAt
    refine ((h.mild.1.differentiableOn.analyticOnNhd isOpen_ne).eqOn_of_preconnected_of_eventuallyEq (d.analyticOnNhd isOpen_ne)
      (isConnected_compl_singleton_of_one_lt_rank (by simp) _).2 (z₀ := 2) (by simp) ?_ n).trans (by simp [z])
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (show 1 < re 2 by simp))] with s l
    rw [h.eq l, series_rat l]
  refine fun s z trivial n => (right s n z).antisymm ?_
  have s0 : s ≠ 0 := by rintro rfl; simp [riemannZeta_zero] at z
  rw [riemannZeta_def_of_ne_zero s0, div_eq_zero_iff, Gammaℝ_eq_zero_iff] at z
  obtain z | ⟨_ | k, rfl⟩ := z
  · have := right (1 - s) (by simpa) (by rw [riemannZeta_def_of_ne_zero (sub_ne_zero.2 n.symm), completedRiemannZeta_one_sub, z, zero_div])
    rw [sub_re, one_re] at this
    linarith
  · simp at s0
  · exact (trivial ⟨k, by simp⟩).elim

open MeasureTheory Set in
theorem residue_rat (σ : ℝ) (mem : σ ∈ Ioo (1 / 2) 1) : (1 : Hecke ℚ).residue σ = 0 := by
  obtain ⟨m, τ, E, h⟩ := (1 : Hecke ℚ).exists_E
  let x (n : ℕ) := Real.log (n + 1)
  have mono : StrictMono x := fun a b l => by dsimp only [x]; gcongr
  let U := ⋃ n, Ioc (x (2 * n)) (x (2 * n + 1))
  have sub : U ⊆ Ioi (x 0) := iUnion_subset fun n _ k => (mono.monotone (Nat.zero_le _)).trans_lt k.1
  have c : Converges (volume.restrict U) id 1 0 := fun s l => by
    simpa [IntegrableOn] using (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) _).mono_set sub
  have eq (s : ℂ) (l : 1 < s.re) : s * laplace (volume.restrict U) id 1 s = (1 - 2 * exp (-s * Real.log 2)) * riemannZeta s := by
    let f (n) := exp (-s * x n)
    have Z : HasSum f (riemannZeta s) := by
      have := (hasSum_nat_add_iff' 1).2 (LSeriesHasSum_one l)
      simpa [f, x, exp_neg, cpow_def_of_ne_zero (Nat.cast_add_one_ne_zero _), ofReal_log (Nat.cast_add_one_pos _).le, mul_comm] using this
    have O : HasSum (fun n => f (2 * n + 1)) _ := (Z.mul_left (exp (-s * Real.log 2))).congr_fun fun n => by
      simp only [f, x]; rw [← exp_add, ← mul_add, ← ofReal_add, ← Real.log_mul two_ne_zero (by positivity)]; push_cast; ring_nf
    obtain ⟨a, A : HasSum (fun n => f (2 * n)) a⟩ := Z.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have S := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc)
      (mono.monotone.pairwise_disjoint_on_Ioc_succ.comp_of_injective (mul_right_injective₀ two_ne_zero)) (c s (by linarith))).mul_left s
    refine (S.unique ((A.sub O).congr_fun fun n => ?_)).trans (by linear_combination (A.even_add_odd O).unique Z)
    have := ne_zero_of_one_lt_re l
    simp only [id, Pi.one_apply, mul_one, Order.succ_eq_add_one]
    rw [← intervalIntegral.integral_of_le (mono (lt_add_one _)).le, integral_exp_mul_complex (neg_ne_zero.2 this)]
    simp only [f]; field_simp; ring
  have p : 0 < σ := one_half_pos.trans mem.1
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 2) (g := fun s => (1 - 2 * exp (-s * Real.log 2)) * E s)
    (f := fun s => (s - τ * I - 1) ^ m * s * laplace (volume.restrict U) id 1 s) (fun s l => .mul (by fun_prop) (c.analyticAt measurable_id s l))
    (fun s _ => .mul (by fun_prop) (h.mild.1.analyticAt s)) (convex_halfSpace_re_gt 0).isPreconnected (two_pos (α := ℝ))
    ((eventually_re (β := 1) (by simp)).mono fun s l => by dsimp only; rw [mul_assoc, eq s l, h.eq l, series_rat l]; ring) (x := σ) p
  refine (h.res_eq_zero (s := σ) mem.1 mem.2).2 (right_ne_zero_of_mul (this.symm.trans_ne
    (mul_ne_zero (mul_ne_zero (Hecke.den_ne mem.2.ne) (ofReal_ne_zero.2 p.ne')) ((laplace_ofReal 1 σ).trans_ne ?_))))
  have : NeZero (volume U) := ⟨fun z => by simpa [mono.le_iff_le, sub_nonpos] using measure_iUnion_null_iff.1 z 0⟩
  simpa using (integral_exp_pos ((integrableOn_exp_mul_Ioi (neg_neg_of_pos p) _).mono_set sub)).ne'

end GaussianFoundations.HeckeCharacters₂
end

