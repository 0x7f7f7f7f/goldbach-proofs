import Conjectures.Bsd.PortErStripZeroFree.L062
import Conjectures.Bsd.PortErStripZeroFree.L066
import Conjectures.Bsd.PortErStripZeroFree.L070

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Integers/Minimality/RationalDivisors.lean
section
namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set Curve Metric
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι : Type} [Finite ι] {B : L.Sub ι} {δ η : ℝ}

theorem ht_tr_le (h : c.Expr B) : ∃ C, ∀ z, ht (c.tr z B) ≤ C * Z.exp z := by
  have b {ι : Type} [Finite ι] {X : L.Sub ι} (h : c.Expr X) z := c.isBundle_of_expr (c.expr_tr z h)
  refine Class.adjoin_induction (p := fun B => ∃ C, ∀ z, ht (c.tr z B) ≤ C * Z.exp z) h (fun X k => ⟨0, by simp [k, c.C.ht_eq k]⟩) (fun p => ?_)
    (fun X Y x y ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun z => ?_⟩) (fun f X x => .imp fun C h z => ?_) fun f X x => .imp fun C h z => ?_
  · obtain ⟨C, h⟩ := c.ht_le
    exact ⟨C * Z.exp p.2, fun z => by simpa [ht_perm, mul_assoc] using h (p.2 * z)⟩
  · rw [PHom.map_inf _ (c.alg_of_expr x) (c.alg_of_expr y)]; linarith [ht_inf_le (b x z) (b y z), h z, h' z]
  · rw [PHom.map_map _ _ (c.alg_of_expr x)]; exact (ht_map_le f (b x z)).trans (h z)
  · rw [PHom.map_comap _ _ (c.alg_of_expr x)]; exact (ht_comap_le f (b x z)).trans (h z)

theorem no_return (a : c.Alg B) (n : ¬Neutral B) (h : 0 < η) : ∃ δ > 0, ∀ s u, dist (c.tr s B) (c.tr u B) ≤ δ → Z.pos u - Z.pos s < η := by
  contrapose! n
  refine neutral_iff_le.2 (bdl_and_height_le_of_approximation fun ε e => ?_)
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 a _ (half_pos e)
  obtain ⟨C, b⟩ := ht_tr_le y
  obtain ⟨t, low⟩ := eventually_atBot.1 ((Real.tendsto_exp_atBot.const_mul C).eventually_le_const (u := 0 + ε) (by simpa))
  obtain ⟨k, l⟩ := exists_lt_nsmul h (-t)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (half_pos e) k
  obtain ⟨s, u, near, far⟩ := n δ p
  rw [c.dist_tr] at near
  have pow (k : ℕ) : dist (c.tr ((s * u⁻¹) ^ k) Y) B ≤ ε / 2 + k * δ := by
    induction k with
    | zero => simpa [dist_comm] using d.le
    | succ k ih =>
      grw [dist_triangle _ (c.tr (s * u⁻¹) B), near, pow_succ, ← c.tr_tr, PartialRankEmbedding.dist_eq _ (c.alg_tr _ (c.alg_of_expr y)) a, ih]
      push_cast; linarith
  refine ⟨_, c.isBundle_of_expr (c.expr_tr _ y), (pow k).trans (by linarith), (b _).trans (low _ ?_)⟩
  simp [Z.pos_mul] at l ⊢; nlinarith [k.cast_nonneg (α := ℝ)]

variable [MovingDivisors c] {P : Class L} [sub : c.IsSubfield P]

theorem exists_cut (a : c.Alg B) (n : ¬Neutral B) (h : 0 < δ) : ∃ ρ > 0, ∃ C, ∀ z u, P (c.tr (z * u) B) → ∃ J, c.MovingDivIn P J ∧
    ∀ᶠ y : c.Point in c.generic, ∫ v, J y v ≤ C * Z.exp z ∧ ∀ᵐ v, (v ∈ y.Ω (ball u ρ) → 0 < J y v) ∧
      (0 < J y v → dist (val v (c.tr z B)) (val v (y (c.tr (z * u) B))) ≤ δ) := by
  obtain ⟨γ, g, gap⟩ := Metric.isOpen_iff.1 (closed_neutral ι).isOpen_compl B n
  obtain ⟨r, p, small⟩ := exists_pos_mul_lt (lt_min g h) 8
  rw [lt_min_iff] at small
  obtain ⟨Y, (e : c.Expr Y), d⟩ := Class.closure_iff.1 a r p
  obtain ⟨C, ht⟩ := ht_tr_le e
  obtain ⟨ρ, hρ, cont⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr B) r p
  refine ⟨ρ, hρ, C / r, fun z u m => ?_⟩
  rw [← (c.tr z).dist_eq a (c.alg_of_expr e), dist_eq_excess_add_excess] at d
  have d₁ := exc_nonneg (c.tr z B) (c.tr z Y); have d₂ := exc_nonneg (c.tr z Y) (c.tr z B)
  replace e := c.expr_tr z e
  have b := c.isBundle_of_expr e
  let F (y : c.Point) := sheaf (c.tr z Y) ⊔ sheaf (y (c.tr (z * u) B))
  have mov : c.MovingIn P F := .sup (.const (c.C.sheaves_sheaf (c.C.regular_of_expr e))) (.value m)
  have ck {y : c.Point} (dom : y.Dom B) : r ≤ Nat.card ι - rk B - 2 * r - sheafCorank (F y) := by
    have far : γ ≤ dist B (y (c.tr (z * u) B)) := not_lt.1 fun l => gap (mem_ball'.2 l) (y.neutral _)
    have rank : rk (y (c.tr (z * u) B)) = rk B := by simp [dom]
    have : sheafCorank (F y) = Nat.card ι - rk B - exc (c.tr z Y) (y (c.tr (z * u) B)) := by simp [F, sheafCorank, exc, b, dom]
    rw [← c.dist_tr_const z _ (y.const _), dist_eq_two_mul_excess, rank, c.rk_tr] at far
    linarith [excess_triangle₄ (c.tr z B) (c.tr z Y) (y (c.tr (z * u) B))]
  have lt {y : c.Point} (dom : y.Dom B) := sub_pos.1 (p.trans_le (ck dom))
  refine ⟨_, mov.quantile ((c.eventually_dom a).mono fun _ => lt), (c.eventually_dom a).mono fun y dom => ⟨?_, ?_⟩⟩
  · have : height (F y) - hid (F y) ≤ C * Z.exp z :=
      (sub_le_self _ (hiddenDegree_nonneg _)).trans ((height_sup_le ..).trans (by simpa [b, (y.neutral _).2] using ht z))
    rw [div_mul_eq_mul_div]
    exact (integral_quantile_le (lt dom)).trans (div_le_div₀ ((ht_nonneg b).trans (ht z)) this p (ck dom))
  filter_upwards [ae_lt_quantile_iff (F y), ae_tail_zero (F y)] with v q t
  have rank : rk (val v (y (c.tr (z * u) B))) = rk (val v (c.tr z B)) := by simp [dom]
  have : share (F y) v = Nat.card ι - rk B - exc (val v (c.tr z Y)) (val v (y (c.tr (z * u) B))) := by simp [F, share, exc, b, dom]
  rw [q _ (lt dom) 0 le_rfl, t, this]
  refine ⟨fun ⟨s, i, pure⟩ => ?_, fun l => ?_⟩
  · have := excess_le_dist₂ (val v (c.tr z B)) (val v (y (c.tr (z * u) B)))
    rw [pure.dist_eq (y.dom_tr _ dom) (y.dom_tr _ dom), c.tr_tr] at this
    linarith [cont ((dist_mul_left z s u).trans_lt i), (val v).excess_spec_le (c.tr z Y) (c.tr z B),
      excess_triangle₄ (val v (c.tr z Y)) (val v (c.tr z B)) (val v (y (c.tr (z * u) B)))]
  · rw [dist_eq_two_mul_excess]
    linarith [(val v).excess_spec_le (c.tr z B) (c.tr z Y), excess_triangle₄ (val v (c.tr z B)) (val v (c.tr z Y)) (val v (y (c.tr (z * u) B)))]

theorem exists_share [RegularDivisors L] [PurePlaces c] {I : Set Z} {J} (i : I ∈ 𝓝 1) (j : c.MovingDivIn P J)
    (h : ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω I → 0 < J y v) :
    ∃ d : ℕ, ∃ᶠ y in c.generic, 0 < ∫ v in y.Ω I, J y v ∧ ∫ v, J y v ≤ d * ∫ v in y.Ω I, J y v := by
  by_contra! bad
  obtain ⟨D, S, p, -, s, pure⟩ := exists_pure (c := c) i
  obtain ⟨y, bad, h, r, e, pure, z⟩ := ((eventually_countable_forall.2 bad).and <| h.and <| j.regular.and <| D.mass_eq.and <|
    Eventually.and (pure.mono s) Div.coe_zero).exists
  suffices p : 0 < ∫ v in y.Ω I, J y v from
    (exists_lt_nsmul p (∫ v, J y v)).elim fun d l => (bad d p).not_gt (by simpa using l)
  refine (integral_nonneg_of_ae (ae_restrict_of_ae r.nonneg)).lt_of_ne' fun k => p.ne' (e ▸ integral_eq_zero_of_ae ?_)
  filter_upwards [ae_imp_of_ae_restrict ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae r.nonneg) r.integrable.restrict).1 k), h, pure, z]
    with v k h pure z using (pure fun m => (h m).ne' (k m)).trans z

end GaussianFoundations.Integers.Minimal
end

-- CompactLieGroups/TangentSpace.lean
section
noncomputable section
namespace GaussianFoundations.Lie
open NormedSpace Filter Topology Set Function
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {X Y : A}

abbrev ratAlgebra : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
local instance fgx1201_1 : FoundationFieldType (@ratAlgebra) := @ratAlgebra

theorem strict_exp : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero

def matrixLog : A → A := strict_exp.localInverse

theorem eventually_matrixLog_exp : ∀ᶠ X : A in 𝓝 0, matrixLog (exp X) = X := strict_exp.eventually_left_inverse
theorem eventually_exp_matrixLog₂ : ∀ᶠ u : A in 𝓝 1, exp (matrixLog u) = u := exp_zero (𝔸 := A) ▸ strict_exp.eventually_right_inverse
@[simp] theorem matrixLog_one : matrixLog (1 : A) = 0 := by simpa using eventually_matrixLog_exp (A := A).self_of_nhds
theorem hasStrictFDerivAt_matrixLog : HasStrictFDerivAt matrixLog (.id ℝ A) 1 := exp_zero (𝔸 := A) ▸ strict_exp.to_localInverse
theorem tendsto_matrixLog : Tendsto matrixLog (𝓝 (1 : A)) (𝓝 0) := matrixLog_one (A := A) ▸ hasStrictFDerivAt_matrixLog.continuousAt

theorem hasDerivAt_line (X : A) : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by simpa using hasDerivAt_exp_smul_const X (0 : ℝ)

theorem eq_of_exp_eq (h : ∀ t : ℝ, exp (t • X) = exp (t • Y)) : X = Y :=
  (hasDerivAt_line X).unique (funext h ▸ hasDerivAt_line Y)

theorem hasDerivAt_conj (X Y : A) : HasDerivAt (fun t : ℝ => exp (t • X) * Y * exp (t • -X)) (X * Y - Y * X) 0 := by
  simpa [sub_eq_add_neg] using ((hasDerivAt_line X).mul_const Y).fun_mul (hasDerivAt_line (-X))

theorem strict_exp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E →L[ℝ] A) : HasStrictFDerivAt (fun Z => exp (p Z)) p 0 :=
  (p.map_zero ▸ strict_exp (A := A)).comp 0 p.hasStrictFDerivAt

theorem strict_exp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : E →L[ℝ] A) :
    HasStrictFDerivAt (fun Z => exp (p Z) * exp (q Z)) (p + q) 0 := by
  simpa [add_comm] using (strict_exp_comp p).fun_mul' (strict_exp_comp q)

variable {G : Type*} [Group G] {π : G →* A} {g : G}

theorem exp_neg_eq (h : π g = exp X) : π g⁻¹ = exp (-X) :=
  left_inv_eq_right_inv (a := π g) (by simp [← map_mul]) (by simp [h, ← exp_add_of_commute (Commute.refl X).neg_right])

theorem exp_zsmul_eq (h : π g = exp X) (k : ℤ) : π (g ^ k) = exp (k • X) := by
  have (n : ℕ) : π (g ^ n) = exp (n • X) := by rw [exp_nsmul, map_pow, h]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, natCast_zsmul, this]
  · rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul, exp_neg_eq (this n)]

theorem exp_conj_eq (π : G →* A) (g : G) (X : A) : exp (π g * X * π g⁻¹) = π g * exp X * π g⁻¹ := exp_units_conj (π.toHomUnits g) X

theorem exp_mem_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {Z : ι → A} {c : ι → ℝ} (z : Tendsto Z l (𝓝 0))
    (m : ∀ᶠ i in l, exp (Z i) ∈ range π) (h : Tendsto (fun i => c i • Z i) l (𝓝 X)) (t : ℝ) : exp (t • X) ∈ closure (range π) := by
  have : Tendsto (fun i => Int.fract (t * c i) • Z i) l (𝓝 0) := squeeze_zero_norm
    (fun i => by grw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _), Int.fract_lt_one, one_mul]) (tendsto_zero_iff_norm_tendsto_zero.1 z)
  refine mem_closure_of_tendsto (sub_zero (t • X) ▸ (h.const_smul t).sub this).exp (m.mono fun i ⟨g, e⟩ => ⟨g ^ ⌊t * c i⌋, ?_⟩)
  rw [exp_zsmul_eq e, smul_smul, ← sub_smul, Int.self_sub_fract, Int.cast_smul_eq_zsmul]

theorem exp_mem_of_hasDerivAt {γ : ℝ → A} (m : ∀ t, γ t ∈ range π) (z : γ 0 = 1) (d : HasDerivAt γ X 0) (t : ℝ) :
    exp (t • X) ∈ closure (range π) := by
  have o : Tendsto γ (𝓝[≠] 0) (𝓝 1) := z ▸ d.continuousAt.continuousWithinAt
  refine exp_mem_of_tendsto (c := Inv.inv) (tendsto_matrixLog.comp o) ((o.eventually eventually_exp_matrixLog₂).mono fun t e => by rw [comp, e]; exact m t) ?_ t
  simpa [z] using (hasStrictFDerivAt_matrixLog.hasFDerivAt.comp_hasDerivAt_of_eq 0 d z.symm).tendsto_slope_zero

variable [TopologicalSpace G] [CompactSpace G] (c : Continuous π)

def tangent : Submodule ℝ A :=
  { carrier := {X | ∀ t : ℝ, exp (t • X) ∈ range π}
    zero_mem' _ := ⟨1, by simp⟩
    smul_mem' s X h t := smul_smul t s X ▸ h _, add_mem' {X Y} x y t := (isCompact_range c).isClosed.closure_subset <| exp_mem_of_hasDerivAt (γ := fun t => exp (t • X) * exp (t • Y))
      (fun t => (MonoidHom.mrange π).mul_mem (x t) (y t)) (by simp) (by simpa using (hasDerivAt_line X).fun_mul (hasDerivAt_line Y)) t }

theorem mem_tangent : X ∈ tangent c ↔ ∀ t : ℝ, ∃ g, π g = exp (t • X) := .rfl

theorem conj_mem_tangent (g : G) (x : X ∈ tangent c) : π g * X * π g⁻¹ ∈ tangent c := fun t =>
  have ⟨a, e⟩ := x t
  ⟨g * a * g⁻¹, by rw [← smul_mul_assoc, ← mul_smul_comm, exp_conj_eq, ← e, map_mul, map_mul]⟩

theorem lie_mem_tangent (x : X ∈ tangent c) (y : Y ∈ tangent c) : X * Y - Y * X ∈ tangent c := by
  have (t : ℝ) : exp (t • X) * Y * exp (t • -X) ∈ tangent c := by
    obtain ⟨g, e⟩ := x t
    rw [smul_neg, ← exp_neg_eq e, ← e]; exact conj_mem_tangent c g y
  exact (tangent c).closed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_conj X Y).tendsto_slope_zero
    (.of_forall fun t => Submodule.smul_mem _ _ (sub_mem (this _) (this _)))

theorem star_of_mem_tangent [StarRing A] [StarModule ℝ A] [ContinuousStar A] (u : ∀ g, star (π g) = π g⁻¹) (x : X ∈ tangent c) :
    star X = -X := eq_of_exp_eq fun t => by
  obtain ⟨g, e⟩ := x t
  rw [smul_neg, ← exp_neg_eq e, ← u, e, star_exp, star_smul, star_trivial t]

theorem eventually_matrixLog_mem_tangent : ∀ᶠ u in 𝓝 1, u ∈ range π → matrixLog u ∈ tangent c := by
  obtain ⟨Q, k⟩ := (tangent c).exists_isCompl
  have iso : ¬AccPt 0 (𝓟 {Z | Z ∈ Q ∧ exp Z ∈ range π}) := fun a => by
    obtain ⟨X, x, n⟩ := tangentConeAt_nonempty_of_properSpace (𝕜 := ℝ) a
    obtain ⟨ι, l, _, s, Z, z, m, h⟩ := exists_fun_of_mem_tangentConeAt x
    simp only [zero_add] at m
    exact n (Submodule.disjoint_def.1 k.disjoint X
      (fun t => (isCompact_range c).isClosed.closure_subset (exp_mem_of_tendsto z (m.mono fun _ h => h.2) h t))
      (Q.closed_of_finiteDimensional.mem_of_tendsto h (m.mono fun _ h => Q.smul_mem _ h.1)))
  obtain ⟨p, q, e, hp, hq⟩ : ∃ p q : A →L[ℝ] A, p + q = ContinuousLinearEquiv.refl ℝ A ∧ (∀ Z, p Z ∈ tangent c) ∧ ∀ Z, q Z ∈ Q :=
    ⟨(Submodule.projection _ _ k).toContinuousLinearMap, (Submodule.projection _ _ k.symm).toContinuousLinearMap,
      ContinuousLinearMap.ext (Submodule.projection_add_projection_eq_self k), Submodule.projection_apply_mem k, Submodule.projection_apply_mem k.symm⟩
  have := (e ▸ strict_exp_mul p q).map_nhds_eq_of_equiv
  simp only [map_zero, exp_zero, mul_one] at this
  rw [← this, eventually_map]
  rw [accPt_iff_frequently, not_frequently] at iso
  filter_upwards [(q.continuous.tendsto' 0 0 q.map_zero).eventually iso, (p.continuous.tendsto' 0 0 p.map_zero).eventually eventually_matrixLog_exp] with Z z l ⟨g, e⟩
  obtain ⟨a, h⟩ := hp Z 1
  rw [one_smul] at h
  have : q Z = 0 := by_contra fun n => z ⟨n, hq Z, a⁻¹ * g, by rw [map_mul, e, ← h, ← mul_assoc, ← map_mul]; simp⟩
  simpa [this, l] using hp Z

end GaussianFoundations.Lie
end
end

-- CompactLieGroups/Exponential.lean
section
noncomputable section
namespace GaussianFoundations.Lie
open NormedSpace Filter Topology Set Function
open scoped RealInnerProductSpace
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]

theorem exists_faithful : ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ ∧ (∀ g, star (ρ g) = ρ g⁻¹) ∧ Injective ρ :=
  have ⟨_, n, h⟩ := IsLie.out (G := G)
  have ⟨n, ρ, c, u, k⟩ := Galois.exists_rep n
  ⟨n, ρ, c, u, ρ.ker_eq_bot_iff.1 (h _ k)⟩

structure Embedded where
  A : Type
  [alg : CStarAlgebra A]
  [fin : FiniteDimensional ℂ A]
  τ : A →L[ℝ] ℝ
  trace : Galois.IsTrace τ
  ρ : G →* A
  cont : Continuous ρ
  unit (g) : star (ρ g) = ρ g⁻¹
  inj : Injective ρ
instance fgx1202_1 : FoundationFieldType (@Embedded.alg) := @Embedded.alg
instance fgx1202_2 : FoundationFieldType (@Embedded.fin) := @Embedded.fin

open scoped Matrix.Norms.L2Operator in
def embedded : Embedded G := Classical.choice <|
  have ⟨n, ρ, c, u, i⟩ := exists_faithful G
  have ⟨τ, t⟩ := Galois.exists_isTrace n
  ⟨Matrix (Fin n) (Fin n) ℂ, τ, t, ρ, c, u, i⟩

local instance fgx1202_3 : FoundationFieldType (@ratAlgebra) := @ratAlgebra

def Alg : Type := tangent (embedded G).cont

variable {G} {X Y : Alg G}
namespace Alg

abbrev core : InnerProductSpace.Core ℝ (tangent (embedded G).cont) :=
  have z (X : tangent (embedded G).cont) (h : -(embedded G).τ (X * X) ≤ 0) : X = 0 :=
    Subtype.ext ((embedded G).trace.eq_zero _ (by simpa [star_of_mem_tangent _ (embedded G).unit X.2] using h))
  { inner X Y := -(embedded G).τ (X * Y)
    conj_inner_symm X Y := by simp [(embedded G).trace.comm X]
    re_inner_nonneg X := (le_total _ _).elim id fun h => by simp [z X h], add_left := by simp [add_mul, add_comm]
    smul_left := by simp
    definite X h := z X h.le }

instance : NormedAddCommGroup (Alg G) := (core (G := G)).toNormedAddCommGroup
instance : InnerProductSpace ℝ (Alg G) := InnerProductSpace.ofCore (core (G := G)).toCore
instance instAddCommGroup : AddCommGroup (Alg G) := NormedAddCommGroup.toAddCommGroup
instance : Module ℝ (Alg G) := NormedSpace.toModule
instance : FiniteDimensional ℝ (Alg G) := inferInstanceAs (FiniteDimensional ℝ (tangent (embedded G).cont))

def mat : Alg G →ₗ[ℝ] (embedded G).A := (tangent (embedded G).cont).subtype
theorem mat_mem (X : Alg G) : mat X ∈ tangent (embedded G).cont := X.2
theorem mat_injective : Injective (mat (G := G)) := Subtype.val_injective
theorem inner_def (X Y : Alg G) : ⟪X, Y⟫ = -(embedded G).τ (mat X * mat Y) := rfl

instance : Bracket (Alg G) (Alg G) := ⟨fun X Y => ⟨_, lie_mem_tangent _ X.mat_mem Y.mat_mem⟩⟩
theorem mat_lie (X Y : Alg G) : mat ⁅X, Y⁆ = mat X * mat Y - mat Y * mat X := rfl

instance : LieRing (Alg G) :=
  { add_lie _ _ _ := mat_injective (by simp only [mat_lie, map_add]; noncomm_ring)
    lie_add _ _ _ := mat_injective (by simp only [mat_lie, map_add]; noncomm_ring)
    lie_self _ := mat_injective (by simp [mat_lie])
    leibniz_lie _ _ _ := mat_injective (by simp only [mat_lie, map_add]; noncomm_ring) }

instance : LieAlgebra ℝ (Alg G) where
  lie_smul _ _ _ := mat_injective (by simp [mat_lie, smul_sub])

theorem isEmbedding_rep : IsEmbedding (embedded G).ρ := ((embedded G).cont.isClosedEmbedding (embedded G).inj).isEmbedding
theorem isEmbedding_mat : IsEmbedding (mat (G := G)) :=
  ((mat (G := G)).isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 mat_injective)).isEmbedding

end Alg
open Alg

def Exp (X : Alg G) : G := (X.mat_mem 1).choose

theorem Alg.rep_Exp (X : Alg G) : (embedded G).ρ (Exp X) = exp (mat X) := by rw [Exp, (X.mat_mem 1).choose_spec, one_smul]

theorem continuous_Exp : Continuous (Exp (G := G)) :=
  isEmbedding_rep.continuous_iff.2 <| (exp_continuous.comp isEmbedding_mat.continuous).congr fun X => (rep_Exp X).symm

@[simp] theorem Exp_zero : Exp (0 : Alg G) = 1 := (embedded G).inj (by simp [rep_Exp])
theorem Exp_zsmul (k : ℤ) (X : Alg G) : Exp (k • X) = Exp X ^ k := (embedded G).inj (by rw [exp_zsmul_eq (rep_Exp X), rep_Exp, map_zsmul])
theorem Exp_nsmul (k : ℕ) (X : Alg G) : Exp (k • X) = Exp X ^ k := by simpa using Exp_zsmul k X
@[simp] theorem Exp_neg (X : Alg G) : Exp (-X) = (Exp X)⁻¹ := by simpa using Exp_zsmul (-1) X

theorem Exp_add (h : ⁅X, Y⁆ = 0) : Exp (X + Y) = Exp X * Exp Y := (embedded G).inj <| by
  simpa [rep_Exp] using exp_add_of_commute (x := mat X) (y := mat Y) (sub_eq_zero.1 (by rw [← mat_lie, h, map_zero]))

theorem Exp_add_smul (s t : ℝ) (X : Alg G) : Exp ((s + t) • X) = Exp (s • X) * Exp (t • X) := by rw [add_smul, Exp_add (by simp)]

theorem eq_of_Exp_eq (h : ∀ t : ℝ, Exp (t • X) = Exp (t • Y)) : X = Y :=
  mat_injective (eq_of_exp_eq fun t => by simpa [rep_Exp] using (let hCongr1 := h t; congr((embedded G).ρ ($hCongr1))))

theorem tendsto_Exp : Tendsto Exp (𝓝 0) (𝓝 (1 : G)) := continuous_Exp.tendsto' 0 1 Exp_zero

theorem map_Exp_nhds : map Exp (𝓝 0) = 𝓝 (1 : G) := tendsto_Exp.antisymm fun V v => by
  have o := (embedded G).cont.tendsto' 1 1 (map_one _)
  rw [mem_map, isEmbedding_mat.nhds_eq_comap, map_zero] at v
  obtain ⟨U, u, h⟩ := v
  filter_upwards [o.eventually (eventually_matrixLog_mem_tangent (embedded G).cont), o.eventually eventually_exp_matrixLog₂, tendsto_matrixLog.comp o u] with g m e u
  obtain ⟨X, x⟩ : ∃ X : Alg G, mat X = matrixLog ((embedded G).ρ g) := ⟨⟨_, m ⟨g, rfl⟩⟩, rfl⟩
  have : Exp X = g := (embedded G).inj (by rw [rep_Exp, x, e])
  exact this ▸ h (show mat X ∈ U from x ▸ u)

theorem exists_log : ∃ L : C(G, Alg G), ∀ᶠ X in 𝓝 0, L (Exp X) = X := by
  obtain ⟨K, n, h, k⟩ := local_compact_nhds ((isEmbedding_mat (G := G)).continuous.tendsto' 0 0 (map_zero _) eventually_matrixLog_exp)
  have := isCompact_iff_compactSpace.1 k
  have := RCLike.instTietzeExtensionTVS.{0} (𝕜 := ℝ) (E := Alg G)
  have e : IsClosedEmbedding fun X : K => Exp X.1 := Continuous.isClosedEmbedding (by (have mathRule0 := @GaussianFoundations.Lie.continuous_Exp; fun_prop)) fun X Y e => Subtype.ext <| mat_injective <|
    (h X.2).symm.trans (.trans (by simp only [← rep_Exp, e]) (h Y.2))
  obtain ⟨L, l⟩ := ContinuousMap.exists_extension' e ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨L, mem_of_superset n fun X x => congr_fun l ⟨X, x⟩⟩

def Log : G → Alg G := exists_log.choose

theorem continuous_Log : Continuous (Log (G := G)) := map_continuous _
theorem Log_Exp : ∀ᶠ X : Alg G in 𝓝 0, Log (Exp X) = X := exists_log.choose_spec
@[simp] theorem Log_one : Log (1 : G) = 0 := by simpa using (Log_Exp (G := G)).self_of_nhds
theorem tendsto_Log : Tendsto Log (𝓝 (1 : G)) (𝓝 0) := continuous_Log.tendsto' 1 0 Log_one

theorem Exp_Log : ∀ᶠ g : G in 𝓝 1, Exp (Log g) = g := by
  rw [← map_Exp_nhds, eventually_map]; exact Log_Exp.mono fun _ => congrArg Exp

theorem exists_Ad : ∃ Ad : G →* Alg G →L[ℝ] Alg G, ∀ g X, mat (Ad g X) = (embedded G).ρ g * mat X * (embedded G).ρ g⁻¹ := by
  have (g : G) (X : Alg G) : ∃ Y : Alg G, mat Y = _ := ⟨⟨_, conj_mem_tangent _ g X.mat_mem⟩, Eq.refl ((embedded G).ρ g * mat X * (embedded G).ρ g⁻¹)⟩
  choose f h using this
  replace h (g X) : mat (f g X) = (embedded G).ρ g * mat X * (embedded G).ρ g⁻¹ := h g X
  refine ⟨⟨⟨fun g => LinearMap.toContinuousLinearMap ⟨⟨f g, fun _ _ => mat_injective ?_⟩, fun _ _ => mat_injective ?_⟩,
    ContinuousLinearMap.ext fun _ => mat_injective ?_⟩, fun _ _ => ContinuousLinearMap.ext fun _ => mat_injective ?_⟩, h⟩ <;>
    simp [h, mul_add, add_mul, mul_assoc]

def Ad : G →* Alg G →L[ℝ] Alg G := exists_Ad.choose

theorem Alg.mat_Ad : ∀ g X, mat (Ad g X) = (embedded G).ρ g * mat X * (embedded G).ρ g⁻¹ := exists_Ad.choose_spec

theorem continuous_Ad : Continuous (Ad (G := G)) := continuous_clm_apply.2 fun X => isEmbedding_mat.continuous_iff.2 <| by
  have := (embedded G).cont
  simp only [comp_def, mat_Ad]; fun_prop

theorem Exp_Ad (g : G) (X : Alg G) : Exp (Ad g X) = g * Exp X * g⁻¹ := (embedded G).inj (by simp only [rep_Exp, mat_Ad, exp_conj_eq, map_mul])

theorem Ad_mul (g h : G) (X : Alg G) : Ad (g * h) X = Ad g (Ad h X) := by rw [map_mul]; rfl
@[simp] theorem Ad_inv_Ad (g : G) (X : Alg G) : Ad g⁻¹ (Ad g X) = X := by rw [← Ad_mul, inv_mul_cancel, map_one]; rfl
@[simp] theorem Ad_Ad_inv (g : G) (X : Alg G) : Ad g (Ad g⁻¹ X) = X := by simpa using Ad_inv_Ad g⁻¹ X

theorem Alg.mat_Ad_mul (g : G) (X Y : Alg G) : mat (Ad g X) * mat (Ad g Y) = (embedded G).ρ g * (mat X * mat Y) * (embedded G).ρ g⁻¹ := by
  simp only [mat_Ad, mul_assoc]
  rw [← mul_assoc ((embedded G).ρ g⁻¹), ← map_mul]; simp

theorem Ad_lie (g : G) (X Y : Alg G) : Ad g ⁅X, Y⁆ = ⁅Ad g X, Ad g Y⁆ := mat_injective <| by
  rw [mat_lie, mat_Ad_mul, mat_Ad_mul, mat_Ad, mat_lie, mul_sub, sub_mul]

@[simp] theorem inner_Ad (g : G) (X Y : Alg G) : ⟪Ad g X, Ad g Y⟫ = ⟪X, Y⟫ := by
  rw [inner_def, inner_def, mat_Ad_mul, (embedded G).trace.comm, ← mul_assoc, ← map_mul]; simp

@[simp] theorem norm_Ad (g : G) (X : Alg G) : ‖Ad g X‖ = ‖X‖ := by simp only [norm_eq_sqrt_real_inner, inner_Ad]

theorem inner_lie (X Y Z : Alg G) : ⟪⁅X, Y⁆, Z⟫ = ⟪X, ⁅Y, Z⁆⟫ := by
  simp only [inner_def, mat_lie, mul_sub, sub_mul, map_sub, mul_assoc, (embedded G).trace.comm (mat Y)]

theorem Ad_eq_iff {g : G} : Ad g X = X ↔ ∀ t : ℝ, Commute g (Exp (t • X)) := by
  simp only [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← Exp_Ad, map_smul]
  exact ⟨fun h t => by rw [h], eq_of_Exp_eq⟩

end GaussianFoundations.Lie
end
end

-- CompactLieGroups/LieAlgebra.lean
section
noncomputable section
namespace GaussianFoundations.Lie
open NormedSpace Filter Topology Set Function Alg
open scoped RealInnerProductSpace
local instance fgx1203_1 : FoundationFieldType (@ratAlgebra) := @ratAlgebra
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {X Y : Alg G}

theorem mem_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Submodule ℝ E) (h : ∀ᶠ x in 𝓝 0, x ∈ V) (x : E) : x ∈ V :=
  V.eq_top_of_nonempty_interior' ⟨0, mem_interior_iff_mem_nhds.2 h⟩ ▸ trivial

section diff
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {π : G →* A} (c : Continuous π)

open Classical in
def diff {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A] (π : G →* A) : Alg G →L[ℝ] A :=
  if h : ∃ D : Alg G →L[ℝ] A, ∀ X, π (Exp X) = exp (D X) then h.choose else 0

include c

def Alg.graph := tangent (π := (embedded G).ρ.prod π) ((embedded G).cont.prodMk c)

theorem Alg.mem_graph {Z : A} : (mat X, Z) ∈ Alg.graph c ↔ ∀ t : ℝ, π (Exp (t • X)) = exp (t • Z) := forall_congr' fun t => by
  have := rep_Exp (t • X)
  rw [map_smul] at this
  simp [Prod.ext_iff, ← this, (embedded G).inj.eq_iff]

theorem exists_diff : ∃ D : Alg G →L[ℝ] A, ∀ X, π (Exp X) = exp (D X) := by
  have (X : Alg G) : ∃ Z, (mat X, Z) ∈ Alg.graph c := by
    suffices X ∈ ((Alg.graph c).map (LinearMap.fst ℝ _ _)).comap mat by simpa
    refine mem_of_eventually _ ?_ X
    have k : Continuous ((embedded G).ρ.prod π) := (embedded G).cont.prodMk c
    have o := (k.tendsto' 1 1 (map_one _)).comp tendsto_Exp
    filter_upwards [o.eventually (eventually_matrixLog_mem_tangent k), o.eventually eventually_exp_matrixLog₂, (tendsto_matrixLog.comp o).fst_nhds.eventually eventually_matrixLog_exp,
      (isEmbedding_mat.continuous.tendsto' 0 0 (map_zero _)).eventually eventually_matrixLog_exp] with X m e l l'
    refine ⟨_, m ⟨_, rfl⟩, l.symm.trans (.trans (congrArg matrixLog ?_) l')⟩
    simpa [rep_Exp] using congr($e.1)
  choose D h using this
  have u {X Z} (m : (mat X, Z) ∈ Alg.graph c) : D X = Z :=
    eq_of_exp_eq fun t => ((Alg.mem_graph c).1 (h X) t).symm.trans ((Alg.mem_graph c).1 m t)
  exact ⟨LinearMap.toContinuousLinearMap ⟨⟨D, fun X Y => u (by simpa using add_mem (h X) (h Y))⟩,
    fun t X => u (by simpa using Submodule.smul_mem _ t (h X))⟩, fun X => by simpa using (Alg.mem_graph c).1 (h X) 1⟩

theorem map_Exp (X : Alg G) : π (Exp X) = exp (diff π X) := by
  simp only [diff, exists_diff c, ↓reduceDIte]; exact (exists_diff c).choose_spec X

theorem diff_eq_iff {Z : A} : diff π X = Z ↔ ∀ t : ℝ, π (Exp (t • X)) = exp (t • Z) := by
  simp only [map_Exp c, map_smul]; exact ⟨fun h t => by rw [h], eq_of_exp_eq⟩

theorem diff_eq_zero : diff π X = 0 ↔ ∀ t : ℝ, π (Exp (t • X)) = 1 := by simp [diff_eq_iff c]

theorem hasDerivAt_diff (X : Alg G) : HasDerivAt (fun t : ℝ => π (Exp (t • X))) (diff π X) 0 := by
  simpa only [map_Exp c, map_smul] using hasDerivAt_line _

set_option maxHeartbeats 4600000 in
theorem diff_lie (X Y : Alg G) : diff π ⁅X, Y⁆ = diff π X * diff π Y - diff π Y * diff π X :=
  have m (X : Alg G) := (Alg.mem_graph c).2 ((diff_eq_iff (X := X) c).1 rfl)
  by
    apply (diff_eq_iff c).2
    apply (Alg.mem_graph c).1
    have z := lie_mem_tangent _ (m X) (m Y)
    exact z

theorem diff_Ad (g : G) (X : Alg G) : diff π (Ad g X) = π g * diff π X * π g⁻¹ := (diff_eq_iff c).2 fun t => by
  rw [← map_smul, Exp_Ad, map_mul, map_mul, map_Exp c, ← exp_conj_eq]; simp

theorem diff_mem_tangent (X : Alg G) : diff π X ∈ tangent c := fun t => ⟨_, (diff_eq_iff c).1 rfl t⟩

theorem star_diff [StarRing A] [StarModule ℝ A] [ContinuousStar A] (u : ∀ g, star (π g) = π g⁻¹) (X : Alg G) : star (diff π X) = -diff π X :=
  star_of_mem_tangent c u (diff_mem_tangent c X)

theorem diff_injective (i : Injective π) : Injective (diff π) := fun X Y e => eq_of_Exp_eq fun t => i (by simp [map_Exp c, e])

theorem isBigO_diff : (fun X => π (Exp X) - 1 - diff π X) =O[𝓝 0] fun X => ‖X‖ ^ 2 := by
  have := (((exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub_partialSum_pow 2).comp_tendsto
    ((diff π).continuous.tendsto' 0 0 (map_zero _))).trans (((diff π).isBigO_id _).norm_norm.pow 2)
  simpa [comp_def, FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq, map_Exp c, sub_sub] using this

end diff

@[simp] theorem diff_Ad_apply (X Y : Alg G) : diff Ad X Y = ⁅X, Y⁆ := mat_injective <|
  ((mat.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ (Alg G) Y)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_diff continuous_Ad X)).unique <| by
    simpa [comp_def, mat_Ad, ← Exp_neg, rep_Exp, mat_lie] using hasDerivAt_conj (mat X) (mat Y)

theorem hasDerivAt_Ad (X Y : Alg G) : HasDerivAt (fun t : ℝ => Ad (Exp (t • X)) Y) ⁅X, Y⁆ 0 := by
  simpa using (hasDerivAt_diff continuous_Ad X).clm_apply (hasDerivAt_const _ Y)

theorem commute_Exp (h : ⁅X, Y⁆ = 0) : Commute (Exp X) (Exp Y) := by
  rw [commute_iff_eq, ← Exp_add h, add_comm, Exp_add (by rw [← lie_skew, h, neg_zero])]

theorem lie_eq_zero_iff : ⁅X, Y⁆ = 0 ↔ ∀ t : ℝ, Ad (Exp (t • X)) Y = Y :=
  ⟨fun h t => Ad_eq_iff.2 fun s => commute_Exp (by simp [h]), fun h => (hasDerivAt_Ad X Y).unique (funext h ▸ hasDerivAt_const _ _)⟩

theorem lie_mem_of_Ad {V : Submodule ℝ (Alg G)} (h : ∀ t : ℝ, Ad (Exp (t • X)) Y ∈ V) : ⁅X, Y⁆ ∈ V :=
  V.closed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_Ad X Y).tendsto_slope_zero (.of_forall fun _ => V.smul_mem _ (sub_mem (h _) (h _)))

theorem isOpen_of_Exp_mem {S : Subgroup G} (h : ∀ X, Exp X ∈ S) : IsOpen (S : Set G) :=
  S.isOpen_of_mem_nhds (g := 1) (map_Exp_nhds (G := G) ▸ mem_map.2 (univ_mem' h))

theorem eq_top_of_Exp_mem [ConnectedSpace G] {S : Subgroup G} (h : ∀ X, Exp X ∈ S) : S = ⊤ :=
  Subgroup.coe_eq_univ.1 (IsClopen.eq_univ ⟨S.isClosed_of_isOpen (isOpen_of_Exp_mem h), isOpen_of_Exp_mem h⟩ ⟨1, S.one_mem⟩)

section map
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [IsLie H] (f : G →* H) (c : Continuous f)
include c

theorem exists_lieHom_Exp_comm : ∃ D : Alg G →ₗ⁅ℝ⁆ Alg H, ∀ X, Exp (D X) = f (Exp X) := by
  have k : Continuous ((embedded H).ρ.comp f) := (embedded H).cont.comp c
  have (X : Alg G) : ∃ Y : Alg H, mat Y = diff ((embedded H).ρ.comp f) X := ⟨⟨_, fun t => ⟨_, (diff_eq_iff k).1 rfl t⟩⟩, rfl⟩
  choose D h using this
  exact ⟨⟨⟨⟨D, fun _ _ => mat_injective (by simp [h])⟩, fun _ _ => mat_injective (by simp [h])⟩, mat_injective (by simp [h, mat_lie, diff_lie k])⟩,
    fun X => (embedded H).inj (((rep_Exp (D X)).trans (congrArg exp (h X))).trans (map_Exp k X).symm)⟩

def dmap : Alg G →ₗ⁅ℝ⁆ Alg H := (exists_lieHom_Exp_comm f c).choose

theorem Exp_differential : ∀ X, Exp (dmap f c X) = f (Exp X) := (exists_lieHom_Exp_comm f c).choose_spec

theorem differential_eq_iff {Z : Alg H} : dmap f c X = Z ↔ ∀ t : ℝ, f (Exp (t • X)) = Exp (t • Z) := by
  simp only [← Exp_differential f c, map_smul]; exact ⟨fun h t => by rw [h], eq_of_Exp_eq⟩

theorem differential_Ad (g : G) (X : Alg G) : dmap f c (Ad g X) = Ad (f g) (dmap f c X) :=
  (differential_eq_iff f c).2 fun t => by simp only [← map_smul, Exp_Ad, Exp_differential, map_mul, map_inv]

theorem differential_injective (i : Injective f) : Injective (dmap f c) := fun X Y e => eq_of_Exp_eq fun t => i (by simp [← Exp_differential f c, e])

theorem diff_comp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {π : H →* A} (k : Continuous π) (X : Alg G) :
    diff (π.comp f) X = diff π (dmap f c X) := (diff_eq_iff (π := π.comp f) (k.comp c)).2 fun t => by simp [← Exp_differential f c, map_Exp k]

theorem differential_surjective (s : Surjective f) : Surjective (dmap f c) := mem_of_eventually (dmap f c).toLinearMap.range <| by
  have : ∀ᶠ h : H in 𝓝 1, ∃ X, dmap f c X = Log h := by
    rw [← f.map_one, ← (f.isOpenMap_of_sigmaCompact s c).map_nhds_eq c.continuousAt, ← map_Exp_nhds, eventually_map, eventually_map]
    exact (((dmap f c).toLinearMap.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually Log_Exp).mono fun X e =>
      ⟨X, Exp_differential f c X ▸ e.symm⟩
  filter_upwards [tendsto_Exp.eventually this, Log_Exp] with Y h e using e ▸ h

end map

section sub
variable {S T : Subgroup G}

theorem exists_subAlg (k : IsClosed (S : Set G)) : ∃ V : LieSubalgebra ℝ (Alg G), (∀ X, X ∈ V ↔ ∀ t : ℝ, Exp (t • X) ∈ S) ∧
    ∀ᶠ X in 𝓝 0, Exp X ∈ S → X ∈ V := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 k.isCompact
  have c : Continuous ((embedded G).ρ.comp S.subtype) := (embedded G).cont.comp continuous_subtype_val
  refine ⟨⟨(tangent c).comap mat, lie_mem_tangent c⟩, fun X => forall_congr' fun t => ?_, ?_⟩
  · rw [← map_smul, ← rep_Exp]; simp [(embedded G).inj.eq_iff]
  filter_upwards [(((embedded G).cont.tendsto' 1 1 (map_one _)).comp tendsto_Exp).eventually (eventually_matrixLog_mem_tangent c),
    (isEmbedding_mat.continuous.tendsto' 0 0 (map_zero _)).eventually eventually_matrixLog_exp] with X h e m
  have := h ⟨⟨_, m⟩, rfl⟩
  rwa [comp, rep_Exp, e] at this

def subAlg (S : Subgroup G) : LieSubalgebra ℝ (Alg G) := (exists_subAlg S.isClosed_topologicalClosure).choose

theorem mem_subAlg' : X ∈ subAlg S ↔ ∀ t : ℝ, Exp (t • X) ∈ closure (S : Set G) := (exists_subAlg S.isClosed_topologicalClosure).choose_spec.1 X
theorem mem_subAlg (k : IsClosed (S : Set G)) : X ∈ subAlg S ↔ ∀ t : ℝ, Exp (t • X) ∈ S := by rw [mem_subAlg', k.closure_eq]; rfl
theorem Exp_mem (k : IsClosed (S : Set G)) (h : X ∈ subAlg S) : Exp X ∈ S := by simpa using (mem_subAlg k).1 h 1
theorem subAlg_mono (h : S ≤ T) : subAlg S ≤ subAlg T := fun _ x => mem_subAlg'.2 fun t => closure_mono h (mem_subAlg'.1 x t)

theorem Log_mem_subAlg (S : Subgroup G) : ∀ᶠ g in 𝓝 1, g ∈ S → Log g ∈ subAlg S := by
  filter_upwards [tendsto_Log.eventually (exists_subAlg S.isClosed_topologicalClosure).choose_spec.2, Exp_Log] with g h e m
  exact h (e.symm ▸ subset_closure m)

theorem Ad_mem_subAlg (k : IsClosed (S : Set G)) {g : G} (h : ∀ s ∈ S, g * s * g⁻¹ ∈ S) (x : X ∈ subAlg S) : Ad g X ∈ subAlg S :=
  (mem_subAlg k).2 fun t => by rw [← map_smul, Exp_Ad]; exact h _ ((mem_subAlg k).1 x t)

end sub
end GaussianFoundations.Lie
end
end

-- CompactLieGroups/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Lie
open Filter Topology Set Function TopologicalSpace

section
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem IsLie.eventually_le_ker [IsLie H] (f : G →* H) (c : Continuous f) : ∀ᶠ V in (𝓝 (1 : G)).smallSets, ∀ S : Subgroup G, ↑S ⊆ V → S ≤ f.ker :=
  have ⟨_, n, h⟩ := IsLie.out (G := H)
  eventually_smallSets.2 ⟨_, c.tendsto' 1 1 f.map_one n, fun _ v S s => S.map_eq_bot_iff.1 (h _ (image_subset_iff.2 (s.trans v)))⟩

theorem IsLie.of_family {ι : Type*} [Finite ι] {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsLie (H i)]
    (f : ∀ i, G →* H i) (c : ∀ i, Continuous (f i)) (h : ∀ g, (∀ i, f i g = 1) → g = 1) : IsLie G :=
  have ⟨V, n, k⟩ := (eventually_all.2 fun i => eventually_le_ker (f i) (c i)).exists_mem_of_smallSets
  ⟨V, n, fun S s => S.eq_bot_iff_forall.2 fun g m => h g fun i => k i S s m⟩

theorem IsLie.of_injective [IsLie H] (f : G →* H) (c : Continuous f) (i : Injective f) : IsLie G :=
  .of_family (fun _ : Unit => f) (fun _ => c) fun _ h => i ((h ()).trans f.map_one.symm)

theorem IsLie.of_equiv [IsLie H] (e : G ≃ₜ* H) : IsLie G := .of_injective (e : G →* H) e.continuous e.injective

instance (priority := 100) IsLie.of_discrete [DiscreteTopology G] : IsLie G := ⟨{1}, by simp, fun S h => S.eq_bot_iff_forall.2 h⟩

instance IsLie.subgroup [IsLie G] (S : Subgroup G) : IsLie S := .of_injective S.subtype continuous_subtype_val Subtype.val_injective

instance IsLie.pi {ι : Type*} [Finite ι] {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsLie (H i)] : IsLie (∀ i, H i) :=
  .of_family (Pi.evalMonoidHom H) continuous_apply fun _ => funext

instance IsLie.prod [IsLie G] [IsLie H] : IsLie (G × H) :=
  have ⟨V, n, a, b⟩ := ((eventually_le_ker (.fst G H) continuous_fst).and (eventually_le_ker (.snd G H) continuous_snd)).exists_mem_of_smallSets
  ⟨V, n, fun S s => S.eq_bot_iff_forall.2 fun _ m => Prod.ext (a S s m) (b S s m)⟩

end

theorem IsLie.of_rep {G A : Type} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A] (ρ : G →* A) (c : Continuous ρ)
    (i : Injective ρ) : IsLie G := ⟨Galois.noSmallSubgroups_of_injective ρ c i⟩

instance IsLie.circle : IsLie Circle := .of_rep Circle.coeHom continuous_subtype_val Circle.coe_injective

section
open scoped Matrix.Norms.Operator
variable {n K : Type} [Fintype n] [DecidableEq n] [RCLike K]

instance IsLie.unitaryGroup : IsLie (Matrix.unitaryGroup n K) :=
  .of_rep (Matrix.unitaryGroup n K).subtype continuous_subtype_val Subtype.val_injective

instance IsLie.specialUnitaryGroup : IsLie (Matrix.specialUnitaryGroup n K) :=
  .of_rep (Matrix.specialUnitaryGroup n K).subtype continuous_subtype_val Subtype.val_injective

instance IsLie.so3 : IsLie SpecialOrthogonalThree := .specialUnitaryGroup (K := ℝ)

end

instance (priority := 10) IsLie.secondCountable (G : Type) [TopologicalSpace G] [Group G] [IsLie G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] : SecondCountableTopology G :=
  have ⟨n, _, c, _, i⟩ := exists_faithful G
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  (c.isClosedEmbedding i).secondCountableTopology

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G]

def sandwich : C(G, C(G × G, G)) := .curry ⟨fun p => p.2.1 * p.1 * p.2.2, by fun_prop⟩

abbrev invariantMetric : MetricSpace G :=
  have : Injective (sandwich G) := fun _ _ e => by simpa [sandwich] using congr($e 1)
  @IsEmbedding.comapMetricSpace G C(G × G, G) _ (letI := metrizableSpaceMetric G; inferInstance) (sandwich G)
    ((sandwich G).continuous.isClosedEmbedding this).isEmbedding

variable {G} in
theorem invariantMetric_dist (a b x y : G) : (invariantMetric G).dist (a * x * b) (a * y * b) = (invariantMetric G).dist x y := by
  suffices h : ∀ a b x y : G, (invariantMetric G).dist (a * x * b) (a * y * b) ≤ (invariantMetric G).dist x y from
    (h ..).antisymm (by simpa [mul_assoc] using h a⁻¹ b⁻¹ (a * x * b) (a * y * b))
  intro a b x y
  let := metrizableSpaceMetric G
  change dist (sandwich G _) (sandwich G _) ≤ dist (sandwich G _) (sandwich G _)
  refine (ContinuousMap.dist_le dist_nonneg).2 fun p => le_trans ?_ (ContinuousMap.dist_apply_le_dist (p.1 * a, b * p.2))
  simp [sandwich, mul_assoc]

instance invariantMetric_left : @IsIsometricSMul G G (letI := invariantMetric G; inferInstance) _ :=
  letI := invariantMetric G
  ⟨fun a => .of_dist_eq fun x y => by simpa using invariantMetric_dist a 1 x y⟩

instance invariantMetric_right : @IsIsometricSMul Gᵐᵒᵖ G (letI := invariantMetric G; inferInstance) _ :=
  letI := invariantMetric G
  ⟨fun a => .of_dist_eq fun x y => by simpa using invariantMetric_dist 1 a.unop x y⟩

example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] :
    let m := invariantMetric G
    IsIsometricSMul G G ∧ IsIsometricSMul Gᵐᵒᵖ G ∧ @CompactSpace G m.toUniformSpace.toTopologicalSpace := by
  intro m; exact ⟨inferInstance, inferInstance, inferInstance⟩

end GaussianFoundations.Lie
end
end

-- CompactLieGroups/SubgroupChains.lean
section
noncomputable section
namespace GaussianFoundations.Lie
open Filter Topology Set Function Subgroup
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {S : Subgroup G}

theorem Exp_mem_component (X : Alg G) : Exp X ∈ connectedComponentOfOne G :=
  (isPreconnected_range continuous_Exp).subset_connectedComponent ⟨0, Exp_zero⟩ ⟨X, rfl⟩

variable (G) in
theorem isOpen_component : IsOpen (connectedComponentOfOne G : Set G) := isOpen_of_Exp_mem Exp_mem_component

instance finite_components : Finite (G ⧸ connectedComponentOfOne G) := quotient_finite_of_isOpen _ (isOpen_component G)

theorem relIndex_Exp (k : IsClosed (S : Set G)) : (Subgroup.closure (Exp '' (subAlg S).toSubmodule)).relIndex S ≠ 0 := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 k.isCompact
  refine index_ne_zero_iff_finite.2 (quotient_finite_of_isOpen _ (isOpen_of_mem_nhds _ (g := 1) ?_))
  filter_upwards [(continuous_subtype_val.tendsto (1 : S)).eventually ((Log_mem_subAlg S).and Exp_Log)] with g h
  exact Subgroup.subset_closure ⟨_, h.1 g.2, h.2⟩

theorem wellFounded_closed : WellFounded fun S T : Subgroup G => IsClosed (S : Set G) ∧ IsClosed (T : Set G) ∧ S < T := by
  refine Subrelation.wf (fun {S T} ⟨s, t, l⟩ => ?_) (InvImage.wf (fun S : Subgroup G =>
    toLex (Module.finrank ℝ (subAlg S).toSubmodule, (Subgroup.closure (Exp '' (subAlg S).toSubmodule)).relIndex S)) wellFounded_lt)
  have m : (subAlg S).toSubmodule ≤ (subAlg T).toSubmodule := subAlg_mono l.le
  refine Prod.Lex.toLex_lt_toLex'.2 ⟨Submodule.finrank_mono m, fun e => ?_⟩
  have n := relIndex_Exp t
  have h := relIndex_mul_relIndex (.closure (Exp '' (subAlg S).toSubmodule)) S T
    ((closure_le _).2 (image_subset_iff.2 fun _ => Exp_mem s)) l.le
  dsimp only at e ⊢
  rw [← Submodule.eq_of_le_of_finrank_eq m e, ← h] at n ⊢
  have := mt relIndex_eq_one.1 l.not_ge
  rw [mul_ne_zero_iff] at n
  exact lt_mul_of_one_lt_right (by omega) (by omega)

theorem exists_minimal {P : Subgroup G → Prop} (k : ∀ S, P S → IsClosed (S : Set G)) (h : P S) : ∃ S, Minimal P S :=
  have ⟨S, s, h⟩ := wellFounded_closed.has_min {S | P S} ⟨S, h⟩
  ⟨S, minimal_iff_forall_lt.2 ⟨s, fun T l t => h T t ⟨k T t, k S s, l⟩⟩⟩

instance instWellFoundedLTClosedSubgroup : WellFoundedLT (ClosedSubgroup G) :=
  (InvImage.wf ClosedSubgroup.toSubgroup (wellFounded_closed (G := G))).mono fun S T l => ⟨S.isClosed', T.isClosed', l⟩

theorem exists_least {ι : Type*} [Nonempty ι] (S : ι → Subgroup G) (k : ∀ i, IsClosed (S i : Set G)) (d : Directed (· ≥ ·) S) :
    ∃ i, ∀ j, S i ≤ S j := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := exists_minimal (P := (· ∈ range S)) (forall_mem_range.2 k) ⟨Classical.arbitrary ι, rfl⟩
  exact ⟨i, fun j => have ⟨l, a, b⟩ := d i j; (h ⟨l, rfl⟩ a).trans b⟩

theorem exists_finset_inf {ι : Type*} (S : ι → Subgroup G) (k : ∀ i, IsClosed (S i : Set G)) :
    ∃ s : Finset ι, ∀ g, (∀ i ∈ s, g ∈ S i) → ∀ i, g ∈ S i := by
  obtain ⟨s, h⟩ := exists_least (fun s : Finset ι => ⨅ i ∈ s, S i) (fun s => by simpa using isClosed_biInter (s := (s : Set ι)) fun i _ => k i)
    (Antitone.directed_ge fun _ _ h => biInf_mono h)
  exact ⟨s, fun g m i => by simpa using @h {i} g (by simpa [mem_iInf])⟩

theorem map_eq_of_le (f : G →* G) (c : Continuous f) (i : Injective f) (k : IsClosed (S : Set G)) (h : S.map f ≤ S) : S.map f = S := by
  induction S using (wellFounded_closed (G := G)).induction with | _ S ih
  have k' : IsClosed (S.map f : Set G) := c.isClosedMap _ k
  exact h.eq_or_lt.elim id fun l => Subgroup.map_injective i (ih _ ⟨k', k, l⟩ k' (Subgroup.map_mono h))

theorem conj_mem_iff (k : IsClosed (S : Set G)) {g : G} (h : ∀ s ∈ S, g * s * g⁻¹ ∈ S) {s : G} : g * s * g⁻¹ ∈ S ↔ s ∈ S := by
  nth_rw 1 [← map_eq_of_le (MulAut.conj g).toMonoidHom (IsTopologicalGroup.continuous_conj g) (MulEquiv.injective _) k (Subgroup.map_le_iff_le_comap.2 h)]
  exact mem_map_iff_mem (f := (MulAut.conj g).toMonoidHom) (MulEquiv.injective _)

theorem IsLie.of_surjective {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (f : G →* H) (c : Continuous f)
    (s : Surjective f) : IsLie H := by
  have := s.compactSpace c
  choose K i₁ i₂ i₃ i₄ i₅ π l k o h using fun h : {h : H // 1 ≠ h} => Galois.exists_lie H (compl_singleton_mem_nhds h.2)
  have : ∀ i : {h : H // 1 ≠ h}, IsLie (K i) := fun i => ⟨l i⟩
  obtain ⟨t, m⟩ := exists_finset_inf (fun i => ((π i).comp f).ker) fun i => isClosed_singleton.preimage ((k i).comp c)
  exact .of_family (fun i : t => π i) (fun i => k i) <| s.forall.2 fun g e => by_contra fun n =>
    h ⟨f g, .symm n⟩ _ (m g (fun i m => e ⟨i, m⟩) _) rfl

instance IsLie.quotient [S.Normal] [T2Space (G ⧸ S)] : IsLie (G ⧸ S) :=
  .of_surjective (QuotientGroup.mk' S) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective S)

variable (G) in
theorem exists_finset_dense : ∃ s : Finset G, Dense (Subgroup.closure (s : Set G) : Set G) := by
  obtain ⟨b, e⟩ := Module.Finite.fg_top (R := ℝ) (M := Alg G)
  let s := image2 (fun (t : ℝ) (X : Alg G) => Exp (t • X)) {√2, 1} b
  let T := (Subgroup.closure s).topologicalClosure
  have k : IsClosed (T : Set G) := isClosed_closure
  have : ⊤ ≤ (subAlg T).toSubmodule := e ▸ Submodule.span_le.2 fun X x => (mem_subAlg k).2 <| by
    refine (dense_addSubgroupClosure_pair_iff.2 ((div_one √2).symm ▸ irrational_sqrt_two)).induction (fun t m => ?_)
      (k.preimage (f := fun t : ℝ => Exp (t • X)) (by (have mathRule0 := @GaussianFoundations.Lie.continuous_Exp; fun_prop)))
    induction m using AddSubgroup.closure_induction with
    | mem t m => exact le_topologicalClosure _ (Subgroup.subset_closure ⟨t, m, X, x, rfl⟩)
    | zero => simp
    | add _ _ _ _ a b => rw [Exp_add_smul]; exact mul_mem a b
    | neg => simpa
  have := T.quotient_finite_of_isOpen (isOpen_of_Exp_mem fun X => Exp_mem k (this trivial))
  obtain ⟨u, e⟩ := ((Finite.image2 _ (toFinite _) b.finite_toSet : s.Finite).union (finite_range fun x : G ⧸ T => x.out)).exists_finset_coe
  refine ⟨u, fun g => show g ∈ (Subgroup.closure (u : Set G)).topologicalClosure from ?_⟩
  obtain ⟨t, h⟩ := QuotientGroup.mk_out_eq_mul T g
  rw [e]
  exact (mul_mem_cancel_right (topologicalClosure_mono (Subgroup.closure_mono subset_union_left) t.2)).1
    (le_topologicalClosure _ (Subgroup.subset_closure (.inr ⟨_, h⟩)))

end GaussianFoundations.Lie
end
end

-- Motives/ArtinInduction/WeylDensity.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter Topology TopologicalSpace
open scoped InnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g : G) {x : G}

def cartan : Subgroup G := (Subgroup.zpowers g).topologicalClosure

theorem mem_cartan : g ∈ cartan g := subset_closure (Subgroup.mem_zpowers g)

variable [CompactSpace G] [T2Space G] [IsLie G]

theorem metrizable : MetrizableSpace G := Alg.isEmbedding_rep.metrizableSpace

def fixed : Submodule ℝ (Alg G) := (Ad g).toLinearMap.eqLocus .id

theorem mem_fixed {g : G} {X} : X ∈ fixed g ↔ Ad g X = X := Iff.rfl

def Generic : Prop := ∀ X ∈ fixed g, Exp X ∈ cartan g

theorem dense_generic : Dense {g : G | Generic g} := by
  have := metrizable (G := G)
  have o (U) (m : U ∈ countableBasis G) : IsOpen (⋃ k : ℕ, (· ^ k) ⁻¹' U) :=
    isOpen_iUnion fun k => (isOpen_of_mem_countableBasis m).preimage (continuous_pow k)
  refine dense_of_mem_residual (((eventually_countable_ball (countable_countableBasis G)).2 fun U m =>
    residual_of_dense_open (o U m).isLocallyClosed.isOpen_coborder dense_coborder).mono fun g h X e => ?_)
  refine (isBasis_countableBasis G).mem_closure_iff.2 fun U m x => ?_
  have t : Tendsto (fun k : ℕ => g * Exp ((k : ℝ)⁻¹ • X)) atTop (𝓝 g) :=
    ((by (have mathRule0 := @GaussianFoundations.Lie.continuous_Exp; fun_prop) : Continuous fun t : ℝ => g * Exp (t • X)).tendsto' 0 g (by simp)).comp tendsto_inv_atTop_nhds_zero_nat
  have f : ∃ᶠ k : ℕ in atTop, g ^ k * Exp X ∈ U := (mapClusterPt_one_atTop_pow g).frequently
    (((isOpen_of_mem_countableBasis m).preimage (continuous_mul_const (Exp X))).mem_nhds (by simpa))
  obtain ⟨k, l⟩ := mem_iUnion.1 <| coborder_inter_closure.subset ⟨h U m, mem_closure_of_frequently_of_tendsto
    ((f.and_eventually (eventually_ne_atTop 0)).mono fun k ⟨a, n⟩ => mem_iUnion.2 ⟨k, by
      rwa [mem_preimage, (Ad_eq_iff.1 e _).mul_pow, ← Exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by simpa)]⟩) t⟩
  exact ⟨_, l, Subgroup.npow_mem_zpowers g k⟩

variable {g} in
theorem commute_of_mem {y : G} (m : x ∈ cartan g) (c : Commute g y) : Commute x y :=
  closure_minimal (t := {x | x * y = y * x}) (range_subset_iff.2 c.zpow_left) (isClosed_eq (by fun_prop) (by fun_prop)) m

variable {g} in
theorem Ad_fixed (m : x ∈ cartan g) (X) (h : X ∈ fixed g) : Ad x X = X := Ad_eq_iff.2 fun t => commute_of_mem m (Ad_eq_iff.1 h t)

def across (x : G) : Alg G →L[ℝ] Alg G := Ad x * (1 - (fixed g).starProjection)

def density (x : G) : ℝ := (1 - across g x).det

theorem continuous_across : Continuous (across g) := continuous_Ad.mul continuous_const

theorem continuous_density : Continuous (density g) := ContinuousLinearMap.continuous_det.comp (by (have mathRule0 := @GaussianFoundations.Motives.Induction.continuous_across; fun_prop))

theorem density_nonneg (x) : 0 ≤ density g x := det_one_sub_nonneg _ fun X => (norm_Ad ..).trans_le <| by
  simpa using (fixed g)ᗮ.norm_starProjection_apply_le X

variable {g} in
theorem across_apply (m : x ∈ cartan g) (X) : across g x X = Ad x X - (fixed g).starProjection X := by
  simp [across, Ad_fixed m]

theorem proj_Ad (X) : (fixed g).starProjection (Ad g X) = (fixed g).starProjection X := by
  simp only [(stdOrthonormalBasis ℝ (fixed g)).starProjection_eq_sum_rankOne, FunLike.coe_sum, Finset.sum_apply,
    InnerProductSpace.rankOne_apply, ← inner_Ad g _ X, Ad_fixed (mem_cartan g) _ (SetLike.coe_mem _)]

theorem proj_across (X) : (fixed g).starProjection (across g g X) = 0 := by
  rw [across_apply (mem_cartan g), map_sub, proj_Ad, Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem ..), sub_self]

theorem density_pos : 0 < density g g := (density_nonneg g g).lt_of_ne' <| det_ne_zero fun X e => by
  have e : across g g X = X := (sub_eq_zero.1 e).symm
  have p := e ▸ proj_across g X
  rw [across_apply (mem_cartan g), p, sub_zero] at e
  rwa [Submodule.starProjection_eq_self_iff.2 (mem_fixed.2 e)] at p

theorem density_mem : (fun k => (density g (g ^ (k + 1)) : ℂ)) ∈ sums := by
  have pow (k : ℕ) : across g (g ^ (k + 1)) = across g g ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [pow_succ (across g g), ← h, pow_succ]
      ext X : 1
      change Ad _ _ = Ad _ (across g g X - (fixed g).starProjection (across g g X))
      rw [proj_across, sub_zero, Ad_mul]; rfl
  convert det_mem (Complex.ofRealHom.mapMatrix (mat (across g g))) with k
  rw [density, det_mat, ← Complex.ofRealHom_eq_coe, RingHom.map_det, pow]
  simp only [map_sub, map_one, map_pow]

theorem inner_ad (H X Y : Alg G) : ⟪diff Ad H X, Y⟫_ℝ = -⟪X, diff Ad H Y⟫_ℝ := by
  rw [diff_Ad_apply, diff_Ad_apply, ← inner_lie, ← lie_skew, inner_neg_left]

theorem hasDerivAt_density (H : Alg G) (x : G) :
    HasDerivAt (fun t : ℝ => density g (Exp (t • H) * x)) (-detFDeriv (1 - across g x) (diff Ad H)) 0 := by
  convert hasDerivAt_det (((hasDerivAt_diff continuous_Ad H).mul_const (across g x)).const_sub 1) using 1
  · simp only [density, across, map_mul, mul_assoc]
  have := detDeriv_mul (1 - across g x) (diff Ad H)
  simp only [inner_self_eq_zero_of_skew (inner_ad H), Finset.sum_const_zero, mul_zero, mul_sub, mul_one, map_sub, sub_eq_zero] at this
  simpa using this

end GaussianFoundations.Motives.Induction
end
end

-- Motives/ArtinInduction/Casimir.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter MeasureTheory InnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {g x : G}

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {π : G →* A} (c : Continuous π) (τ : A →L[ℝ] ℝ)

variable (π) in
def casimir : A := ∑ i, diff π ((stdOrthonormalBasis ℝ (Alg G)) i) * diff π ((stdOrthonormalBasis ℝ (Alg G)) i)

include c

theorem commute_casimir (g : G) : Commute (casimir π) (π g) := by
  have := congrArg (TensorProduct.lift ((LinearMap.mul ℝ A).compl₁₂ (diff π).toLinearMap (diff π).toLinearMap))
    (canonicalCovariantTensor_eq_sum (Alg G) (((stdOrthonormalBasis ℝ (Alg G))).map (LinearIsometry.toLinearIsometryEquiv ⟨(Ad g).toLinearMap, norm_Ad g⟩ rfl)))
  have : casimir π = ∑ i, diff π (Ad g ((stdOrthonormalBasis ℝ (Alg G)) i)) * diff π (Ad g ((stdOrthonormalBasis ℝ (Alg G)) i)) := by simpa [canonicalCovariantTensor, casimir] using this
  have inv : π g⁻¹ * π g = 1 := by simp [← map_mul]
  refine (congrArg (· * π g) this).trans ?_
  simp only [diff_Ad c, casimir, Finset.sum_mul, Finset.mul_sum, mul_assoc, ← mul_assoc (π g⁻¹) (π g), inv, mul_one, one_mul]

theorem hasDerivAt_coeff (a : A) (H : Alg G) (x : G) : HasDerivAt (fun t : ℝ => τ (a * π (Exp (t • H) * x))) (τ (a * diff π H * π x)) 0 := by
  simp only [map_mul, ← mul_assoc]
  exact τ.hasFDerivAt.comp_hasDerivAt _ (((hasDerivAt_diff c H).const_mul a).mul_const (π x))

theorem radial (comm : ∀ a b, τ (a * b) = τ (b * a)) {ι : Type} [Fintype ι] (f : OrthonormalBasis ι ℝ (fixed g)) (m : x ∈ cartan g) :
    density g x * τ (casimir π * π x) =
      ∑ j, (-detFDeriv (1 - across g x) (diff Ad (f j).1) * τ (diff π (f j) * π x) + density g x * τ (diff π (f j) * diff π (f j) * π x)) := by
  have inv (g : G) (a : A) : a * π g⁻¹ * π g = a := by simp [mul_assoc, ← map_mul]
  let β := τ ∘L (ContinuousLinearMap.mul ℝ A).flip (π x)
  obtain ⟨h, grad⟩ : ∃ h : Alg G, ∀ X, ⟪h, X⟫_ℝ = τ (diff π X * π x) := ⟨(toDual ℝ _).symm (β ∘L diff π), fun _ => toDual_symm_apply⟩
  have fix : Ad g h = h := ext_inner_right ℝ fun X => by
    rw [← Ad_Ad_inv g X, inner_Ad, grad, grad, diff_Ad c g, mul_assoc _ _ (π x), mul_assoc (π g), comm (π g), mul_assoc, mul_assoc]
    simp [← map_mul, (commute_of_mem m (.refl g)).eq]
  let B := (ContinuousLinearMap.compL ℝ A A ℝ β ∘L .mul ℝ A).bilinearComp (diff π) (diff π)
  have b (X Y) : B X Y = τ (diff π X * diff π Y * π x) := rfl
  have := freudenthal_identity (1 - across g x) (diff Ad h) f (Ad x) B (Ad_fixed m) (inner_Ad x) (fun X Y => by
    rw [← neg_neg ⟪X, _⟫_ℝ, ← inner_ad, diff_Ad_apply, inner_lie, grad, diff_lie c, b, b, diff_Ad c, ← mul_assoc, inv, ← mul_assoc, comm _ (diff π Y)]
    simp [sub_mul, mul_assoc]) rfl
  have sum : ∑ j, τ (diff π (f j) * π x) • (f j).1 = h := by simpa [← grad, real_inner_comm h] using congrArg Subtype.val (f.sum_repr' ⟨h, fix⟩)
  simp only [b] at this
  rw [density, casimir, Finset.sum_mul, map_sum, this, ← sum]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasure ν]

omit [Group G] [IsTopologicalGroup G] [T2Space G] [IsLie G] in
theorem integrable {E : Type*} [NormedAddCommGroup E] {F : G → E} (c : Continuous F := by fun_prop) : Integrable F ν :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_deriv {H : Alg G} {F F' : G → ℝ} (inv : ∀ t : ℝ, MeasurePreserving (Exp (t • H) * ·) ν ν)
    (d : ∀ x, HasDerivAt (fun t : ℝ => F (Exp (t • H) * x)) (F' x) 0) (c : Continuous F) (c' : Continuous F') : ∫ x, F' x ∂ν = 0 := by
  obtain ⟨C, le⟩ := c'.bounded_above_of_compact_support (.of_compactSpace _)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun (t : ℝ) x => F (Exp (t • H) * x))
    (F' := fun t x => F' (Exp (t • H) * x)) (x₀ := 0) univ_mem (.of_forall fun t => (integrable (by fun_prop)).1) integrable (integrable (by fun_prop)).1
    (.of_forall fun _ _ _ => le _) (integrable_const C) (.of_forall fun x t _ => by
      have := d (Exp (t • H) * x)
      rw [← sub_self t] at this
      convert this.comp_sub_const t t using 3
      rw [← mul_assoc, ← Exp_add_smul, sub_add_cancel])).2
  simp only [(inv _).integral_comp (Homeomorph.mulLeft _).measurableEmbedding] at this
  exact this.unique (hasDerivAt_const ..)

variable (ν) in
def Kills : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] [DecidableEq ι] (π : G →* Matrix ι ι ℂ), Continuous π → (∀ g, star (π g) = π g⁻¹) →
  (∀ M, (∀ g, Commute M (π g)) → ∃ c : ℂ, M = c • 1) → (∀ X, π (Exp X) = 1) ∨ ∫ x, (π x).trace ∂ν = 0

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder in
theorem kills_of_casimir (h : ∀ ⦃A : Type⦄ [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] (π : G →* A) (τ : A →L[ℝ] ℝ), Continuous π →
    (∀ a b, τ (a * b) = τ (b * a)) → ∫ x, τ (casimir π * π x) ∂ν = 0) : Kills ν := by
  intro ι _ _ π c u irr
  obtain ⟨a, e⟩ := irr _ (commute_casimir c)
  obtain rfl | n := eq_or_ne a 0
  · have : ∑ i, star (diff π ((stdOrthonormalBasis ℝ (Alg G)) i)) * diff π ((stdOrthonormalBasis ℝ (Alg G)) i) = 0 := by simpa [star_diff c u, casimir] using e
    have z (i) : diff π ((stdOrthonormalBasis ℝ (Alg G)) i) = 0 := Matrix.conjTranspose_mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => star_mul_self_nonneg _).1 this i (Finset.mem_univ i))
    exact .inl fun X => by rw [map_Exp c, ← ((stdOrthonormalBasis ℝ (Alg G))).sum_repr X]; simp [z]
  refine .inr (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => ?_)
  rw [← l.integral_comp_comm (integrable c.matrix_trace)]
  convert h π (l ∘L (a⁻¹ • Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap) c (fun x y => congrArg (l <| a⁻¹ • ·) (Matrix.trace_mul_comm x y)) using 3 with x
  refine congrArg l (?_ : _ = a⁻¹ • (casimir π * π x).trace)
  simp [e, n]

theorem kills_of_invariant (inv : ∀ X : Alg G, MeasurePreserving (Exp X * ·) ν ν) : Kills ν := kills_of_casimir fun A _ _ _ π τ c _ => by
  simp only [casimir, Finset.sum_mul, map_sum]
  rw [integral_finsetSum _ fun _ _ => integrable (by have cd := @continuous_detDeriv.{0}; have df := @continuous_density; have ca := @continuous_across; fun_prop)]
  exact Finset.sum_eq_zero fun i _ => integral_deriv (F := fun x => τ (diff π ((stdOrthonormalBasis ℝ (Alg G)) i) * π x)) (fun _ => inv _) (hasDerivAt_coeff c τ _ _) (by fun_prop) (by fun_prop)

variable (g ν) in
def weigh : Measure G := ν.withDensity fun x => .ofReal (density g x)

instance : IsFiniteMeasure (weigh g ν) := isFiniteMeasure_withDensity_ofReal (integrable (continuous_density g)).2

omit [IsFiniteMeasure ν] in
theorem integral_weigh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : G → E) : ∫ x, F x ∂weigh g ν = ∫ x, density g x • F x ∂ν := by
  rw [weigh, integral_withDensity_eq_integral_toReal_smul (continuous_density g).measurable.ennreal_ofReal (by simp)]
  simp [density_nonneg]

theorem kills_weigh (m : ∀ᵐ x ∂ν, x ∈ cartan g) (inv : ∀ X ∈ fixed g, MeasurePreserving (Exp X * ·) ν ν) : Kills (weigh g ν) :=
    kills_of_casimir fun A _ _ _ π τ c comm => by
  obtain ⟨n, ⟨f⟩⟩ : ∃ n, Nonempty (OrthonormalBasis (Fin n) ℝ (fixed g)) := ⟨_, ⟨stdOrthonormalBasis ..⟩⟩
  refine (integral_weigh _).trans ((integral_congr_ae (m.mono fun x => radial c τ comm f)).trans ?_)
  rw [integral_finsetSum _ fun _ _ => integrable (by have cd := @continuous_detDeriv.{0}; have df := @continuous_density; have ca := @continuous_across; fun_prop)]
  refine Finset.sum_eq_zero fun j _ => integral_deriv (F := fun x => density g x * τ (diff π (f j) * π x))
    (fun t => inv _ (t • f j).2) (fun x => ?_) (by (have mathRule0 := @GaussianFoundations.Motives.Induction.continuous_detDeriv.{0}; (have mathRule0 := @GaussianFoundations.Motives.Induction.continuous_across; have df := @continuous_density; fun_prop))) (by (have mathRule0 := @GaussianFoundations.Motives.Induction.continuous_detDeriv.{0}; (have mathRule0 := @GaussianFoundations.Motives.Induction.continuous_across; have df := @continuous_density; fun_prop)))
  simpa using (hasDerivAt_density g (f j) x).fun_mul (hasDerivAt_coeff c τ (diff π (f j)) (f j) x)

end GaussianFoundations.Motives.Induction
end
end

-- Motives/ArtinInduction/WeylMeasure.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter MeasureTheory
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {g x : G}

variable (G) in
abbrev Component := G ⧸ Subgroup.normalClosure (range (Exp (G := G)))

instance : DiscreteTopology (Component G) := QuotientGroup.discreteTopology (isOpen_of_Exp_mem fun X => Subgroup.subset_normalClosure ⟨X, rfl⟩)
instance : Fintype (Component G) := @Fintype.ofFinite _ finite_of_compact_of_discrete

@[simp] theorem coe_Exp (X : Alg G) : ((Exp X : G) : Component G) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨X, rfl⟩)

def coset (c : Component G) : Set G := {x | x = c}

@[simp] theorem mem_coset {c} : x ∈ coset c ↔ x = c := Iff.rfl

theorem isClopen_coset (c : Component G) : IsClopen (coset c) := (isClopen_discrete {c}).preimage QuotientGroup.continuous_mk

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}

theorem measurableSet_coset (c : Component G) : MeasurableSet (coset c) := (isClopen_coset c).2.measurableSet

theorem invariant_coset {X : Alg G} (h : MeasurePreserving (Exp X * ·) ν ν) (c) :
    MeasurePreserving (Exp X * ·) (ν.restrict (coset c)) (ν.restrict (coset c)) := by
  convert h.restrict_preimage (measurableSet_coset c) using 2
  ext; simp

theorem exists_int [IsProbabilityMeasure ν] (mem : ∀ᵐ x ∂ν, x ∈ cartan g) (inv : ∀ y ∈ cartan g, MeasurePreserving (y * ·) ν ν)
    {F : G → ℂ} (c : Continuous F) (h : (fun k => F (g ^ (k + 1))) ∈ sums) : ∃ m : ℤ, ∫ x, F x ∂ν = m := by
  obtain ⟨m, p, n, e⟩ := exists_mean h
  have : ∫ x, ∑ j ∈ p.support, p.coeff j * (F (g ^ j * x) - m) ∂ν = 0 := integral_eq_zero_of_ae <| mem.mono fun x a =>
    (isClosed_eq (f := fun x => ∑ j ∈ p.support, p.coeff j * (F (g ^ j * x) - m)) (by fun_prop) continuous_zero).mem_of_mapClusterPt
      (mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers.2 a) <| (eventually_ne_atTop 0).mono fun
        | k + 1, _ => by simpa only [add_assoc, pow_add g _ (k + 1)] using! e k
  have shift (j : ℕ) : ∫ x, F (g ^ j * x) - m ∂ν = ∫ x, F x ∂ν - m := by
    rw [integral_sub integrable integrable, (inv _ (pow_mem (mem_cartan g) j)).integral_comp (Homeomorph.mulLeft _).measurableEmbedding]; simp
  rw [integral_finsetSum _ fun _ _ => by exact integrable] at this
  simp only [integral_const_mul, shift, ← Finset.sum_mul, mul_eq_zero, sub_eq_zero] at this
  exact ⟨m, this.resolve_left (by simpa [Polynomial.eval_eq_sum, Polynomial.sum] using n)⟩

variable (g ν) in
structure IsWeyl : Prop where
  kills (c) : Kills (ν.restrict (coset c))
  pos : 0 < ν.real (coset g)
  int {F : G → ℂ} : Continuous F → (fun k => F (g ^ (k + 1))) ∈ sums → ∃ m : ℤ, ∫ x, F x ∂ν = m

theorem exists_weyl (c : Component G) : ∃ g ∈ coset c, ∃ ν, IsFiniteMeasure ν ∧ IsWeyl g ν := by
  obtain ⟨g, gen, e⟩ := dense_generic.exists_mem_open (isClopen_coset c).2 (QuotientGroup.mk_surjective c)
  have cl : IsClosed (cartan g : Set G) := isClosed_closure
  have : CompactSpace (cartan g) := isCompact_iff_compactSpace.1 cl.isCompact
  obtain ⟨μ, _, _⟩ := Galois.exists_haar (cartan g)
  let ν := μ.map Subtype.val
  have val : MeasurePreserving Subtype.val μ ν := measurable_subtype_coe.measurePreserving μ
  have : IsProbabilityMeasure ν := ⟨(Measure.map_apply val.1 .univ).trans measure_univ⟩
  have mem : ∀ᵐ x ∂ν, x ∈ cartan g := (ae_map_iff val.aemeasurable cl.measurableSet).2 (.of_forall (·.2))
  have inv (y) (m : y ∈ cartan g) : MeasurePreserving (y * ·) ν ν :=
    val.of_semiconj (measurePreserving_mul_left μ ⟨y, m⟩) (fun _ => rfl) (by fun_prop)
  have res (c) : (weigh g ν).restrict (coset c) = weigh g (ν.restrict (coset c)) := restrict_withDensity (measurableSet_coset c) _
  refine ⟨g, e, weigh g ν, inferInstance, fun c => ?_, ?_, fun c h => ?_⟩
  · exact res c ▸ kills_weigh (ae_restrict_of_ae mem) fun X m => invariant_coset (inv _ (gen X m)) c
  · refine ENNReal.toReal_pos (fun z => ?_) (by finiteness)
    rw [weigh, withDensity_apply_eq_zero (continuous_density g).measurable.ennreal_ofReal] at z
    exact (((isOpen_ne_fun (ENNReal.continuous_ofReal.comp (continuous_density g)) continuous_const).inter (isClopen_coset _).2).preimage
      continuous_subtype_val).measure_ne_zero μ ⟨⟨g, mem_cartan g⟩, by simp [density_pos]⟩ (val.preimage_null z)
  · rw [integral_weigh]
    exact exists_int mem inv (by have cd := @continuous_density; fun_prop) (sums.mul_mem (density_mem g) h)

end GaussianFoundations.Motives.Induction
end
end

-- Motives/FlagGeometry/Stack.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal ProbabilityTheory
variable {I : Type*} {ε : ℝ}

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P R : α → Prop} {y y' z : Flag α} {Q : I → α}

theorem rk_sup_of_supIndep {s : Finset I} (h : s.SupIndep Q) : rk (s.sup Q) = ∑ i ∈ s, rk (Q i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    simpa [(h (Finset.subset_cons n) (Finset.mem_cons_self ..) n).eq_bot, ih (h.subset (Finset.subset_cons n))] using rk_sup_add_inf (Q i) (s.sup Q)

theorem dist_sup_le_sum (s : Finset I) (X Y : I → α) : dist (s.sup X) (s.sup Y) ≤ ∑ i ∈ s, dist (X i) (Y i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => simpa using (dist_sup_sup (X i) _ (Y i) _).trans (add_le_add le_rfl ih)

theorem dist_sup_inf_le (s : Finset I) (Q X Y : I → α) : dist (s.sup fun i => X i ⊓ Q i) (s.sup fun i => Y i ⊓ Q i) ≤ ∑ i ∈ s, dist (X i) (Y i) :=
  (dist_sup_le_sum ..).trans (Finset.sum_le_sum fun i _ => by simpa using dist_inf_inf (X i) (Q i) (Y i) (Q i))

variable [CompleteSpace α]

theorem inf_le_stack (z y : Flag α) (t) : y t ⊓ z (-t) ≤ stack z y := inf_le_add _ _ (by simp)
theorem stack_le_sup (z y : Flag α) (t) : stack z y ≤ y t ⊔ z (-t) := add_le_sup _ _ (by simp)
theorem stack_mono (z : Flag α) : Monotone (stack z) := fun _ _ l => add_le_add_left l z 0

theorem Factors.rk_stack (h : Factors P R) (a : y.In P) (b : z.In R) : rk (stack z y) = ∫ t, rk (y (-t)) ∂z.law := by
  have m : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 + p.2} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [stack, rk_add, h.joint_eq a b, measureReal_def, Measure.prod_apply_symm m,
    ← integral_toReal (measurable_measure_prodMk_right m).aemeasurable (.of_forall fun _ => by finiteness)]
  simp only [← law_Ici, measureReal_def, Ici, neg_le_iff_add_nonneg]; rfl

theorem Factors.dist_stack_le (h : Factors P R) (a : y.In P) (a' : y'.In P) (b : z.In R) (l : z.law ≤ volume) :
    dist (stack z y) (stack z y') ≤ dist y y' := by
  have i (y : Flag α) : Integrable (fun t => rk (y (-t))) z.law :=
    .of_bound ((rk_strictMono.monotone.comp_antitone y.antitone).measurable.comp measurable_neg).aestronglyMeasurable (rk (⊤ : α))
      (.of_forall fun _ => by simpa [abs_of_nonneg] using rk_le_top _)
  rw [dist_eq_rk]; grw [rk_mono ((stack_mono z).le_map_sup y y'), ← rk_mono ((stack_mono z).map_inf_le y y')]
  rw [h.rk_stack (a.sup a' h.left) b, h.rk_stack (a.inf a' h.left) b, ← integral_sub (i _) (i _), ← (integrates_dist y y').2, ← integral_neg_eq_self _ volume]
  simp only [Flag.sup_apply, Flag.inf_apply, ← dist_eq_rk]
  exact integral_mono_measure l (.of_forall (by simp)) (integrates_dist y y').1.comp_neg

theorem eventually_directSum (h : ∀ s : Finset I, s.SupIndep Q) (p : 0 < ε) :
    ∀ᶠ s : Finset I in atTop, ∀ X, dist (s.sup fun i => X i ⊓ Q i) (directSum Q X) ≤ ε := by
  classical
  obtain ⟨u, k⟩ := (summable_of_sum_le (fun i => rk_nonneg (Q i)) fun s => rk_sup_of_supIndep (h s) ▸ rk_le_top _).vanishing (Iic_mem_nhds p)
  filter_upwards [eventually_ge_atTop u] with s l X
  refine le_of_tendsto (tendsto_const_nhds.dist (tendsto_lub _)) ((eventually_ge_atTop s).mono fun t m => ?_)
  rw [← Finset.union_sdiff_of_subset m, Finset.sup_union, dist_of_le le_sup_left]
  have := rk_sup_of_supIndep (h _) ▸ mem_Iic.1 (k (t \ s) (Finset.sdiff_disjoint.mono_right l))
  grw [rk_sup_le, rk_mono (Finset.sup_mono_fun (s := t \ s) fun i _ => inf_le_right)]; linarith

theorem directSum_inf (h : ∀ s : Finset I, s.SupIndep Q) (X : I → α) (i) : directSum Q X ⊓ Q i = X i ⊓ Q i := by
  classical
  have := RankLattice.isModular (α := α)
  refine tendsto_nhds_unique_of_eventuallyEq ((tendsto_lub _).inf_nhds tendsto_const_nhds) tendsto_const_nhds ((eventually_mem_finset i).mono fun s m => ?_)
  dsimp only
  rw [← Finset.insert_erase m, Finset.sup_insert, sup_inf_assoc_of_le _ inf_le_right,
    ((h s (s.erase_subset i) m (by simp)).symm.mono_left (Finset.sup_mono_fun fun i _ => inf_le_right)).eq_bot, sup_bot_eq]

end

variable {L : Lin} [World L] {S T : Set Site} {y y' z : L.SubspaceFlag}

theorem Simple.eheight_stack_le (h : y.Simple) (i : ∀ s t, Indep (y s) (z t)) (n : ∀ t, Neutral (z t)) (l : z.law ≤ volume) : extendedHeight (stack z y) ≤ y.height := by
  obtain ⟨b, e⟩ := h.isFinite.exists_bot
  rw [← inf_eq_left.2 (show stack z y ≤ z (-b) by simpa [e] using stack_le_sup z y b)]
  refine le_trans ?_ (setLIntegral_le_lintegral (Iic b) _)
  refine h.isFinite.climb (p := fun b => extendedHeight (stack z y ⊓ z (-b)) ≤ ∫⁻ t in Iic b, extendedHeight (y t)) (fun b e => ?_) (fun a b k e ih => ?_) b
  · rw [inf_eq_right.2 (by simpa [e] using inf_le_stack z y b), eheight_eq_zero.2 (n _)]; simp
  have up : stack z y ≤ y b ⊔ z (-a) := ge_of_tendsto (tendsto_const_nhds.sup_nhds (z.tendsto_lt _)) <| by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_neg k)] with t m
    simpa [e (-t) (by grind)] using stack_le_sup z y (-t)
  have down := inf_le_stack z y b; have m := z.step_le (neg_le_neg k.le)
  have sum : stack z y ⊓ z (-a) ⊔ y b ⊓ z (-b) = stack z y ⊓ z (-b) := by
    rw [inf_sup_assoc_of_le _ down, ← sup_inf_assoc_of_le _ m]; order
  have key := eheight_inf_add_sup (stack z y ⊓ z (-a)) (y b ⊓ z (-b))
  have q t : extendedHeight (y b ⊓ z t) = z.law (Ici t) * extendedHeight (y b) := by
    rw [eht_eq_ofReal_of_finiteHeight (Bdl.inf (h.bdl b) (n t).1), (i b t).ht_inf (h.bdl b) (n t).1, (n t).2, eht_eq_ofReal_of_finiteHeight (h.bdl b), ← ofReal_measureReal]; simp [ofReal_mul]
  have r : z.law (Ici (-b)) ≤ z.law (Ici (-a)) + .ofReal (b - a) := by
    rw [← Ico_union_Ici_eq_Ici (neg_le_neg k.le), add_comm]
    exact (measure_union_le ..).trans (add_le_add ((l _).trans (by simp [neg_add_eq_sub])) le_rfl)
  rw [sum, show stack z y ⊓ z (-a) ⊓ (y b ⊓ z (-b)) = y b ⊓ z (-a) by order, q, q] at key
  rw [← Iic_union_Ioc_eq_Iic k.le, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
    setLIntegral_congr_fun measurableSet_Ioc fun t m => congrArg extendedHeight (e t m), setLIntegral_const, Real.volume_Ioc]
  grw [ih, r] at key
  exact ENNReal.le_of_add_le_add_left (mul_ne_top (by finiteness) (eheight_ne_top.2 (h.bdl b))) (key.trans_eq (by ring))

namespace IndependentSpectators
variable (K : IndependentSpectators L S I)

theorem law_le : K.gauss.law ≤ volume := by
  rw [K.law_gauss, gaussianReal_of_var_ne_zero _ one_ne_zero]
  refine (withDensity_mono (g := 1) (.of_forall fun x => ofReal_le_one.2 ?_)).trans_eq withDensity_one
  exact mul_le_one₀ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by simp; linarith [Real.two_le_pi]))) (by positivity) (by simp; nlinarith)

theorem on_stack (a : y.In fun X => On S X) : On (S ∪ K.sites) (stack K.gauss y) :=
  In.add (P := fun X => On (S ∪ K.sites) X) (fun t => On.inl (a t)) (fun t => On.inr (K.on_gauss t)) (isLat_class _) (On.closed _ _) 0

theorem dist_stack_le (a : y.In fun X => On S X) (a' : y'.In fun X => On S X) : dist (stack K.gauss y) (stack K.gauss y') ≤ dist y y' :=
  (factors_on K.disjoint).dist_stack_le a a' K.on_gauss K.law_le

theorem eheight_stack_le (a : y.In fun X => On S X) : extendedHeight (stack K.gauss y) ≤ y.height := by
  obtain e | n := eq_or_ne y.height ∞
  · simp [e]
  refine (lowerSemicontinuous_eheight.isClosed_preimage _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨w, f, d, -, l, b⟩ := y.exists_isFinite (half_pos p)
  replace b := b _ (isLat_class _) a
  have : dist w y ≤ d2 w y := by simpa using dist_le_d2 w y
  exact ⟨_, ((f.simple_of_height (ne_top_of_le_ne_top n l)).eheight_stack_le (fun s t => On.indep (b s) (K.on_gauss t) K.disjoint) K.neutral_gauss K.law_le).trans l,
    by linarith [K.dist_stack_le a b, dist_comm w y]⟩

theorem eventually_sum (p : 0 < ε) : ∀ᶠ s : Finset I in atTop, ∀ y : I → L.SubspaceFlag, (∀ i, (y i).In fun X => On S X) →
    (∃ X, dist X (K.sum y) ≤ ε ∧ extendedHeight X ≤ ∑ i ∈ s, (y i).height) ∧
      ∀ y' : I → L.SubspaceFlag, (∀ i, (y' i).In fun X => On S X) → dist (K.sum y) (K.sum y') ≤ ε + ∑ i ∈ s, dist (y i) (y' i) := by
  filter_upwards [eventually_directSum K.supIndep (half_pos p)] with s h y a
  refine ⟨⟨_, (h _).trans (by linarith), ?_⟩, fun y' a' => ?_⟩
  · refine (Finset.apply_sup_le_sum eheight_bot (eheight_sup_le _ _) s).trans (Finset.sum_le_sum fun i _ => (eheight_inf_le ..).trans ?_)
    simpa [eheight_eq_zero.2 (K.neutral_part i)] using K.eheight_stack_le (a i)
  refine (dist_triangle4 ..).trans ((add_le_add_three ((dist_comm ..).trans_le (h _)) (dist_sup_inf_le ..) (h _)).trans ?_)
  linarith [Finset.sum_le_sum fun i (_ : i ∈ s) => K.dist_stack_le (a i) (a' i)]

end IndependentSpectators
end GaussianFoundations.Flag
end
end

-- Motives/FlagGeometry/StackLimits.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ProbabilityTheory Galois Lin.Sub
variable {L : Lin} [World L] {I : Type*} {S : Set Site} {ε : ℝ}

theorem exists_neutral_law (L : Lin) [World L] (c : S.Countable) (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : MemLp id 2 μ) :
    ∃ z : L.SubspaceFlag, z.law = μ ∧ (∀ t, Neutral (z t)) ∧ ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ ∀ t, On T (z t) := by
  have : (Neutral : Class L).Ample := ⟨⟨closed_neutral, fun g _ => (neutral_perm g).2⟩, World.exists_packing⟩
  obtain ⟨F, s, n, T, c, d, o⟩ := this.exists_scale c
  exact ⟨ofVar (fun t => F (μ.real (Ici t))) (fun _ _ l => s.mono (measureReal_mono (Ici_subset_Ici.2 l))) m (by simp)
    fun t => (s.rk_eq measureReal_nonneg measureReal_le_one).symm, (law_ofVar ..).trans Measure.map_id, fun _ => n _, T, c, d, fun _ => o _⟩

theorem exists_parts (L : Lin) [World L] (c : S.Countable) :
    ∃ Q : ℕ → L.Sub Unit, (∀ s : Finset ℕ, s.SupIndep Q) ∧ ∀ n, Neutral (Q n) ∧ On Sᶜ (Q n) ∧ Q n ≠ ⊥ := by
  obtain ⟨Φ, h, b, z, o⟩ := exists_fresh_packing L (Unit ⊕ Unit) c
  obtain ⟨T, -, cT, o⟩ := On.exists_countable o
  obtain ⟨g, k, d⟩ := exists_copies ℕ countable_empty cT c (empty_disjoint T)
  obtain ⟨A, B, m, e, rA, rB⟩ : ∃ A B : L.Sub Unit, (∀ P : Class L, P Φ → P A ∧ P B) ∧ A ⊓ B = ⊥ ∧ rk A ≠ 0 ∧ rk B ≠ 0 := by
    refine ⟨pack Φ (.prod ⊤ ⊥), pack Φ (.prod ⊥ ⊤), fun P m => ⟨P.pack m (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), P.pack m (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))⟩, ?_, ?_, ?_⟩
    · rw [← h.packs.pack_inf]; convert h.packs.pack_bot; apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff, and_comm]
    all_goals rw [h.rk_pack (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))]; simp
  have mem (P : Class L) (h : ∀ i, P (perm (g i) A) ∧ P (perm (g i) B)) n : P (perm (g n) A ⊓ (Finset.range n).inf fun i => perm (g i) B) :=
    P.inf (h n).1 (P.finsetInf fun i _ => (h i).2)
  obtain ⟨oA, oB⟩ := m _ o
  refine ⟨_, fun s => ?_, fun n => ⟨mem _ (by simpa using m Neutral ⟨b, z⟩) n,
    mem _ (fun i => ⟨On.compl (On.image oA _) (d i), On.compl (On.image oB _) (d i)⟩) n, ?_⟩⟩
  · induction s using Finset.induction_on_min with
    | empty => simp
    | insert n s l ih =>
      refine ih.insert (Disjoint.mono inf_le_left (Finset.sup_le fun j m => inf_le_of_right_le (Finset.inf_le (Finset.mem_range.2 (l j m)))) ?_)
      rw [disjoint_iff, ← Hom.map_inf, e, Lax.map_bot]
  · rw [Ne, ← rk_eq_zero, (Indep.finsetInf fun i m => k.indep oB oA (Finset.mem_range.1 m).ne).symm.rk_inf, rk_finsetInf_indep ((k.indep oB oB).set_pairwise _)]
    exact mul_ne_zero (by rwa [Emb.rk_eq]) (Finset.prod_ne_zero_iff.2 fun _ _ => by rwa [Emb.rk_eq])

theorem IndependentSpectators.nonempty (L : Lin) [World L] (c : S.Countable) (I : Type*) [Countable I] : Nonempty (IndependentSpectators L S I) := by
  obtain ⟨z, e, n, T, cT, d, o⟩ := exists_neutral_law L c (gaussianReal 0 1) (memLp_id_gaussianReal 2)
  obtain ⟨Q, i, h⟩ := exists_parts L (c.union cT)
  obtain ⟨f⟩ := nonempty_embedding_nat I
  exact ⟨z, Q ∘ f, T, e, n, fun _ => (h _).1, fun _ => (h _).2.2, fun _ => Finset.supIndep_map.1 (i _), c.union cT, d, o, fun _ => (h _).2.1⟩

theorem exists_sorted (c : S.Countable) {A B : L.Sub Unit} (a : On Sᶜ A) (b : On Sᶜ B) (l : rk B < rk A) (p : 0 < ε) :
    ∃ (g : ℕ → Equiv.Perm Site) (m k : ℕ), ∀ {X X' U : L.Sub Unit}, On S X → On S X' → X ⊓ A ≤ U → U ≤ X' ⊔ B →
      dist (sorted (fun i => perm (g i) U) m k) X ≤ dist X' X + ε := by
  obtain ⟨T, d, cT, o⟩ := On.exists_countable_family (X := fun i : Bool => cond i A B) (Bool.forall_bool.2 ⟨b, a⟩)
  replace a : On T A := o true; replace b : On T B := o false
  obtain ⟨g, h, -⟩ := exists_copies ℕ c cT c (subset_compl_iff_disjoint_left.1 d)
  obtain ⟨t, tB, tA⟩ := exists_between l
  have pos := (rk_nonneg B).trans_lt tB
  have one := tendsto_binTail_one (rk_nonneg A) (rk_le_one A) (k := fun m => ⌊t * m⌋₊ + 1) tA (.of_forall fun m => by simpa using Nat.floor_le (by positivity))
  have zero := tendsto_binTail_zero (rk_nonneg B) (rk_le_one B) (k := fun m => ⌊t * m⌋₊ + 1) tB (.of_forall fun m => by simpa using (Nat.lt_floor_add_one _).le)
  obtain ⟨m, small⟩ := (((one.const_sub 1).add zero).eventually_lt_const (u := ε) (by simpa)).exists
  generalize ⌊t * m⌋₊ = k at small
  refine ⟨g, m, k + 1, fun {X X' U} x x' up down => ?_⟩
  have unit (Y : L.Sub Unit) : Y.pow Unit = Y := by apply GaussianFoundations.Lin.Sub.ext; intro x; exact mem_pow.trans ⟨fun h => h (), fun h _ => h⟩
  have lo := sorted_inf_pow (j := m) (fun i _ => h.indep_shared x a i) k.succ_pos
  simp only [unit] at lo
  replace lo := lo.ge.trans (sorted_mono (Y := fun i => perm (g i) U) (fun i _ => by simpa only [Hom.map_inf, On.fixed x (h.fix i)] using (perm (g i)).mono up) _)
  have hi : sorted (fun i => perm (g i) U) m (k + 1) ≤ X' ⊔ sorted (fun i => perm (g i) B) m (k + 1) := by
    obtain n | n := lt_or_ge m (k + 1)
    · simp [sorted_eq_bot _ n]
    have := sorted_sup_pow (fun i _ => h.indep_shared x' b i) n
    simp only [unit] at this
    exact this ▸ sorted_mono (fun i _ => by simpa only [Hom.map_sup, On.fixed x' (h.fix i)] using (perm (g i)).mono down) _
  rw [← h.rk_sorted a, ← h.rk_sorted b] at small
  rw [dist_eq_excess_add_excess]; grw [excess_mono₃ hi le_rfl, excess_mono₃ le_rfl lo, excess_sup_le₂, excess_inf_le₂, excess_le_dist₂ X', excess_le_rk₂ (sorted ..), excess_self₃,
    excess_mono₃ le_top le_rfl, excess_of_ge₂ le_top]
  simp only [rk_top, Nat.card_unique, Nat.cast_one]; linarith

variable {N : SubField L} (σ : PartialFieldEmb N L)

theorem recover_of_sorted {U X Y : L.Sub Unit} (u : N U) (h : ∀ ε > 0, ∃ (g : ℕ → Equiv.Perm Site) (m k : ℕ),
    dist (sorted (fun i => perm (g i) U) m k) X ≤ ε ∧ dist (sorted (fun i => perm (g i) (σ U)) m k) Y ≤ ε) : N X ∧ σ X = Y := by
  have key ε (p : 0 < ε) : ∃ V, N V ∧ dist V X ≤ ε / 2 ∧ dist (σ V) Y ≤ ε / 2 := by
    obtain ⟨g, m, k, a, b⟩ := h _ (half_pos p)
    obtain ⟨n, e⟩ := sorted_rel (fun V V' : L.Sub Unit => N V ∧ σ V = V') (j := m) (by simp) (by simp)
      (fun a b => ⟨N.toClass.sup a.1 b.1, by simp [a, b]⟩) (fun a b => ⟨N.toClass.inf a.1 b.1, by simp [a, b]⟩)
      (fun i _ => ⟨N.perm_mem (g i) u, σ.map_perm (g i) u⟩) k
    exact ⟨_, n, a, e ▸ b⟩
  have x : N X := (N.closed Unit).closure_subset <| Metric.mem_closure_iff.2 fun ε p =>
    let ⟨V, n, d, _⟩ := key ε p; ⟨V, n, by linarith [dist_comm V X]⟩
  exact ⟨x, eq_of_forall_dist_le fun ε p => let ⟨V, n, a, b⟩ := key ε p; by linarith [dist_triangle_left (σ X) Y (σ V), σ.dist_eq n x]⟩

namespace IndependentSpectators
variable (K : IndependentSpectators L S I)

theorem recover_stack {y y' : L.SubspaceFlag} (a : y.In fun X => On S X) (a' : y'.In fun X => On S X) (n : N (stack K.gauss y))
    (e : σ (stack K.gauss y) = stack K.gauss y') (t) : N (y t) ∧ σ (y t) = y' t := recover_of_sorted σ n fun ε p => by
  have near (y : L.SubspaceFlag) := Metric.tendsto_nhds.1 (y.tendsto_lt t) _ (half_pos p)
  obtain ⟨s, ⟨d, d'⟩, l : s < t⟩ := (((near y).and (near y')).and self_mem_nhdsWithin).exists
  have : rk (K.gauss (-s)) < rk (K.gauss (-t)) := by
    rw [← sub_pos, ← law_Ico _ (neg_le_neg l.le), K.law_gauss]
    exact ENNReal.toReal_pos (mt (@gaussianReal_absolutelyContinuous' 0 1 one_ne_zero _) (by simpa)) (by finiteness)
  obtain ⟨g, m, k, h⟩ := exists_sorted (K.countable.mono subset_union_left) (On.compl (K.on_gauss _) K.disjoint) (On.compl (K.on_gauss _) K.disjoint) this (half_pos p)
  exact ⟨g, m, k, (h (a t) (a s) (inf_le_stack ..) (stack_le_sup ..)).trans (by linarith),
    e ▸ (h (a' t) (a' s) (inf_le_stack ..) (stack_le_sup ..)).trans (by linarith)⟩

theorem recover (c : ∀ X : L.Sub Unit, Neutral X → N X ∧ σ X = X) {y y' : I → L.SubspaceFlag} (a : ∀ i, (y i).In fun X => On S X)
    (a' : ∀ i, (y' i).In fun X => On S X) (n : N (K.sum y)) (e : σ (K.sum y) = K.sum y') (i t) : N (y i t) ∧ σ (y i t) = y' i t := by
  obtain ⟨q, f⟩ := c _ (K.neutral_part i)
  refine And.elim (K.recover_stack σ (a i) (a' i) · · t) (recover_of_sorted σ (N.toClass.inf n q) fun ε p => ?_)
  obtain ⟨g, m, k, h⟩ := exists_sorted K.countable (K.on_part i) (On _).bot (rk_strictMono (K.part_ne_bot i).bot_lt) p
  rw [σ.map_inf n q, e, f]; simp only [sum, directSum_inf K.supIndep]
  have r {y : L.SubspaceFlag} (a : y.In fun X => On S X) := h (K.on_stack a) (K.on_stack a) le_rfl (by simp)
  exact ⟨g, m, k, by simpa using r (a i), by simpa using r (a' i)⟩

end IndependentSpectators
end GaussianFoundations.Flag
end
end

-- Motives/FlagGeometry/ReducedStacks.lean
section
namespace GaussianFoundations.Flag
open Set Filter Topology Motives Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {I : Type*} {S : Set Site} {v : L.Place} {a ε : ℝ}

theorem factors_redAt (v : L.Place) (a : ℝ) (S : Set Site) :
    Factors (fun Z : (Loc v a).Sub Unit => On S Z) fun Z => ∃ Q : L.Sub Unit, (Neutral Q ∧ On Sᶜ Q) ∧ redAt v a Q = Z := by
  refine ⟨isLat_class _, ⟨⟨⊥, by simp⟩, ⟨⊤, by simp⟩, ?_, ?_⟩, On.closed S _, ?_, ?_⟩
  · rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, ⟨Neutral.inf x.1 y.1, (On _).inf x.2 y.2⟩, redAt_inf x.1 y.1⟩
  · rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, ⟨Neutral.sup x.1 y.1, (On _).sup x.2 y.2⟩, redAt_sup x.1 y.1⟩
  · have : CompleteSpace {Q : L.Sub Unit // Neutral Q ∧ On Sᶜ Q} := ((closed_neutral Unit).and (On.closed Sᶜ Unit)).completeSpace_coe
    simpa [range] using (Isometry.of_dist_eq (f := fun Q : {Q : L.Sub Unit // Neutral Q ∧ On Sᶜ Q} => redAt v a Q.1) fun X Y => by
      simp [Subtype.dist_eq, dist_eq_rk, ← redAt_inf X.2.1 Y.2.1, ← redAt_sup X.2.1 Y.2.1]).isClosedEmbedding.isClosed_range
  · rintro Z _ z ⟨Q, q, rfl⟩; simpa using rk_inf_redAt z q.2

namespace IndependentSpectators
variable (K : IndependentSpectators L S I) {y y' : L.SubspaceFlag}

theorem redAt_stack (h : y.In fun X => On S X) : redAt v a (stack K.gauss y) = stack (K.gauss.map (redMap v a)) (y.map (redMap v a)) :=
  DFunLike.congr_fun ((isSpec_redMap v a).scales.map_add fun s t => redAt_inf_indep (On.indep (h s) (K.on_gauss t) K.disjoint)) 0

theorem locDist_stack_le (r : RegularPlace v) (p : 0 < a) (h : y.In fun X => On S X) (h' : y'.In fun X => On S X) :
    locDist v a (stack K.gauss y) (stack K.gauss y') ≤ flagDist v a y y' := by
  rw [r.locDist_eq p, r.flagDist_eq p, K.redAt_stack h, K.redAt_stack h']
  exact (factors_redAt v a S).dist_stack_le (fun t => on_redAt (h t)) (fun t => on_redAt (h' t))
    (fun t => ⟨_, ⟨K.neutral_gauss t, On.compl (K.on_gauss t) K.disjoint⟩, rfl⟩) (((isSpec_redMap v a).law _).trans_le K.law_le)

theorem redAt_sup {X : I → L.Sub Unit} (h : ∀ i, On (S ∪ K.sites) (X i)) (s : Finset I) :
    redAt v a (s.sup fun i => X i ⊓ K.part i) = s.sup fun i => redAt v a (X i) ⊓ redAt v a (K.part i) := by
  have le (s : Finset I) (X : I → L.Sub Unit) : (s.sup fun i => redAt v a (X i)) ≤ redAt v a (s.sup X) :=
    Finset.sup_le fun _ m => (redAt v a).mono (Finset.le_sup m)
  have k : s.SupIndep fun i => redAt v a (K.part i) := fun t l i m n => Disjoint.mono_right (le ..) <| by
    rw [disjoint_iff, ← redAt_inf (K.neutral_part i) (Neutral.finsetSup fun j _ => K.neutral_part j), (K.supIndep s l m n).eq_bot, Lax.map_bot]
  simp only [← redAt_inf_indep (On.indep_compl (h _) (K.on_part _))]
  refine (eq_of_le_of_rk_le (le ..) ?_).symm
  rw [Spec.rk_eq, rk_sup_of_supIndep ((K.supIndep s).antitone_fun fun _ _ => inf_le_right),
    rk_sup_of_supIndep (k.antitone_fun fun _ _ => (redAt v a).mono inf_le_right)]; simp

theorem eventually_locDist (e : 0 < ε) : ∀ᶠ s : Finset I in atTop, ∀ v, RegularPlace v → ∀ a > 0, ∀ y y' : I → L.SubspaceFlag, (∀ i, (y i).In fun X => On S X) →
    (∀ i, (y' i).In fun X => On S X) → locDist v a (K.sum y) (K.sum y') ≤ ε + ∑ i ∈ s, flagDist v a (y i) (y' i) := by
  filter_upwards [eventually_directSum K.supIndep (half_pos e)] with s h v r a p y y' o o'
  have k {y : I → L.SubspaceFlag} (o : ∀ i, (y i).In fun X => On S X) :=
    K.redAt_sup (v := v) (a := a) (fun i => K.on_stack (o i)) s ▸ ((redAt v a).dist_le _ _).trans (h fun i => stack K.gauss (y i))
  have := Finset.sum_le_sum fun i (_ : i ∈ s) => K.locDist_stack_le r p (o i) (o' i)
  simp only [r.locDist_eq p] at this ⊢
  exact (dist_triangle4 ..).trans ((add_le_add_three ((dist_comm ..).trans_le (k o)) (dist_sup_inf_le ..) (k o')).trans (by linarith))

end IndependentSpectators
end GaussianFoundations.Flag
end

-- SlidingFunctions/Packets/Torus.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Set hiding diagonal
open Filter Topology Matrix Polynomial GaussianFoundations.Lie Motives.Induction
open scoped InnerProductSpace

def HasNoRootOfUnityRatio (s : Set ℂ) : Prop := ∀ n > 0, InjOn (· ^ (n : ℕ)) s

theorem eq_of_sums {s t : Multiset ℂ} (h : ∀ k : ℕ, (s.map (· ^ k)).sum = (t.map (· ^ k)).sum) : s = t := by
  have e (s : Multiset ℂ) (k) : Finsupp.linearCombination ℕ (fun z => ⇑(powersHom ℂ z)) s.toFinsupp k = (s.map (· ^ k.toAdd)).sum := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_multiset_map_count]
  exact Multiset.toFinsupp.injective <| ((linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective).restrict_scalars' ℕ <|
    funext fun k => (e s k).trans ((h _).trans (e t k).symm)

section
variable {n : Type} [Fintype n] [DecidableEq n]

instance instCompactSpaceSubtypeMatrixComplexMemSubmonoidUnitaryGroup : CompactSpace (unitaryGroup n ℂ) := isCompact_iff_compactSpace.1 <|
  (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j

theorem exists_simple_weight [Nonempty n] {𝔭 : Submodule ℝ (Matrix n n ℂ)} (sym : ∀ H ∈ 𝔭, IsHermitian H)
    (lie : ∀ X ∈ 𝔭, ∀ Y ∈ 𝔭, Complex.I • (X * Y - Y * X) ∈ 𝔭) (diag : ∀ f, diagonal f ∈ Algebra.adjoin ℂ (𝔭 : Set (Matrix n n ℂ))) :
    ∃ H m j, ∀ i, (sym H m).eigenvalues i = (sym H m).eigenvalues j → i = j := by
  let e := toLpLinAlgEquiv (R := ℂ) (n := n) 2
  obtain ⟨_, ⟨H, m, rfl⟩, μ, has, orth⟩ := exists_highest (𝔭 := 𝔭.map (e.toLinearMap.restrictScalars ℝ))
    (by rintro _ ⟨H, m, rfl⟩; exact isSymmetric_toEuclideanLin_iff.2 (sym H m))
    (by rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩; exact ⟨_, lie X x Y y, by simp⟩)
  have h := sym H m
  obtain ⟨_, ⟨j, rfl⟩, eq⟩ := h.spectrum_eq_image_range ▸ AlgEquiv.spectrum_eq e H ▸ has.mem_spectrum
  refine ⟨H, m, j, fun i same => by_contra fun ne => ?_⟩
  let v := h.eigenvectorBasis
  have mem {i} (k : h.eigenvalues i = h.eigenvalues j) : v i ∈ Module.End.eigenspace (e H) μ :=
    Module.End.mem_eigenspace_iff.2 (by rw [← eq, ← k]; exact congrArg (WithLp.toLp 2) (h.mulVec_eigenvectorBasis i))
  have disj {x y : EuclideanSpace ℂ n} (a : x ∈ Module.End.eigenspace (e H) μ) (b : y ∈ Module.End.eigenspace (e H) μ)
      (o : ⟪y, x⟫_ℂ = 0) (k) : x k = 0 ∨ y k = 0 := by
    have := orth x a y b o (e (diagonal (Pi.single k 1))) ((e.toAlgHom.map_adjoin _).le ⟨_, diag _, rfl⟩)
    simpa [e, PiLp.inner_apply, mulVec_diagonal, Pi.single_apply] using this
  refine v.orthonormal.ne_zero i (PiLp.ext fun k => ?_)
  have a := disj (mem same) (mem rfl) (v.orthonormal.2 (Ne.symm ne)) k
  have b := disj (add_mem (mem same) (mem rfl)) (sub_mem (mem same) (mem rfl))
    (by simp [inner_add_right, inner_sub_left, ne, Ne.symm ne]) k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at b ⊢
  grind only

open scoped Matrix.Norms.L2Operator
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] {ρ : K →* Matrix n n ℂ} (c : Continuous ρ)
  (u : ∀ g, star (ρ g) = ρ g⁻¹)
include c u

theorem mem_adjoin_tangent {g} (h : HasNoRootOfUnityRatio (spectrum ℂ (ρ g))) : ρ g ∈ Algebra.adjoin ℂ (tangent c : Set (Matrix n n ℂ)) := by
  have near := (c.tendsto' 1 1 ρ.map_one).eventually ((eventually_matrixLog_mem_tangent c).and eventually_exp_matrixLog₂)
  obtain ⟨k, ⟨m, e⟩, pos⟩ := (((mapClusterPt_one_atTop_pow g).frequently near).and_eventually (eventually_gt_atTop 0)).exists
  have mem : ρ g ^ k ∈ Algebra.adjoin ℂ (tangent c : Set (Matrix n n ℂ)) := by
    rw [← map_pow, ← e]
    have closed := (Algebra.adjoin ℂ (tangent c : Set (Matrix n n ℂ))).toSubmodule.closed_of_finiteDimensional
    exact NormedSpace.exp_mem (R := ℂ) (s := Algebra.adjoin ℂ _) closed (Algebra.subset_adjoin (m ⟨_, rfl⟩))
  have : IsStarNormal (ρ g) := ⟨u g ▸ (Commute.refl g).inv_left.map ρ⟩
  refine Algebra.adjoin_singleton_le mem ((Algebra.adjoin_singleton_eq_range_aeval ..).ge ⟨Lagrange.interpolate (ρ g).finite_spectrum.toFinset (· ^ k) id, ?_⟩)
  change aeval (ρ g ^ k) _ = _
  rw [← aeval_X_pow (R := ℂ), ← aeval_comp, ← cfc_polynomial _ (ρ g)]
  refine (cfc_congr fun z m => ?_).trans (cfc_id ℂ (ρ g))
  rw [eval_comp, eval_X_pow]
  exact Lagrange.eval_interpolate_at_node (v := (· ^ k)) id (by simpa using h k pos) (by simpa)

theorem exists_simple_root [Nonempty n] (diag : ∀ f, diagonal f ∈ Submodule.span ℂ (ρ '' {g | HasNoRootOfUnityRatio (spectrum ℂ (ρ g))})) :
    ∃ g z, (ρ g).charpoly.roots.count z = 1 := by
  let 𝔭 := (tangent c).comap (DistribSMul.toLinearMap ℝ _ Complex.I)
  have mem {H} : H ∈ 𝔭 ↔ Complex.I • H ∈ tangent c := Iff.rfl
  have sym (H) (m : H ∈ 𝔭) : IsHermitian H := by simpa using! star_of_mem_tangent c u (mem.1 m)
  obtain ⟨H, m, j, simple⟩ := exists_simple_weight sym
    (fun X x Y y => by simpa [mem, smul_sub, smul_smul] using lie_mem_tangent c (mem.1 x) (mem.1 y)) fun f => by
      refine (Submodule.span_le (p := (Algebra.adjoin ℂ (𝔭 : Set (Matrix n n ℂ))).toSubmodule)).2 (image_subset_iff.2 fun g h => ?_) (diag f)
      refine Algebra.adjoin_le (S := Algebra.adjoin ℂ (𝔭 : Set (Matrix n n ℂ))) (fun X x => ?_) (mem_adjoin_tangent c u h)
      have : Complex.I • X ∈ 𝔭 := mem.2 (by simpa [smul_smul] using x)
      exact ((Algebra.adjoin ℂ (𝔭 : Set (Matrix n n ℂ))).toSubmodule.smul_mem_iff Complex.I_ne_zero).1 (Algebra.subset_adjoin this)
  have h := sym H m
  obtain ⟨t, pos, small⟩ := exists_pos_mul_lt Real.pi_pos ‖h.eigenvalues‖
  obtain ⟨g, e⟩ := mem.1 m t
  let f (i) : ℂ := Circle.exp (h.eigenvalues i * t)
  have : (ρ g).charpoly = ∏ i, (X - C (f i)) := by
    have : t • Complex.I • H = Unitary.toUnits h.eigenvectorUnitary * diagonal (fun i => (h.eigenvalues i * t : ℝ) * Complex.I) *
        (Unitary.toUnits h.eigenvectorUnitary)⁻¹.1 := by
      conv_lhs => rw [h.spectral_theorem, ← smul_assoc, ← map_smul, ← diagonal_smul]
      simp only [Unitary.conjStarAlgAut_apply]
      congr 3; ext; simp; ring
    rw [e, this, Matrix.exp_units_conj, charpoly_mul_comm, Units.inv_mul_cancel_left, exp_diagonal, charpoly_diagonal]
    simp [f, Complex.exp_eq_exp_ℂ]
  have inside (i) : h.eigenvalues i * t ∈ Ioo (-Real.pi) Real.pi := abs_lt.1 <| by
    rw [abs_mul, abs_of_pos pos]; exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm h.eigenvalues i) pos.le).trans_lt small
  refine ⟨g, f j, ?_⟩
  rw [this, roots_prod _ _ (this ▸ (charpoly_monic _).ne_zero)]
  simp only [roots_X_sub_C, Multiset.bind_singleton, Multiset.count_map]
  refine Finset.card_eq_one (s := {i | f j = f i}).2 ⟨j, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp, fun i k => simple i ?_⟩⟩
  have := congrArg Complex.arg (Finset.mem_filter.1 k).2
  rw [Circle.arg_exp (inside _).1 (inside _).2.le, Circle.arg_exp (inside _).1 (inside _).2.le] at this
  exact mul_right_cancel₀ pos.ne' this.symm

end

theorem exists_large {G I : Type} [Group G] [Fintype I] [Nonempty I] {n : I → ℕ} {d : ℕ} (pos : ∀ i, 0 < n i)
    (π : G →* ∀ i, unitaryGroup (Fin (n i)) ℂ) {S : Set G} (dense : ∀ g, π g ∈ closure (π '' S))
    (span : Submodule.span ℂ (range fun g i => (π g i).1) = ⊤)
    (h : ∀ g ∈ S, ∃ s : Multiset ℂ, s.card = d ∧ (∀ z ∈ s, ‖z‖ ≤ 1) ∧ HasNoRootOfUnityRatio {z | z ∈ s} ∧
      ∀ k : ℕ, ∑ i, n i * ((π g i).1 ^ k).trace = d * (s.map (· ^ k)).sum) : ∃ i, d ≤ n i := by
  classical
  let K := π.range.topologicalClosure
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have : Nonempty (Σ i, Fin (n i)) := ⟨Classical.arbitrary I, 0, pos _⟩
  let ρ : (∀ i, unitaryGroup (Fin (n i)) ℂ) →* Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℂ :=
    (blockDiagonal'RingHom _ ℂ).toMonoidHom.comp (.piMap fun _ => Submonoid.subtype _)
  have eq (g) : ρ g = blockDiagonal' fun i => (g i).1 := rfl
  have c : Continuous ρ := Continuous.matrix_blockDiagonal' (continuous_pi fun i => (continuous_apply i).subtype_val)
  have total (m : I → ℕ) (g : ∀ i, unitaryGroup (Fin (n i)) ℂ) (k : ℕ) :
      ((∑ i, m i • (g i).1.charpoly.roots).map (· ^ k)).sum = ∑ i, m i * ((g i).1 ^ k).trace :=
    (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ k))) ..).trans (by simp only [map_nsmul]; simp [trace_pow])
  have roots (g) : (ρ g).charpoly.roots = ∑ i, 1 • (g i).1.charpoly.roots := eq_of_sums fun k => by
    rw [total, ← trace_pow, ← map_pow, eq]; simp [trace_blockDiagonal']
  have equal {g : ∀ i, unitaryGroup (Fin (n i)) ℂ} {s : Multiset ℂ} (e : ∀ k : ℕ, ∑ i, n i * ((g i).1 ^ k).trace = d * (s.map (· ^ k)).sum) (z) :
      ∑ i, n i * (g i).1.charpoly.roots.count z = d * s.count z := by
    have := eq_of_sums (t := d • s) fun k => (total n g k).trans (by simp [e, Multiset.map_nsmul, Multiset.sum_nsmul])
    simpa only [Multiset.count_sum', Multiset.count_nsmul] using congr(Multiset.count z $this)
  obtain ⟨g, z, one⟩ := exists_simple_root (ρ := ρ.comp K.subtype) (c.comp continuous_subtype_val) (fun g => blockDiagonal'_conjTranspose _) fun f => by
    set V := Submodule.span ℂ (ρ.comp K.subtype '' {g | HasNoRootOfUnityRatio (spectrum ℂ (ρ.comp K.subtype g))})
    have mem (g) : ρ (π g) ∈ V := by
      refine (V.closed_of_finiteDimensional.preimage c).closure_subset_iff.2 (image_subset_iff.2 fun g m => ?_) (dense g)
      obtain ⟨s, -, -, neat, e⟩ := h g m
      refine Submodule.subset_span ⟨⟨π g, subset_closure ⟨g, rfl⟩⟩, fun k p => (neat k p).mono fun z m => ?_, rfl⟩
      have m : z ∈ (ρ (π g)).charpoly.roots := (mem_roots (charpoly_monic _).ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 m)
      obtain ⟨i, -, m⟩ := Multiset.mem_sum.1 (roots _ ▸ m)
      by_contra no
      have := Finset.sum_eq_zero_iff.1 ((equal e z).trans (by rw [Multiset.count_eq_zero.2 no, mul_zero])) i (by simp)
      exact Multiset.count_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pos i).ne') (Multiset.mem_of_mem_nsmul m)
    have := (Submodule.span_le (p := V.comap (IsLinearMap.mk' (R := ℂ) blockDiagonal' ⟨blockDiagonal'_add, blockDiagonal'_smul⟩))).2
      (range_subset_iff.2 mem) (span.ge (Submodule.mem_top (x := fun i => diagonal fun a => f ⟨i, a⟩)))
    exact blockDiagonal'_diagonal (fun i a => f ⟨i, a⟩) ▸ this
  obtain ⟨⟨_, s⟩, e, rfl⟩ : g.1 ∈ Prod.fst '' ⋂ k : ℕ, {x : (∀ i, unitaryGroup (Fin (n i)) ℂ) × (Fin d → Metric.closedBall (0 : ℂ) 1) |
      ∑ i, n i * ((x.1 i).1 ^ k).trace = d * ∑ j, (x.2 j).1 ^ k} := by
    refine (isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun k => isClosed_eq (by fun_prop) (by fun_prop))).closure_subset_iff.2
      (image_subset_iff.2 fun g m => ?_) (closure_minimal (range_subset_iff.2 dense) isClosed_closure g.2)
    obtain ⟨⟨s⟩, rfl, le, -, e⟩ := h g m
    exact ⟨(π g, fun j => ⟨s[j.1]'j.2, by simpa using le _ (List.getElem_mem _)⟩),
      mem_iInter.2 fun k => (e k).trans (congrArg _ (Fin.sum_univ_fun_getElem s (· ^ k)).symm), rfl⟩
  have e := equal (g := g.1) (s := Finset.univ.1.map fun j => (s j).1) (fun k => (mem_iInter.1 e k).trans (by rw [Multiset.map_map]; rfl)) z
  simp only [MonoidHom.comp_apply, roots, Multiset.count_sum', one_smul, K.subtype_apply] at one
  obtain ⟨i, -, max⟩ := Finset.univ.exists_max_image n Finset.univ_nonempty
  refine ⟨i, (Nat.le_of_dvd (one.ge.trans (Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (pos i))) ⟨_, e⟩).trans ?_⟩
  rw [← mul_one (n i), ← one, Finset.mul_sum]
  exact Finset.sum_le_sum fun j m => Nat.mul_le_mul_right _ (max j m)

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- Integers/Rigidity/IsolatedEmbeddings.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {ι : Type} [Finite ι]

structure Embedding (b : Curve L Z') (c : Curve L Z) extends PartialRankEmbedding b.Alg L where
  const_eq : b.C = c.C
  alg {ι : Type} [Finite ι] {X : L.Sub ι} : b.Alg X → c.Alg (toFun X)
  map_const {ι : Type} [Finite ι] {X : L.Sub ι} : b.C X → toFun X = X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

variable {b : Curve L Z'} {c : Curve L Z} {X : L.Sub ι}

instance : CoeFun (Embedding b c) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι := ⟨fun τ => @PHom.toFun _ _ _ τ.toPHom⟩

theorem exists_embedding (e : b.C = c.C) {A : Z' → L.Sub Unit} (a : ∀ z, c.Alg (A z))
    (s : SameRanks (.id b.C.toClass) (fun p : Equiv.Perm Site × Z' => perm p.1 (b.A p.2)) fun p => perm p.1 (A p.2)) :
    ∃ τ : Embedding b c, ∀ z, τ (b.A z) = A z := by
  obtain ⟨τ, const, gen, out⟩ : ∃ τ : PartialRankEmbedding b.Alg L, (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, b.C X → τ X = X) ∧
      (∀ g z, τ (perm g (b.A z)) = perm g (A z)) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, ¬b.Alg X → τ X = X :=
    ⟨.orElse (P := b.Alg) s.extend fun X => X, fun h => (ite_eq_left (b.alg_of_const h)).trans (s.extend_const h),
      fun g z => (ite_eq_left (by simp)).trans (s.extend_gen (g, z)), fun h => ite_eq_right h⟩
  refine ⟨⟨τ, e, fun h => ?_, const, fun g X => ?_⟩, fun z => by simpa using gen 1 z⟩
  · exact (b.alg_le (τ.closed_preimage b.closed_alg c.closed_alg)
      (fun _ _ _ h => by simp [const h, b.alg_of_const h, c.alg_of_const (e ▸ h)]) (by simp [gen, a]) h).2
  by_cases h : b.Alg X
  · exact b.alg_ext (τ.comp ((perm g).toPartialRankEmbedding _) (by simp)) ((perm g).compPEmb τ)
      (fun X m => show τ (perm g X) = _ by simp [const, m]) (fun k z => show τ (perm g _) = _ by simp [← perm_mul, gen]) h
  · rw [out h, out (by simpa)]

theorem eventually_pure (b : Curve L Z') [MovingDivisors b] [PurePlaces b] : ∀ᶠ y in b.generic, ∃ v s, y.Pure v s := by
  obtain ⟨D, S, m, -, -, p⟩ := b.exists_pure (z := 1) univ_mem
  filter_upwards [p, D.dist_eq 0] with y p e
  by_contra! n
  exact m.ne' (e.trans (integral_eq_zero_of_ae (p.mono fun v h => by simp [h fun ⟨s, _, p⟩ => n v s p])))

namespace Embedding
variable (τ : Embedding b c)
@[simp] alias fgx970_1 := alg
@[simp] alias fgx970_2 := map_const
@[simp] alias fgx970_3 := map_perm

def tr (z : Z) : Embedding b c :=
  ⟨(c.tr z).comp τ.toPartialRankEmbedding fun _ _ _ => τ.alg, τ.const_eq, fun h => c.alg_tr z (τ.alg h),
    fun h => show c.tr z (τ _) = _ by rw [τ.map_const h, c.tr_const (τ.const_eq ▸ h)], fun g X => show c.tr z (τ _) = perm g (c.tr z (τ X)) by simp⟩

@[simp] theorem tr_apply (z) : τ.tr z X = c.tr z (τ X) := rfl

def pull {F : Lin} [Tensor F] (x : c.Valued F) : b.Valued F :=
  x.comp (.ofPEmb τ.toPartialRankEmbedding (fun _ _ _ => b.alg_of_const) fun g X _ => τ.map_perm g X)
    (fun _ _ _ h => show c.C (τ _) by rwa [τ.map_const h, ← τ.const_eq]) fun _ _ _ => τ.alg

@[simp] theorem pull_apply {F : Lin} [Tensor F] (x : c.Valued F) : τ.pull x X = x (τ X) := rfl

theorem eq_tr {τ τ' : Embedding b c} {s} (e : ∀ z, τ' (b.A z) = τ (b.A (z * s))) (h : b.Alg X) : τ' X = τ (b.tr s X) :=
  b.alg_ext τ'.toPartialRankEmbedding (τ.toPartialRankEmbedding.comp (b.tr s) fun _ _ _ => b.alg_tr s) (fun X h => show _ = τ (b.tr s X) by simp [h])
    (fun g z => show _ = τ (b.tr s _) by simp [e]) h

theorem eventually {p : b.Point → Prop} (h : ∀ᶠ y in b.generic, p y) :
    ∀ᶠ y : c.Point in c.generic, ∃ y' : b.Point, p y' ∧ ∀ X : L.Sub Unit, y' X = y (τ X) := by
  obtain ⟨P, a, n, h⟩ := h
  obtain ⟨D, G, l, d, g, one, m⟩ := b.exists_over a n
  obtain ⟨Y, gen, ne⟩ := b.exists_generic D G l d g
  obtain ⟨v, s, pure⟩ := nonempty_of_measure_ne_zero ne
  obtain ⟨y₀, dom, -⟩ := b.exists_point l one gen pure
  have := d.members
  have := g.to_subtype
  filter_upwards [eventually_countable_forall.2 fun X : D.Members => c.eventually_dom (τ.alg (b.alg_of_const (l X.2.2))),
    eventually_countable_forall.2 fun g : G => c.eventually_dom_separable (TopologicalSpace.isSeparable_range
      (τ.continuous (X := fun z => perm g.1 (b.A z)) (by simp) ((perm g.1).continuous.comp b.uniformContinuous.continuous))) (by simp)] with y const code
  have le : y₀.Dom ≤ τ.preimage y.Dom := dom ▸ (τ.closed_preimage b.closed_alg y.closed).span_le.2
    ⟨D.gen_members.ge.trans (Class.gen_le.2 fun X => ⟨b.alg_of_const (l X.2.2), const X⟩), fun p => ⟨by simp, code p.1 _ ⟨p.2, rfl⟩⟩⟩
  exact ⟨{ y₀ with
    emb := y.emb.comp (τ.toPartialRankEmbedding.restrict fun _ _ _ => y₀.alg) fun _ _ _ h => (le h).2
    const _ := τ.const_eq ▸ y.const _
    map_const h := show y (τ _) = _ by rw [τ.map_const h, y.map_const (τ.const_eq ▸ h)]
    map_perm g X := show y (τ _) = perm g (y (τ X)) by simp }, h _ (m.trans dom.ge), fun _ => rfl⟩

end Embedding

theorem isolated (b : Curve L Z') (c : Curve L Z) [MovingDivisors b] [PurePlaces b] [Fibres b] {r : ℝ} (pos : 0 < r) :
    ∃ U : Finset Z', ∃ δ > 0, ∀ τ τ' : Embedding b c, (∀ u ∈ U, dist (τ (b.A u)) (τ' (b.A u)) ≤ δ) →
      ∃ s, dist s 1 < r ∧ ∀ z, τ' (b.A z) = τ (b.A (z * s)) := by
  obtain ⟨U, δ, -, d, near⟩ := b.isolation pos
  refine ⟨U, δ, d, fun τ τ' l => ?_⟩
  have dom (τ : Embedding b c) : ∀ᶠ y in c.generic, ∀ z, y.Dom (τ (b.A z)) := by
    simpa using c.eventually_dom_separable (TopologicalSpace.isSeparable_range (τ.continuous b.alg_code b.continuous)) (by simp)
  obtain ⟨y, m, m', ⟨y₁, ⟨v, s, p⟩, e⟩, y₂, near, e'⟩ :=
    ((dom τ).and ((dom τ').and ((τ.eventually (eventually_pure b)).and (τ'.eventually near)))).exists
  obtain ⟨s', p', l⟩ := near v s⁻¹ 1 (by simpa [p _, e, e', y.dist_val v (m _) (m' _)])
  refine ⟨s'⁻¹ * s, by rw [← dist_mul_left s', dist_comm]; simpa using l, fun z => ?_⟩
  rw [← dist_eq_zero, ← y.dist_val v (m' _) (m _), ← e, ← e', ← mul_assoc, ← p, p']; simp

end GaussianFoundations.Integers.Rigid
end
end

-- Integers/Rigidity/FlowEquivariance.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Rigid.Embedding
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {b : Curve L .line} {c : Curve L Z} {ι : Type} [Finite ι]

def Respects (τ : Embedding b c) (z : Z) (s : ℝ) : Prop := ∀ t, c.tr z (τ (b.A t)) = τ (b.A (t * line.real s))

namespace Respects
variable {τ : Embedding b c} {z z' : Z} {s s' : ℝ} (h : τ.Respects z s)
include h

theorem apply {X : L.Sub ι} (a : b.Alg X) : c.tr z (τ X) = τ (b.tr (line.real s) X) := eq_tr (τ' := τ.tr z) h a

theorem mul (h' : τ.Respects z' s') : τ.Respects (z * z') (s + s') := fun t => by rw [← c.tr_tr, h, h', line.real_add, mul_assoc]

theorem pow : ∀ n : ℕ, τ.Respects (z ^ n) (n * s)
  | 0 => by simp [Respects]
  | n + 1 => by simpa [pow_succ, add_mul] using (pow n).mul h

theorem unique (h' : τ.Respects z s') : s = s' := by
  simpa using congrArg line.pos (b.injective ((τ.eq_iff (b.alg_code _) (b.alg_code _)).1 ((h 1).symm.trans (h' 1))))

end Respects

variable [MovingDivisors b] [PurePlaces b] [Fibres b] (τ : Embedding b c)

theorem eventually_respects {r : ℝ} (pos : 0 < r) : ∀ᶠ z in 𝓝 1, ∃ s, |s| < r ∧ τ.Respects z s := by
  obtain ⟨U, δ, d, h⟩ := isolated b c pos
  filter_upwards [U.eventually_all.2 fun u _ => (c.continuous_tr (τ (b.A u))).tendsto 1 (Metric.closedBall_mem_nhds _ d)] with z l
  obtain ⟨s, l, e⟩ := h τ (τ.tr z) (by simpa [dist_comm] using l)
  exact ⟨line.pos s, by simpa [line.dist_eq] using l, e⟩

theorem exists_speed : (∃ a, ∀ ξ, τ.Respects (Z.real ξ) (ξ * a)) ∧ ∀ᶠ g in 𝓝 1, Z.pos g = 0 → τ.Respects g 0 := by
  have near r := τ.eventually_respects (r := r)
  constructor
  · have small r pos := (Z.continuous_real.tendsto' 0 1 Z.real_zero).eventually (near r pos)
    have ex ξ : ∃ s, τ.Respects (Z.real ξ) s := by
      obtain ⟨n, ⟨s, -, h⟩, ne⟩ := (((tendsto_const_div_atTop_nhds_zero_nat ξ).eventually (small 1 one_pos)).and (eventually_ne_atTop 0)).exists
      exact ⟨_, by simpa only [← Z.real_nat_mul, mul_div_cancel₀ ξ (Nat.cast_ne_zero.2 ne)] using h.pow n⟩
    choose f h using ex
    let F : ℝ →+ ℝ := .mk' f fun s t => (h _).unique (Z.real_add s t ▸ (h s).mul (h t))
    have k : Continuous F := continuous_of_tendsto_nhds_zero F <| Metric.tendsto_nhds.2 fun r pos =>
      (small r pos).mono fun ξ ⟨s, l, e⟩ => by simpa [F, (h ξ).unique e]
    exact ⟨f 1, fun ξ => (show f ξ = ξ * f 1 by simpa [F] using map_real_smul F k ξ 1) ▸ h ξ⟩
  · filter_upwards [near 1 one_pos] with g ⟨s, _, h⟩ p
    obtain rfl | ne := eq_or_ne s 0
    · exact h
    obtain ⟨n, ⟨_, l, e⟩, one⟩ := (((mapClusterPt_one_atTop_pow (⟨g, p⟩ : Z.ker)).frequently
      ((continuous_subtype_val.tendsto 1).eventually (near _ (abs_pos.2 ne)))).and_eventually (eventually_ge_atTop 1)).exists
    rw [← (h.pow n).unique e, abs_mul, Nat.abs_cast] at l
    exact absurd (le_mul_of_one_le_left (abs_nonneg s) (Nat.one_le_cast.2 one)) l.not_ge

end GaussianFoundations.Integers.Rigid.Embedding
end
end

-- Integers/Rigidity/PrimesPreserved.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Rigid
open Filter Topology GaussianFoundations.Flow Places Subgroup
variable {L F : Lin} [World L] [Sheaves L] [Places L] [Tensor F] {Z : Flow} {b : Curve L .line} {c : Curve L Z}

structure PrimePoints (b : Curve L .line) : Prop where
  out {F : Lin} [Tensor F] (x x' : b.Valued F) {u} : (∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), b.C X → x X = x' X) → 0 < line.pos u →
    b.periods x = zpowers u → b.periods x' = zpowers u → (∃ p : Nat.Primes, line.pos u = Real.log p) ∧ ∃ s s', b.Meet x s x' s'

theorem log_pos (p : Nat.Primes) : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt)

def Moves (x : b.Valued F) : Prop := x (b.A (line.real 1)) ≠ x (b.A 1)

theorem PrimePoints.exists_prime (P : PrimePoints b) {x : b.Valued F} (ne : Moves x) {t} (pos : 0 < t) (m : line.real t ∈ b.periods x) :
    ∃ (q : Nat.Primes) (k : ℕ), b.periods x = zpowers (line.real (Real.log q)) ∧ Real.exp t = (q.1 ^ k : ℕ) := by
  obtain ⟨ℓ, n, e⟩ : ∃ ℓ ≥ 0, b.periods x = zpowers (line.real ℓ) := by
    let U := (toAddSubgroup' ((b.periods x).comap line.realHom))
    obtain d | cyc := U.dense_or_cyclic
    · exact (ne (by simpa using (b.mem_periods (u := line.real 1)).1 (((b.isClosed_periods x).preimage line.continuous_real).closure_subset (d 1)) _ (b.alg_code 1))).elim
    obtain ⟨a, ea⟩ := U.isAddCyclic_iff_exists_zmultiples_eq.mp cyc
    have e := ea.symm
    rw [← zmultiples_abs] at e
    exact ⟨|a|, abs_nonneg a, Subgroup.ext fun z => SetLike.ext_iff.1 e (line.pos z)⟩
  obtain ⟨k, h⟩ := mem_zpowers_iff.1 (e ▸ m)
  obtain rfl : k * ℓ = t := by simpa using congrArg line.pos h
  lift k to ℕ using Int.cast_nonneg_iff.1 (pos_of_mul_pos_left pos n).le
  obtain ⟨q, rfl : ℓ = _⟩ := (P.out x x (u := line.real ℓ) (by simp) (pos_of_mul_pos_right pos (by simp)) e e).1
  exact ⟨q, k, e, by simp [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 q.2.pos)]⟩

def PrimePlaces (τ τ' : Embedding b c) : Prop := ∀ᶠ p : Nat.Primes in cofinite,
  ∃ v : c.Periodic, Z.pos v.period = Real.log p ∧ Moves (τ.pull (c.place v.place)) ∧ Moves (τ'.pull (c.place v.place))

namespace Embedding
variable [MovingDivisors b] [PurePlaces b] [Fibres b] (τ : Embedding b c)

theorem exists_period : ∃ a > 0, ∀ v, ∀ u ∈ c.stab v, line.real (Z.pos u * a) ∈ b.periods (τ.pull (c.place v)) := by
  obtain ⟨⟨a, speed⟩, near⟩ := τ.exists_speed
  have ne : a ≠ 0 := by
    rintro rfl
    have k : b.C (τ (b.A 1)) := τ.const_eq ▸ const_of_fixed (by simp) fun ξ => by simpa using speed ξ 1
    exact (b.gap_le 1 k).not_gt (by simpa [← τ.dist_eq (b.alg_code 1) (b.alg_of_const k), k] using b.gap_pos)
  let H : Subgroup Z.ker :=
    { carrier := {g | τ.Respects g 0}
      one_mem' := by simp [Respects]
      mul_mem' h k := by simpa using Respects.mul h k
      inv_mem' {g} h t := by simpa using (let hCongr1 := (h t).symm; congr(c.tr g.1⁻¹ ($hCongr1))) }
  have := H.quotient_finite_of_isOpen (H.isOpen_of_mem_nhds (((continuous_subtype_val.tendsto 1).eventually near).mono fun g h => h g.2))
  refine ⟨|H.index.factorial * a|, by positivity, fun v u m => ?_⟩
  have r : τ.Respects (Z.phase u ^ H.index.factorial) 0 :=
    H.pow_mem_of_index_ne_zero_of_dvd H.index_ne_zero_of_finite ⟨_, Z.pos_phase u⟩ fun _ => Nat.dvd_factorial
  replace r := ((speed (Z.pos u)).pow H.index.factorial).mul r
  rw [← Commute.mul_pow (Z.real_comm ..), Z.real_mul_phase, add_zero, mul_left_comm] at r
  have k : line.real (Z.pos u * (H.index.factorial * a)) ∈ b.periods (τ.pull (c.place v)) := fun _ _ B h => by
    simpa [← r.apply h] using c.mem_stab.1 (pow_mem m _) _ (τ.alg h)
  obtain e | e := abs_choice (H.index.factorial * a) <;> simpa only [e, mul_neg, line.real_neg, inv_mem_iff]

theorem periods_pull (P : PrimePoints b) {i} (V : PrimePlaces τ i) {p : Nat.Primes} {v : c.Periodic} (e : Z.pos v.period = Real.log p)
    (ne : Moves (τ.pull (c.place v.place))) : b.periods (τ.pull (c.place v.place)) = zpowers (line.real (Real.log p)) := by
  obtain ⟨a, pos, h⟩ := τ.exists_period
  have key {p : Nat.Primes} {v : c.Periodic} (e : Z.pos v.period = Real.log p) ne :=
    Real.rpow_def_of_pos (Nat.cast_pos.2 p.2.pos) a ▸ P.exists_prime ne (mul_pos (log_pos p) pos) (e ▸ h v.place _ (v.stab_eq.ge (mem_zpowers _)))
  obtain ⟨n, rfl⟩ := exists_nat_of_rpow (V.mono fun p ⟨_, e, ne, _⟩ => let ⟨_, _, _, h⟩ := key e ne; ⟨_, h⟩)
  obtain ⟨q, k, r, h⟩ := key e ne
  replace h : p.1 ^ n = q.1 ^ k := mod_cast h
  rwa [(Nat.prime_dvd_prime_iff_eq p.2 q.2).1 (p.2.dvd_of_dvd_pow (h ▸ dvd_pow_self _ (Nat.cast_pos.1 pos).ne'))]

theorem exists_angle (P : PrimePoints b) {i} (V : PrimePlaces τ i) : ∀ᶠ p : Nat.Primes in cofinite,
    ∃ v : c.Periodic, Z.pos v.period = Real.log p ∧ ∀ t t', ∃ ξ, |ξ| ≤ Real.log p / 2 ∧
      ∀ B : L.Sub Unit, b.Alg B → val v.place (τ (b.tr (line.real t) B)) = val v.place (i (b.tr (line.real (ξ + t')) B)) := by
  filter_upwards [V] with p ⟨v, e, m, m'⟩
  have per := i.periods_pull P (V.mono fun _ => .imp fun _ => .imp_right And.symm) e m'
  obtain ⟨s, s', h⟩ := (P.out _ _ (by simp +contextual) (log_pos p) (τ.periods_pull P V e m) per).2
  refine ⟨v, e, fun t t' => ?_⟩
  obtain ⟨n, l, -⟩ := existsUnique_add_zsmul_mem_Ico (log_pos p) (t - line.pos s + line.pos s' - t') (-(Real.log p / 2))
  refine ⟨_, abs_le.2 ⟨l.1, by linarith [l.2]⟩, fun B a => ?_⟩
  have := (h _ (b.alg_tr (line.real t * s⁻¹) a)).trans (b.mem_periods.1 (per.ge (zpow_mem_zpowers _ n)) _ (by simpa)).symm
  simp only [pull_apply, c.place_apply, b.tr_tr, inv_mul_cancel_right] at this
  rw [this]; congr 5; apply Flow.line.ext; simp; ring

end Embedding
end GaussianFoundations.Integers.Rigid
end
end

-- Integers/Rigidity/WeightedPrimeCount.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Rigid
open Filter Topology GaussianFoundations.Flow Places MeasureTheory Orbits
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {b : Curve L .line} {c : Curve L Z}

def drops (v : c.Periodic) (X Y : L.Sub Unit) (δ : ℝ) : Set Z :=
  domain v.period ∩ {z | dist (val v.place (c.tr z X)) (val v.place (c.tr z Y)) + δ ≤ dist X Y}

def RarelyDrops (c : Curve L Z) (X Y : L.Sub Unit) : Prop := ∀ δ > 0, ∀ᶠ C in atTop, ∀ s ≥ C, ∀ s' ≥ C,
  ∀ {α : Type} (v : α → c.Periodic), (Pairwise fun i j => ¬v i ≈ v j) →
    ∑' i, volume (drops (v i) (c.tr (Z.real s) X) (c.tr (Z.real s') Y) δ) ≤ .ofReal (C * (Real.exp s + Real.exp s'))

private theorem not_forall_le_tsum_of_tsum_le_exp {S : Set Nat.Primes} (s : S ∈ cofinite) {m : S → ℤ → ℝ≥0∞} {r C : ℝ} {V : ℝ≥0∞} (pos : 0 < r) (ne : V ≠ 0)
    (few : ∀ n : ℤ, ∑' p, m p n ≤ .ofReal (C * Real.exp |n * r|)) : ¬∀ p : S, V ≤ ∑' n : {n : ℤ | |n * r| ≤ Real.log p.1 / 2 + r}, m p n := by
  intro many
  let w (n : ℤ) := ENNReal.ofReal (Real.exp (2 * r - 2 * |n * r|))
  have l (p : S) : .ofReal (1 / p.1) * V ≤ ∑' n, w n * m p n := by
    grw [many p, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_comp_le_tsum_of_injective (β := ℤ) Subtype.val_injective]
    refine ENNReal.tsum_le_tsum fun n => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    refine Real.le_exp_of_log_le ?_
    rw [one_div, Real.log_inv]; linarith [n.2.out]
  have g : Summable fun n : ℤ => Real.exp (-|n * r|) := by
    apply Summable.of_nat_of_neg <;> simpa [abs_of_pos pos] using Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 pos)
  have : (∑' p : S, .ofReal (1 / p.1)) * V < ∞ := by
    grw [← ENNReal.tsum_mul_right, ENNReal.tsum_le_tsum l, ENNReal.tsum_comm]
    refine (ENNReal.tsum_le_tsum fun n => ?_).trans_lt (g.mul_left (C * Real.exp (2 * r))).tsum_ofReal_lt_top
    grw [ENNReal.tsum_mul_left, few, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf; rfl
  have := ENNReal.summable_toReal (ENNReal.lt_top_of_mul_ne_top_left this.ne ne).ne
  exact Nat.Primes.not_summable_one_div (summable_subtype_and_compl (s := S) |>.1 ⟨by simpa using this, (mem_cofinite.1 s).summable fun p => 1 / (p : ℝ)⟩)

theorem Embedding.exists_translation [MovingDivisors b] [PurePlaces b] [Fibres b] (τ i : Embedding b c) (P : PrimePoints b) (V : PrimePlaces τ i)
    (incl : ∀ z, i.Respects z (Z.pos z)) (few : ∀ u, RarelyDrops c (τ (b.A u)) (i (b.A u))) : ∃ s, ∀ t, τ (b.A t) = i (b.A (t * s)) := by
  by_contra no
  obtain ⟨U, δ, d, iso⟩ := isolated b c one_pos
  have far ξ : ∃ u ∈ U, δ < dist (τ (b.A u)) (c.tr (Z.real ξ) (i (b.A u))) := by
    by_contra! h
    obtain ⟨s, -, e⟩ := iso (i.tr (Z.real ξ)) τ (by simpa [dist_comm] using h)
    exact no ⟨s * line.real ξ, by simp [e, incl _ _, mul_assoc]⟩
  choose u mem far using far
  obtain ⟨r, pos, slow⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (U.eventually_all.2 fun u _ =>
    Metric.tendsto_nhds.1 (((c.continuous_tr (i (b.A u))).comp Z.continuous_real).tendsto 0) _ (half_pos d))
  obtain ⟨C, C₀, few⟩ := ((eventually_ge_atTop 0).and (U.eventually_all.2 fun u _ => few u _ (half_pos d))).exists
  obtain ⟨S, large, h⟩ := ((τ.exists_angle P V).and ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite))).eventually_ge_atTop (2 * (C + r + 2)))).exists_mem
  choose v len angle using fun p : S => (h p p.2).1
  have ne : Pairwise fun p q => ¬v p ≈ v q := fun p q => mt fun e => by
    have : Z.pos _ = Z.pos _ := (isConj_iff_eq (α := Multiplicative ℝ)).1 (Z.posHom.map_isConj (Curve.Periodic.isConj e))
    exact Subtype.ext (Subtype.ext (by simpa [len, Real.exp_log, p.1.2.pos, q.1.2.pos] using congrArg Real.exp this))
  let s (n : ℤ) := C + max 0 (-(n * r))
  refine not_forall_le_tsum_of_tsum_le_exp large (C := C * (2 * Real.exp C)) pos (Measure.measure_pos_of_mem_nhds volume (τ.eventually_respects one_pos |>.and
    (Metric.tendsto_nhds.1 (Z.continuous_pos.tendsto 1) 1 one_pos))).ne'
    (fun n => (few _ (mem (n * r)) (s n) (by grind) (n * r + s n) (by grind) v ne).trans ?_) fun p => ?_
  · rw [mul_assoc, mul_assoc, ← Real.exp_add, two_mul]; gcongr ENNReal.ofReal (C * (Real.exp ?_ + Real.exp ?_)) <;> grind
  refine le_trans (measure_mono ?_) ((measure_biUnion_le _ (Set.to_countable _) fun n => (Z.real (Real.log p.1 - 1 - s n) * ·) ⁻¹'
    drops (v p) (c.tr (Z.real (s n)) (τ (b.A (u (n * r))))) (c.tr (Z.real (n * r + s n)) (i (b.A (u (n * r))))) (δ / 2)).trans_eq
    (tsum_congr fun _ => measure_preimage_mul ..))
  rintro z ⟨⟨_, -, resp⟩, near⟩
  obtain ⟨a, speed⟩ := τ.exists_speed.1
  replace resp := (speed (Real.log p.1 - 1)).mul resp
  set x := Z.real (Real.log p.1 - 1) * z
  obtain ⟨ξ, small, e⟩ : ∃ ξ, |ξ| ≤ Real.log p.1 / 2 ∧
      ∀ u, val (v p).place (c.tr x (τ (b.A u))) = val (v p).place (c.tr (Z.real ξ * x) (i (b.A u))) := by
    simp only [resp _, incl _ _, Z.pos_mul (Z.real _) x, Z.pos_real, ← b.tr_code]
    exact (angle p _ _).imp fun _ h => ⟨h.1, fun u => h.2 _ (b.alg_code u)⟩
  obtain ⟨n, ⟨l, l'⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico pos ξ 0
  simp only [zsmul_eq_mul, Z.pos_one, Real.dist_0_eq_abs] at l l' near
  have big : _ ≤ Real.log p.1 := (h p p.2).2
  refine Set.mem_biUnion (x := n) (show |n * r| ≤ Real.log p.1 / 2 + r from abs_le.2 (by constructor <;> linarith [abs_le.1 small])) ⟨?_, show dist _ _ + _ ≤ _ from ?_⟩
  · simp only [domain, Set.mem_preimage, Z.pos_mul, Z.pos_real, len, Set.mem_Ico, s]; clear * - l l' near big small C₀; grind
  have shift : Z.real (s n) * (Z.real (Real.log p.1 - 1 - s n) * z) = x := by simp [x, ← mul_assoc, ← Z.real_add]
  have k := @slow (ξ - n * r) (by simpa [abs_of_nonneg l] using l'.le) _ (mem (n * r))
  rw [Z.real_add (n * r), ← c.tr_tr (Z.real (n * r)), PartialRankEmbedding.dist_eq _ (by simp) (by simp), c.tr_tr, c.tr_tr, shift, e]
  grw [Spec.dist_le, c.tr_tr, c.dist_tr, ← div_eq_mul_inv, mul_div_mul_right_eq_div, ← Z.real_sub]
  simp only [Function.comp, Z.real_zero, c.tr_one] at k
  linarith [far (n * r)]

end GaussianFoundations.Integers.Rigid
end
end

-- Motives/Reductions/Means.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι κ : Type} [Finite ι] [Finite κ] (D : PrimeDivisors L Nat.Primes)
  (p : Nat.Primes) {Δ a : ℝ} {v : L.Place} {F : L.Sheaf ι}

theorem RegularPlace.imAt_sheaf_product (r : RegularPlace v) (q : 0 < a) {Y : L.Sub κ} (y : Bdl Y) (h : Sheaf.Apart (sheaf Y) F) :
    imAt v a (Sheaves.product (sheaf Y) F) = (redAt v a Y).tens (imAt v a F) := by
  obtain ⟨S, f, o⟩ := h.symm
  refine eq_of_le_of_rk_le (((imAt v a).mono (product_le_tens ..)).trans ((Lax.inf_le ..).trans_eq (by simp [tens, y]))) (le_of_mul_le_mul_left ?_ q)
  rw [r.rk_imAt q, lenTo_sheaf_product y h, ← r.rk_imAt q, ← tens_comm, rk_reindex, rk_tens_redAt (on_imAt f) (sat_sheaf y ▸ Lies.on_sat o)]; linarith

theorem RegularPlace.imAt_inf_sheaf (r : RegularPlace v) (q : 0 < a) {Q : L.Sub Unit} (y : Bdl Q) (h : Sheaf.Apart (sheaf Q) F) :
    imAt v a (F ⊓ (sheaf Q).pow ι) = imAt v a F ⊓ (redAt v a Q).pow ι := by
  rw [← sheaf_smul h, Sheaf.smul_def, Lax.map_reindex, r.imAt_sheaf_product q y h]; apply GaussianFoundations.Lin.Sub.ext; intro; simp [and_comm]

variable (q : 0 < Δ) (F)
include q

theorem ae_rk_imAt : ∀ᵐ v ∂placesOver D p, rk (imAt v (Δ * D.ord p v) F) = lenTo F v (Δ * D.ord p v) / (Δ * D.ord p v) :=
  (ae_liesOver D p).mono fun _ o => by rw [← o.regular.rk_imAt (mul_pos q o.pos), mul_div_cancel_left₀ _ (mul_pos q o.pos).ne']

theorem integrable_rk_imAt : Integrable (fun v => rk (imAt v (Δ * D.ord p v) F)) (placesOver D p) :=
  have m := (measurable_order (D.div p)).const_mul Δ
  .of_mem_Icc 0 (Nat.card ι) ⟨_, (Measurable.lenTo measurable_id m).div m, ae_rk_imAt D p F q⟩ (.of_forall fun _ => ⟨rk_nonneg _, rk_le_card _⟩)

theorem integral_rk_imAt : Δ * ∫ v, rk (imAt v (Δ * D.ord p v) F) ∂placesOver D p = len F ((ideal (Δ • D.div p)).pow ι) := by
  rw [integral_congr_ae (ae_rk_imAt D p F q), Integers.integral_placesOver, ← integral_const_mul, ← lenMod_order (smul_div_nonneg q.le (D.div_nonneg p))]
  refine integral_congr_ae ((order_smul (D.div_nonneg p) q.le).mono fun v e => ?_)
  simp only [e, PrimeDivisors.ord]
  by_cases z : order (D.div p) v = 0
  · simp [z]
  · field_simp

def Global : Families fun v : L.Place => Loc v (Δ * D.ord p v) where
  Mem {ι} _ Z := ∃ F, (ideal (Δ • D.div p)).pow ι ≤ F ∧ ∀ᵐ v ∂placesOver D p, Z v = imAt v _ F
  top := ⟨⊤, by simp⟩
  inf := fun ⟨F, l, e⟩ ⟨G, l', e'⟩ => ⟨F ⊓ G, le_inf l l', by
    filter_upwards [e, e', ae_liesOver D p] with v e e' o
    rw [e, e', o.regular.imAt_inf (mul_pos q o.pos) (o.smul q.le) le_rfl F l']⟩
  map {_ _ _ _ f _} := fun ⟨F, _, e⟩ => ⟨F.map f ⊔ _, le_sup_right, by
    filter_upwards [e, ae_liesOver D p] with v e o
    have k := mul_pos q o.pos
    simp [e, o.regular.imAt_ideal k (o.smul q.le), twistAt_eq_bot k]⟩
  comap {_ _ _ _ f _} := fun ⟨F, l, e⟩ => ⟨F.comap f, (pow_le_comap _ f).trans (comap_mono f l), by
    filter_upwards [e, ae_liesOver D p] with v e o
    rw [e, o.regular.imAt_comap (mul_pos q o.pos) (o.smul q.le) le_rfl f l]⟩

theorem global_imAt : Global D p q fun v => imAt v _ F := ⟨F ⊔ _, le_sup_right, (ae_liesOver D p).mono fun v o => by
  have k := mul_pos q o.pos
  simp [o.regular.imAt_ideal k (o.smul q.le), twistAt_eq_bot k]⟩

theorem global_twistAt {t : ℝ} (h : 0 ≤ t) : Global D p q fun v => twistAt v _ (t * D.ord p v) :=
  (global_imAt D p (ideal (t • D.div p)) q).imp fun _ e => ⟨e.1, by
    filter_upwards [e.2, ae_liesOver D p] with v e o using o.regular.imAt_ideal (mul_pos q o.pos) (o.smul h) ▸ e⟩

variable {D p q} in
theorem Global.integrable_rk {Z : ∀ v : L.Place, (Loc v (Δ * D.ord p v)).Sub ι} : Global D p q Z → Integrable (fun v => rk (Z v)) (placesOver D p) :=
  fun ⟨F, _, e⟩ => (integrable_rk_imAt D p F q).congr (e.mono fun _ e => congrArg rk e.symm)

end GaussianFoundations.Motives
end
end

