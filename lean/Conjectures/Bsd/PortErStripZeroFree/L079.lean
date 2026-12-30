import Conjectures.Bsd.PortErStripZeroFree.L057
import Conjectures.Bsd.PortErStripZeroFree.L072

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/ExplicitFormula/Mollifiers.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function Metric
open scoped Pointwise
variable {Z : Flow} {𝓔 : Energy Z} {A B β : Z → ℝ} {c : ℝ}

def half (z : Z) : ℝ := Real.exp (Z.pos z / 2)

theorem half_pos' (z : Z) : 0 < half z := Real.exp_pos _
@[simp] theorem half_ne (z : Z) : half z ≠ 0 := (half_pos' z).ne'
@[simp] theorem half_one : half (1 : Z) = 1 := by simp [half]
@[simp] theorem half_mul (y z : Z) : half (y * z) = half y * half z := by simp [half, add_div, Real.exp_add]
@[simp] theorem half_inv (z : Z) : half z⁻¹ = (half z)⁻¹ := by simp [half, neg_div, Real.exp_neg]
theorem half_sq (z : Z) : half z ^ 2 = Z.exp z := by simp [half, Flow.exp, sq, ← Real.exp_add]
theorem continuous_half : Continuous (half (Z := Z)) := by unfold half; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)
theorem continuous_half_inv : Continuous fun z : Z => (half z)⁻¹ := continuous_half.inv₀ half_ne

theorem halfMass_eq (p : 0 ≤ A) : halfMass A = ∫ z, half z * A z := by simp only [halfMass, half, fun z => abs_of_nonneg (p z)]

def move (p : Z × Z) (A : Z → ℝ) (z : Z) : ℝ := (half (p.1 * p.2))⁻¹ * A (p.1⁻¹ * z * p.2⁻¹)

theorem sqrt_smul (a : 𝓔.Fin A) (p : 0 ≤ c) : √(𝓔.E (c • A)) = c * √(𝓔.E A) := by
  rw [(𝓔.smul a p).2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq p]

theorem fin_sum {ι : Type*} (s : Finset ι) {A : ι → Z → ℝ} (h : ∀ i, 𝓔.Fin (A i)) :
    𝓔.Fin (∑ i ∈ s, A i) ∧ √(𝓔.E (∑ i ∈ s, A i)) ≤ ∑ i ∈ s, √(𝓔.E (A i)) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Energy.Tame.zero.1, by simp⟩
  | cons i s _ k => simp only [Finset.sum_cons]; exact (𝓔.add (h i) k.1).imp_right fun l => by linarith

theorem fin_move (a : 𝓔.Fin A) (p) : 𝓔.Fin (move p A) ∧ 𝓔.E (move p A) = 𝓔.E A := by
  have h1 := 𝓔.transpose a
  have h2 := 𝓔.shift p.1⁻¹ h1.1
  have h3 := 𝓔.transpose h2.1
  have h4 := 𝓔.shift p.2 h3.1
  have h := 𝓔.smul h4.1 (div_pos (half_pos' p.1) (half_pos' p.2)).le
  have e : move p A = (half p.1 / half p.2) • shift p.2 (transpose (shift p.1⁻¹ (transpose A))) := by
    ext z; have := half_pos' z; have := half_pos' p.1
    simp [move, shift, transpose, ← half_sq, mul_assoc]; field_simp
  rw [← e, h4.2, h3.2, h2.2, h1.2] at h
  have := half_pos' p.1; have := half_pos' p.2
  exact ⟨h.1, h.2.trans (by simp only [← half_sq, half_inv]; field_simp)⟩

theorem continuous_move (a : Integrable A) : Continuous fun p : (Z × Z) × Z × Z => ∫ z, |move p.1 A z - move p.2 A z| := by
  have m (p : Z × Z) : MeasurePreserving fun z => p.1⁻¹ * z * p.2⁻¹ := (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _)
  let F (p : Z × Z) := (half (p.1 * p.2))⁻¹ • Lp.compMeasurePreserving _ (m p) (a.toL1 A)
  have c : Continuous F := (continuous_half_inv.comp continuous_mul).smul <| Continuous.compMeasurePreservingLp (f := fun _ => a.toL1 A)
    (g := ContinuousMap.curry ⟨fun p : (Z × Z) × Z => p.1.1⁻¹ * p.2 * p.1.2⁻¹, by fun_prop⟩) continuous_const (map_continuous _) m ENNReal.one_ne_top
  have e (p) : F p =ᵐ[volume] move p A := (Lp.coeFn_smul _ _).trans
    (((Lp.coeFn_compMeasurePreserving _ (m p)).trans ((m p).quasiMeasurePreserving.ae_eq_comp a.coeFn_toL1)).const_smul (half (p.1 * p.2))⁻¹)
  refine (c.fst'.dist c.snd').congr fun p => ?_
  rw [L1.dist_eq_integral_dist]
  exact integral_congr_ae ((e p.1).comp₂ dist (e p.2))

theorem closed (b : IsOpenProfile B) {K : Set Z} (k : IsCompact K) (r : ℝ)
    (h : ∀ ε > 0, ∃ A, 𝓔.Fin A ∧ 𝓔.E A ≤ c ∧ (∀ z, A z ≤ K.indicator 1 z * r) ∧ ∫ z, |A z - B z| ≤ ε) : 𝓔.Fin B ∧ 𝓔.E B ≤ c := by
  choose A f e l n using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  obtain ⟨M, t, -, one⟩ := 𝓔.exists_one_le k isOpen_univ (subset_univ _)
  refine 𝓔.lsc b (𝓔.profile (t.smul (abs_nonneg r)).1) (fun n => ⟨f n, e n, fun z => (l n z).trans ?_⟩)
    (squeeze_zero (fun _ => by positivity) n tendsto_one_div_add_atTop_nhds_zero_nat)
  by_cases m : z ∈ K
  · simpa [m] using (le_abs_self r).trans (le_mul_of_one_le_right (abs_nonneg r) (one z m))
  · simpa [m] using mul_nonneg (abs_nonneg r) (t.nonneg z)

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {u : X → ℝ} {p q : X → Z × Z} {K : Set (Z × Z)}

theorem move_le (a : IsBdd A) (k : IsCompact K) : ∃ L r, IsCompact L ∧ ∀ p ∈ K, ∀ z, |move p A z| ≤ L.indicator 1 z * r := by
  obtain ⟨r, h⟩ := a.bdd
  obtain ⟨s, l⟩ := k.exists_bound_of_continuousOn (continuous_half_inv.comp continuous_mul).continuousOn
  refine ⟨(fun x : (Z × Z) × Z => x.1.1 * x.2 * x.1.2) '' K ×ˢ tsupport A, s * r, (k.prod a.compact).image (by fun_prop), fun p m z => ?_⟩
  classical
  rw [indicator_apply]
  split_ifs with n
  · exact (norm_mul_le_of_le (l p m) (h _)).trans_eq (one_mul _).symm
  · rw [move, image_eq_zero_of_notMem_tsupport (f := A) fun h => n ⟨(p, _), ⟨m, h⟩, by group⟩]; simp

theorem average_dist (a : IsBdd A) (k : IsCompact K) (i : Integrable u μ) (n : ∀ x, 0 ≤ u x) (mp : Measurable p) (mq : Measurable q)
    (hp : ∀ x, u x ≠ 0 → p x ∈ K) (hq : ∀ x, u x ≠ 0 → q x ∈ K) :
    ∫ z, |∫ x, u x * move (p x) A z ∂μ - ∫ x, u x * move (q x) A z ∂μ| ≤ ∫ x, u x * (∫ z, |move (p x) A z - move (q x) A z|) ∂μ := by
  obtain ⟨L, r, l, b⟩ := move_le a k
  have j {p : X → Z × Z} (m : Measurable p) (h : ∀ x, u x ≠ 0 → p x ∈ K) : Integrable (fun y : Z × X => u y.2 * move (p y.2) A y.1) (volume.prod μ) := by
    have := a.measurable
    refine ((((integrable_indicator_iff l.measurableSet).2 (integrableOn_const (C := (1 : ℝ)) l.measure_ne_top)).mul_const r).mul_prod i).mono'
      (i.1.comp_snd.mul (Measurable.aestronglyMeasurable (by unfold move; (have mathRule0 := @GaussianFoundations.Zeros.Formula.continuous_half; fun_prop)))) (.of_forall fun y => ?_)
    by_cases e : u y.2 = 0
    · simp [e]
    rw [mul_comm]; exact norm_mul_le_of_le (b _ (h _ e) _) (abs_of_nonneg (n _)).le
  have d := (j mp hp).sub (j mq hq)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) d.integral_norm_prod_left ?_).trans_eq ?_
  · filter_upwards [(j mp hp).prod_right_ae, (j mq hq).prod_right_ae] with z f g
    rw [← integral_sub f g]; exact abs_integral_le_integral_abs
  · rw [integral_integral_swap (by exact d.norm)]; simp [← mul_sub, abs_of_nonneg (n _), integral_const_mul]

theorem average (a : 𝓔.Fin A) (k : IsCompact K) (i : Integrable u μ) (n : ∀ x, 0 ≤ u x) (m : Measurable p) (h : ∀ x, u x ≠ 0 → p x ∈ K)
    (c : Continuous B) (e : ∀ z, B z = ∫ x, u x * move (p x) A z ∂μ) : 𝓔.Tame B ∧ √(𝓔.E B) ≤ (∫ x, u x ∂μ) * √(𝓔.E A) := by
  wlog o : 1 ∈ K generalizing K
  · exact this (k.insert 1) (fun x n => .inr (h x n)) (.inl rfl)
  have bdd := (𝓔.profile a).isBdd
  obtain ⟨L, r, l, b⟩ := move_le bdd k
  have le {p : X → Z × Z} (h : ∀ x, u x ≠ 0 → p x ∈ K) (z) : ‖∫ x, u x * move (p x) A z ∂μ‖ ≤ L.indicator 1 z * (r * ∫ x, u x ∂μ) := by
    rw [← mul_assoc, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i.const_mul _) (.of_forall fun x => ?_)
    by_cases e : u x = 0
    · simp [e]
    rw [mul_comm]; exact norm_mul_le_of_le (b _ (h _ e) _) (abs_of_nonneg (n _)).le
  rw [Real.sqrt_le_left (mul_nonneg (integral_nonneg n) (Real.sqrt_nonneg _))]
  refine (closed (.of_continuous c (.intro l fun z n => by simpa [e, n] using le h z)
    fun z => e z ▸ integral_nonneg fun x => mul_nonneg (n x) ((𝓔.profile (fin_move a _).1).nonneg z)) l (r * ∫ x, u x ∂μ) fun ε q => ?_).imp_left (⟨·, c⟩)
  let s := SimpleFunc.approxOn p m K 1 o
  have mem (j x) : s j x ∈ K := SimpleFunc.approxOn_mem m o j x
  have d := continuous_move bdd.integrable
  obtain ⟨C, hC⟩ := (k.prod k).exists_bound_of_continuousOn d.continuousOn
  have t : Tendsto (fun j => ∫ x, u x * (∫ z, |move (s j x) A z - move (p x) A z|) ∂μ) atTop (𝓝 (∫ _, 0 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j => i.1.mul (d.measurable.comp ((s j).measurable.prodMk m)).aestronglyMeasurable)
      (i.norm.mul_const C) (fun j => .of_forall fun x => ?_) (.of_forall fun x => ?_) <;> by_cases e : u x = 0
    · simp [e]
    · exact norm_mul_le_of_le le_rfl (hC (s j x, p x) ⟨mem j x, h x e⟩)
    · simp [e]
    · simpa using ((d.tendsto _).comp ((SimpleFunc.tendsto_approxOn m o (subset_closure (h x e))).prodMk_nhds
        (tendsto_const_nhds (x := p x)))).const_mul (u x)
  obtain ⟨j, t⟩ := (t.eventually_le_const (u := ε) (by simpa)).exists
  have pos (y) : 0 ≤ ∫ x, (s j ⁻¹' {y}).indicator u x ∂μ := integral_nonneg (indicator_nonneg fun x _ => n x)
  have f := fin_sum (s j).range fun y => (𝓔.smul (fin_move a y).1 (pos y)).1
  have sum (g : Z × Z → ℝ) : ∑ y ∈ (s j).range, (∫ x, (s j ⁻¹' {y}).indicator u x ∂μ) * g y = ∫ x, u x * g (s j x) ∂μ := by
    classical
    simp only [← integral_mul_const]
    rw [← integral_finsetSum _ fun y _ => (i.indicator ((s j).measurableSet_fiber y)).mul_const _]
    simp [indicator_apply]
  simp only [sqrt_smul (fin_move a _).1 (pos _), (fin_move a _).2] at f
  rw [sum fun _ => _, integral_mul_const] at f
  refine ⟨_, f.1, (Real.sqrt_le_iff.1 f.2).2, ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum, e]
  exact ⟨fun z => (le_abs_self _).trans (le (fun x _ => mem j x) z), (average_dist bdd k i n (s j).measurable m (fun x _ => mem j x) h).trans t⟩

end

theorem conv_eq_move (A B : Z → ℝ) (z) : conv A B z = ∫ y, half y * B y * move (1, y) A z := by
  rw [conv]; congr 1; ext y; have := half_pos' y; simp [move]; field_simp

theorem smooth (a : 𝓔.Fin A) (b : IsBdd B) (p : 0 ≤ B) : 𝓔.Tame (conv A B) ∧ √(𝓔.E (conv A B)) ≤ halfMass B * √(𝓔.E A) :=
  halfMass_eq p ▸ average a (isCompact_singleton.prod b.compact) (b.continuous_mul continuous_half).integrable
    (fun y => mul_nonneg (half_pos' y).le (p y)) measurable_prodMk_left (fun _ n => ⟨rfl, subset_tsupport _ (right_ne_zero_of_mul n)⟩)
    (continuous_conv (𝓔.profile a).isBdd b) (conv_eq_move A B)

theorem halfMass_pos (c : Continuous A) (k : HasCompactSupport A) {z} (n : A z ≠ 0) : 0 < halfMass A :=
  (continuous_half.mul c.abs).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) k.abs.mul_left
    (fun y => mul_nonneg (half_pos' y).le (abs_nonneg _)) (by simpa)

def Central {E : Type*} (f : Z → E) : Prop := ∀ x y, f (x * y) = f (y * x)

structure IsMollifier (𝓔 : Energy Z) (β : Z → ℝ) : Prop where
  tame : 𝓔.Tame β
  central : Central β
  one : halfMass β = 1

theorem bdd (a : 𝓔.Tame A) : IsBdd A := (𝓔.profile a.1).isBdd

theorem exists_mollifierFilter (𝓔 : Energy Z) {δ : ℝ} (p : 0 < δ) : ∃ β, IsMollifier 𝓔 β ∧ support β ⊆ ball 1 δ := by
  obtain ⟨A, a, c, pos, s⟩ := 𝓔.bump (ball_mem_nhds 1 p)
  let B (z : Z) := ∫ g : Z.ker, A ((g : Z)⁻¹ * z * g) ∂haar Z
  have k : Continuous fun g : Z.ker => ((g : Z), (g : Z)⁻¹) := by fun_prop
  have t : 𝓔.Tame B := (average (μ := haar Z) a (isCompact_range k) (integrable_const 1) (fun _ => zero_le_one) k.measurable (fun g _ => ⟨g, rfl⟩)
    (continuous_mean (by fun_prop)) (by simp [move])).1
  have q := halfMass_pos t.2 t.compact (z := 1) (by simp [B, pos.ne'])
  refine ⟨(halfMass B)⁻¹ • B, ⟨t.smul (by positivity), fun x y => congrArg ((halfMass B)⁻¹ * ·) (?_ : B _ = B _), ?_⟩, fun z n => ?_⟩
  · refine (integral_mul_left_eq_self _ (toKer Z x)).symm.trans (congrArg _ (funext fun g => congrArg A ?_))
    rw [Subgroup.coe_mul, coe_toKer, Z.phase_apply, mul_assoc (Z.real _), mul_assoc _ (x * y), ← mul_assoc (x * y), ← Z.real_comm]; group
  · rw [halfMass]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 q), mul_left_comm (Real.exp _), integral_const_mul]
    exact inv_mul_cancel₀ q.ne'
  · obtain ⟨g, n⟩ := exists_ne_zero_of_integral_ne_zero (right_ne_zero_of_mul n)
    rw [mem_ball, ← dist_mul_left (g : Z)⁻¹, ← dist_mul_right _ _ (g : Z), mul_one, inv_mul_cancel]
    exact s (subset_tsupport _ n)

def mollifierFilter (𝓔 : Energy Z) : Filter (Z → ℝ) := comap support (𝓝 1).smallSets ⊓ 𝓟 {β | IsMollifier 𝓔 β}

instance : (mollifierFilter 𝓔).NeBot := ((nhds_basis_ball.smallSets.comap _).inf_principal _).neBot_iff.2 fun p => (exists_mollifierFilter 𝓔 p).imp fun _ => And.symm

theorem eventually_mollifierFilter (𝓔 : Energy Z) {U} (h : U ∈ 𝓝 1) : ∀ᶠ β in mollifierFilter 𝓔, support β ⊆ U ∧ IsMollifier 𝓔 β :=
  inter_mem_inf (preimage_mem_comap (eventually_smallSets_subset.2 h)) (mem_principal_self _)

theorem tendsto_mollifierFilter (𝓔 : Energy Z) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Z → E} (c : Continuous f) :
    Tendsto (fun β : Z → ℝ => ∫ z, (half z * β z) • f z) (mollifierFilter 𝓔) (𝓝 (f 1)) := by
  refine nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (eventually_mollifierFilter 𝓔 (c.tendsto 1 (closedBall_mem_nhds _ p))).mono fun β ⟨s, h⟩ => ?_
  have b := (bdd h.tame).continuous_mul continuous_half
  have o := halfMass_eq h.tame.nonneg ▸ h.one
  rw [mem_closedBall_iff_norm, ← one_smul ℝ (f 1), ← one_mul ε, ← o, ← integral_smul_const, ← integral_mul_const,
    ← integral_sub (b.integrable_smul c) (b.integrable_smul continuous_const)]
  refine norm_integral_le_of_norm_le (b.integrable.mul_const ε) (.of_forall fun z => ?_)
  by_cases e : β z = 0
  · simp [e]
  have n := mul_nonneg (half_pos' z).le (h.tame.nonneg z)
  grw [← smul_sub, norm_smul, Real.norm_of_nonneg n, mem_closedBall_iff_norm.1 (s e)]

theorem of_mollifierFilter (a : IsOpenProfile A) (h : ∀ β, IsMollifier 𝓔 β → 𝓔.Fin (conv A β) ∧ 𝓔.E (conv A β) ≤ c) : 𝓔.Fin A ∧ 𝓔.E A ≤ c := by
  have k := (isCompact_singleton (x := (1 : Z))).prod (isCompact_closedBall (1 : Z) 1)
  obtain ⟨L, r, l, b⟩ := move_le a.isBdd k
  refine closed a l r fun ε p => ?_
  have t := tendsto_mollifierFilter 𝓔 ((continuous_move a.isBdd.integrable).comp (f := fun y => ((1, y), 1)) (by fun_prop))
  obtain ⟨β, ⟨s, m⟩, t⟩ := ((eventually_mollifierFilter 𝓔 (closedBall_mem_nhds 1 one_pos)).and (t.eventually_le_const (u := ε) (by simpa [move]))).exists
  have i := ((bdd m.tame).continuous_mul continuous_half).integrable (μ := volume)
  have o := halfMass_eq m.tame.nonneg ▸ m.one
  have n (z) := mul_nonneg (half_pos' z).le (m.tame.nonneg z)
  refine ⟨_, (h β m).1, (h β m).2, fun z => ?_, le_trans ?_ t⟩
  · rw [conv_eq_move, ← one_mul (_ * r), ← o, ← integral_mul_const]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (i.mul_const _) (.of_forall fun y => ?_))
    by_cases e : β y = 0
    · simp [e]
    exact norm_mul_le_of_le (abs_of_nonneg (n y)).le (b (1, y) ⟨rfl, s e⟩ z)
  refine le_of_eq_of_le ?_ (average_dist (q := 1) a.isBdd k i n measurable_prodMk_left measurable_const
    (fun y e => ⟨rfl, s (right_ne_zero_of_mul e)⟩) (by simp))
  simp only [← conv_eq_move, Pi.one_apply, integral_mul_const, o]; simp [move]

end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/ExplicitFormula/Seminorm.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set
variable {Z : Flow} {𝓔 : Energy Z} {A B C : Z → ℝ} {r s : ℝ}

theorem le_of_small {f : ℝ → ℝ} (c : Continuous f) (h : ∀ ε > 0, r ≤ f ε) : r ≤ f 0 :=
  ge_of_tendsto (c.continuousWithinAt (s := Ioi 0)) (eventually_nhdsWithin_of_forall h)

def IsSeminormBound (𝓔 : Energy Z) (f : Z → ℝ) (r : ℝ) : Prop := ∃ A B, 𝓔.Tame A ∧ 𝓔.Tame B ∧ f = A - B ∧ √(𝓔.E A) + √(𝓔.E B) ≤ r

namespace IsSeminormBound

theorem of_tame (a : 𝓔.Tame A) (l : √(𝓔.E A) ≤ r) : IsSeminormBound 𝓔 A r := ⟨A, 0, a, .zero, by simpa⟩

variable (h : IsSeminormBound 𝓔 A r)
include h

theorem isBdd : IsBdd A := have ⟨_, _, a, b, e, _⟩ := h; e ▸ (bdd a).sub (bdd b)
theorem nonneg : 0 ≤ r := have ⟨_, _, _, _, _, l⟩ := h; le_trans (by positivity) l
theorem mono (k : r ≤ s) : IsSeminormBound 𝓔 A s := have ⟨_, _, a, b, e, l⟩ := h; ⟨_, _, a, b, e, l.trans k⟩
theorem neg : IsSeminormBound 𝓔 (-A) r := have ⟨_, _, a, b, e, l⟩ := h; ⟨_, _, b, a, by simp [e], by linarith⟩

theorem add (k : IsSeminormBound 𝓔 B s) : IsSeminormBound 𝓔 (A + B) (r + s) := by
  obtain ⟨_, _, a, b, rfl, _⟩ := h
  obtain ⟨_, _, c, d, rfl, _⟩ := k
  exact ⟨_, _, a.add c, b.add d, by abel, by linarith [(𝓔.add a.1 c.1).2, (𝓔.add b.1 d.1).2]⟩

theorem sub (k : IsSeminormBound 𝓔 B s) : IsSeminormBound 𝓔 (A - B) (r + s) := h.add k.neg

theorem conv_of (c : IsBdd C) (p : 0 ≤ s) (k : ∀ {A}, 𝓔.Tame A → IsSeminormBound 𝓔 (conv A C) (s * √(𝓔.E A))) : IsSeminormBound 𝓔 (conv A C) (s * r) := by
  obtain ⟨_, _, a, b, rfl, _⟩ := h
  rw [sub_conv (bdd a) (bdd b) c]; exact ((k a).sub (k b)).mono (by nlinarith)

protected theorem conv (k : IsSeminormBound 𝓔 B s) : IsSeminormBound 𝓔 (conv A B) (s * r) := h.conv_of k.isBdd k.nonneg fun {A} a => by
  have t {B} (b : 𝓔.Tame B) : IsSeminormBound 𝓔 (conv A B) (√(𝓔.E A) * √(𝓔.E B)) :=
    .of_tame (smooth a.1 (bdd b) b.nonneg).1 ((Real.sqrt_le_sqrt (𝓔.conv a.1 a.2 b.1 b.2).2).trans_eq (Real.sqrt_mul (𝓔.nonneg a.1) _))
  obtain ⟨_, _, c, d, rfl, _⟩ := k
  rw [conv_sub (bdd a) (bdd c) (bdd d)]; exact ((t c).sub (t d)).mono (by nlinarith [Real.sqrt_nonneg (𝓔.E A)])

theorem conv_bdd (b : IsBdd B) : IsSeminormBound 𝓔 (conv A B) (halfMass B * r) := h.conv_of b (halfMass_nonneg B) fun {A} a => by
  have p : IsBdd B⁺ := b.sup .zero
  have n : IsBdd B⁻ := b.neg.sup .zero
  have := ((smooth a.1 p (posPart_nonneg B)).elim of_tame).sub ((smooth a.1 n (negPart_nonneg B)).elim of_tame)
  rw [← conv_sub (bdd a) p n, posPart_sub_negPart, ← add_mul, halfMass_eq (posPart_nonneg B), halfMass_eq (negPart_nonneg B),
    ← integral_add (p.continuous_mul continuous_half).integrable (n.continuous_mul continuous_half).integrable] at this
  simpa [← mul_add, halfMass, half, posPart_add_negPart] using this

end IsSeminormBound

theorem le_conv (a : 𝓔.Tame A) (b : IsBdd B) : IsSeminormBound 𝓔 (conv A B) (halfMass B * √(𝓔.E A)) := (IsSeminormBound.of_tame a le_rfl).conv_bdd b

def N (𝓔 : Energy Z) (A B : Z → ℝ) : ℝ := sInf {r | IsSeminormBound 𝓔 (conv A B) r}

theorem N_nonneg : 0 ≤ N 𝓔 A B := Real.sInf_nonneg fun _ => IsSeminormBound.nonneg
theorem IsSeminormBound.N_le (h : IsSeminormBound 𝓔 (conv A B) r) : N 𝓔 A B ≤ r := csInf_le ⟨0, fun _ => IsSeminormBound.nonneg⟩ h
@[simp] theorem N_neg : N 𝓔 A (-B) = N 𝓔 A B := congrArg sInf (Set.ext fun _ => ⟨fun h => by simpa using IsSeminormBound.neg h, fun h => by simpa using IsSeminormBound.neg h⟩)

variable (a : 𝓔.Tame A) (b : IsBdd B)
include a b

theorem le_N (l : N 𝓔 A B < r) : IsSeminormBound 𝓔 (conv A B) r := have ⟨_, h, l⟩ := exists_lt_of_csInf_lt (s := {r | IsSeminormBound 𝓔 (conv A B) r}) ⟨_, le_conv a b⟩ l; IsSeminormBound.mono h l.le

theorem N_add (c : IsBdd C) : N 𝓔 A (B + C) ≤ N 𝓔 A B + N 𝓔 A C := le_of_forall_pos_le_add fun ε p =>
  (conv_add (bdd a) b c ▸ (le_N a b (lt_add_of_pos_right _ (half_pos p))).add (le_N a c (lt_add_of_pos_right _ (half_pos p)))).N_le.trans (by linarith)

theorem N_conv (c : IsBdd C) (h : ∀ {f s}, IsSeminormBound 𝓔 f s → IsSeminormBound 𝓔 (conv f C) (r * s)) : N 𝓔 A (conv B C) ≤ r * N 𝓔 A B := by
  simpa using le_of_small (f := fun ε => r * (N 𝓔 A B + ε)) (by fun_prop) fun ε p =>
    (conv_assoc (bdd a) b c ▸ h (le_N a b (lt_add_of_pos_right _ p))).N_le

end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/EulerProduct/ExplicitFormula.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Metric ComplexConjugate
open Complex (I)
open scoped ContDiff Pointwise Matrix.Norms.Frobenius
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {C : Z → ℝ} {φ : ℝ → ℝ} {χ : Z → ℂ}

theorem exists_cutoff {K U : Set ℝ} (c : IsCompact K) (o : IsOpen U) (s : K ⊆ U) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ (∀ ξ, φ ξ ∈ Icc 0 1) ∧ ∀ ξ ∈ K, φ ξ = 1 := by
  obtain ⟨V, o, s, u, k⟩ := exists_open_between_and_isCompact_closure c o s
  obtain ⟨φ, d, r, rfl, e⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) o c.isClosed s
  exact ⟨φ, d, k, u, range_subset_iff.1 r, fun ξ => (e ξ).1⟩

theorem tsupport_pos {E : Type*} [Zero E] (φ : ℝ → E) : tsupport (fun z => φ (Z.pos z)) ⊆ Z.pos ⁻¹' tsupport φ :=
  tsupport_comp_subset_preimage φ Z.continuous_pos

variable (h : 𝓔.Crosses κ) (G : S.Gives 𝓔)
include h

theorem integrable_crosses {E : Type*} [NormedAddCommGroup E] {f : Z → E} (k : Continuous f) (c : HasCompactSupport f)
    (p : tsupport f ⊆ Z.pos ⁻¹' Ioi 0) : Integrable f κ := (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 <|
  k.continuousOn.integrableOn_of_subset_isCompact c (isClosed_tsupport f).measurableSet le_rfl (h.finite c fun m => by simpa using p m).ne

include G

theorem explicit_nonneg (t : C ∈ flowTestFunctions Z) (p : 0 ≤ C) (r : tsupport C ⊆ Z.pos ⁻¹' Ioi 0) : 2 * S.τ C = mass C + comass C - ∫ z, C z ∂κ := by
  have c := flowTestFunctions.isBdd t
  obtain ⟨δ, δ₀, far⟩ := c.compact.exists_forall_le' Z.continuous_pos.continuousOn (fun _ m => (show 0 < _ from r m))
  choose β mollifierFilter small using fun k : ℕ => Formula.exists_mollifierFilter 𝓔 (lt_min (half_pos δ₀) k.one_div_pos_of_nat)
  have b (k) := Formula.bdd (mollifierFilter k).tame
  have near (k) : tsupport (β k) ⊆ closedBall 1 (δ / 2) :=
    closure_minimal (fun z m => (small k m).out.le.trans (min_le_left _ _)) isClosed_closedBall
  have apart : 1 ∉ closedBall 1 (δ / 2) * tsupport C := by
    rintro ⟨y, m, z, n, e⟩
    have := congrArg Z.pos e
    linarith [(abs_le.1 ((Z.abs_pos_sub_le y 1).trans m)).1, far z n, Z.pos_mul y z]
  have lim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Z → E} (c : Continuous f) :
      Tendsto (fun k => ∫ z, β k z • f z) atTop (𝓝 (f 1)) := by
    have : Tendsto β atTop (Formula.mollifierFilter 𝓔) := tendsto_inf.2 ⟨tendsto_comap_iff.2 (nhds_basis_ball.smallSets.tendsto_right_iff.2 fun ε p =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun k l => (small k).trans (ball_subset_ball (min_le_of_right_le l))),
      tendsto_principal.2 (.of_forall mollifierFilter)⟩
    simpa [Function.comp_def, smul_smul, mul_comm (Formula.half _)] using (Formula.tendsto_mollifierFilter 𝓔 (Formula.continuous_half_inv.smul c)).comp this
  have T₀ : Tendsto (fun k => mass (β k)) atTop (𝓝 1) := by simpa [mass] using lim (continuous_const (y := (1 : ℝ)))
  have T₁ : Tendsto (fun k => comass (β k)) atTop (𝓝 1) := by simpa [comass, mul_comm] using lim Z.continuous_exp
  have k := flowTestFunctions.continuous t
  have T₂ : Tendsto (fun k => ∫ z, conv (β k) C z ∂κ) atTop (𝓝 (∫ z, C z ∂κ)) := by
    obtain ⟨M, le⟩ := c.bdd
    have K := (isCompact_closedBall 1 (δ / 2)).mul c.compact
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun k => (continuous_conv (b k) c).aestronglyMeasurable)
      ((T₀.eventually_le_const one_lt_two).mono fun k l => .of_forall fun z => le_indicator_apply (fun _ => ?_) fun m => ?_)
      ((integrableOn_const (C := 2 * M) (h.finite K apart).ne).integrable_indicator K.measurableSet) (.of_forall fun z => ?_)
    · refine (abs_conv_le (b k).integrable le z).trans (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (le 1)))
      simpa only [fun z => abs_of_nonneg (a := β k z) ((𝓔.profile (mollifierFilter k).tame.fin).nonneg z), mass] using l
    · exact norm_le_zero_iff.2 (image_eq_zero_of_notMem_tsupport fun n => m (mul_subset_mul_right (near k) (tsupport_conv (b k) c n)))
    · simpa [conv_apply'] using lim (f := fun y => C (y⁻¹ * z)) (by fun_prop)
  have e (σ : URep Z) (t k) := (σ.trace_eq t ((b k).conv c)).trans (congrArg _ (σ.hat_conv _ (b k) c))
  have T := S.tendsto_terms (f := fun k χ t => (trace χ t (conv (β k) C)).re) (g := fun χ t => (trace χ t C).re) (F := atTop)
    ⟨(flowTestFunctions.finite t).imp fun F z σ i m k t => by simp [e, z σ i m], fun σ => by
      obtain ⟨D, le⟩ := flowTestFunctions.hat_decay t σ 1
      refine ⟨‖(1 : Matrix σ.ι σ.ι ℂ)‖ * D, fun k t => ?_⟩
      grw [Complex.abs_re_le_norm, e, ← one_mul (_ * σ.hat _ C), norm_trace_mul_le, σ.norm_hat_mul_le t (b k), (mollifierFilter k).one, ← le t]
      exact le_of_eq (by ring)⟩ fun χ t m => by
    obtain ⟨σ, -, rfl⟩ := S.irr m
    have := lim (f := fun z => Complex.exp ((1 / 2 + t * I) * Z.pos z) • σ.hom z) (.fun_smul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) σ.continuous)
    simp only [e, σ.trace_eq t c, σ.hat_eq_integral _ (b _)]
    replace := (Continuous.tendsto (f := fun M : Matrix σ.ι σ.ι ℂ => (M * σ.hat (1 / 2 + t * I) C).trace.re) (by fun_prop) _).comp this
    simp only [Z.pos_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, map_one, one_smul, one_mul] at this
    exact this
  have := tendsto_nhds_unique (T.congr fun n => ?_) (((T₀.mul_const (mass C)).add (T₁.mul_const (comass C))).sub T₂)
  · rw [S.τ_eq, this]; ring
  have f := (𝓔.transpose (mollifierFilter n).tame.fin).1
  have g := (G.of_test t p).1
  have := polar h ⟨f, continuous_transpose (mollifierFilter n).tame.2⟩ ⟨g, k⟩ (disjoint_left.2 fun z u v =>
    apart ⟨z⁻¹, near n (by rwa [tsupport_transpose] at u), z, v, by simp⟩)
  rw [transpose_transpose, mass_transpose, comass_transpose] at this
  rw [← this, ((((G.hasSum (𝓔.add f g).1).sub (G.hasSum f)).sub (G.hasSum g)).div_const 2 |>.congr_fun fun π => ?_).tsum_eq]
  · ring
  by_cases z : S.m π.1 π.2 = 0
  · simp [Spectrum.terms, z]
  · rw [Irr.normSq_add (S.irr z) _ (b n).transpose c, transpose_transpose, Spectrum.terms]; ring

theorem explicit_test (t : C ∈ flowTestFunctions Z) (r : tsupport C ⊆ Z.pos ⁻¹' Ioi 0) : 2 * S.τ C = mass C + comass C - ∫ z, C z ∂κ := by
  have c := flowTestFunctions.isBdd t
  obtain ⟨B, u, s, le⟩ : ∃ B ∈ flowTestFunctions Z, tsupport B ⊆ Z.pos ⁻¹' Ioi 0 ∧ ∀ z, |C z| ≤ B z := by
    obtain ⟨φ, d, k, s, m, e⟩ := exists_cutoff (c.compact.image Z.continuous_pos) isOpen_Ioi (image_subset_iff.2 r)
    obtain ⟨M, le⟩ := c.bdd
    refine ⟨fun z => M * φ (Z.pos z), (flowTestFunctions Z).smul_mem M (flowTestFunctions.comp_pos d k), fun z n => s (tsupport_pos φ (tsupport_mul_subset_right n)), fun z => ?_⟩
    by_cases n : C z = 0
    · simpa [n] using mul_nonneg ((abs_nonneg _).trans (le z)) (m _).1
    · simpa [e _ ⟨z, subset_tsupport _ n, rfl⟩] using le z
  have b := flowTestFunctions.isBdd u
  have e := explicit_nonneg h G (add_mem t u) (fun z => neg_le_iff_add_nonneg.1 (abs_le.1 (le z)).1) ((tsupport_add _ _).trans (union_subset r s))
  rw [(S.hasSum_τ (add_mem t u)).unique (((S.hasSum_τ t).add (S.hasSum_τ u)).congr_fun fun π => ?_), mass_add c b, comass_add c b,
    integral_add' (integrable_crosses h (flowTestFunctions.continuous t) c.compact r) (integrable_crosses h (flowTestFunctions.continuous u) b.compact s)] at e
  · linarith [explicit_nonneg h G u (fun z => (abs_nonneg _).trans (le z)) s]
  by_cases z : S.m π.1 π.2 = 0
  · simp [Spectrum.terms, z]
  · simp [Spectrum.terms, Irr.trace_add (S.irr z) _ c b, mul_add]

theorem explicit_irr (m : χ ∈ Irr Z) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (p : tsupport φ ⊆ Ioi 0) :
    HasSum (fun t => S.m χ (-t) * tilde φ t) ((∫ g, χ g ∂haar Z) * ((∫ ξ, φ ξ) + ∫ ξ, Real.exp ξ * φ ξ : ℝ) - ∫ z, φ (Z.pos z) * χ z ∂κ) := by
  classical
  obtain ⟨D, le⟩ := tilde_decay d k 1
  obtain ⟨X, sum⟩ : Summable fun t => S.m χ (-t) * tilde φ t := (((S.summable χ).comp_injective neg_injective).mul_right D).of_norm_bounded fun t => by
    have := S.zero_le_m χ (-t)
    grw [Function.comp, ← le t, norm_mul, Complex.norm_of_nonneg this]; exact le_of_eq (by field_simp)
  have cont := Irr.continuous m
  have ext {Y : ℂ} (e : ∀ c, (c * Y).re = (c * X).re) : Y = X := Complex.ext (by simpa using e 1) (by simpa using e I)
  refine (congrArg (HasSum _ ·) (ext fun c => ?_)).mpr sum
  have t : (fun z => φ (Z.pos z) * (c * χ z).re) ∈ flowTestFunctions Z := by obtain ⟨σ, -, rfl⟩ := m; exact flowTestFunctions.mem d k ((polys Z).smul_mem σ.char_mem c)
  have real (t z) : (c * χ (Z.real t * z)).re = (c * χ z).re := by rw [Irr.real_mul m]
  have single (ψ : Z → ℂ) {f : ℝ → ℝ} {x} (s : HasSum f x) : HasSum (fun π : (Z → ℂ) × ℝ => if π.1 = ψ then f π.2 else 0) x :=
    ((Prod.mk_right_injective ψ).hasSum_iff (by rintro ⟨a, b⟩; simp +contextual [eq_comm])).1 (by simpa [Function.comp_def])
  have half := (Complex.hasSum_re (sum.mul_left c)).div_const 2
  rw [← add_halves (c * X).re, ← (S.hasSum_τ t).unique (((single (star χ) half).add (single χ ((Equiv.neg ℝ).hasSum_iff.2 half))).congr_fun ?_)]
  · have i : Integrable (fun z => φ (Z.pos z) * χ z) κ := integrable_crosses h (by have := d.continuous; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))
      ((hasCompactSupport_comp_pos k).comp_left Complex.ofReal_zero).mul_right
      fun z m => p (tsupport_pos φ (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_left m)))
    have a := integral_re (i.const_mul c)
    have b := integral_re (integrable_haar (c := fun g : Z.ker => c * χ g) (by fun_prop))
    rw [integral_const_mul] at a b
    simp only [RCLike.re_to_complex, mul_left_comm c, Complex.re_ofReal_mul] at a b
    rw [explicit_test h G t fun z m => p (tsupport_pos φ (tsupport_mul_subset_left m)), mul_sub, Complex.sub_re, a]
    simp only [mass, comass, ← mul_assoc, Flow.exp, Complex.re_mul_ofReal]
    rw [integral_pos_mul φ real, integral_pos_mul (fun ξ => Real.exp ξ * φ ξ) real, b]; ring
  rintro ⟨ψ, t⟩
  have e : S.m ψ t * (trace ψ t fun z => φ (Z.pos z) * (c * χ z).re).re =
      S.m ψ t * (tilde φ t * (c / 2 * (if ψ = star χ then 1 else 0) + conj c / 2 * if ψ = χ then 1 else 0)).re := by
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => congrArg _ ?_)
    have n := S.irr z
    have := Irr.continuous n
    rw [← Irr.orthonormal n (Irr.star m), ← Irr.orthonormal n m, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_haar (by simp only [Pi.star_apply]; fun_prop)) (integrable_haar (by fun_prop)), tilde,
      ← integral_pos_mul _ (c := fun z => c / 2 * (ψ z * conj (star χ z)) + conj c / 2 * (ψ z * conj (χ z))) (by simp [Irr.real_mul m, Irr.real_mul n]), trace]
    congr 1; ext z; rw [Complex.ofReal_mul, Complex.re_eq_add_conj]; simp; ring
  have neg : tilde φ (-t) = conj (tilde φ t) := by simp [tilde, ← integral_conj, ← Complex.exp_conj, map_ofNat]
  rw [Spectrum.terms, e, mul_add, Complex.add_re, mul_add]
  congr 1 <;> dsimp only <;> split_ifs with q
  · simp [q, ← S.conj χ (-t)]; ring
  · simp
  · simp [q, neg]; ring
  · simp

end GaussianFoundations.Zeros.Zeta
end
end

-- Zeros/ExplicitFormula/TrigonometricPolynomials.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function ComplexConjugate
open Complex (I)
open Finsupp (single)
variable {Z : Flow} {𝓔 : Energy Z} {A B F G : Z → ℝ} {w v : ℝ → ℝ}

theorem Central.leftShift_eq_shift_of_central (h : Central B) (z) : leftShift₂ z B = shift z B := funext fun _ => h ..

theorem Central.conv (a : Central A) (b : Central B) : Central (conv A B) := fun x y => by
  have : Zeros.leftShift₂ x⁻¹ (Zeros.conv A B) = shift x⁻¹ (Zeros.conv A B) := by rw [← leftShift₂_conv, a.leftShift_eq_shift_of_central, shift_conv, b.leftShift_eq_shift_of_central, conv_shift]
  simpa [Zeros.leftShift₂, shift] using congrFun this y

theorem Central.hat (h : Central B) (b : IsBdd B) {σ : URep Z} (i : σ.Irreducible) (s) : σ.hat s B = ((σ.hat s B).trace / σ.dim) • 1 :=
  i.eq_smul_one fun z => smul_right_injective _ (Complex.exp_ne_zero (s * Z.pos z)) <| by
    simp only [← σ.hat_shift s b, ← σ.hat_leftShift₂ s b, h.leftShift_eq_shift_of_central]

structure Mode (Z : Flow) where
  χ : Z → ℂ
  t : ℝ
  irr : χ ∈ Irr Z

namespace Mode
variable (π ρ : Mode Z)

theorem ext_iff {a b : Mode Z} : a = b ↔ a.χ = b.χ ∧ a.t = b.t := by
  cases a; cases b; simp

def plain (t : ℝ) : Mode Z := ⟨1, t, one_mem_irr⟩
def bar : Mode Z := ⟨star π.χ, -π.t, Irr.star π.irr⟩
def char (z : Z) : ℂ := Complex.exp (π.t * Z.pos z * I) * π.χ z

def e (z : Z) : ℂ := π.χ 1 * π.char z⁻¹

abbrev tr := trace π.χ π.t
abbrev sq := normSq π.χ π.t

def val (B : Z → ℝ) : ℂ := π.tr B / π.χ 1

@[simp] theorem bar_bar : π.bar.bar = π := by simp [bar]
theorem dim_ne : π.χ 1 ≠ 0 := by obtain ⟨σ, i, e⟩ := π.irr; simpa [← e] using (URep.Irreducible.dim_pos i).ne'
@[simp] theorem conj_dim : conj (π.χ 1) = π.χ 1 := by rw [← Irr.inv π.irr, inv_one]
@[simp] theorem bar_dim : π.bar.χ 1 = π.χ 1 := π.conj_dim
theorem continuous_char : Continuous π.char := by have := Irr.continuous π.irr; unfold char; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)
theorem continuous_e : Continuous π.e := by unfold e; (have mathRule0 := @GaussianFoundations.Zeros.Formula.Mode.continuous_char; fun_prop)
theorem central : Central π.char := fun x y => by simp [char, Irr.comm π.irr x, add_comm]
theorem central_e : Central π.e := fun x y => by simp [e, π.central x⁻¹]
theorem bar_char (z) : π.bar.char z = π.char z⁻¹ := by simp [char, bar, Irr.inv π.irr]
theorem conj_char (z) : conj (π.char z) = π.char z⁻¹ := by simp [char, Irr.inv π.irr, ← Complex.exp_conj]
theorem bar_e (z) : π.bar.e z = conj (π.e z) := by simp [e, bar_char, conj_char]
theorem bar_tr (A) : π.bar.tr A = conj (π.tr A) := trace_star ..
theorem bar_sq (A) : π.bar.sq A = π.sq A := normSq_star ..
theorem plain_e (t) (z : Z) : (plain t).e z = Complex.exp (-(t * Z.pos z * I)) := by simp [e, char, plain]

theorem norm_e_le (z) : ‖π.e z‖ ≤ ‖π.χ 1‖ * ‖π.χ 1‖ := by
  obtain ⟨σ, -, h⟩ := π.irr
  exact norm_mul_le_of_le le_rfl (by simpa [char, Complex.norm_exp, ← h] using σ.norm_char_le _)

theorem tr_eq (A) : π.tr A = ∫ z, (half z * A z : ℝ) * π.char z := by
  unfold tr trace; congr 1; ext z; simp [half, char, add_mul, Complex.exp_add]; ring_nf

theorem integral_char (h : Central B) (b : IsBdd B) (y) : ∫ z, B z * π.char (z * y) = (∫ z, B z * π.char z) / π.χ 1 * π.char y := by
  obtain ⟨σ, i, e⟩ := π.irr
  have k (y) : ∫ z, B z * π.char (z * y) = Complex.exp (π.t * Z.pos y * I) * (σ.hat (π.t * I) B * σ.hom y).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, σ.hat_apply, ← integral_mul_const, ← Fintype.sum_prod_type']
    rw [← integral_finsetSum _ fun _ _ => (b.integrable_exp_mul _ (σ.continuous_entry ..)).mul_const _, ← integral_const_mul]
    congr 1; ext z
    simp [char, ← e, URep.char, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, mul_add, add_mul, Complex.exp_add]
    ring_nf
  have o := k 1
  simp only [mul_one] at o
  rw [k, h.hat b i, o]; simp [char, ← e, mul_left_comm]; exact .inl rfl

theorem tr_conv (a : IsBdd A) (b : IsBdd B) (h : Central B) : π.tr (conv A B) = π.val B * π.tr A := by
  obtain ⟨σ, i, e⟩ := π.irr
  simp only [val, tr, ← e, σ.trace_eq _ a, σ.trace_eq _ b, σ.trace_eq _ (a.conv b), σ.hat_conv _ a b]
  conv_lhs => rw [h.hat b i]
  simp

theorem tendsto_val (𝓔 : Energy Z) : Tendsto π.val (mollifierFilter 𝓔) (𝓝 1) := by
  convert (tendsto_mollifierFilter 𝓔 π.continuous_char).div_const (π.χ 1) using 2
  · rw [val, tr_eq]; rfl
  · simp [char, π.dim_ne]

theorem exists_mollifierFilter (𝓔 : Energy Z) : ∃ β, IsMollifier 𝓔 β ∧ π.val β ≠ 0 :=
  ((eventually_mollifierFilter 𝓔 univ_mem).and ((π.tendsto_val 𝓔).eventually_ne one_ne_zero)).exists.imp fun _ h => ⟨h.1.2, h.2⟩

open scoped Classical in
theorem tendsto_mean : Tendsto (mean · fun z => ρ.e z * π.char z) flat (𝓝 (if ρ = π then π.χ 1 else 0)) := by
  convert mean_exp (π.t - ρ.t) (V := fun z => ρ.χ 1 * (π.χ z * conj (ρ.χ z))) (by simp [Irr.real_mul π.irr, Irr.real_mul ρ.irr]) using 2
  · congr 1; ext z; simp [e, char, Irr.inv ρ.irr, sub_eq_add_neg, add_mul, Complex.exp_add]; ring
  · rw [integral_const_mul, Irr.orthonormal π.irr ρ.irr, Mode.ext_iff]; grind

end Mode

def HasTrigCoefficients (c : Mode Z →₀ ℂ) (F : Z → ℝ) : Prop := ∀ z, (F z : ℂ) = c.linearCombination ℂ (·.e z)

def weightedProfile (w : ℝ → ℝ) (F : Z → ℝ) (z : Z) : ℝ := (half z)⁻¹ * F z * w (Z.pos z)

@[simp] theorem weightedProfile_zero : weightedProfile 0 F = 0 := by ext; simp [weightedProfile]
theorem weightedProfile_add : weightedProfile (w + v) F = weightedProfile w F + weightedProfile v F := by ext; simp [weightedProfile, mul_add]
theorem weightedProfile_smul (s : ℝ) : weightedProfile (s • w) F = s • weightedProfile w F := by ext; simp [weightedProfile, mul_left_comm]

theorem IsFlat.weightedProfile_nonneg {L r} (h : IsFlat L r w) (p : 0 ≤ F) : 0 ≤ weightedProfile w F :=
  fun z => mul_nonneg (mul_nonneg (inv_pos.2 (half_pos' z)).le (p z)) (h.nonneg _)

namespace HasTrigCoefficients
variable {c d : Mode Z →₀ ℂ}

theorem const (r : ℝ) : HasTrigCoefficients (single (.plain 0) r) fun _ : Z => r := by simp [HasTrigCoefficients, Mode.plain_e]

theorem re (π : Mode Z) (a : ℂ) : HasTrigCoefficients (single π (a / 2) + single π.bar (conj a / 2)) fun z => (a * π.e z).re := fun z => by
  rw [Complex.re_eq_add_conj]; simp [π.bar_e]; ring

theorem of_symm (h : ∀ π : Mode Z, c π.bar = conj (c π)) : ∃ F, HasTrigCoefficients c F := by
  refine ⟨fun z => (c.linearCombination ℂ (Mode.e · z)).re, fun z => Complex.conj_eq_iff_re.1 ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_bijective _ (Involutive.bijective Mode.bar_bar) (by simp [h]) (by simp [h, Mode.bar_e])

variable (h : HasTrigCoefficients c F)
include h

theorem add (k : HasTrigCoefficients d G) : HasTrigCoefficients (c + d) (F + G) := fun z => by simp [h z, k z]
theorem eq (z) : (F z : ℂ) = ∑ π ∈ c.support, c π * π.e z := h z
theorem central : Central F := fun x y => Complex.ofReal_injective (by simp only [h.eq, Mode.central_e _ x])
theorem continuous : Continuous F := Complex.continuous_re.comp (f := fun z => (F z : ℂ)) (by simp only [h.eq]; (have mathRule0 := @GaussianFoundations.Zeros.Formula.Mode.continuous_e; fun_prop))

theorem exists_const : ∃ C : ℝ, 0 ≤ C ∧ 0 ≤ F + fun _ => C := by
  refine ⟨∑ π ∈ c.support, ‖c π‖ * (‖π.χ 1‖ * ‖π.χ 1‖), by positivity, fun z => neg_le_iff_add_nonneg.1 (abs_le.1 ?_).1⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h.eq]
  exact norm_sum_le_of_le _ fun π _ => norm_mul_le_of_le le_rfl (π.norm_e_le z)

theorem central_wave_function (w) : Central (weightedProfile w F) := fun x y => by simp only [weightedProfile, half, h.central x, Z.pos_mul, add_comm]
theorem isBdd {L r} (f : IsFlat L r w) : IsBdd (weightedProfile w F) := f.isBdd.continuous_mul (continuous_half_inv.mul h.continuous)

theorem mean_eq {L r} (f : IsFlat L r w) {V : Z → ℂ} (k : Continuous V) :
    mean w (fun z => F z * V z) = ∑ π ∈ c.support, c π * mean w fun z => π.e z * V z := by
  simp only [h.eq, Finset.sum_mul, ← mean_const_mul, mul_assoc]
  exact f.mean_sum _ (by (have mathRule0 := @GaussianFoundations.Zeros.Formula.Mode.continuous_e; fun_prop))

theorem tendsto_val (π : Mode Z) : Tendsto (fun w => π.val (weightedProfile w F)) flat (𝓝 (c π)) := by
  classical
  have := (tendsto_finsetSum c.support fun ρ _ => (π.tendsto_mean ρ).const_mul (c ρ)).div_const (π.χ 1)
  refine .congr' ((eventually_flat 0).mono fun w f => ?_) (this.mono_right (le_of_eq (congrArg _ ?_)))
  · beta_reduce
    rw [← h.mean_eq f π.continuous_char, Mode.val, π.tr_eq]
    simp [mean, weightedProfile, mul_assoc, mul_left_comm (F _ : ℂ)]
  · by_cases e : c π = 0 <;> simp [e, π.dim_ne]

end HasTrigCoefficients
end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/ExplicitFormula/WeilFunctional.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function
open scoped Pointwise
variable {Z : Flow} {𝓔 : Energy Z} {A B : Z → ℝ} {κ : Measure Z} {r s : ℝ}

def Beyond (r : ℝ) (A : Z → ℝ) : Prop := ∀ z, A z ≠ 0 → r ≤ Z.pos z

theorem exists_beyond (a : IsBdd A) : ∃ r, Beyond r A :=
  (IsCompact.bddBelow_image a.compact Z.continuous_pos.continuousOn).imp fun _ h z n => h ⟨z, subset_tsupport _ n, rfl⟩

namespace Beyond
variable (a : Beyond r A)
include a

theorem mono (l : s ≤ r) : Beyond s A := fun z n => l.trans (a z n)
theorem smul (t : ℝ) : Beyond r (t • A) := fun z n => a z (right_ne_zero_of_mul n)
theorem shift (y : Z) : Beyond (r + Z.pos y) (shift y A) := fun z n => by simpa using a _ n
theorem tsupport : tsupport A ⊆ {z | r ≤ Z.pos z} := closure_minimal a (isClosed_Ici.preimage Z.continuous_pos)

theorem conv (b : Beyond s B) : Beyond (r + s) (conv A B) := fun z n => by
  obtain ⟨x, h, y, k, rfl⟩ := support_conv A B n
  simpa using add_le_add (a x h) (b y k)

end Beyond

def cut (κ : Measure Z) : Measure Z := κ.restrict {z | 1 ≤ Z.pos z}

structure IsClass (κ : Measure Z) : Prop where
  finite : IsFiniteMeasureOnCompacts κ
  conj (A : Z → ℝ) (z) : ∫ x, leftShift₂ z A x ∂κ = ∫ x, shift z A x ∂κ

theorem isClass_cut (f : ∀ {K}, IsCompact K → 1 ∉ K → κ K < ⊤) (c : ∀ g : Z, κ.map (fun z => g * z * g⁻¹) = κ) : IsClass (cut κ) := by
  refine ⟨⟨fun K k => ?_⟩, fun A g => ?_⟩
  · rw [cut, Measure.restrict_apply k.measurableSet]
    exact f (k.inter_right (isClosed_Ici.preimage Z.continuous_pos)) (by simp)
  · simpa [leftShift₂, shift, mul_assoc, cut] using (MeasurePreserving.setIntegral_preimage_emb ⟨by fun_prop, c g⟩
      ((Homeomorph.mulLeft g).trans (.mulRight g⁻¹)).measurableEmbedding (leftShift₂ g A) {z | 1 ≤ Z.pos z}).symm

theorem isClass_volume : IsClass (cut (volume : Measure Z)) := isClass_cut (fun k _ => k.measure_lt_top)
  fun g => ((measurePreserving_mul_right volume g⁻¹).comp (measurePreserving_mul_left volume g)).map_eq

theorem IsClass.continuous (h : IsClass κ) (a : 𝓔.Tame A) : Continuous fun z => ∫ x, shift z A x ∂κ := by
  have := h.finite
  simpa [← h.conj, leftShift₂] using continuous_integral_apply_inv_mul (μ := κ) (a.2.comp continuous_inv) (a.compact.comp_homeomorph (.inv Z))

set_option maxHeartbeats 1200000 in
theorem IsClass.conv (h : IsClass κ) (a : IsBdd A) (b : IsBdd B) : ∫ x, conv A B x ∂κ = ∫ y, B y * ∫ x, shift y A x ∂κ := by
  have := h.finite; have := a.measurable; have := b.measurable
  obtain ⟨r, p⟩ := a.bdd; obtain ⟨s, q⟩ := b.bdd
  have h₀ : IntegrableOn (fun x : Z × Z => A (x.1 * x.2⁻¹) * B x.2)
      ((tsupport A * tsupport B) ×ˢ tsupport B) (κ.prod volume) := by
    refine Measure.integrableOn_of_bounded (M := r * s)
      ((IsCompact.mul a.compact b.compact).prod b.compact).measure_ne_top ?_ ?_
    · exact ((a.measurable.comp (measurable_fst.mul measurable_snd.inv)).mul
        (b.measurable.comp measurable_snd)).aestronglyMeasurable
    · exact .of_forall fun x => norm_mul_le_of_le (p (x.1 * x.2⁻¹)) (q x.2)
  have h₁ : Integrable (fun x : Z × Z => A (x.1 * x.2⁻¹) * B x.2) (κ.prod volume) := by
    refine h₀.integrable_of_forall_notMem_eq_zero fun x hx => ?_
    by_contra n
    have m := subset_tsupport B (right_ne_zero_of_mul n)
    exact hx ⟨⟨_, subset_tsupport A (left_ne_zero_of_mul n), _, m, by simp⟩, m⟩
  refine Eq.trans (integral_integral_swap (μ := κ) (ν := volume)
    (f := fun x y : Z => A (x * y⁻¹) * B y) h₁) ?_
  exact integral_congr_ae (.of_forall fun y => by simp only [shift, integral_mul_const, mul_comm (B y)])

def weil (κ : Measure Z) (A : Z → ℝ) : ℝ := ∫ z, A z ∂cut volume + comass A - ∫ z, A z ∂cut κ

def W (κ : Measure Z) (A : Z → ℝ) (z : Z) : ℝ := (half z)⁻¹ * weil κ (shift z A)

theorem weil_smul : weil κ (s • A) = s * weil κ A := by simp [weil, integral_const_mul]; ring

theorem Beyond.weil (a : Beyond 1 A) : weil κ A = mass A + comass A - ∫ z, A z ∂κ := by
  simp only [Formula.weil, cut, mass, setIntegral_eq_integral_of_forall_compl_eq_zero (s := {z | 1 ≤ Z.pos z}) fun z => Not.imp_symm (a z)]

section
variable (h : 𝓔.Crosses κ) (a : 𝓔.Tame A)
include h

theorem isClass : IsClass (cut κ) := isClass_cut h.finite h.conj

theorem central_W (b : Central B) : Central (W κ B) := fun x y => by
  have e : shift (x * y) B = leftShift₂ x (shift y B) := by rw [← shift_shift, ← b.leftShift_eq_shift_of_central]; ext; simp [shift, leftShift₂, mul_assoc]
  simp only [W, weil, e, (isClass h).conj, isClass_volume.conj, comass_leftShift₂, ← comass_shift, shift_shift, half_mul, mul_comm (half x)]

include a

theorem continuous_W : Continuous (W κ A) :=
  continuous_half_inv.mul (((isClass_volume.continuous a).add (by simp only [comass_shift]; (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop))).sub ((isClass h).continuous a))

theorem weil_conv (b : IsBdd B) : weil κ (conv A B) = ∫ y, half y * B y * W κ A y := by
  have e (y) : half y * B y * W κ A y = B y * weil κ (shift y A) := by have := half_pos' y; rw [W]; field_simp
  have i {f : Z → ℝ} (c : Continuous f) : Integrable fun y => B y * f y := b.integrable_smul c
  have i1 := i (isClass_volume.continuous a)
  have i2 := i (Z.continuous_exp.mul_const (comass A))
  simp only [e, weil, mul_sub, mul_add, comass_shift]
  rw [integral_sub (by exact i1.add i2) (i ((isClass h).continuous a)), integral_add i1 i2, (isClass h).conv (bdd a) b, isClass_volume.conv (bdd a) b,
    comass_conv (bdd a) b, mul_comm]
  simp only [← mul_assoc, integral_mul_const, mul_comm (B _) (Z.exp _), comass]

theorem W_conv (b : IsBdd B) (z) : W κ (conv A B) z = ∫ y, half y * B y * W κ A (y * z) := by
  rw [W, ← conv_shift, weil_conv h a (b.shift z), ← integral_const_mul, ← integral_mul_right_eq_self _ z]
  congr 1; ext y; have := half_pos' z; simp [shift]; field_simp

theorem cross (b : 𝓔.Tame B) (p : Beyond r (transpose A)) (q : Beyond s B) (l : 1 ≤ r + s) :
    𝓔.E (A + B) = 𝓔.E A + 𝓔.E B + weil κ (conv (transpose A) B) := by
  have := h.len .zero a b (disjoint_left.2 fun z m n => by
    have := p.tsupport (show z⁻¹ ∈ _ by simpa [tsupport_transpose])
    simp at this; linarith [(q.tsupport n).out])
  have e (z) : conv (transpose A) B z = ∫ σ, Z.exp σ * A σ * B (σ * z) := by rw [conv_apply', ← integral_inv_eq_self]; simp [transpose]
  simp only [Energy.len, zero_add, 𝓔.energy_zero, ← e] at this
  rw [((p.conv q).mono l).weil, mass_conv (bdd a).transpose (bdd b), comass_conv (bdd a).transpose (bdd b), mass_transpose, comass_transpose]
  linarith

theorem bounded_W (b : 𝓔.Tame B) : ∃ c, ∀ z, ‖(W κ (conv A B) z : ℂ)‖ ≤ c := by
  have t := (smooth a.1 (bdd b) b.nonneg).1
  obtain ⟨r, p⟩ := exists_beyond (bdd a)
  obtain ⟨s, q⟩ := exists_beyond (bdd b)
  obtain ⟨u, v⟩ := exists_beyond (bdd t).transpose
  obtain ⟨c, k⟩ := (Z.isCompact_setOf_pos_mem_Icc u (1 - r - s)).exists_bound_of_continuousOn (continuous_W h t).continuousOn
  refine ⟨(√(𝓔.E A) + √(𝓔.E B)) ^ 2 + 𝓔.E A + 𝓔.E B |> max (max c (Real.exp (u / 2) * |comass (conv A B)|)), fun z => ?_⟩
  have o := half_pos' z
  rw [Complex.norm_real]
  rcases le_total (1 - r - s) (Z.pos z) with l | l
  · have b' := (b.shift z).smul (inv_pos.2 o).le
    have e : 𝓔.E ((half z)⁻¹ • shift z B) = 𝓔.E B := by
      rw [← (fin_move b.1 (1, z)).2]; congr 1; ext; simp [move, shift]
    have x := cross h a.transpose b' (by rwa [transpose_transpose]) ((q.shift z).smul _) (by linarith)
    have y := 𝓔.add a.transpose.1 b'.1
    rw [e, (𝓔.transpose a.1).2] at x y
    rw [transpose_transpose, conv_smul, conv_shift, weil_smul, ← W] at x
    have := (Real.sqrt_le_iff.1 y.2).2; have := 𝓔.nonneg y.1; have := 𝓔.nonneg a.1; have := 𝓔.nonneg b.1
    exact le_max_of_le_right (abs_le.2 ⟨by linarith, by linarith⟩)
  refine le_max_of_le_left ((le_total u (Z.pos z)).elim (fun m => le_max_of_le_left (k z ⟨m, l⟩)) fun m => le_max_of_le_right ?_)
  have e (ν) : ∫ x, shift z (conv A B) x ∂cut ν = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x l => by_contra fun n => by
    have := v (x * z⁻¹)⁻¹ (mul_ne_zero (inv_pos.2 (Z.exp_pos _)).ne' (by rwa [inv_inv]))
    simp at this; linarith [l.out]
  rw [W, weil, e, e, comass_shift, ← half_sq, zero_add, sub_zero, sq, mul_assoc, inv_mul_cancel_left₀ o.ne']
  exact norm_mul_le_of_le ((abs_of_pos o).trans_le (Real.exp_le_exp.2 (by linarith))) le_rfl

end

structure Weights (𝓔 : Energy Z) (κ : Measure Z) where
  crosses : 𝓔.Crosses κ
  j : Mode Z → ℂ
  tendsto (π : Mode Z) {A B} : 𝓔.Tame A → 𝓔.Tame B → Tendsto (mean · fun z => π.e z * W κ (conv A B) z) far (𝓝 (j π * π.tr (conv A B)))

theorem tame_conv (a : 𝓔.Tame A) (b : 𝓔.Tame B) : 𝓔.Tame (conv A B) := (smooth a.1 (bdd b) b.nonneg).1

theorem mean_W (h : 𝓔.Crosses κ) (π : Mode Z) (a : 𝓔.Tame A) (b : 𝓔.Tame B) (c : Central B)
    (p : ∀ z, ‖(W κ A z : ℂ)‖ ≤ r) (q : ∀ z, ‖(W κ B z : ℂ)‖ ≤ s) {x y} (u : Tendsto (mean · fun z => π.e z * W κ A z) far (𝓝 x))
    (v : Tendsto (mean · fun z => π.e z * W κ B z) far (𝓝 y)) : π.val B * x = π.val A * y := by
  have k := continuous_W h b
  have t := mean_adjoint ((bdd b).continuous_mul continuous_half) (Complex.continuous_ofReal.comp' (continuous_W h a)) π.continuous_e p π.norm_e_le
    ((u.const_mul (π.val B)).congr fun w => by
      rw [← mean_const_mul]; congr 1; ext z
      have := π.integral_char (fun x y => by simp only [half_mul, c x, mul_comm (half x)]) ((bdd b).continuous_mul continuous_half) z⁻¹
      simp only [Mode.e, mul_inv_rev, inv_inv, π.central z⁻¹, mul_left_comm ((_ * _ : ℝ) : ℂ), integral_const_mul, this, Mode.val, π.tr_eq]; ring)
  have t' := mean_adjoint ((bdd a).continuous_mul continuous_half) (Complex.continuous_ofReal.comp' k) π.continuous_e q π.norm_e_le
    ((v.const_mul (π.val A)).congr' (((eventually_flat 0).filter_mono far_le).mono fun w f => by
      beta_reduce
      rw [(f.mean_integral ((bdd a).continuous_mul continuous_half) (by (have mathRule0 := @GaussianFoundations.Zeros.Formula.Mode.continuous_e; fun_prop))).2, Mode.val, π.tr_eq, ← integral_div, ← integral_mul_const]
      congr 1; ext y
      have := π.bar.integral_char (fun x y => by simp only [central_W h c x, Z.pos_mul, add_comm]) (f.isBdd.continuous_mul k) y⁻¹
      have e (y) : mean w (fun z => W κ B z * π.e (y * z)) = π.χ 1 * ∫ z, (W κ B z * w (Z.pos z) : ℝ) * π.bar.char (z * y) := by
        rw [← integral_const_mul, mean]; congr 1; ext z; rw [π.central_e, Mode.e, π.bar_char]; push_cast; ring
      have o := e 1
      simp only [one_mul, mul_one, mul_comm _ (π.e _)] at o
      rw [e, this, o, π.bar_dim, π.bar_char y⁻¹, inv_inv]; ring))
  refine tendsto_nhds_unique t (t'.congr fun w => congrArg _ (funext fun z => ?_))
  simp only [← mul_assoc, integral_mul_const, ← Complex.ofReal_mul, integral_complex_ofReal]
  rw [← W_conv h a (bdd b), ← W_conv h b (bdd a), conv_comm c]

theorem exists_weights (h : 𝓔.Crosses κ) : Nonempty (Weights 𝓔 κ) := by
  suffices ∀ π : Mode Z, ∃ j, ∀ {A B}, 𝓔.Tame A → 𝓔.Tame B → Tendsto (mean · fun z => π.e z * W κ (conv A B) z) far (𝓝 (j * π.tr (conv A B))) by
    choose j t using this; exact ⟨h, j, t⟩
  intro π
  obtain ⟨β, ⟨t, c, -⟩, n⟩ := π.exists_mollifierFilter 𝓔
  have n : π.tr (conv β β) ≠ 0 := π.tr_conv (bdd t) (bdd t) c ▸ mul_ne_zero n (left_ne_zero_of_mul n)
  obtain ⟨s, q⟩ := bounded_W h t t
  obtain ⟨y, v⟩ := exists_mean fun z => norm_mul_le_of_le (π.norm_e_le z) (q z)
  refine ⟨y / π.tr (conv β β), fun a b => ?_⟩
  obtain ⟨r, p⟩ := bounded_W h a b
  obtain ⟨x, u⟩ := exists_mean fun z => norm_mul_le_of_le (π.norm_e_le z) (p z)
  have := mean_W h π (tame_conv a b) (tame_conv t t) (c.conv c) p q u v
  have := π.dim_ne
  convert u using 2
  simp only [Mode.val] at *; grind

end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/ExplicitFormula/LowFrequencyEnergy.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set ComplexConjugate
variable {Z : Flow} {𝓔 : Energy Z} {A B F : Z → ℝ} {κ : Measure Z} {c : Mode Z →₀ ℂ}

theorem Mode.tr_self (π : Mode Z) (a : IsBdd A) : π.tr (conv (transpose A) A) = π.sq A := by
  obtain ⟨σ, -, e⟩ := π.irr
  rw [tr, sq, ← e, σ.trace_transpose_conv _ a, σ.normSq_eq _ a]

theorem Mode.tr_swap (π : Mode Z) (a : IsBdd A) (b : IsBdd B) : π.tr (conv (transpose A) B) = conj (π.tr (conv (transpose B) A)) := by
  rw [← Irr.trace_transpose π.irr _ (b.transpose.conv a), transpose_conv, transpose_transpose]

theorem Mode.exists_pos (π : Mode Z) (𝓔 : Energy Z) : ∃ A, 𝓔.Tame A ∧ 0 < π.sq A := by
  obtain ⟨β, ⟨t, c, -⟩, n⟩ := π.exists_mollifierFilter 𝓔
  have n : π.tr (conv β β) ≠ 0 := π.tr_conv (bdd t) (bdd t) c ▸ mul_ne_zero n (left_ne_zero_of_mul n)
  exact ⟨β, t, (norm_pos_iff.2 n).trans_le ((Irr.norm_trace_conv_le π.irr _ (bdd t) (bdd t)).trans_eq
    (Real.mul_self_sqrt (Irr.normSq_nonneg π.irr _ (bdd t))))⟩

theorem HasTrigCoefficients.tame (h : HasTrigCoefficients c F) (p : 0 ≤ F) (b : 𝓔.Tame B) {L r w} (f : IsFlat L r w) : 𝓔.Tame (conv B (weightedProfile w F)) :=
  (smooth b.1 (h.isBdd f) (f.weightedProfile_nonneg p)).1

theorem HasTrigCoefficients.energy_le (h : HasTrigCoefficients c F) (p : 0 ≤ F) (b : 𝓔.Tame B) : ∃ C, ∀ᶠ w in flat, 𝓔.E (conv B (weightedProfile w F)) ≤ C := by
  refine ⟨((‖c (.plain 0)‖ + 1) * √(𝓔.E B)) ^ 2, ?_⟩
  filter_upwards [(h.tendsto_val (.plain 0)).norm.eventually_le_const (lt_add_one _), eventually_flat 0] with w l f
  refine (Real.sqrt_le_iff.1 ((smooth b.1 (h.isBdd f) (f.weightedProfile_nonneg p)).2.trans ?_)).2
  grw [← l, ← Complex.re_le_norm, halfMass_eq (f.weightedProfile_nonneg p), Mode.val, Mode.tr_eq]
  simp [Mode.char, Mode.plain, -Complex.ofReal_mul, integral_complex_ofReal]

namespace Weights
variable (J : Weights 𝓔 κ)

def m (π : Mode Z) : ℝ := (J.j π).re

theorem m_bar (π : Mode Z) : J.m π.bar = J.m π := by
  obtain ⟨A, a, p⟩ := π.exists_pos 𝓔
  have := tendsto_nhds_unique (J.tendsto π.bar a.transpose a) ((J.tendsto π a.transpose a).star.congr fun w => by simp [mean, ← integral_conj, π.bar_e])
  simpa [m, Mode.tr_self _ (bdd a), π.bar_sq, p.ne'] using congrArg Complex.re this

variable (h : HasTrigCoefficients c F) (p : 0 ≤ F) (a : 𝓔.Tame A) (b : 𝓔.Tame B)
include h a b

theorem tendsto_weil : Tendsto (fun w => weil κ (conv A (conv B (weightedProfile w F)))) far (𝓝 (∑ π ∈ c.support, c π * (J.j π * π.tr (conv A B))).re) := by
  refine ((Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ fun π _ => (J.tendsto π a b).const_mul (c π))).congr'
    (((eventually_flat 0).filter_mono far_le).mono fun w f => ?_)
  have t := tame_conv a b
  dsimp only [Function.comp]
  rw [← h.mean_eq f (Complex.continuous_ofReal.comp' (continuous_W J.crosses t)), ← conv_assoc (bdd a) (bdd b) (h.isBdd f), weil_conv J.crosses t (h.isBdd f)]
  simp [mean, ← Complex.ofReal_mul, integral_complex_ofReal, weightedProfile, mul_assoc, mul_left_comm (F _)]

include p

theorem eventually_energy_add_conv_wave_le {x : ℝ}
    (l : 𝓔.E A + (∑ π ∈ c.support, c π * (J.j π * π.tr (conv (transpose A) B))).re + (∑ π ∈ c.support, J.m π * ‖c π‖ ^ 2 * π.sq B) / 2 < x) :
    ∀ᶠ w in long, 𝓔.E (A + conv B (weightedProfile w F)) ≤ x := by
  obtain ⟨C, k⟩ := h.energy_le p b
  set y := (∑ π ∈ c.support, c π * (J.j π * π.tr (conv (transpose A) B))).re
  set z := ∑ π ∈ c.support, J.m π * ‖c π‖ ^ 2 * π.sq B
  refine (eventually_long (G := fun w => 𝓔.E (A + conv B (weightedProfile w F))) (a := y) (b := z) (C := C) (sub_pos.2 l) fun δ q => ?_).mono fun w => by simp
  let g (w) := (∑ π ∈ c.support, c π * (J.j π * (conj (π.val (weightedProfile w F)) * π.sq B))).re
  have t : Tendsto g flat (𝓝 z) := by
    refine ((Complex.continuous_re.tendsto' _ _ ?_).comp (tendsto_finsetSum _ fun π _ => (((h.tendsto_val π).star.mul_const _).const_mul _).const_mul _))
    exact (Complex.re_sum ..).trans (Finset.sum_congr rfl fun π _ => by simp [m, Complex.sq_norm, Complex.normSq_apply]; ring)
  obtain ⟨L, -, t⟩ := flat_basis.eventually_iff.1 (t.eventually_lt_const (lt_add_of_pos_right _ (half_pos q)))
  refine ⟨L, fun r w f l s o => ?_⟩
  have hom (s : ℝ) : g (s • w) = s * g w := by
    simp only [g, ← Complex.re_ofReal_mul, Finset.mul_sum]; congr 2; ext π; simp [weightedProfile_smul, Mode.val]; ring
  have le : g w ≤ r * (z + δ / 2) := by
    rcases f.mass_nonneg.eq_or_lt with rfl | n
    · simpa [f.eq_zero rfl] using (hom 0).le
    · rw [← inv_mul_le_iff₀ n, ← hom]; exact (t (inv_mul_cancel₀ n.ne' ▸ f.smul (inv_pos.2 n).le)).le
  have u := h.tame p b f
  have e : (∑ π ∈ c.support, c π * (J.j π * π.tr (conv (transpose (A + conv B (weightedProfile w F))) B))).re = y + g w := by
    have a := bdd a; have b := bdd b; have u := bdd u
    rw [← Complex.add_re, ← Finset.sum_add_distrib]; congr 2; ext π
    rw [transpose_add, add_conv a.transpose u.transpose b, Mode.tr, Irr.trace_add π.irr _ (a.transpose.conv b) (u.transpose.conv b), ← Mode.tr,
      π.tr_swap u b, ← conv_assoc b.transpose b (h.isBdd f), π.tr_conv (b.transpose.conv b) (h.isBdd f) (h.central_wave_function w), π.tr_self b]
    simp [mul_add]
  obtain ⟨r₁, b₁⟩ := exists_beyond (bdd (a.add u)).transpose
  obtain ⟨r₂, b₂⟩ := exists_beyond (bdd b)
  obtain ⟨M, big⟩ := exists_nat_ge (1 - r₁ - r₂)
  filter_upwards [(J.tendsto_weil h (a.add u).transpose b).eventually_le_const (u := y + r * z + δ) (by nlinarith),
    (k.and (eventually_flat M)).filter_mono far_le] with v l ⟨k, f⟩
  have v' := h.tame p b f
  have b₃ : Beyond M (weightedProfile v F) := fun z n => not_lt.1 (mt f.far (right_ne_zero_of_mul n))
  rw [weightedProfile_add, weightedProfile_smul, conv_add (bdd b) (h.isBdd ‹_›) ((h.isBdd f).smul s), conv_smul, ← add_assoc,
    cross J.crosses (a.add u) (v'.smul o.le) b₁ ((b₂.conv b₃).smul s) (by linarith), conv_smul, weil_smul, (𝓔.smul v'.1 o.le).2]
  grw [l, k]; linarith

theorem energy_add_trace_sum_add_sq_sum_nonneg :
    0 ≤ 𝓔.E A + (∑ π ∈ c.support, c π * (J.j π * π.tr (conv (transpose A) B))).re + (∑ π ∈ c.support, J.m π * ‖c π‖ ^ 2 * π.sq B) / 2 :=
  le_of_forall_gt_imp_ge_of_dense fun _ l =>
    have ⟨_, l, f⟩ := ((J.eventually_energy_add_conv_wave_le h p a b l).and ((eventually_flat 0).filter_mono long_le)).exists
    (𝓔.nonneg (a.add (h.tame p b f)).1).trans l

omit h p a b in
theorem m_one_nonneg : 0 ≤ J.m (.plain 0) := by
  obtain ⟨B, b, p⟩ := (Mode.plain 0).exists_pos 𝓔
  have := J.energy_add_trace_sum_add_sq_sum_nonneg (.const 1) zero_le_one .zero b
  simp at this; nlinarith

end Weights
end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/ExplicitFormula/ZetaComparison.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function ArithmeticFunction
open Complex (I)
open scoped ContDiff Convolution
variable {Z : Flow} {𝓔 : Energy Z} {A B : Z → ℝ} {κ : Measure Z} {a : ℝ → ℝ}

theorem tr_plain (t) (a : ℝ → ℝ) : (Mode.plain t).tr (fun z => a (Z.pos z)) = tilde a t := by
  rw [tilde, ← integral_comp_pos (Z := Z)]; simp [trace, Mode.plain]

theorem conv_plain (b : IsBdd B) (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ (conv B fun z => a (Z.pos z)) = (fun z => c (Z.pos z)) ∧
      ∀ t, tilde c t = tilde a t * (Mode.plain t).tr B := by
  have i : IsBdd fun z => a (Z.pos z) := .of_continuous (d.continuous.comp Z.continuous_pos) (hasCompactSupport_comp_pos k)
  let c := (fun x => ∫ g, B (Z.real x * g) ∂haar Z) ⋆ a
  have e : (conv B fun z => a (Z.pos z)) = fun z => c (Z.pos z) := by
    ext z; have := d.continuous
    rw [conv_apply', integral_split (by exact b.integrable_smul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)))]; simp [c, convolution, integral_mul_const, neg_add_eq_sub]
  refine ⟨c, k.contDiff_convolution_right _ (integrable_split.2 b.integrable).integral_prod_left.locallyIntegrable d, ?_, e, fun t => ?_⟩
  · simpa [e, comp_def] using (b.conv i).compact.comp_isClosedEmbedding Z.isometry_real.isClosedEmbedding
  · rw [← tr_plain (Z := Z), ← e, Mode.tr_conv _ b i (by simp [Central, add_comm]), Mode.val, tr_plain]; simp [Mode.plain]

theorem exists_tilde (t : ℝ) : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ 0 ≤ a ∧ tilde a t ≠ 0 := by
  have c : Continuous fun x : ℝ => Complex.exp ((1 / 2 + t * I) * x) := by fun_prop
  obtain ⟨δ, p, h⟩ := Metric.eventually_nhds_iff_ball.1 (((Complex.continuous_re.comp c).tendsto 0).eventually_const_lt (u := 0) (by simp))
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos p, half_lt_self p⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, b.nonneg', Complex.ne_zero_of_re_pos (lt_of_lt_of_eq ?_ (integral_re
    ((b.continuous.smul c).integrable_of_hasCompactSupport b.hasCompactSupport.smul_right)))⟩
  simp only [Pi.smul_apply', RCLike.smul_re]
  refine (b.continuous.mul (Complex.continuous_re.comp c)).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) b.hasCompactSupport.mul_right
    (fun x => ?_) (by simpa using (b.pos_of_mem_ball (Metric.mem_ball_self p)).ne')
  by_cases e : b x = 0
  · simp [e]
  · exact mul_nonneg b.nonneg (h x (b.support_eq.subset e)).le

def loss (κ : Measure Z) (n : ℕ) : ℝ := max (vonMangoldt n - κ.real {z | Z.pos z = Real.log n}) 0

theorem primes_le (h : 𝓔.Crosses κ) (c : Continuous a) (k : HasCompactSupport a) (p : ∀ x, 0 ≤ a x) (s : ∀ x, a x ≠ 0 → 1 ≤ x)
    (u : Summable fun n => loss κ n * a (Real.log n)) :
    ∫ x, a x ∂primeMeasure ≤ (∫ x, 2 * a x) + (∑' n, loss κ n * a (Real.log n) + ∫ z, a (Z.pos z) ∂cut κ) := by
  have := (isClass h).finite
  have q (n) : 0 ≤ loss κ n * a (Real.log n) := mul_nonneg (le_max_right ..) (p _)
  have p2 (x) : 0 ≤ 2 * a x := by linarith [p x]
  have n1 : 0 ≤ ∫ z, a (Z.pos z) ∂cut κ := integral_nonneg fun _ => p _
  have n2 := add_nonneg (tsum_nonneg (L := .unconditional _) q) n1
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall p) c.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (integral_nonneg p2) n2) ?_
  rw [ENNReal.ofReal_add (integral_nonneg p2) n2, ENNReal.ofReal_add (tsum_nonneg q) n1, ENNReal.ofReal_tsum_of_nonneg q u,
    ofReal_integral_eq_lintegral_ofReal ((c.integrable_of_hasCompactSupport k).const_mul 2) (.of_forall p2),
    ofReal_integral_eq_lintegral_ofReal ((c.comp' Z.continuous_pos).integrable_of_hasCompactSupport (hasCompactSupport_comp_pos k)) (.of_forall fun _ => p _),
    primeMeasure, lintegral_add_measure, lintegral_sum_measure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine add_le_add (lintegral_mono' Measure.restrict_le_self fun x => ?_) ?_
  · by_cases e : a x = 0
    · simp [e]
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul' (p x)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ two_pos ?_) (p x))
    linarith [Real.exp_le_exp.2 (show -2 * x ≤ -1 by linarith [s x e]), Real.exp_neg_one_lt_half]
  let S (n : ℕ) := Z.exp ⁻¹' {(n : ℝ)}
  have m (n) : MeasurableSet (S n) := Z.measurable_exp (.singleton _)
  grw [← setLIntegral_le_lintegral (μ := cut κ) (⋃ n, S n), lintegral_iUnion m fun i j n => .preimage _ (by simpa), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases e : a (Real.log n) = 0
  · simp [e]
  have l := s _ e
  have o : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at l))
  have e : S n = {z | Z.pos z = Real.log n} := by
    ext z
    change Real.exp (Z.pos z) = n ↔ Z.pos z = Real.log n
    rw [← Real.exp_eq_exp (x := Z.pos z) (y := Real.log n), Real.exp_log o]
  have f : κ (S n) ≠ ⊤ := e ▸ (h.finite (Z.isCompact_preimage_pos isCompact_singleton) (by simp; linarith)).ne
  rw [setLIntegral_congr_fun (m n) (g := fun _ => .ofReal (a (Real.log n))) fun z k => by simp [(e ▸ k).out], setLIntegral_const, cut,
    κ.restrict_eq_self (t := {z | 1 ≤ Z.pos z}) fun z k => l.trans (e ▸ k).out.ge, ← ofReal_measureReal f, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ← ENNReal.ofReal_mul' (p _), ← ENNReal.ofReal_mul (p _), e]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith [mul_le_mul_of_nonneg_right (show _ ≤ loss κ n from le_max_left ..) (p (Real.log n))]

def slide (a : ℝ → ℝ) (x ξ : ℝ) : ℝ := (Real.exp (x / 2))⁻¹ * a (ξ - x)

theorem tilde_slide (x t : ℝ) : tilde (slide a x) t = tilde a t * Complex.exp (t * x * I) := by
  rw [tilde, ← integral_add_right_eq_self _ x, tilde, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp [slide, ← Complex.exp_neg, mul_comm _ (a ξ : ℂ), mul_assoc, ← Complex.exp_add]; left; ring_nf

theorem slide_far (k : HasCompactSupport a) (r : ℝ) : ∀ᶠ x in atTop, ∀ ξ, slide a x ξ ≠ 0 → r ≤ ξ :=
  have ⟨b, h⟩ := k.isCompact.bddBelow
  (eventually_ge_atTop (r - b)).mono fun x l ξ n => by linarith [h (subset_tsupport a (right_ne_zero_of_mul n))]

theorem loss_slide (l : FiniteLoss κ) (c : Continuous a) (k : HasCompactSupport a) :
    (∀ x, Summable fun n => loss κ n * slide a x (Real.log n)) ∧ Tendsto (fun x => ∑' n, loss κ n * slide a x (Real.log n)) atTop (𝓝 0) := by
  obtain ⟨M, h⟩ := (show Continuous fun x => Real.exp (x / 2) * a x by fun_prop).bounded_above_of_compact_support k.mul_left
  have b (x n) : ‖loss κ n * slide a x (Real.log n)‖ ≤ loss κ n / √n * M := by
    rcases n.eq_zero_or_pos with rfl | p
    · simp [loss]
    refine le_of_eq_of_le (congrArg _ ?_) (norm_mul_le_of_le (a₁ := loss κ n / √n) (abs_of_nonneg (by unfold loss; positivity)).le (h (Real.log n - x)))
    rw [sub_div, Real.exp_sub, Real.exp_half (Real.log n), Real.exp_log (by positivity), slide]; field_simp
  refine ⟨fun x => (l.mul_right M).of_norm_bounded (b x), ?_⟩
  simpa using tendsto_tsum_of_dominated_convergence (g := fun _ => 0) (l.mul_right M) (fun n => tendsto_nhds_of_eventually_eq
    ((slide_far k (Real.log n + 1)).mono fun x h => mul_eq_zero_of_right _ (Not.imp_symm (h (Real.log n)) (by simp)))) (.of_forall b)

variable [Riemann]

theorem explicit_le (h : 𝓔.Crosses κ) (l : FiniteLoss κ) (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) (p : 0 ≤ a) {ε : ℝ} (q : 0 < ε) :
    ∃ L : ℕ, ∀ z, L ≤ Z.pos z → ∃ y : ℝ, HasSum (fun t => zetaOrder t * tilde a t * Complex.exp (t * Z.pos z * I)) y ∧
      W κ (fun z => a (Z.pos z)) z ≤ y + ε := by
  obtain ⟨u, t⟩ := loss_slide l d.continuous k
  have m : Tendsto (fun x => ∫ ξ, slide a x ξ) atTop (𝓝 0) := by
    simpa [slide, integral_const_mul, integral_sub_right_eq_self] using
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).inv_tendsto_atTop.mul_const (∫ ξ, a ξ)
  obtain ⟨r, b⟩ := ((slide_far k 1).and (((m.const_mul 2).add t).eventually_le_const (u := ε) (by simpa))).exists_forall_of_atTop
  refine ⟨⌈r⌉₊, fun z le => ?_⟩
  obtain ⟨s, b⟩ := b _ ((Nat.le_ceil r).trans le)
  have d' : ContDiff ℝ ∞ (slide a (Z.pos z)) := by unfold slide; fun_prop
  have k' : HasCompactSupport (slide a (Z.pos z)) := (k.comp_homeomorph (.subRight _)).mul_left
  have e := Riemann.explicit d' k' ((closure_minimal (show support (slide a (Z.pos z)) ⊆ Ici 1 from fun ξ m => s ξ m) isClosed_Ici).trans (Ici_subset_Ioi.2 one_pos))
  simp only [tilde_slide, ← mul_assoc] at e
  refine ⟨_, e, ?_⟩
  have := primes_le h d'.continuous k' (fun x => mul_nonneg (by positivity) (p _)) s (u _)
  have e : ((half z)⁻¹ • shift z fun z => a (Z.pos z)) = fun y => slide a (Z.pos z) (Z.pos y) := by ext; simp [shift, slide, half, sub_eq_add_neg]
  rw [W, ← weil_smul, e, weil, cut, setIntegral_eq_integral_of_forall_compl_eq_zero (s := {z | 1 ≤ Z.pos z}) fun y => Not.imp_symm (s _), integral_comp_pos,
    show comass _ = _ from integral_comp_pos fun ξ => Real.exp ξ * slide a (Z.pos z) ξ]
  rw [integral_const_mul] at this; linarith

omit [Riemann] in
theorem mean_series {b : ℝ → ℂ} (s : Summable b) (t : ℝ) :
    Tendsto (mean · fun z : Z => (Mode.plain t).e z * ∑' u, b u * Complex.exp (u * Z.pos z * I)) flat (𝓝 (b t)) := by
  have f := eventually_flat 0
  have n (u : ℝ) (z : Z) : ‖(Mode.plain t).e z * (b u * Complex.exp (u * Z.pos z * I))‖ = ‖b u‖ := by simp [Mode.plain_e, Complex.norm_exp]
  have := tendsto_tsum_of_dominated_convergence (g := fun u => if u = t then b u else 0) (s.norm.mul_left 1) (fun u => ?_)
    (f.mono fun w h u => h.norm_mean_le fun z => (n u z).le)
  · rw [tsum_ite_eq] at this
    refine this.congr' (f.mono fun w h => ?_)
    simp only [mean, ← tsum_mul_left]
    have := s.countable_support.to_subtype
    have e {g : ℝ → ℂ} (h : ∀ u, b u = 0 → g u = 0) : ∑' u, g u = ∑' u : support b, g u := (tsum_subtype_eq_of_support_subset (s := support b) (f := g) fun u => mt (h u)).symm
    rw [e (by simp +contextual), integral_tsum_of_summable_integral_norm fun _ => h.integrable_mul (by (have mathRule0 := @GaussianFoundations.Zeros.Formula.Mode.continuous_e; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)))]
    · exact congrArg _ (funext fun z => Eq.symm (e (by simp +contextual)))
    · simp only [norm_mul (w _ : ℂ), n, integral_mul_const]; exact (s.norm.subtype _).mul_left _
  simpa [← mean_const_mul, Mode.char, Mode.plain, mul_left_comm, eq_comm] using ((Mode.plain (Z := Z) u).tendsto_mean (.plain t)).const_mul (b u)

theorem Weights.j_tilde (J : Weights 𝓔 κ) (l : FiniteLoss κ) (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) (x : 𝓔.Tame A) (y : 𝓔.Tame B)
    (e : conv A B = fun z => a (Z.pos z)) (t : ℝ) : zetaOrder t * tilde a t = J.j (.plain t) * tilde a t := by
  have p : 0 ≤ a := fun ξ => by simpa [e] using (tame_conv x y).nonneg (Z.real ξ)
  have ex := e ▸ @explicit_le _ _ _ _ _ J.crosses l d k p
  obtain ⟨L, h⟩ := ex one_pos
  have s : Summable fun t => zetaOrder t * tilde a t := .of_norm <| by
    simpa [Complex.norm_exp] using (h (Z.real L) (by simp)).choose_spec.1.summable.norm
  let Y (z : Z) := ∑' t, zetaOrder t * tilde a t * Complex.exp (t * Z.pos z * I)
  have c : Continuous Y := continuous_tsum (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) s.norm (by simp [Complex.norm_exp])
  have := continuous_W J.crosses (tame_conv x y)
  have m (t) : Tendsto (mean · fun z => ((Y z).re - W κ (conv A B) z : ℝ) * (Mode.plain t).e z) far (𝓝 (zetaOrder t * tilde a t - J.j (.plain t) * tilde a t)) := by
    have := ((mean_series (Z := Z) s t).mono_left far_le).sub (J.tendsto (.plain t) x y)
    rw [show (Mode.plain t).tr (conv A B) = _ from e ▸ tr_plain t a] at this
    refine this.congr' (((eventually_flat L).filter_mono far_le).mono fun w f => ?_)
    refine (f.mean_sub (V := fun z => _ * Y z) (by (have mathRule0 := @GaussianFoundations.Zeros.Formula.Mode.continuous_e; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Zeros.Formula.Mode.continuous_e; fun_prop))).symm.trans (congrArg (integral _) (funext fun z => ?_))
    rcases lt_or_ge (Z.pos z) L with l | l
    · simp [f.far l]
    obtain ⟨y, h, -⟩ := h z l
    simp only [Y, h.tsum_eq, Complex.ofReal_re, Complex.ofReal_sub]; ring
  have o := m 0
  simp only [Mode.plain_e, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at o
  refine sub_eq_zero.1 (tendsto_nhds_unique (m t) (mean_null (by fun_prop) (fun ε q => (ex q).imp fun L h z l => ?_) o ?_ (by simp [Mode.plain_e, Complex.norm_exp])))
  · obtain ⟨y, h, l⟩ := h z l
    simp only [Y, h.tsum_eq, Complex.ofReal_re]; linarith
  have : tilde a 0 = (∫ ξ, a ξ * Real.exp (2⁻¹ * ξ) : ℝ) := by simp [tilde, ← integral_complex_ofReal]
  simpa [Riemann.centre, this, Weights.m] using mul_nonneg J.m_one_nonneg (integral_nonneg (μ := volume) fun ξ => mul_nonneg (p ξ) (Real.exp_pos (2⁻¹ * ξ)).le)

theorem Weights.j_plain (J : Weights 𝓔 κ) (l : FiniteLoss κ) (t : ℝ) : J.j (.plain t) = zetaOrder t := by
  obtain ⟨β, ⟨b, -, -⟩, n⟩ := (Mode.plain t).exists_mollifierFilter 𝓔
  have n := left_ne_zero_of_mul n
  obtain ⟨a, d, k, p, o⟩ := exists_tilde t
  have y := (smooth b.1 (.of_continuous (d.continuous.comp' Z.continuous_pos) (hasCompactSupport_comp_pos k)) fun _ => p _).1
  obtain ⟨a₁, d, k, e₁, t₁⟩ := conv_plain (bdd b) d k
  obtain ⟨a₂, d, k, e₂, t₂⟩ := conv_plain (bdd b) d k
  exact mul_right_cancel₀ (by simp [t₂, t₁, n, o]) (J.j_tilde l d k b (e₁ ▸ y) e₂ t).symm

end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/ExplicitFormula/LowerBoundGap.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped Matrix Matrix.Norms.Frobenius
variable {Z : Flow} {𝓔 : Energy Z} {A B F : Z → ℝ} {κ : Measure Z} {c : Mode Z →₀ ℂ} {S : Finset (Mode Z)} {π : Mode Z}

instance : DecidableEq (Mode Z) := Classical.decEq _

theorem HasTrigCoefficients.exists_nonneg (h : HasTrigCoefficients c F) : ∃ d G, HasTrigCoefficients d G ∧ 0 ≤ G ∧ ∀ π ≠ .plain 0, d π = c π :=
  have ⟨C, _, p⟩ := h.exists_const
  ⟨_, _, h.add (.const C), p, fun π n => by simp [n]⟩

theorem exists_minus (h : ∀ π ∈ S, π.bar ∈ S) : ∃ c F, HasTrigCoefficients c F ∧ 0 ≤ F ∧ ∀ π ≠ .plain 0, c π = if π ∈ S then -1 else 0 := by
  obtain ⟨F, t⟩ := HasTrigCoefficients.of_symm (c := .indicator S fun _ _ => -1) fun π => by
    simp [apply_ite conj, show π.bar ∈ S ↔ π ∈ S from ⟨by simpa using h π.bar, h π⟩]
  simpa using t.exists_nonneg

section
variable {σ : URep Z} (i : σ.Irreducible) (e : σ.char = π.χ)
include i e

theorem hat_central (b : IsBdd B) (h : Central B) : σ.hat (1 / 2 + π.t * I) B = π.val B • 1 := by
  rw [Mode.val, Mode.tr, ← e, σ.trace_eq _ b, σ.char_one]; exact h.hat b i _

variable (𝓔 σ π) in
def cone := closure (σ.hat (1 / 2 + π.t * I) '' {A | 𝓔.Tame A})

omit i e in
theorem cone_add {X Y} (x : X ∈ cone 𝓔 π σ) (y : Y ∈ cone 𝓔 π σ) : X + Y ∈ cone 𝓔 π σ := map_mem_closure₂ continuous_add x y <| by
  rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩
  exact ⟨_, a.out.add b, σ.hat_add _ (bdd a) (bdd b)⟩

theorem cone_smul (n : π ≠ .plain 0) (h : HasTrigCoefficients c F) {X} (x : X ∈ cone 𝓔 π σ) : c π • X ∈ cone 𝓔 π σ := by
  obtain ⟨d, G, h, p, k⟩ := h.exists_nonneg
  refine isClosed_closure.closure_subset (map_mem_closure (continuous_const_smul _) x ?_)
  rintro _ ⟨A, a, rfl⟩
  refine mem_closure_of_tendsto ((k π n ▸ h.tendsto_val π).smul_const _) ((eventually_flat 0).mono fun w f => ⟨_, h.tame p a f, ?_⟩)
  rw [σ.hat_conv _ (bdd a) (h.isBdd f), hat_central i e (h.isBdd f) (h.central_wave_function w), mul_smul_one]

theorem hat_mem_cone (n : π ≠ .plain 0) (a : IsBdd A) : σ.hat (1 / 2 + π.t * I) A ∈ cone 𝓔 π σ := by
  have pos {A} (a : IsBdd A) (p : 0 ≤ A) : σ.hat (1 / 2 + π.t * I) A ∈ cone 𝓔 π σ := by
    rw [← one_smul ℂ (σ.hat _ A)]
    refine mem_closure_of_tendsto ((π.tendsto_val 𝓔).smul_const _) ((eventually_mollifierFilter 𝓔 univ_mem).mono fun β ⟨_, t, c, _⟩ => ⟨_, (smooth t.1 a p).1, ?_⟩)
    rw [σ.hat_conv _ (bdd t) a, hat_central i e (bdd t) c, smul_one_mul]
  obtain ⟨c, F, h, -, k⟩ := exists_minus (S := {π, π.bar}) (by simp)
  convert cone_add (pos a.abs (abs_nonneg A)) (cone_smul i e n h (pos (a.abs.sub a) (sub_nonneg.2 (le_abs_self A))))
  simp [k π n, σ.hat_sub _ a.abs a]

end

theorem Mode.sq_conv (π : Mode Z) (a : IsBdd A) (b : IsBdd B) (c : Central B) : π.sq (conv A B) = ‖π.val B‖ ^ 2 * π.sq A := by
  obtain ⟨σ, i, e⟩ := π.irr
  simp only [Mode.sq, ← e, σ.normSq_eq _ a, σ.normSq_eq _ (a.conv b), σ.hat_conv _ a b, hat_central i e b c, mul_smul_one, norm_smul, mul_pow]

namespace Weights
variable (J : Weights 𝓔 κ)

def Q (S : Finset (Mode Z)) (A : Z → ℝ) : ℝ := (∑ π ∈ S, J.m π * π.sq A) / 2

theorem Q_pair (π : Mode Z) (A) : J.Q {π, π.bar} A = (if π = π.bar then J.m π / 2 else J.m π) * π.sq A := by
  split_ifs with h
  · simp [Q, ← h]; ring
  · rw [Q, Finset.sum_pair h, J.m_bar, π.bar_sq]; ring

variable (o : J.j (.plain 0) = 0)
include o

theorem exists_cancel (h : ∀ π ∈ S, π.bar ∈ S) : ∃ c F, HasTrigCoefficients c F ∧ 0 ≤ F ∧ (∀ π ∈ S, π ≠ .plain 0 → c π = -1) ∧
    ∀ {A}, 𝓔.Tame A → ∀ r ≥ 0, ∀ x > r ^ 2 * 𝓔.E A + (1 - 2 * r) * J.Q S A, ∀ᶠ w in long, 𝓔.E (r • A + conv A (weightedProfile w F)) ≤ x := by
  obtain ⟨c, F, t, p, k⟩ := exists_minus h
  refine ⟨c, F, t, p, fun π m n => by simp [k π n, m], fun {A} a r q x l => J.eventually_energy_add_conv_wave_le t p (a.smul q) a (lt_of_eq_of_lt ?_ l)⟩
  rw [(𝓔.smul a.1 q).2, add_assoc, Q, Complex.re_sum, Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr_of_eq_on_inter <;> intro π <;> rcases eq_or_ne π (.plain 0) with rfl | n <;> try (simp [m, o]; done)
  all_goals simp +contextual [k π n, π.tr_self (bdd a), m]
  intro; ring

theorem quadratic_nonneg (h : ∀ π ∈ S, π.bar ∈ S) (a : 𝓔.Tame A) {r : ℝ} (q : 0 ≤ r) : 0 ≤ r ^ 2 * 𝓔.E A + (1 - 2 * r) * J.Q S A :=
  have ⟨_, _, t, p, _, k⟩ := J.exists_cancel o h
  le_of_forall_gt_imp_ge_of_dense fun x l =>
    have ⟨_, l, f⟩ := ((k a r q x l).and ((eventually_flat 0).filter_mono long_le)).exists
    (𝓔.nonneg ((a.smul q).add (t.tame p a f)).1).trans l

theorem m_nonneg (π) : 0 ≤ J.m π := by
  obtain ⟨A, a, p⟩ := π.exists_pos 𝓔
  have := J.quadratic_nonneg o (S := {π, π.bar}) (by simp) a le_rfl
  rw [Q_pair] at this
  split_ifs at this <;> nlinarith

theorem term_nonneg (a : IsBdd A) (π) : 0 ≤ J.m π * π.sq A := mul_nonneg (J.m_nonneg o π) (Irr.normSq_nonneg π.irr _ a)

theorem Q_le (a : 𝓔.Fin A) (S) : J.Q S A ≤ 𝓔.E A := by
  have b := (𝓔.profile a).isBdd
  have t := (tendsto_finsetSum S fun π _ => (((π.tendsto_val 𝓔).norm.pow 2).mul_const (π.sq A)).const_mul (J.m π)).div_const 2
  simp only [norm_one, one_pow, one_mul] at t
  refine le_of_tendsto t ((eventually_mollifierFilter 𝓔 univ_mem).mono fun β ⟨_, t, c, one⟩ => ?_)
  obtain ⟨u, l⟩ := smooth a (bdd t) t.nonneg
  rw [one, one_mul, Real.sqrt_le_sqrt_iff (𝓔.nonneg a)] at l
  have := J.quadratic_nonneg o (S := S ∪ S.image Mode.bar) (by grind [Mode.bar_bar]) u zero_le_one
  simp only [← Mode.sq_conv _ b (bdd t) c, Q] at this ⊢
  linarith [Finset.sum_le_sum_of_subset_of_nonneg (S.subset_union_left (s₂ := S.image Mode.bar)) fun π _ _ => J.term_nonneg o (bdd u) π]

theorem summable (a : 𝓔.Fin A) : Summable fun π => J.m π * π.sq A :=
  summable_of_sum_le (J.term_nonneg o (𝓔.profile a).isBdd) fun S => (div_le_iff₀ two_pos).1 (J.Q_le o a S)

theorem Q_conv (n : π ≠ .plain 0) (a : 𝓔.Tame A) (b : 𝓔.Tame B) : J.Q {π, π.bar} (conv A B) ≤ J.Q {π, π.bar} A * J.Q {π, π.bar} B := by
  obtain ⟨c, F, t, p, v, k⟩ := J.exists_cancel o (S := {π, π.bar}) (by simp)
  refine ge_of_tendsto ((Continuous.tendsto' (f := fun δ => (J.Q {π, π.bar} A + δ) * (J.Q {π, π.bar} B + δ)) (by fun_prop) 0 _ (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun δ q => ?_)
  have l := (((t.tendsto_val π).norm.pow 4).mul_const (J.Q {π, π.bar} (conv A B))).mono_left long_le
  rw [v π (by simp) n, norm_neg, norm_one, one_pow, one_mul] at l
  refine le_of_tendsto l ?_
  filter_upwards [k a 0 le_rfl (J.Q {π, π.bar} A + δ) (by simpa), k b 0 le_rfl (J.Q {π, π.bar} B + δ) (by simpa),
    (eventually_flat 0).filter_mono long_le] with w x y f
  rw [zero_smul, zero_add] at x y
  have a' := t.tame p a f; have b' := t.tame p b f
  have u := 𝓔.conv a'.1 a'.2 b'.1 b'.2
  refine le_of_eq_of_le ?_ ((J.Q_le o u.1 {π, π.bar}).trans (u.2.trans (mul_le_mul x y (𝓔.nonneg b'.1) ((𝓔.nonneg a'.1).trans x))))
  obtain ⟨σ, i, e⟩ := π.irr
  simp only [Q_pair, Mode.sq, ← e, σ.normSq_eq, σ.hat_conv, IsBdd.conv, bdd a, bdd b, bdd a', bdd b', t.isBdd f, hat_central i e (t.isBdd f) (t.central_wave_function w),
    mul_one, mul_smul_comm, smul_mul_assoc, norm_smul]
  ring

theorem one_le (z : J.m π ≠ 0) : 1 ≤ J.m π := by
  have n : π ≠ .plain 0 := by rintro rfl; simp [m, o] at z
  have z := (J.m_nonneg o π).lt_of_ne' z
  obtain ⟨σ, i : σ.Irreducible, e⟩ := π.irr
  have mul {X Y} (x : X ∈ cone 𝓔 π σ) (y : Y ∈ cone 𝓔 π σ) : ‖X * Y‖ ^ 2 ≤ (if π = π.bar then J.m π / 2 else J.m π) * (‖X‖ ^ 2 * ‖Y‖ ^ 2) := by
    have Q := J.Q_pair π
    have p : 0 < if π = π.bar then J.m π / 2 else J.m π := by positivity
    generalize (if π = π.bar then J.m π / 2 else J.m π) = g at *
    refine sub_nonneg.1 (isClosed_Ici.closure_subset (map_mem_closure₂ (f := fun X Y => g * (‖X‖ ^ 2 * ‖Y‖ ^ 2) - ‖X * Y‖ ^ 2) (by fun_prop) x y ?_))
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩
    have := J.Q_conv o n a b
    simp only [Q, Mode.sq, ← e, σ.normSq_eq, σ.hat_conv, IsBdd.conv, bdd a, bdd b] at this
    exact sub_nonneg.2 (le_of_mul_le_mul_left (by linarith) p)
  let H := σ.hat (1 / 2 + π.t * I)
  have mem {A} (a : IsBdd A) : H A ∈ cone 𝓔 π σ := hat_mem_cone i e n a
  have key {A B M} (a : IsBdd A) (b : IsBdd B) (h : H A + I • H B = M) : ‖M * M‖ ^ 2 ≤ J.m π * (‖M‖ ^ 2 * ‖M‖ ^ 2) := by
    split_ifs at mul with r; swap
    · have : M ∈ cone 𝓔 π σ := by simpa [r, h] using cone_add (mem a) (cone_smul i e n (.re π (2 * I)) (mem b))
      exact mul this this
    have orth {A B} (a : IsBdd A) (b : IsBdd B) : ‖H A + I • H B‖ ^ 2 = ‖H A‖ ^ 2 + ‖H B‖ ^ 2 := by
      have s := π.tr_swap a b
      rw [← π.bar_tr, ← r] at s
      simp only [Mode.tr, ← e, σ.trace_eq, σ.hat_conv, IsBdd.conv, a, b, a.transpose, b.transpose, σ.hat_transpose'] at s
      rw [← Complex.ofReal_inj, Complex.ofReal_add]; simp only [← trace_star_mul]
      simp [add_mul, mul_add, show ((H A)ᴴ * H B).trace = ((H B)ᴴ * H A).trace from s, ← mul_assoc]
    have part {C} (c : IsBdd C) : ‖M * H C‖ ^ 2 ≤ J.m π / 2 * (‖M‖ ^ 2 * ‖H C‖ ^ 2) := by
      have := orth (a.conv c) (b.conv c)
      rw [show H (conv A C) = H A * H C from σ.hat_conv _ a c, show H (conv B C) = H B * H C from σ.hat_conv _ b c] at this
      rw [← h, add_mul, smul_mul_assoc, this, orth a b]; linarith [mul (mem a) (mem c), mul (mem b) (mem c)]
    have : ‖M * M‖ ≤ ‖M * H A‖ + ‖M * H B‖ := by nth_rw 2 [← h]; rw [mul_add]; exact norm_add_le_of_le le_rfl (by simp [norm_smul])
    grw [this, add_sq_le, part a, part b, ← h, orth a b]; linarith
  obtain ⟨a, d, k, -, t⟩ := exists_tilde π.t
  obtain ⟨v⟩ := i.1
  have b {c : Z → ℝ} (h : Continuous c) : IsBdd fun z => a (Z.pos z) * c z :=
    .of_continuous ((d.continuous.comp Z.continuous_pos).mul h) (hasCompactSupport_comp_pos k).mul_right
  have x : 0 < ‖tilde a π.t / σ.dim‖ := by simp [t, i.dim_pos]
  have l := key (b (c := fun z => (conj (σ.hom z v v)).re) (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))) (b (c := fun z => (conj (σ.hom z v v)).im) (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop)))
    (M := .single v v (tilde a π.t / σ.dim)) (by
      unfold H
      rw [σ.hat_pos_mul _ a (by simp [σ.real]), σ.hat_pos_mul _ a (by simp [σ.real])]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, σ.mean_apply]
      rw [← tilde, mul_left_comm I, ← mul_add, ← integral_const_mul,
        ← integral_add (integrable_haar (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))) (integrable_haar (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop)))]
      simp only [← mul_assoc, ← add_mul, mul_comm I (_ : ℝ), Complex.re_add_im, mul_comm (conj _), i.schur]
      simp [Matrix.single_apply, eq_comm, div_eq_mul_inv])
  generalize tilde a π.t / σ.dim = y at x l
  have s (y : ℂ) : ‖Matrix.single v v y‖ ^ 2 = ‖y‖ ^ 2 := by simp [frobenius_sq, Matrix.single_apply, apply_ite norm, ite_and]
  rw [Matrix.single_mul_single_same, s, s, norm_mul, mul_pow] at l
  exact (le_mul_iff_one_le_left (by positivity)).1 l

theorem discrete {χ} (h : χ ∈ Irr Z) (t : ℝ) : ∀ᶠ s in 𝓝 t, J.m ⟨χ, s, h⟩ ≠ 0 → s = t := by
  obtain ⟨A, a, p⟩ := Mode.exists_pos ⟨χ, t, h⟩ 𝓔
  have c : Continuous (normSq χ · A) := by
    obtain ⟨σ, -, rfl⟩ := h
    simp only [σ.normSq_eq _ (bdd a)]; exact (σ.continuous_hat (bdd a)).norm.pow 2
  filter_upwards [(c.tendsto t).eventually_const_lt (half_lt_self p), eventually_nhdsWithin_iff.1 ((((J.summable o a.1).comp_injective
    (i := fun s => ⟨χ, s, h⟩) fun _ _ => congrArg Mode.t).tendsto_cofinite_zero.mono_left (nhdsNE_le_cofinite t)).eventually_lt_const (half_pos p))] with s x y z
  exact by_contra fun n => (y n).not_gt (x.trans_le (le_mul_of_one_le_left ((half_pos p).trans x).le (J.one_le o z)))

end Weights
end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/EulerProduct/LocalCoefficients.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open Filter Topology Set MeasureTheory Metric ProbabilityTheory Zeta
open scoped ContDiff
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {N : ℕ} {θ : ℕ → Z}

theorem Zeta.measure_le {μ ν : Measure ℝ} (f : ∀ {K}, IsCompact K → K ⊆ Ioi 0 → μ K < ⊤) (g : ∀ {K}, IsCompact K → K ⊆ Ioi 0 → ν K < ⊤)
    (e : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 → ∫ ξ, φ ξ ∂μ = ∫ ξ, φ ξ ∂ν)
    {K} (c : IsCompact K) (p : K ⊆ Ioi 0) : μ K ≤ ν K := by
  obtain ⟨δ, δ₀, s⟩ := c.exists_cthickening_subset_open isOpen_Ioi p
  refine ge_of_tendsto (tendsto_measure_thickening_of_isClosed
    ⟨δ, δ₀, ((measure_mono (thickening_subset_cthickening δ K)).trans_lt (g c.cthickening s)).ne⟩ c.isClosed) (eventually_mem_nhdsWithin.mono fun r r₀ => ?_)
  obtain ⟨φ, d, k, s, m, one⟩ := exists_cutoff c (isOpen_Ioi.inter isOpen_thickening) (subset_inter p (self_subset_thickening r₀ K))
  rw [subset_inter_iff] at s
  refine ((integrable_right f d.continuous k s.1).measure_le_integral (.of_forall fun ξ => (m ξ).1) fun ξ n => (one ξ n).ge).trans ?_
  rw [e φ d k s.1]
  exact integral_le_measure (fun ξ _ => (m ξ).2) fun ξ n => (image_eq_zero_of_notMem_tsupport (n <| s.2 ·)).le

instance [Riemann] : IsFull := ⟨fun {Z _ κ S} h G => by
  have e (φ : ℝ → ℝ) (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) (p : tsupport φ ⊆ Ioi 0) : ∫ ξ, φ ξ ∂κ.map Z.pos = ∫ ξ, φ ξ ∂primeMeasure := by
    rw [integral_map (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) d.continuous.aestronglyMeasurable]
    simpa [integral_complex_ofReal] using (explicit_irr h G one_mem_irr d c p).unique
      ((Riemann.explicit d c p).congr_fun fun t => by simp [← S.conj 1 (-t), S.zeta t])
  have u : Ioi (0 : ℝ) = ⋃ n : ℕ × ℕ, Icc (1 / (n.1 + 1) : ℝ) n.2 := subset_antisymm
    (fun ξ p => by obtain ⟨n, l⟩ := exists_nat_one_div_lt p.out; exact mem_iUnion.2 ⟨(n, ⌈ξ⌉₊), l.le, Nat.le_ceil ξ⟩)
    (iUnion_subset fun n ξ m => n.1.one_div_pos_of_nat.trans_le m.1)
  rw [Full, ← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) primeMeasure_ae_pos, u, Measure.restrict_iUnion_congr]
  intro n
  have p := (subset_iUnion _ n).trans u.ge
  have := isFiniteMeasure_restrict.2 (map_lt_top h isCompact_Icc p).ne
  refine Measure.ext_of_Iic _ _ fun x => ?_
  simp only [Measure.restrict_apply measurableSet_Iic]
  exact (measure_le (map_lt_top h) primeMeasure_lt_top e (isCompact_Icc.inter_left isClosed_Iic) (inter_subset_right.trans p)).antisymm
    (measure_le primeMeasure_lt_top (map_lt_top h) (e · · · · |>.symm) (isCompact_Icc.inter_left isClosed_Iic) (inter_subset_right.trans p))⟩

set_option maxHeartbeats 2400000 in
theorem Full.exists_local (full : Full κ) {χ : Z → ℂ} {d : ℝ} (m : Measurable χ) (b : ∀ z, ‖χ z‖ ≤ d) : ∃ a : ℝ → ℂ, Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧
    ∀ f : ℝ → ℝ, Measurable f → Integrable f primeMeasure → f.support ⊆ Ioi 0 → ∫ z, f (Z.pos z) * χ z ∂κ = ∫ ξ, f ξ * a ξ ∂primeMeasure := by
  set μ := κ.restrict (Z.pos ⁻¹' Ioi 0)
  have P : MeasurePreserving Z.pos μ primeMeasure := ⟨Z.measurable_pos, (Measure.restrict_map Z.measurable_pos measurableSet_Ioi).symm.trans full⟩
  let ν := μ.withDensity fun z => ‖rampExponential 2 (Z.pos z)‖₊
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (P.integrable_comp_of_integrable (integrable_expTestFunction_primeMeasure (s := 2) (by simp))).2.ne
  have ma : Measurable fun ξ => ∫ z, χ z ∂condDistrib id Z.pos ν ξ := m.stronglyMeasurable.integral_kernel.measurable
  refine ⟨_, ma, fun ξ => by simpa using norm_integral_le_of_norm_le_const (μ := condDistrib id Z.pos ν ξ) (.of_forall b), fun f mf i s => ?_⟩
  let g (ξ) : ℂ := (f ξ / ‖rampExponential 2 ξ‖ : ℝ)
  have mg : Measurable g := by have hR : Measurable (rampExponential 2) := continuous_rampExponential.measurable; unfold g; fun_prop
  have cancel (ξ) (x : ℂ) : ‖rampExponential 2 ξ‖₊ • (g ξ * x) = f ξ * x := by
    rw [NNReal.smul_def, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, coe_nnnorm,
      mul_div_cancel_of_imp' (not_imp_not.1 fun n => by simpa [rampExponential] using s n)]
  have e (w : Z → ℂ) : ∫ z, f (Z.pos z) * w z ∂μ = ∫ z, g (Z.pos z) * w z ∂ν := by
    have hR : Measurable (rampExponential 2) := continuous_rampExponential.measurable
    rw [integral_withDensity_eq_integral_smul (by have hp := Z.measurable_pos; fun_prop)]; simp only [cancel]
  have hp := Z.measurable_pos
  have hR : Measurable (rampExponential 2) := continuous_rampExponential.measurable
  have split := compProd_map_condDistrib (μ := ν) Z.measurable_pos.aemeasurable aemeasurable_id
  have mF : Measurable fun p : ℝ × Z => g p.1 * χ p.2 := by fun_prop
  have := Measure.integral_compProd (split ▸ (integrable_map_measure mF.aestronglyMeasurable (by fun_prop)).2
    ((integrable_withDensity_iff_integrable_smul (by fun_prop)).2 (by
      simp only [Function.comp, cancel]; exact (P.integrable_comp_of_integrable i).ofReal.mul_bdd m.aestronglyMeasurable (.of_forall b))) :
    Integrable _ (ν.map Z.pos ⊗ₘ condDistrib id Z.pos ν))
  simp only [integral_const_mul, split] at this
  rw [integral_map (by fun_prop) mF.aestronglyMeasurable, integral_map (by fun_prop) (mg.fun_mul ma).aestronglyMeasurable] at this
  rw [← P.map_eq, integral_map (by fun_prop) (mf.complex_ofReal.fun_mul ma).aestronglyMeasurable, e, ← this, ← e]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => by simp [not_not.1 (n <| s ·)]).symm

theorem exists_obeys [Riemann] (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral) (frob : Frobenius κ N θ) (σ : URep Z)
    {ι : Type} [Fintype ι] {χ : ι → Z → ℂ} (irr : ∀ i, χ i ∈ Irr Z) (sum : σ.char = ∑ i, χ i) :
    ∃ a n, Obeys a σ.dim (∫ g, σ.char g ∂haar Z) n ∧ (∀ t, n t = ∑ i, S.m (χ i) (-t)) ∧
      ∀ p : ℕ, p.Prime → N ≤ p → ∀ j : ℕ, 0 < j → a (j * Real.log p) = σ.char (θ p ^ j) := by
  have full := IsFull.out h G
  obtain ⟨a, ma, le, e⟩ := full.exists_local σ.continuous_char.measurable σ.norm_char_le
  choose n hn using int
  refine ⟨a, fun t => ∑ i, n (χ i) (-t), ⟨ma, le, ?_, fun {φ} d c p => ?_⟩, by simp [hn], fun p hp l j j₀ => ?_⟩
  · simpa [← hn, Finset.sum_div] using summable_sum (s := .univ) fun i _ => (S.summable (χ i)).comp_injective neg_injective
  · have k (i) := Irr.continuous (irr i)
    rw [← e φ d.continuous.measurable (integrable_right primeMeasure_lt_top d.continuous c p) ((subset_tsupport _).trans p)]
    convert hasSum_sum (s := .univ) fun i _ => explicit_irr h G (irr i) d c p using 1
    · simp [hn, Finset.sum_mul]
    simp only [sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), Finset.sum_mul, integral_finsetSum _ fun i _ => ?_]
    exact integrable_crosses h (by have := d.continuous; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) ((hasCompactSupport_comp_pos c).comp_left Complex.ofReal_zero).mul_right
      fun z m => p (tsupport_pos φ (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_left m)))
  obtain ⟨pos, big⟩ := frob p hp l
  have l₀ := hp.log_pos
  have right : {j * Real.log p} ⊆ Ioi 0 := by simp; positivity
  have atom := primeMeasure_log (pow_ne_zero j hp.ne_zero)
  rw [Nat.cast_pow, Real.log_pow, ArithmeticFunction.vonMangoldt_apply_pow j₀.ne', ArithmeticFunction.vonMangoldt_apply_prime hp] at atom
  have slice := atom
  rw [← full, Measure.restrict_eq_self _ right, Measure.map_apply Z.measurable_pos (.singleton _)] at slice
  have ms : MeasurableSet {z | Z.pos z = j * Real.log p ∧ σ.char z = σ.char (θ p ^ j)} :=
    ((isClosed_eq Z.continuous_pos continuous_const).and (isClosed_eq σ.continuous_char continuous_const)).measurableSet
  have ae := ae_eq_of_subset_of_measure_ge (μ := κ)
    (s := {z | Z.pos z = j * Real.log p ∧ σ.char z = σ.char (θ p ^ j)}) (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ m => m.1)
    (slice.le.trans ((big j j₀).trans (measure_mono fun z m => by
      obtain ⟨g, rfl⟩ := isConj_iff.1 m
      exact ⟨by simp [pos], by rw [σ.char_comm]; simp⟩))) ms.nullMeasurableSet (by simp [slice])
  have := e (({j * Real.log p} : Set ℝ).indicator fun _ => 1) (measurable_const.indicator (.singleton _))
    ((integrableOn_const (by simp [atom])).integrable_indicator (.singleton _)) (support_indicator_subset.trans right)
  rw [integral_congr_ae (g := (Z.pos ⁻¹' {j * Real.log p}).indicator fun _ => σ.char (θ p ^ j)) (ae.mem_iff.mono fun z m => ?_),
    integral_congr_ae (μ := primeMeasure) (g := ({j * Real.log p} : Set ℝ).indicator fun _ => a (j * Real.log p)) (.of_forall fun ξ => ?_),
    integral_indicator_const _ (.singleton _), integral_indicator_const _ (Z.measurable_pos (.singleton _)), Measure.real, Measure.real, atom, slice] at this
  · exact (smul_right_injective ℂ (by simpa [l₀.le] using l₀.ne') this).symm
  · by_cases e : ξ = j * Real.log p <;> simp [e]
  · by_cases e : Z.pos z = j * Real.log p
    · simp [e, (m.2 e).2]
    · simp [e]

end GaussianFoundations.Zeros
end
end

-- Zeros/ExplicitFormula/CharacterAction.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped FourierTransform
variable {Z : Flow} {χ p : Z → ℂ} {a b : ℝ → ℂ} {β : Z → ℝ}

def lift (p : Z → ℂ) (a : ℝ → ℂ) (z : Z) : ℝ := (half z)⁻¹ * (a (Z.pos z) * p z).re

def idem (χ : Z → ℂ) (z : Z) : ℂ := χ 1 * χ z⁻¹

theorem lift_add : lift p (a + b) = lift p a + lift p b := by ext; simp only [lift, Pi.add_apply, add_mul, Complex.add_re, mul_add]
theorem lift_neg : lift p (-a) = -lift p a := by ext; simp only [lift, Pi.neg_apply, neg_mul, Complex.neg_re, mul_neg]

theorem IsContinuousCompactSupport.isBdd (h : IsContinuousCompactSupport a) (c : Continuous p) : IsBdd (lift p a) := have := h.1
  .continuous_mul (.of_continuous (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) (((hasCompactSupport_comp_pos h.2).mul_right (f' := p)).comp_left Complex.zero_re)) continuous_half_inv

theorem IsContinuousCompactSupport.integrable_mul (h : IsContinuousCompactSupport a) (c : Continuous p) : Integrable fun z => a (Z.pos z) * p z :=
  ((h.1.comp Z.continuous_pos).mul c).integrable_of_hasCompactSupport (hasCompactSupport_comp_pos h.2).mul_right

theorem IsContinuousCompactSupport.halfMass_le (h : IsContinuousCompactSupport a) {r} (l : ∀ z, ‖p z‖ ≤ r) : halfMass (lift p a) ≤ l1 a * r := by
  have i := integrable_comp_pos (Z := Z) (h.nice.2.norm.mul_const r)
  rw [l1, ← integral_mul_const, ← integral_comp_pos (Z := Z)]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) i (.of_forall fun z => ?_)
  change half z * |_| ≤ _
  rw [lift, abs_mul, abs_of_pos (inv_pos.2 (half_pos' z)), mul_inv_cancel_left₀ (half_ne z)]
  exact (Complex.abs_re_le_norm _).trans (norm_mul_le_of_le le_rfl (l z))

variable (h : χ ∈ Irr Z)

def mode (t : ℝ) : Mode Z := ⟨χ, -(2 * .pi) * t, h⟩

theorem mode_e (t z) : (mode h t).e z = ch (t * Z.pos z) * idem χ z := by
  simp [Mode.e, Mode.char, mode, idem, ch, Real.fourierChar_apply]; ring_nf

include h

theorem continuous_idem : Continuous (idem χ) := continuous_const.mul ((Irr.continuous h).comp continuous_inv)

theorem Central.integral_char (k : Central p) (c : Continuous p) (y) : ∫ g, p g * χ (g * y) ∂haar Z = (∫ g, p g * χ g ∂haar Z) / χ 1 * χ y := by
  obtain ⟨σ, i : σ.Irreducible, rfl⟩ := h
  let M := matrixIntegral₂ (haar Z) fun g => p g • σ.hom g
  have e (y) : ∫ g, p g * σ.char (g * y) ∂haar Z = (M * σ.hom y).trace := by
    rw [matrixIntegral_mul (integrable_entries (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))), trace_matrixIntegral (integrable_entries (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop)))]; simp [URep.char]
  have s := i.eq_smul_one (M := M) fun z => by
    rw [commute_iff_eq, ← σ.hom_toKer z, matrixIntegral_mul (integrable_entries (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))), mul_matrixIntegral (integrable_entries (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop)))]
    generalize toKer Z z = g
    ext u v
    rw [matrixIntegral_apply, ← integral_mul_right_eq_self _ g⁻¹, ← integral_mul_left_eq_self _ g, matrixIntegral_apply]
    simp only [smul_mul_assoc, mul_smul_comm, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv, k _ (g : Z)⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]
  have o := e 1
  simp only [mul_one, map_one] at o
  rw [e, o]; nth_rw 1 [s]; simp [URep.char]

theorem lift_lineConvolution (x : IsContinuousCompactSupport a) (y : IsContinuousCompactSupport b) :
    lift (idem χ) (lineConvolution a b) = conv (lift (idem χ) b) (lift (idem χ) a) + -conv (lift (idem χ) (I • b)) (lift (idem χ) (I • a)) := by
  ext z
  have c := continuous_idem h; have := y.1
  have e : lineConvolution a b (Z.pos z) * idem χ z = ∫ u, a (Z.pos u) * (b (Z.pos z - Z.pos u) * (idem χ u * idem χ (z * u⁻¹))) := by
    simp only [← mul_assoc (a _) (b _)]
    rw [integral_pos_mul (fun ξ => a ξ * b (Z.pos z - ξ)) fun t u => by
      simp [idem, mul_assoc, ← Z.real_neg, ← Z.real_comm, Irr.real_mul h]]
    have o := Irr.orthonormal h h
    simp only [← Irr.inv h, mul_comm (χ _) (χ _⁻¹)] at o
    simp only [idem, mul_assoc, mul_left_comm (χ _⁻¹) (χ 1), integral_const_mul, mul_inv_rev, inv_inv]
    rw [Central.integral_char h (p := fun z => χ z⁻¹) (fun x y => by simp [Irr.comm h x⁻¹]) ((Irr.continuous h).comp continuous_inv), o, lineConvolution, ite_true]
    field_simp
  rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, conv, conv, ← integral_sub ((y.isBdd c).integrable_conv (x.isBdd c) z)
    (((y.smul I).isBdd c).integrable_conv ((x.smul I).isBdd c) z), lift, e, ← RCLike.re_to_complex, ← integral_re (x.integrable_mul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))), ← integral_const_mul]
  congr 1; ext u; have := half_pos' u
  simp [lift, sub_eq_add_neg]; field_simp; ring

theorem conv_lift (c : Continuous β) (k : HasCompactSupport β) (n : Central β) :
    ∃ b : ℝ → ℂ, IsContinuousCompactSupport b ∧ (∀ t, 𝓕 b t = (mode h t).val β) ∧ ∀ a, Continuous a → conv β (lift (idem χ) a) = lift (idem χ) (lineConvolution b a) := by
  have := Irr.continuous h; have := continuous_idem h
  have i {f : Z → ℂ} (d : Continuous f) : Integrable fun z => (half z * β z : ℝ) * f z := ((IsBdd.of_continuous c k).continuous_mul continuous_half).integrable_smul d
  refine ⟨fun ξ => (∫ g : Z.ker, (half (Z.real ξ * g : Z) * β (Z.real ξ * g) : ℝ) * χ g ∂haar Z) / χ 1,
    ⟨(continuous_mean (by (have mathRule0 := @GaussianFoundations.Zeros.Formula.continuous_half; (have mathRule0 := @GaussianFoundations.Flow.continuous_real; fun_prop)))).div_const _, .intro (k.image Z.continuous_pos) fun ξ m => ?_⟩, fun t => ?_, fun a d => funext fun z => ?_⟩
  · have (g : Z.ker) : β (Z.real ξ * g) = 0 := image_eq_zero_of_notMem_tsupport fun k => m ⟨_, k, by simp⟩
    simp [this]
  · rw [fourier_eq_integral_mul_ch, Mode.val, Mode.tr_eq, integral_split (i (by (have mathRule0 := @GaussianFoundations.Zeros.Formula.Mode.continuous_char; fun_prop)))]
    simp only [← integral_div, ← integral_mul_const]
    congr 1; ext ξ; congr 1; ext g
    simp [Mode.char, mode, ch, Real.fourierChar_apply, Irr.real_mul h]; ring_nf
  trans (half z)⁻¹ * (∫ y, (half y * β y : ℝ) * (a (Z.pos (y⁻¹ * z)) * idem χ (y⁻¹ * z))).re
  · rw [conv_apply', ← RCLike.re_to_complex, ← integral_re (i (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))), ← integral_const_mul]
    congr 1; ext y; simp [lift]; ring
  rw [integral_split (i (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))), lift, lineConvolution, ← integral_mul_const]
  congr 3; ext ξ
  have := Central.integral_char h (p := fun g => (half (Z.real ξ * g : Z) * β (Z.real ξ * g) : ℝ)) (fun x y => by
    have : β (Z.real ξ * (x * y)) = β (Z.real ξ * (y * x)) := by rw [← mul_assoc, Z.real_comm, mul_assoc, n, mul_assoc]
    simp only [this, half_mul, mul_comm (half x)]) (by (have mathRule0 := @GaussianFoundations.Zeros.Formula.continuous_half; fun_prop)) z⁻¹
  trans (∫ g : Z.ker, (half (Z.real ξ * g : Z) * β (Z.real ξ * g) : ℝ) * χ (g * z⁻¹) ∂haar Z) * (a (Z.pos z - ξ) * χ 1)
  · rw [← integral_mul_const]; congr 1; ext g
    rw [idem, mul_inv_rev _ z, inv_inv, Irr.comm h z⁻¹, mul_assoc (Z.real ξ), Irr.real_mul h]; simp [neg_add_eq_sub]; ring
  · rw [this, idem]; ring

omit h in
theorem lift_flat (w : ℝ → ℝ) (a : ℝ → ℂ) : lift p (fun x => w x * a x) = weightedProfile w fun z => (a (Z.pos z) * p z).re := by
  ext; simp only [lift, weightedProfile, mul_assoc, Complex.re_ofReal_mul]; ring

theorem exists_trigCoefficients_of_mem_sines (m : a ∈ sines) : ∃ c, HasTrigCoefficients c fun z => (a (Z.pos z) * idem χ z).re := by
  induction m using Submodule.closure_induction with
  | zero => exact ⟨0, by simp [HasTrigCoefficients]⟩
  | add a b _ _ x y => exact ⟨_, by simpa only [Pi.add_def, add_mul, Complex.add_re] using x.choose_spec.add y.choose_spec⟩
  | smul_mem r a m => obtain ⟨t, rfl⟩ := m; exact ⟨_, by simpa only [mode_e, Pi.smul_apply, smul_eq_mul, mul_assoc] using HasTrigCoefficients.re (mode h t) r⟩

end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/ExplicitFormula/UpperBound.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set
open Complex (I)
open scoped FourierTransform
variable {Z : Flow} {𝓔 : Energy Z} {A B C F β : Z → ℝ} {κ : Measure Z} {c : Mode Z →₀ ℂ} {χ : Z → ℂ} {q : ℝ}

theorem N_lineConvolution (a : 𝓔.Tame A) (h : χ ∈ Irr Z) {u v} (x : IsContinuousCompactSupport u) (y : IsContinuousCompactSupport v) {r : ℝ}
    (l : ∀ k ∈ ({1, I} : Finset ℂ), ∀ B, IsBdd B → N 𝓔 A (conv B (lift (idem χ) (k • u))) ≤ r * N 𝓔 A B) :
    N 𝓔 A (lift (idem χ) (lineConvolution u v)) + N 𝓔 A (lift (idem χ) (I • lineConvolution u v)) ≤ 2 * r * (N 𝓔 A (lift (idem χ) v) + N 𝓔 A (lift (idem χ) (I • v))) := by
  have c := continuous_idem h
  have k {v} (y : IsContinuousCompactSupport v) : N 𝓔 A (lift (idem χ) (lineConvolution u v)) ≤ r * N 𝓔 A (lift (idem χ) v) + r * N 𝓔 A (lift (idem χ) (I • v)) := by
    grw [lift_lineConvolution h x y, N_add a ((y.isBdd c).conv (x.isBdd c)) (((y.smul I).isBdd c).conv ((x.smul I).isBdd c)).neg, N_neg,
      ← l 1 (by simp) _ (y.isBdd c), l I (by simp) _ ((y.smul I).isBdd c), one_smul]
  have := k (y.smul I)
  rw [lineConvolution_smul, smul_smul, Complex.I_mul_I, neg_one_smul, lift_neg, N_neg] at this
  linarith [k y]

theorem semi (a : 𝓔.Tame A) (h : χ ∈ Irr Z) : ∃ C, Semi IsContinuousCompactSupport (fun b => N 𝓔 A (lift (idem χ) b) + N 𝓔 A (lift (idem χ) (I • b))) C := by
  have c := continuous_idem h
  have l (z) : ‖idem χ z‖ ≤ ‖χ 1‖ * ‖χ 1‖ := le_of_eq_of_le (by simp [mode_e]) ((mode h 0).norm_e_le z)
  have d := mul_self_nonneg ‖χ 1‖
  generalize ‖χ 1‖ * ‖χ 1‖ = D at l d
  have s := Real.sqrt_nonneg (𝓔.E A)
  refine ⟨2 * D * √(𝓔.E A) + 2 * D + 1, by positivity, fun _ => add_nonneg N_nonneg N_nonneg, fun {b} x => ?_, fun x y => ?_, fun {u v} x y => ?_⟩
  · grw [(le_conv a (x.isBdd c)).N_le, (le_conv a ((x.smul I).isBdd c)).N_le, x.halfMass_le l, (x.smul I).halfMass_le l, l1_smul, Complex.norm_I]
    nlinarith [l1_nonneg b]
  · simp only [smul_add, lift_add]
    linarith [N_add a (x.isBdd c) (y.isBdd c), N_add a ((x.smul I).isBdd c) ((y.smul I).isBdd c)]
  refine (N_lineConvolution a h x y (r := l1 u * D) fun k n B b => ?_).trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg N_nonneg N_nonneg))
  · refine (N_conv a b ((x.smul k).isBdd c) (·.conv_bdd ((x.smul k).isBdd c))).trans (mul_le_mul_of_nonneg_right ?_ N_nonneg)
    simpa [l1_smul, show ‖k‖ = 1 by aesop] using (x.smul k).halfMass_le l
  · nlinarith [l1_nonneg u, mul_nonneg d s]

structure IsTrigPolynomialLimit (𝓔 : Energy Z) (A B : Z → ℝ) : Prop where
  bdd : IsBdd B
  near : ∀ δ > 0, ∃ c F, HasTrigCoefficients c F ∧ ∀ᶠ w in flat, N 𝓔 A (B - weightedProfile w F) ≤ δ

theorem IsTrigPolynomialLimit.add (a : 𝓔.Tame A) (b : IsTrigPolynomialLimit 𝓔 A B) (c : IsTrigPolynomialLimit 𝓔 A C) : IsTrigPolynomialLimit 𝓔 A (B + C) := by
  refine ⟨b.1.add c.1, fun δ p => ?_⟩
  obtain ⟨_, F, s, x⟩ := b.2 _ (half_pos p)
  obtain ⟨_, G, t, y⟩ := c.2 _ (half_pos p)
  refine ⟨_, _, s.add t, ?_⟩
  filter_upwards [x, y, eventually_flat 0] with w x y f
  exact le_of_eq_of_le (congrArg _ (by ext; simp [weightedProfile]; ring)) ((N_add a (b.1.sub (s.isBdd f)) (c.1.sub (t.isBdd f))).trans (by linarith))

namespace Weights
variable (J : Weights 𝓔 κ) (o : J.j (.plain 0) = 0)
include o

theorem energy_null (h : HasTrigCoefficients c F) (p : 0 ≤ F) (z : ∀ π ≠ .plain 0, J.m π ≠ 0 → c π = 0) (a : 𝓔.Tame A) {δ} (q : 0 < δ) :
    ∀ᶠ w in long, IsSeminormBound 𝓔 (conv A (weightedProfile w F)) δ := by
  filter_upwards [J.eventually_energy_add_conv_wave_le h p .zero a (x := δ ^ 2) (by
    rw [Finset.sum_eq_zero (f := fun π => J.m π * _ * _) fun π k => by
      simp [show J.m π = 0 from by_contra fun n => Finsupp.mem_support_iff.1 k (z π (by rintro rfl; simp [m, o] at n) n)]]
    simp; positivity), long_le (eventually_flat 0)] with w l f
  exact .of_tame (h.tame p a f) (Real.sqrt_le_iff.2 ⟨q.le, by simpa using l⟩)

theorem exists_const (h : HasTrigCoefficients c F) (a : 𝓔.Tame A) {δ} (q : 0 < δ) :
    ∃ d G, HasTrigCoefficients d G ∧ 0 ≤ G ∧ (∀ π ≠ .plain 0, d π = c π) ∧ ∀ᶠ w in long, IsSeminormBound 𝓔 (conv A (weightedProfile w F) - conv A (weightedProfile w G)) δ := by
  obtain ⟨C, n, p⟩ := h.exists_const
  refine ⟨_, _, h.add (.const C), p, fun π n => by simp [n], ?_⟩
  filter_upwards [J.energy_null o (.const C) (fun _ => n) (fun π n => by simp [n]) a q, long_le (eventually_flat 0)] with w l f
  convert l.neg
  rw [← conv_sub (bdd a) (h.isBdd f) ((h.add (.const C)).isBdd f), ← conv_neg]; congr 1; ext; simp [weightedProfile]; ring

theorem exists_small (h : χ ∈ Irr Z) {t} (z : J.m (mode h t) = 0) {δ} (q : 0 < δ) :
    ∃ a : ℝ → ℂ, IsContinuousCompactSupport a ∧ 𝓕 a t = 1 ∧ ∀ k ∈ ({1, I} : Finset ℂ), IsSeminormBound 𝓔 (lift (idem χ) (k • a)) (δ + δ) := by
  obtain ⟨β, ⟨a, c, -⟩, n⟩ := (mode h t).exists_mollifierFilter 𝓔
  obtain ⟨b, x, v, e⟩ := conv_lift h a.2 a.compact c
  have small (k : ℂ) : ∀ᶠ w in long, IsSeminormBound 𝓔 (conv β (weightedProfile w fun z => (k * ((mode h t).val β)⁻¹ * (mode h t).e z).re)) (δ + δ) := by
    obtain ⟨d, G, g, p, e, l⟩ := J.exists_const o (.re (mode h t) (k * ((mode h t).val β)⁻¹)) a q
    filter_upwards [l, J.energy_null o g p (fun π k n => by
      simp [e π k, show π ≠ mode h t from fun e => n (e ▸ z), show π ≠ (mode h t).bar from fun e => n (by rwa [e, m_bar])]) a q] with w l k
    simpa only [sub_add_cancel] using l.add k
  obtain ⟨w, l, f⟩ := (((eventually_all_finset {1, I}).2 fun k _ => small k).and ((eventually_flat 0).filter_mono long_le)).exists
  have y := (f.cc (Submodule.subset_span ⟨t, rfl⟩)).smul ((mode h t).val β)⁻¹
  refine ⟨_, x.lineConvolution y, by rw [x.nice.fourier_lineConvolution y.nice, fourier_smul', f.fourier, v, mul_one, mul_inv_cancel₀ n], fun k m => ?_⟩
  rw [← lineConvolution_smul, ← e _ (y.smul k).1]
  convert l k m using 2
  simp only [mode_e, ← mul_assoc]
  rw [← lift_flat w fun x => k * _ * ch (t * x)]; congr 1; ext; simp; ring

theorem wavy_lift_idem (a : 𝓔.Tame A) (h : χ ∈ Irr Z) {b} (x : IsContinuousCompactSupport b) : IsTrigPolynomialLimit 𝓔 A (lift (idem χ) b) := by
  obtain ⟨C, s⟩ := semi a h
  refine ⟨x.isBdd (continuous_idem h), fun δ q => ?_⟩
  obtain ⟨F, m, l⟩ := s.near (Z := {t | J.m (mode h t) ≠ 0})
    (fun t => (((continuous_const_mul (-(2 * Real.pi))).tendsto t).eventually (J.discrete o h _)).mono fun s k n => by simpa using k n)
    (fun t z => by
      obtain ⟨u, y, one, l⟩ := J.exists_small o h (not_not.1 z) (δ := 1 / 8) (by norm_num)
      exact ⟨u, y, one, fun v k => (N_lineConvolution a h y k fun k m B b => N_conv a b (l k m).isBdd (·.conv (l k m))).trans_eq (by ring)⟩) x δ q
  obtain ⟨c, t⟩ := exists_trigCoefficients_of_mem_sines h m
  refine ⟨c, _, t, l.mono fun w l => le_of_add_le_of_nonneg_left ?_ (N_nonneg (𝓔 := 𝓔) (A := A) (B := lift (idem χ) (I • (b - fun x => w x * F x))))⟩
  rwa [← lift_flat, sub_eq_add_neg (lift _ b), ← lift_neg, ← lift_add, ← sub_eq_add_neg]

theorem wavy_lift_of_mem_span (a : 𝓔.Tame A) {p} (m : p ∈ Submodule.span ℂ (Irr Z)) {b} (x : IsContinuousCompactSupport b) : IsTrigPolynomialLimit 𝓔 A (lift p b) := by
  induction m using Submodule.closure_induction with
  | zero => convert J.wavy_lift_idem o a one_mem_irr .zero using 1; ext; simp [lift]
  | add p q _ _ u v => convert u.add a v; ext; simp [lift]; ring
  | smul_mem r χ h =>
    convert J.wavy_lift_idem o a (Irr.star h) (x.smul (r / χ 1)) using 1
    have : χ 1 ≠ 0 := (mode h 0).dim_ne
    ext z; unfold lift; congr 2; simp [idem, ← Irr.inv h]; field_simp

set_option maxHeartbeats 850000 in
theorem isTrigPolynomialLimit_of_central (a : 𝓔.Tame A) (b : 𝓔.Tame β) (c : Central β) : IsTrigPolynomialLimit 𝓔 A β := by
  have test {B} (m : B ∈ flowTestFunctions Z) : IsTrigPolynomialLimit 𝓔 A fun z => (half z)⁻¹ * ∫ g, B (g * z * (g : Z)⁻¹) ∂haar Z := by
    induction m using flowTestFunctions.induction with
    | gen φ p d k m =>
      have := polys.continuous m
      have ip (z : Z) := integrable_haar (Z := Z) (c := fun g => p (g * z * (g : Z)⁻¹)) (by fun_prop)
      convert J.wavy_lift_of_mem_span o a (polys.mean_conj m) (b := fun x => φ x) ⟨Complex.continuous_ofReal.comp d.continuous, k.comp_left Complex.ofReal_zero⟩
      rw [lift, Complex.re_ofReal_mul, ← RCLike.re_to_complex, ← integral_re (ip _)]; simp [integral_const_mul]
    | add B C m n u v =>
      have := flowTestFunctions.continuous m; have := flowTestFunctions.continuous n
      have iB (z : Z) := integrable_haar (Z := Z) (c := fun g => B (g * z * (g : Z)⁻¹)) (by fun_prop)
      have iC (z : Z) := integrable_haar (Z := Z) (c := fun g => C (g * z * (g : Z)⁻¹)) (by fun_prop)
      convert u.add a v
      simp only [Pi.add_apply]; rw [integral_add (iB _) (iC _), mul_add]
  refine ⟨bdd b, fun δ q => ?_⟩
  obtain ⟨R, s⟩ := (b.compact.image Z.continuous_pos).isBounded.subset_ball 0
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt (half_pos q) (volume.real (Metric.ball (0 : ℝ) R) * √(𝓔.E A))
  have s := (tsupport_mul_subset_right (f := half)).trans (image_subset_iff.1 s)
  obtain ⟨B, m, u, v⟩ := flowTestFunctions.dense (continuous_half.fun_mul b.2) b.compact.mul_left Metric.isOpen_ball s p
  have k := test m
  obtain ⟨d, F, t, n⟩ := k.2 _ (half_pos q)
  refine ⟨d, F, t, ?_⟩
  filter_upwards [n, eventually_flat 0] with w n f
  have := N_add a ((bdd b).sub k.1) (k.1.sub (t.isBdd f))
  rw [sub_add_sub_cancel] at this
  suffices h : halfMass (β - fun z : Z => (half z)⁻¹ * ∫ g : Z.ker, B (g * z * (g : Z)⁻¹) ∂haar Z) ≤ volume.real (Metric.ball (0 : ℝ) R) • ε by
    grw [this, n, (le_conv a ((bdd b).sub k.1)).N_le, h, smul_eq_mul]; linarith
  have i := integrable_comp_pos (Z := Z) ((integrableOn_const (C := ε) (measure_ball_ne_top (x := (0 : ℝ)) (r := R))).integrable_indicator measurableSet_ball)
  rw [← integral_indicator_const _ measurableSet_ball, ← integral_comp_pos (Z := Z)]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) i (.of_forall fun z => ?_)
  have le (y) : ‖half y * β y - B y‖ ≤ (Metric.ball 0 R).indicator (fun _ => ε) (Z.pos y) := by
    by_cases h : Z.pos y ∈ Metric.ball 0 R
    · rw [indicator_of_mem h]; exact abs_le.2 ⟨by linarith [v y], by linarith [v y]⟩
    · rw [indicator_of_notMem h, image_eq_zero_of_notMem_tsupport (mt (@u y) h), image_eq_zero_of_notMem_tsupport (f := fun y => half y * β y) (mt (@s y) h)]; simp
  have := flowTestFunctions.continuous m
  have x := norm_integral_le_of_norm_le_const (μ := haar Z) (f := fun g => half z * β z - B (g * z * (g : Z)⁻¹))
    (C := (Metric.ball 0 R).indicator (fun _ => ε) (Z.pos z)) (.of_forall fun g => by simpa [half, c _ (g : Z)⁻¹] using le (g * z * (g : Z)⁻¹))
  rw [integral_sub (integrable_const _) (integrable_haar (by fun_prop))] at x
  change half z * |_ - _| ≤ _
  rw [← abs_of_pos (half_pos' z), ← abs_mul]; simpa [mul_sub] using x

theorem sqrt_Q_add (a : IsBdd A) (b : IsBdd B) (S) : √(J.Q S (A + B)) ≤ √(J.Q S A) + √(J.Q S B) := by
  have p := S.sum_nonneg fun π _ => J.term_nonneg o a π
  have q := S.sum_nonneg fun π _ => J.term_nonneg o b π
  simp only [Q, Real.sqrt_div' _ zero_le_two, ← add_div]
  gcongr 1
  grw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt p, Real.sq_sqrt q, mul_assoc, ← Real.sum_sqrt_mul_sqrt_le S (J.term_nonneg o a) (J.term_nonneg o b)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun π _ => ?_
  have m := J.m_nonneg o π
  grw [Mode.sq, (Real.sqrt_le_iff.1 (Irr.sqrt_normSq_add_le π.irr π.t a b)).2, Real.sqrt_mul m, Real.sqrt_mul m, mul_mul_mul_comm, Real.mul_self_sqrt m, add_sq, Real.sq_sqrt (Irr.normSq_nonneg π.irr _ a), Real.sq_sqrt (Irr.normSq_nonneg π.irr _ b)]
  linarith

theorem energy_conv_le (a : 𝓔.Tame A) (b : IsMollifier 𝓔 β) (h : ∀ S, J.Q S (conv A β) ≤ q) : 𝓔.E (conv A β) ≤ q := by
  have x := tame_conv a b.tame
  have q0 : 0 ≤ q := by simpa [Q] using h ∅
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨η, e, cancel⟩ := 𝓔.cancel x.1 x.2 _ (half_pos p)
  obtain ⟨δ, d, l₁, l₂⟩ := (((show Continuous fun δ : ℝ => (3 * δ) ^ 2 by fun_prop).tendsto 0 |>.eventually_le_const (u := η) (by simpa)).and
    ((show Continuous fun δ => (√q + 7 * δ) ^ 2 by fun_prop).tendsto 0 |>.eventually_le_const (u := q + ε / 2) (by simpa [q0]))).exists_gt
  obtain ⟨_, F, t, near⟩ := (J.isTrigPolynomialLimit_of_central o a b.tame b.central).2 δ d
  obtain ⟨c, G, g, n, -, const⟩ := J.exists_const o t a d
  have lim := ((tendsto_finsetSum c.support fun π _ => (((g.tendsto_val π).norm.pow 2).const_mul (J.m π)).mul_const (π.sq A)).div_const 2).sqrt
  have up := @eventually_energy_add_conv_wave_le _ _ _ _ _ _ _ J g n .zero a
  generalize (∑ π ∈ c.support, J.m π * ‖c π‖ ^ 2 * π.sq A) / 2 = r at lim up
  obtain ⟨w, ⟨const, up⟩, ⟨near, f⟩, lim⟩ := ((const.and (up (x := (√r + δ / 2) ^ 2) (by simpa using Real.lt_sq_of_sqrt_lt (by linarith)))).and
    (((near.and (eventually_flat 0)).and (lim.eventually_const_le (sub_lt_self _ (half_pos d)))).filter_mono long_le)).exists
  simp only [mul_assoc, ← Mode.sq_conv _ (bdd a) (g.isBdd f) (g.central_wave_function w), ← Q.eq_1] at lim
  have y := g.tame n a f
  have := (le_N a ((bdd b.tame).sub (t.isBdd f)) (near.trans_lt (lt_add_of_pos_right δ d))).add const
  rw [conv_sub (bdd a) (bdd b.tame) (t.isBdd f), sub_add_sub_cancel] at this
  obtain ⟨R', R, u, v, e, l⟩ := this
  rw [sub_eq_sub_iff_add_eq_add] at e
  rw [zero_add, ← Real.sqrt_le_left (by positivity)] at up
  have tri := J.sqrt_Q_add o (bdd u).neg (bdd (x.add v)) c.support
  grw [J.sqrt_Q_add o (bdd x) (bdd v), e, neg_add_cancel_left, show J.Q _ (-R') = J.Q c.support R' by simp [Q], h, J.Q_le o u.1, J.Q_le o v.1] at tri
  have := cancel R v.1 v.2 ((Real.sqrt_le_iff.1 (by linarith [Real.sqrt_nonneg (𝓔.E R')])).2.trans l₁)
  rw [e] at this
  linarith [(Real.sqrt_le_iff.1 ((𝓔.add u.1 y.1).2.trans (by linarith [Real.sqrt_nonneg (𝓔.E R)]))).2.trans l₂]

theorem Q_mollifierFilter (a : IsBdd A) (b : IsMollifier 𝓔 β) (S) : J.Q S (conv A β) ≤ J.Q S A := by
  unfold Q; gcongr with π
  · exact J.m_nonneg o π
  · simpa [b.one, conv_comm b.central] using Irr.normSq_conv_le_right π.irr π.t (bdd b.tame) a

theorem energy_le (a : IsOpenProfile A) (h : ∀ S, J.Q S A ≤ q) : 𝓔.Fin A ∧ 𝓔.E A ≤ q := of_mollifierFilter a fun β b =>
  have t : 𝓔.Tame (conv A β) := conv_comm b.central A ▸ (smooth b.tame.1 a.isBdd a.nonneg).1
  of_mollifierFilter (𝓔.profile t.1) fun _ c => ⟨(tame_conv t c.tame).1,
    J.energy_conv_le o t c fun S => (J.Q_mollifierFilter o (bdd t) c S).trans ((J.Q_mollifierFilter o a.isBdd b S).trans (h S))⟩

end Weights
end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/ExplicitFormula/Strips.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set
open Complex (I)
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {γ : Z → ℝ}

def strip (γ : Z → ℝ) (z : Z) : ℝ := (Ioo 0 1).indicator 1 (Z.pos z) * γ z

theorem tilde_strip (t : ℝ) : ‖tilde ((Ioo 0 1).indicator 1) t‖ ^ 2 ∈ Icc ((1 / 2) ^ 2 / (1 + t ^ 2)) (4 * (Real.exp (1 / 2) + 1) ^ 2 / (1 + t ^ 2)) := by
  have e : tilde ((Ioo 0 1).indicator 1) t = ∫ x in (0 : ℝ)..1, Complex.exp ((1 / 2 + t * I) * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo, tilde]
    congr 1; ext x; by_cases h : x ∈ Ioo 0 1 <;> simp [h]
  have n : ‖Complex.exp (1 / 2 + t * I)‖ = Real.exp (1 / 2) := by simp [Complex.norm_exp]
  have d : ‖1 / 2 + t * I‖ ^ 2 = 1 / 4 + t ^ 2 := by simp [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e, integral_exp_mul_complex (Complex.ne_zero_of_re_pos (by simp)), norm_div, div_pow ‖_‖, d]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  constructor
  · gcongr
    · grw [← norm_sub_norm_le, n, ← Real.add_one_le_exp]; simp
    · norm_num
  · grw [norm_sub_le, n, norm_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [sq_nonneg ((Real.exp (1 / 2) + 1) * t)]

theorem normSq_strip (σ : URep Z) (b : IsBdd (strip γ)) (h : ∀ t z, γ (Z.real t * z) = γ z) (t) :
    normSq σ.char t (strip γ) = ‖tilde ((Ioo 0 1).indicator 1) t‖ ^ 2 * ∑ i, ∑ j, ‖∫ g, γ g * σ.hom g i j ∂haar Z‖ ^ 2 := by
  rw [σ.normSq_eq_sum t b]; unfold strip
  simp only [σ.hat_pos_mul _ _ h, Matrix.smul_apply, smul_eq_mul, σ.mean_apply, norm_mul, mul_pow, Finset.mul_sum, tilde]

variable [Riemann] (J : Weights 𝓔 κ) (l : FiniteLoss κ)
include l

theorem Weights.j_one : J.j (.plain 0) = 0 := by simp [J.j_plain l, Riemann.centre]

include J

theorem Weights.fin_strip : 𝓔.Fin (strip 1) := by
  have e : strip 1 = (Z.pos ⁻¹' Ioo 0 1).indicator fun _ => 1 := funext fun _ => mul_one _
  have p : IsOpenProfile (strip (Z := Z) 1) := e ▸ ⟨indicator_nonneg (by simp), (isOpen_Ioo.preimage Z.continuous_pos).lowerSemicontinuous_indicator zero_le_one,
    ⟨1, forall_mem_range.2 (indicator_le_self' (by simp))⟩, .intro (Z.isCompact_setOf_pos_mem_Icc 0 1) fun z n => indicator_of_notMem (s := Z.pos ⁻¹' Ioo 0 1) (a := z) (fun m => n (Ioo_subset_Icc_self m)) _⟩
  suffices s : Summable fun π => J.m π * π.sq (strip 1) from
    (J.energy_le (J.j_one l) p fun S => div_le_div_of_nonneg_right (s.sum_le_tsum S fun π _ => J.term_nonneg (J.j_one l) p.isBdd π) zero_le_two).1
  refine (Function.Injective.summable_iff (g := Mode.plain) (fun _ _ => congrArg Mode.t) ?_).1
    ((Riemann.summable.mul_left (4 * (Real.exp (1 / 2) + 1) ^ 2)).of_nonneg_of_le (fun t => J.term_nonneg (J.j_one l) p.isBdd _) fun t => ?_)
  · rintro ⟨_, t, σ, i : σ.Irreducible, rfl⟩ n
    have (u v : σ.ι) : ∫ g, σ.hom g u v ∂haar Z = 0 := by
      simpa using i.schur_ne URep.one_irreducible (fun e => n ⟨t, by simp [Mode.plain, e]⟩) u v () ()
    simp [normSq_strip σ p.isBdd (by simp), this]
  have : (Mode.plain t).sq (strip (Z := Z) 1) = ‖tilde ((Ioo 0 1).indicator 1) t‖ ^ 2 := by
    simpa [Mode.sq, Mode.plain] using normSq_strip (.one Z) p.isBdd (by simp) t
  grw [Function.comp, Weights.m, J.j_plain l, Complex.natCast_re, this, (tilde_strip t).2]; exact le_of_eq (by ring)

theorem Weights.exists_strip {χ} (h : χ ∈ Irr Z) :
    ∃ γ : Z → ℝ, (Continuous fun g : Z.ker => γ g) ∧ 𝓔.Fin (strip γ) ∧ (∀ t z, γ (Z.real t * z) = γ z) ∧ ∫ g, γ g * χ g ∂haar Z ≠ 0 := by
  obtain ⟨β, ⟨s, b, -, -⟩, n⟩ := ((eventually_mollifierFilter 𝓔 (Z.continuous_pos.tendsto' 1 0 Z.pos_one (Icc_mem_nhds neg_one_lt_zero one_pos))).and
    ((tendsto_mollifierFilter 𝓔 (continuous_half_inv.fun_smul (Irr.continuous h))).eventually_ne (b₂ := 0) (by simpa using Mode.dim_ne ⟨χ, 0, h⟩))).exists
  have := b.2
  have k : Continuous fun x => ((Z.real x)⁻¹, (1 : Z)) := by (have mathRule0 := @GaussianFoundations.Flow.continuous_real; fun_prop)
  let F (z : Z) := ∫ x in Icc (-2) 2, β (Z.real x * z)
  have f : 𝓔.Tame F := (average (μ := volume) b.1 (isCompact_Icc.image k)
    ((continuous_half_inv.comp' Z.continuous_real).integrableOn_Icc.integrable_indicator (measurableSet_Icc (a := -2) (b := 2)))
    (indicator_nonneg fun _ _ => (inv_pos.2 (half_pos' _)).le) k.measurable (fun x n => ⟨x, mem_of_indicator_ne_zero n, rfl⟩)
    (continuous_parametric_integral_of_continuous (by (have mathRule0 := @GaussianFoundations.Flow.continuous_real; fun_prop)) isCompact_Icc) fun z => by
      rw [← integral_indicator measurableSet_Icc]; simp [indicator_apply, move]).1
  obtain ⟨r, le⟩ := (bdd f).bdd
  have e {z} (m : Z.pos z ∈ Icc 0 1) : F z = ∫ x, β (Z.real x * z) := setIntegral_eq_integral_of_forall_compl_eq_zero fun x => Not.imp_symm fun n => by
    have := s n; simp at this; grind
  refine ⟨fun z => ∫ x, β (Z.real x * z), (f.2.comp continuous_subtype_val).congr fun g => e (by simp), ?_, fun t z => ?_, ?_⟩
  · convert (𝓔.lattice f.1 (𝓔.smul (J.fin_strip l) ((abs_nonneg _).trans (le 1))).1).2.1
    ext z
    by_cases m : Z.pos z ∈ Ioo 0 1; swap
    · simpa [strip, m] using f.nonneg z
    simpa [strip, m, ← e (Ioo_subset_Icc_self m)] using (abs_le.1 (le z)).2
  · simp only [← mul_assoc, ← Z.real_add]; exact integral_add_right_eq_self (fun x => β (Z.real x * z)) t
  · simp only [smul_smul, mul_comm (half _), mul_inv_cancel_right₀ (half_ne _)] at n
    rw [integral_split' ((bdd b).integrable_smul (Irr.continuous h))] at n
    simpa [Irr.real_mul h, integral_mul_const, integral_complex_ofReal] using n

theorem Weights.sparse {χ} (h : χ ∈ Irr Z) : Summable fun t => J.m ⟨χ, t, h⟩ / (1 + t ^ 2) := by
  obtain ⟨γ, c, f, r, n⟩ := J.exists_strip l h
  obtain ⟨σ, -, rfl⟩ := id h
  have e := normSq_strip σ (𝓔.profile f).isBdd r
  have p : 0 < ∑ i, ∑ j, ‖∫ g, γ g * σ.hom g i j ∂haar Z‖ ^ 2 := by
    simp only [URep.char, Matrix.trace, Matrix.diag, Finset.mul_sum] at n
    rw [integral_finsetSum _ fun _ _ => integrable_haar ((Complex.continuous_ofReal.comp' c).fun_mul (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop)))] at n
    obtain ⟨i, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, m, Finset.sum_pos' (fun _ _ => by positivity) ⟨i, m, by positivity⟩⟩
  generalize ∑ i, ∑ j, ‖∫ g, γ g * σ.hom g i j ∂haar Z‖ ^ 2 = K at e p
  refine (((J.summable (J.j_one l) f).comp_injective (i := fun t => ⟨_, t, h⟩) fun _ _ => congrArg Mode.t).mul_left (4 / K)).of_nonneg_of_le
    (fun t => div_nonneg (J.m_nonneg (J.j_one l) _) (by positivity)) fun t => ?_
  have := J.m_nonneg (J.j_one l) ⟨_, t, h⟩
  grw [Function.comp, Mode.sq, e, ← (tilde_strip t).1]; exact le_of_eq (by field_simp; norm_num)

end GaussianFoundations.Zeros.Formula
end
end

