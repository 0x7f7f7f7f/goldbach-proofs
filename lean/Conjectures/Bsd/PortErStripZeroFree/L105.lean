import Conjectures.Bsd.PortErStripZeroFree.L091
import Conjectures.Bsd.PortErStripZeroFree.L094
import Conjectures.Bsd.PortErStripZeroFree.L099

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Digits/Styles.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function Matrix MeasureTheory Filter Topology
variable {L : Lin} [World L] {ℓ r n N : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ}

namespace Coefs
variable (M : Coefs ℓ)

def slack : ℕ := (exists_solve M.independent).choose

theorem exists_values (σ) (w : M.TypeIndex → ℤ_[ℓ]) : ∃ v, ∀ i, M.form i σ ⬝ᵥ v = ℓ ^ M.slack * w i :=
  let ⟨v, e⟩ := (exists_solve M.independent).choose_spec w
  ⟨M.act σ⁻¹ *ᵥ v, by simpa [form, slack, ← dotProduct_mulVec, ← map_mul]⟩

theorem ample (p : 0 < N) (l : N + M.slack ≤ n) (i σ) : Ample N n (M.form i σ) :=
  let ⟨_, e⟩ := M.exists_values σ 1; .of_eq ((e i).trans (mul_one _)) p l

theorem eventually_slack : ∀ᶠ n in atTop, ∀ N, 10 * N ≤ n → N + M.slack ≤ n := (eventually_ge_atTop (2 * M.slack)).mono (by omega)

def gate (r n : ℕ) : GalQ →* Gate Digit (Fin ℓ) := (linear r n).comp M.act.toMonoidHom.toHomUnits

theorem gate_on (g) : GateOn (block r M.s 0 n) (M.gate r n g).1 := linear_on _
theorem gate_eq_one {g} (h : g ∈ M.level n) : M.gate r n g = 1 := linear_eq_one h
@[simp] theorem gate_inr (g x) : pull (M.gate r n g) x ∘ .inr = x ∘ .inr := linear_inr _ x

theorem coefficient_gate (i σ g x) : coefficient r n (M.form i σ) (pull (M.gate r n g) x) = coefficient r n (M.form i (σ * g⁻¹)) x :=
  (coefficient_linear _ x).trans (by simp only [form, vecMul_vecMul, map_mul]; rfl)

theorem gate_mul_push {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} (h : Finitary e) (g) :
    M.gate r n g * push r n e = push r n (M.act g *ᵥ e ·) * M.gate r n g := linear_mul_push h _

theorem residue_form_mul {g} (h : g ∈ M.level n) (i σ) : residue n (M.form i (σ * g)) = residue n (M.form i σ) := by
  rw [form, map_mul, ← vecMul_vecMul, residue_vecMul, show (PadicInt.toZModPow n).mapMatrix (M.act g) = 1 from h, vecMul_one, form]

theorem continuous_residue_form (n i) : Continuous fun σ => residue n (M.form i σ) := by
  have : Continuous (PadicInt.toZModPow (p := ℓ) n) := continuous_of_continuousAt_zero _ <| by
    have := NeZero.pos ℓ
    rw [ContinuousAt, nhds_discrete (ZMod _), tendsto_pure, map_zero]
    filter_upwards [Metric.closedBall_mem_nhds 0 (show 0 < (ℓ : ℝ) ^ (-n : ℤ) by positivity)] with x h
    rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← mem_closedBall_zero_iff]
  exact continuous_pi fun k => this.comp ((continuous_apply k).comp (continuous_const.matrix_vecMul M.act.continuous))

end Coefs

variable {M : Coefs ℓ} {Z : Flow}

theorem Lead.galois_mark (c : Lead R) (i σ g δ) :
    R.gate (M.gate 0 n g) • c.mark N n (M.form i σ) δ = c.mark N n (M.form i (σ * g⁻¹)) δ := c.digit_lemma1 (by simp [M.coefficient_gate])

namespace Style
variable (A : Style M Z) (c : Lead R) {γ : Z → GalQ} {B ξ : ℝ}

theorem finitary_shift (ζ) : Finitary (A.shift ζ) := A.narrow.finitary.imp fun _ h => h ζ
theorem neutral_marks (N n γ ζ) : (A.marks c N n γ ζ).In (Neutral ·) := (c.neutral_mark _ _ _ _).smul (isLat_class _) _
@[simp] theorem mean_marks (N n γ ζ) : (A.marks c N n γ ζ).mean = 0 := by simp [marks, mean_smul, A.narrow.nonneg]
theorem marks_eq_zero {ζ} (h : A.strength ζ = 0) : A.marks c N n γ ζ = 0 := by simp [marks, h]

theorem norm_marks_le (N n γ ζ) : ‖A.marks c N n γ ζ‖ ≤ A.strength ζ :=
  (Flag.norm_smul _ (A.narrow.nonneg ζ)).trans_le (mul_le_of_le_one_right (A.narrow.nonneg ζ) (c.norm_le ..))

theorem on_marks (N n γ) {ζ S} (d : DependsOn (A.shift ζ) S) : (A.marks c N n γ ζ).In (On (R.site '' (block 0 M.s 0 n ∪ .inr '' S)) ·) :=
  (c.on_mark N n _ d).smul (isLat_class _) _

variable (p : 0 < N) (l : N + M.slack ≤ n) (g : Continuous γ)
include p l g

omit p l in
set_option maxHeartbeats 600000 in
private theorem residue_measurable : Measurable fun ζ => residue n (M.form (A.type ζ) (γ ζ)) := by
  have m : Measurable fun v : Z × M.TypeIndex => residue n (M.form v.2 (γ v.1)) :=
    measurable_from_prod_countable_left fun i => ((M.continuous_residue_form n i).comp g).measurable
  exact m.comp (measurable_id.prodMk A.measurable_type)

set_option maxHeartbeats 600000 in
private theorem bare_measurable : StronglyMeasurable fun ζ => Sq.mk (c.mark N n (M.form (A.type ζ) (γ ζ)) (A.shift ζ)) := by
  obtain ⟨K, d⟩ := A.narrow.finitary
  exact c.measurable_mark (b := fun ζ => M.form (A.type ζ) (γ ζ)) (δ := A.shift)
    (fun ζ => M.ample p l (A.type ζ) (γ ζ)) (A.residue_measurable g) d A.narrow.measurable_shift

omit p l g in
private theorem smul_measurable (F : Z → L.SubspaceFlag) (hF : StronglyMeasurable fun ζ => Sq.mk (F ζ)) :
    StronglyMeasurable fun ζ => Sq.mk (A.strength ζ • F ζ) := by
  have pair := A.narrow.measurable_strength.stronglyMeasurable.prodMk hF
  have hs := Sq.continuous_smul.comp_stronglyMeasurable pair
  simp only [Function.comp_def] at hs
  exact hs

theorem measurable_marks : StronglyMeasurable fun ζ => Sq.mk (A.marks c N n γ ζ) := by
  exact A.smul_measurable _ (A.bare_measurable c p l g)

theorem continuousAt_marks {ζ} (h : ContinuousAt A.strength ζ) (t : ∀ᶠ z in 𝓝 ζ, A.type z = A.type ζ) (k : ∀ u, ContinuousAt (A.shift · u) ζ) :
    ContinuousAt (fun ζ => Sq.mk (A.marks c N n γ ζ)) ζ := by
  obtain ⟨K, d⟩ := A.narrow.finitary
  refine ((c.converges_mark (M.ample p l _ _) ?_ (d ζ) d k).smul h).sq
  have := ((M.continuous_residue_form n (A.type ζ)).comp g).tendsto ζ
  rw [nhds_discrete (_ → ZMod _), tendsto_pure] at this
  filter_upwards [t, this] with z t e using t ▸ e

theorem isMarking (h : ∀ ζ, A.strength ζ ≤ B) (k : ∀ ζ, A.strength ζ ≠ 0 → |Z.pos ζ| ≤ ξ) : IsMarking (B ^ 4 * gauss4) ξ (A.marks c N n γ) :=
  ⟨A.measurable_marks c p l g, A.neutral_marks c N n γ, A.mean_marks c N n γ, fun ζ => Boxes.momentLE_mono (c.momentLE_smul _ _ (A.narrow.nonneg ζ))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (A.narrow.nonneg ζ) (h ζ) 4) gauss4_nonneg), fun e => k _ (mt (A.marks_eq_zero c) e)⟩

theorem exists_isMarking : ∃ B ξ, IsMarking B ξ (A.marks c N n γ) :=
  let ⟨_, h⟩ := A.narrow.bounded; ⟨_, _, A.isMarking c p l g (fun ζ => (h ζ).1) fun ζ => (h ζ).2⟩

end GaussianFoundations.SlidingFunctions.Style
end
end

-- SlidingFunctions/FunctionSpace/AdmissibleMarks.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {A : Style M Z} {N n k : ℕ} {H : Subgroup GalQ} {B : ℝ}

namespace Style

def Alike (A : Style M Z) (η : ℝ) (ζ' ζ : Z) : Prop :=
  A.strength ζ' = A.strength ζ ∧ (A.strength ζ ≠ 0 → A.type ζ' = A.type ζ ∧ ∀ x, dist (A.shift ζ' x) (A.shift ζ x) ≤ η)

def Plain (A : Style M Z) (γ : Z → GalQ) (H : Subgroup GalQ) (J : Finset ℝ) (ρ : ℝ) : Prop :=
  ∀ ζ u, γ u ∈ H → (∀ a ∈ J, |Z.pos u| < |Z.pos ζ - a|) → A.Alike (ρ * |Z.pos u|) (ζ * u) ζ

theorem Fits.integral_le (h : A.Fits B k) : ∫ ζ, A.strength ζ ≤ B ^ 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ζ | A.strength ζ ≠ 0}) (by simp), sq]
  refine (le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (h.volume_le.trans_lt ENNReal.ofReal_lt_top)
    fun ζ _ => (norm_of_nonneg (A.nonneg ζ)).trans_le (h.le ζ)).trans ?_)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal h.nonneg h.volume_le) h.nonneg

theorem steady (p : 0 < N) (l : N + M.slack ≤ n) (lev : H ≤ M.level n) (f : A.Fits B k) {U E : Set Z} {v η : ℝ} (hv : 0 ≤ v) (hη : 0 ≤ η)
    (m : MeasurableSet E) (vol : volume E ≤ .ofReal v) (h : ∀ ζ ∉ E, ∀ u ∈ U, T.galois u ∈ H → A.Alike η (ζ * u) ζ) :
    T.Steady U H (v * (2 * B) + B ^ 2 * (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ))) (A.marks c N n T.galois) := by
  have := f.nonneg; have := c.C_pos
  have i : Integrable (E.indicator fun _ => 2 * B) := (integrableOn_const (vol.trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator m
  have j := A.narrow.confined.integrable_volume.mul_const (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ))
  refine ⟨_, i.add j, ?_, fun ζ u hu g => ?_⟩
  · rw [integral_add' i j, integral_indicator_const _ m, integral_mul_const, smul_eq_mul]
    gcongr; exacts [ENNReal.toReal_le_of_le_ofReal hv vol, f.integral_le]
  have := A.nonneg ζ
  by_cases e : ζ ∈ E
  · rw [Pi.add_apply, indicator_of_mem e]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    grw [d2_triangle _ 0, d2_comm 0, d2_zero, d2_zero, norm_marks_le, norm_marks_le, f.le, f.le, two_mul]
  · obtain ⟨a, b⟩ := h ζ e u hu g
    rw [Pi.add_apply, indicator_of_notMem e, zero_add, marks, marks, a, d2_smul _ _ this]
    by_cases z : A.strength ζ = 0
    · simp [z]
    rw [(b z).1, map_mul, c.mark_congr (M.residue_form_mul (lev g) ..)]
    gcongr; exact c.d2_mark_le (M.ample p l ..) (A.finitary_shift _) (A.finitary_shift _) (b z).2

theorem Plain.steady {J ρ r} (h : A.Plain T.galois H J ρ) (p : 0 < N) (l : N + M.slack ≤ n) (lev : H ≤ M.level n) (f : A.Fits B k)
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    T.Steady {u | |Z.pos u| ≤ r} H (J.card * (2 * r) * (2 * B) + B ^ 2 * (c.C * (ℓ ^ N * (ρ * r)) ^ (3⁻¹ : ℝ))) (A.marks c N n T.galois) := by
  have m : MeasurableSet (⋃ a ∈ J, Metric.closedBall a r) := J.measurableSet_biUnion fun _ _ => measurableSet_closedBall
  refine A.steady T c p l lev f (by positivity) (by positivity) (Z.measurable_pos m) ?_ fun ζ e u (hu : _ ≤ r) g => ?_
  · grw [Z.volume_preimage_pos m, measure_biUnion_finset_le]; simp
  · refine (h ζ u g fun a m => hu.trans_lt (lt_of_not_ge fun l => e (mem_biUnion m l))).imp_right fun k z => (k z).imp_right fun k x => ?_
    grw [k x, hu]

theorem eventually_fine (M : Coefs ℓ) (B : ℝ) : ∀ᶠ j : ℕ in atTop, ∀ {N n k H J ρ} {A : Style M Z}, 0 < N → N + M.slack ≤ n → Tame j H →
    H ≤ M.level n → A.Fits B k → (∀ ζ, A.strength ζ ≠ 0 → |Z.pos ζ| ≤ log j) → A.Plain T.galois H J ρ → J.card ≤ j → 0 ≤ ρ →
      ℓ ^ N * ρ ≤ exp (j / 2) → T.Fine j H (A.marks c N n T.galois) := by
  have t := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_cast_ge (B ^ 4 * gauss4), t.eventually_ge_atTop 12, t.eventually_ge_atTop (8 * B + B ^ 2 * c.C)]
    with j a (b : _ ≤ √j) (d : _ ≤ √j) N n k H J ρ A p l tame lev f s h card hρ rate
  have m := A.isMarking c p l (map_continuous T.galois) f.le s
  refine ⟨{ m with moment := fun ζ => le_trans (m.moment ζ) (ENNReal.ofReal_le_ofReal a) }, tame, (h.steady T c p l lev f hρ (exp_pos _).le).imp fun e h => ⟨h.1, h.2.1.trans ?_, h.2.2⟩⟩
  have := f.nonneg; have := c.C_pos; have := j.cast_nonneg (α := ℝ)
  have u : (ℓ ^ N * (ρ * exp (-j))) ^ (3⁻¹ : ℝ) ≤ exp (-j / 6) := by
    grw [← mul_assoc, rate, ← exp_add, ← exp_mul]; gcongr; linarith
  have v : J.card * (2 * exp (-j)) ≤ 4 * exp (-j / 6) := by
    grw [card, show -j / 6 ≥ j / 2 + -(j : ℝ) by linarith, exp_add]
    nlinarith [exp_pos (-j), add_one_le_exp (j / 2)]
  have w : 8 * B + B ^ 2 * c.C ≤ exp (-√j - -j / 6) := by nlinarith [add_one_le_exp (-√j - -j / 6), sq_sqrt this]
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at w
  grw [u, v]; linarith

end GaussianFoundations.SlidingFunctions.Style
end
end

-- SlidingFunctions/Box/Basic.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {δ δ' : Z → Controls ℓ → ℝ} {η : ℝ} {u : Z}

def Frame.shifted (γ : Z →ₜ* GalQ) (h : RealShift δ) : Style M Z := (B.style γ).addShift (fun _ => δ) fun _ => h

theorem Frame.fits_shifted (γ : Z →ₜ* GalQ) (h : RealShift δ) (p : 0 < n) : (B.shifted γ h).Fits B.top n := B.fits rfl p

theorem Frame.confined (γ : Z →ₜ* GalQ) : Confined (B.strength γ) := (B.style γ).narrow.confined

omit [Fact ℓ.Prime] in
theorem isPlain_zero (n) : IsPlain n (0 : Z → Controls ℓ → ℝ) := fun _ _ _ _ _ => by simp; positivity

namespace Tower

variable (M) in
theorem isShift_zero : T.IsShift c M 0 := ⟨⟨∅, fun _ _ _ _ => rfl⟩, fun _ => continuous_const, fun _ => (T.sliding c M).zero_mem⟩

variable {T c} in
theorem IsShift.real (h : T.IsShift c M δ) : RealShift δ := ⟨fun x => (h.continuous x).measurable, h.finitary⟩

theorem marks_shifted (h : RealShift δ) : (B.shifted T.galois h).marks c N n T.galois = T.main c B N n δ := by
  ext1; simp [Style.marks, Frame.shifted, main, natural, Style.addShift, Frame.style, Style.ofStrength]

theorem marks_style : (B.style T.galois).marks c N n T.galois = T.main c B N n 0 := rfl

theorem narrow_style : T.narrow c N n (B.style T.galois) = T.box c B N n 0 := rfl

theorem norm_natural_le (N n δ i ζ) : ‖T.natural c M N n δ i ζ‖ ≤ 1 := c.norm_mark_le ..

theorem neutral_natural (N n δ i ζ) : (T.natural c M N n δ i ζ).In (Neutral ·) := c.neutral_mark _ _ _ _

theorem norm_main_le (N n δ ζ) : ‖T.main c B N n δ ζ‖ ≤ B.strength T.galois ζ := by
  rw [main, Flag.norm_smul _ (B.strength_nonneg ..)]; exact mul_le_of_le_one_right (B.strength_nonneg ..) (T.norm_natural_le ..)

variable {T c B} in
theorem main_eq_zero {ζ} (h : Z.pos ζ ∉ Ioo 0 (1 / 2)) : T.main c B N n δ ζ = 0 := by simp [main, of_not_not (mt (B.pos_mem (γ := T.galois)) h)]

theorem total_strength_le (z) : T.total (B.strength T.galois) z ≤ 8 * B.top :=
  (T.total_le (ξ := 1 / 2) (fun ζ => (abs_of_nonneg (B.strength_nonneg ..)).trans_le (B.strength_le ..)) (by simp)
    (fun ζ h => by grind [B.pos_mem h]) z).trans_eq (by ring)

theorem push_natural {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} (f : Finitary e) (i ζ) :
    R.gate (push 0 n e) • T.natural c M N n δ i ζ = c.mark N n (M.form i (T.galois ζ)) fun x => ↑(δ ζ x) + fracPow n (M.form i (T.galois ζ) ⬝ᵥ e x) :=
  c.push_mark f

theorem galois_natural (u i ζ) :
    R.gate (M.gate 0 n (T.galois u)) • T.natural c M N n (fun ζ => δ (ζ * u⁻¹)) i ζ = T.natural c M N n δ i (ζ * u⁻¹) := by
  rw [natural, natural, c.galois_mark, map_mul, map_inv]

variable (p : 0 < N) (l : N + M.slack ≤ n)
include p l

theorem bddFlags_natural (h : RealShift δ) (i) : BddFlags (T.natural c M N n δ i) := h.finitary.elim fun _ d =>
  ⟨c.measurable_mark (fun _ => M.ample p l ..) ((M.continuous_residue_form n i).comp (map_continuous _)).measurable
    (fun ζ _ _ e => congrArg _ (d ζ e)) fun x => AddCircle.measurable_mk'.comp (h.1 x), 1, T.norm_natural_le c N n δ i⟩

theorem isMarking_main (h : RealShift δ) : IsMarking (B.top ^ 4 * gauss4) (1 / 2) (T.main c B N n δ) :=
  T.marks_shifted c B h ▸ (B.shifted _ h).isMarking c p l (map_continuous _) (B.strength_le _) fun ζ k => by grind [B.pos_mem k]

theorem marked_main (h : RealShift δ) : Marked (T.main c B N n δ) := (T.isMarking_main c B p l h).marked

theorem ae_continuousAt_main (h : T.IsShift c M δ) : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (T.main c B N n δ ζ)) ζ :=
  T.marks_shifted c B h.real ▸ (B.ae_continuousAt_strength T.galois).mono fun _ k => (B.shifted _ h.real).continuousAt_marks c p l (map_continuous _) k
    (.of_forall fun _ => rfl) fun x => (continuous_const.add ((AddCircle.continuous_mk' _).comp (h.continuous x))).continuousAt

theorem d2_natural_le (h : RealShift δ) (h' : RealShift δ') (i) {ζ} (k : T.galois u ∈ M.level n) (e : ∀ x, |δ (ζ * u) x - δ' ζ x| ≤ η) :
    d2 (T.natural c M N n δ i (ζ * u)) (T.natural c M N n δ' i ζ) ≤ c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ) := by
  rw [natural, map_mul, c.mark_congr (M.residue_form_mul k ..)]
  refine c.d2_mark_le (M.ample p l ..) (h.finitary'.map fun f => (f _ : UnitAddCircle)) (h'.finitary'.map fun f => (f _ : UnitAddCircle)) fun x => ?_
  rw [dist_eq_norm, ← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm.trans (e x)

theorem steady_main (h : RealShift δ) (a : B.a ≤ n) {U : Set Z} {r : ℝ} (r0 : 0 ≤ r) (η0 : 0 ≤ η) (k : ∀ u ∈ U, |Z.pos u| ≤ r)
    (e : ∀ u ∈ U, ∀ ζ, Z.pos ζ ∈ Ioo 0 (1 / 2) → Z.pos (ζ * u) ∈ Ioo 0 (1 / 2) → ∀ x, |δ (ζ * u) x - δ ζ x| ≤ η) :
    T.Steady U (M.level n) (B.top * (4 * r + c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ))) (T.main c B N n δ) := by
  have := c.C_pos; have t := B.top_pos
  have d0 : 0 ≤ B.top * (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ)) := by positivity
  let f (a b x : ℝ) := (Z.pos ⁻¹' Icc a b).indicator fun _ => x
  have i (a b x) : Integrable (f a b x) := (integrableOn_const (by simp [Z.volume_preimage_pos])).integrable_indicator (Z.measurable_pos measurableSet_Icc)
  have v (a b x) (l : a ≤ b) : ∫ ζ, f a b x ζ = (b - a) * x := by
    simp [f, integral_indicator_const _ (Z.measurable_pos measurableSet_Icc), Measure.real, Z.volume_preimage_pos, l]
  refine ⟨f (-r) r B.top + f (1 / 2 - r) (1 / 2 + r) B.top + f 0 1 (B.top * (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ))), ((i ..).add (i ..)).add (i ..), ?_, fun ζ u m g => ?_⟩
  · rw [integral_add' ((i ..).add (i ..)) (i ..), integral_add' (i ..) (i ..), v, v, v] <;> linarith
  have s := abs_le.1 (k u m)
  have b (ζ) := (T.norm_main_le c B N n δ ζ).trans (B.strength_le ..)
  have q := Z.pos_mul ζ u
  simp only [f, Pi.add_apply, indicator, mem_preimage, mem_Icc]
  by_cases x : Z.pos ζ ∈ Ioo 0 (1 / 2) <;> by_cases y : Z.pos (ζ * u) ∈ Ioo 0 (1 / 2)
  · rw [main, main, B.strength_mul _ (M.antitone_level a g) (iff_of_true y x), d2_smul _ _ (B.strength_nonneg ..)]
    refine (mul_le_mul (B.strength_le ..) (T.d2_natural_le c p l h h 0 g (e u m ζ x y)) (d2_nonneg ..) t.le).trans ?_
    clear * - x t; grind
  · rw [main_eq_zero y, d2_comm, d2_zero]; refine (b _).trans ?_; clear * - x y t s q d0; grind
  · rw [main_eq_zero x, d2_zero]; refine (b _).trans ?_; clear * - x y t s q d0; grind
  · rw [main_eq_zero x, main_eq_zero y, d2_self]; positivity

omit l in
theorem exists_steady_main (h : T.IsShift c M δ) {ε} (e : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : Z), ∀ᶠ n in atTop, T.Steady U (M.level n) ε (T.main c B N n δ) := by
  obtain ⟨r, r0, hr⟩ := (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun r => B.top * (4 * r + c.C * (ℓ ^ N * r) ^ (3⁻¹ : ℝ))) (g := fun _ => ε)
    (by fun_prop (disch := simp)) continuousAt_const (by simpa)).exists_gt
  have (f) (m : f ∈ range fun x ζ => δ ζ x) : ∀ᶠ u in 𝓝 (1 : Z), ∀ ζ ∈ Z.pos ⁻¹' Icc 0 (1 / 2), |f (ζ * u) - f ζ| < r := by
    have : Continuous f := by obtain ⟨x, rfl⟩ := m; exact h.continuous x
    exact (Z.isCompact_preimage_pos isCompact_Icc).eventually_forall_of_forall_eventually fun ζ _ =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  refine ⟨_, (h.real.finitary'.finite_range.eventually_all.2 this).and (Z.continuous_pos.abs.continuousAt.eventually_lt (g := fun _ => r) continuousAt_const (by simpa)), ?_⟩
  filter_upwards [eventually_ge_atTop (N + M.slack), eventually_ge_atTop B.a] with n l a
  refine (T.steady_main c B p l h.real a r0.le r0.le ?_ ?_).imp fun _ k => ⟨k.1, k.2.1.trans hr.le, k.2.2⟩
  · exact fun u m => m.2.le
  · exact fun u m ζ k _ x => (m.1 _ ⟨x, rfl⟩ ζ (Ioo_subset_Icc_self k)).le

omit p l in
theorem fine_cut : ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ δ, RealShift δ → IsPlain n δ → ∀ j ≥ n ^ 3, ∀ a b,
    T.Fine j (M.level n) ((Z.pos ⁻¹' Ico a b)ᶜ.indicator (T.main c B N n δ)) := by
  obtain ⟨C, -, hC⟩ := M.tame_level
  filter_upwards [M.eventually_slack, eventually_ge_atTop (B.a + C + 1), eventually_cast_ge (2 * (log ℓ + 1)),
    eventually_forall_ge_atTop.2 ((eventually_log_ge (1 / 2)).and <| (eventually_ge_atTop 4).and (Style.eventually_fine T c M B.top))]
    with n l large big F N p ten δ h k j o a b
  obtain ⟨j1, j2, F⟩ := F j ((Nat.le_self_pow (by simp) n).trans o)
  have near {ζ} (m : B.strength T.galois ζ ≠ 0) : |Z.pos ζ| ≤ 1 / 2 := (abs_of_pos (B.pos_mem m).1).trans_le (B.pos_mem m).2.le
  have n1 : 1 / 2 ≤ √n := by linarith [one_le_sqrt.2 (show (1 : ℝ) ≤ n by norm_cast; omega)]
  rw [← T.marks_shifted c B h, ← Style.marks_restrict _ _ _ _ _ (Z.measurable_pos measurableSet_Ico).compl]
  refine F (J := {0, 1 / 2, a, b}) (ρ := exp (n ^ 2)) p (l N ten) (hC n (by omega) _ ?_) le_rfl ((B.fits_shifted _ h p).restrict ..)
    (fun ζ m => (near (right_ne_zero_of_mul m)).trans j1) (fun ζ u g J => ?_) (Finset.card_le_four.trans j2) (exp_pos _).le ?_
  · exact_mod_cast (Nat.mul_le_mul_right n ((show C ≤ n by omega).trans (Nat.le_self_pow (by simp) n))).trans o
  · have q := Z.pos_mul ζ u
    have side (x) (m : x ∈ ({0, 1 / 2, a, b} : Finset ℝ)) : (x ≤ Z.pos (ζ * u) ↔ x ≤ Z.pos ζ) ∧ (Z.pos (ζ * u) ≤ x ↔ Z.pos ζ ≤ x) := by have := J x m; clear * - this q; grind
    have e := B.strength_mul T.galois (ζ := ζ) (M.antitone_level (by omega) g) (by simp only [mem_Ioo, ← not_le, side 0 (by simp), side (1 / 2) (by simp)])
    refine ⟨?_, fun m => ⟨rfl, fun x => ?_⟩⟩
    · simp only [Style.restrict_strength, indicator, mem_compl_iff, mem_preimage, mem_Ico, ← not_le, side a (by simp), side b (by simp)]; congr 1
    · replace m : B.strength T.galois ζ ≠ 0 := right_ne_zero_of_mul m
      refine (dist_add_left _ _ _).trans_le ?_
      rw [dist_eq_norm, ← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm.trans (by simpa [q] using k _ _ x ((near (e.trans_ne m)).trans n1) ((near m).trans n1))
  · have o : (n : ℝ) ^ 3 ≤ j := mod_cast o
    rw [← exp_log (x := ℓ) (mod_cast (Fact.out : ℓ.Prime).pos), ← exp_nat_mul, ← exp_add, exp_le_exp]
    have : (N : ℝ) * log ℓ ≤ n ^ 2 * log ℓ := by gcongr; norm_cast; nlinarith
    linarith [mul_le_mul_of_nonneg_left big (sq_nonneg (n : ℝ))]

omit p l in
theorem fine_main : ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ δ, RealShift δ → IsPlain n δ → ∀ j ≥ n ^ 3, T.Fine j (M.level n) (T.main c B N n δ) :=
  (T.fine_cut c B).mono fun n f N p l δ h k j o => by simpa using f N p l δ h k j o 0 0

variable [Averaging L]

theorem total_main_le (h : RealShift δ) (z) : T.total (‖T.main c B N n δ ·‖) z ≤ 8 * B.top :=
  (T.total_mono (T.marked_main c B p l h).norm (B.confined _) (T.norm_main_le c B N n δ) z).trans (T.total_strength_le B z)

theorem norm_box_le (h : RealShift δ) (t z) : ‖T.box c B N n δ t z‖ ≤ 8 * B.top :=
  (T.norm_avg_le (T.marked_main c B p l h) t z).trans (T.total_main_le c B p l h z)

theorem momentLE_box (h : RealShift δ) (t z) : (T.box c B N n δ t z).MomentLE ((8 * B.top) ^ 4 * gauss4) := by
  convert T.momentLE_avg (T.isMarking_main c B p l h) t z using 1; ring

theorem height_box_le (h : RealShift δ) (t z) : (T.box c B N n δ t z).height ≤ .ofReal (exp (Z.pos z - t) * (8 * B.top) ^ 2 / 4) :=
  (T.height_avg_le (T.marked_main c B p l h) t z).trans <| by
    have := T.total_nonneg (fun ζ => Flag.norm_nonneg (T.main c B N n δ ζ)) z
    grw [T.total_main_le c B p l h]

theorem box_mul (h : RealShift δ) (o : Z.pos u = 0) (k : T.galois u ∈ M.level B.a) (t z) :
    T.box c B N n δ t (u * z) = R.gate (M.gate 0 n (T.galois u)) • T.box c B N n (fun ζ => δ (ζ * u⁻¹)) t z := by
  have := T.avg_translate (T.main c B N n δ) u⁻¹ t z
  simp only [Z.pos_inv, o, neg_zero, sub_zero, inv_inv] at this
  rw [← T.avg_aut (T.marked_main c B p l (h.comp (measurable_mul_const _))), box, ← this]
  congr 1; ext1 ζ
  rw [main, main, aut_smul, galois_natural, B.strength_mul _ (by rwa [map_inv, inv_mem_iff]) (by simp [Z.pos_mul, o])]

theorem box_zero_mul (o : Z.pos u = 0) (k : T.galois u ∈ M.level B.a) (t z) :
    T.box c B N n 0 t (u * z) = R.gate (M.gate 0 n (T.galois u)) • T.box c B N n 0 t z := T.box_mul c B p l .zero o k t z

theorem d2_aut_box_le (h : RealShift δ) (h' : RealShift δ') (τ : Aut L) (t z) : d2 (τ • T.box c B N n δ t z) (T.box c B N n δ' t z) ≤
    T.total (fun ζ => B.strength T.galois ζ * d2 (τ • T.natural c M N n δ 0 ζ) (T.natural c M N n δ' 0 ζ)) z := by
  have m := T.marked_main c B p l h
  simpa only [← T.avg_aut m, main, aut_smul, d2_smul _ _ (B.strength_nonneg ..)] using T.d2_avg_le (m.aut τ) (T.marked_main c B p l h') t z

theorem push_box (h : RealShift δ) {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} (f : Finitary e) (t z) : R.gate (push 0 n e) • T.box c B N n δ t z =
    T.avg (fun ζ => B.strength T.galois ζ • c.mark N n (M.form 0 (T.galois ζ)) fun x => ↑(δ ζ x) + fracPow n (M.form 0 (T.galois ζ) ⬝ᵥ e x)) t z := by
  simp only [← T.avg_aut (T.marked_main c B p l h), main, aut_smul, T.push_natural c f]

theorem d2_push_box_le (h : RealShift δ) (h' : RealShift δ') {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} (f : Finitary e) (t z) (η0 : 0 ≤ η)
    (k : ∀ᵐ ω ∂weights D, let ζ := T.θ ω * z⁻¹
      Z.pos ζ ∈ Ioo 0 (1 / 2) → ∀ x, dist (↑(δ ζ x) + fracPow n (M.form 0 (T.galois ζ) ⬝ᵥ e x)) ↑(δ' ζ x) ≤ η) :
    d2 (R.gate (push 0 n e) • T.box c B N n δ t z) (T.box c B N n δ' t z) ≤ 8 * B.top * (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ)) := by
  have := c.C_pos
  grw [T.d2_aut_box_le c B p l h h', ← T.total_strength_le B z, ← T.total_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (B.strength_nonneg ..) (d2_nonneg ..))
    ((T.integrable_total (B.confined _) z).mul_const _) (k.mono fun ω k => ?_)
  by_cases s : B.strength T.galois (T.θ ω * z⁻¹) = 0
  · simp only [s, zero_mul, le_rfl]
  refine mul_le_mul_of_nonneg_left ?_ (B.strength_nonneg ..)
  rw [T.push_natural c f]
  exact c.d2_mark_le (M.ample p l ..) ((h.finitary'.pair f).map fun a => (a.1 _ : UnitAddCircle) + fracPow n (_ ⬝ᵥ a.2))
    (h'.finitary'.map fun f => (f _ : UnitAddCircle)) (k (B.pos_mem s))

omit p l in
theorem lipschitz_box : ∃ C > 0, ∀ N > 0, ∀ n, N + M.slack ≤ n → ∀ t z, ∀ r ≥ 0,
    d2 (T.box c B N n 0 t z) (T.box c B N n 0 t (z * Z.real r)) ≤ C * (r + exp (-Z.pos z / 4)) := by
  obtain ⟨C, C0, h⟩ := T.lipschitz_avg
  have t0 := B.top_pos
  refine ⟨B.top * (20 + 4 * C), by positivity, fun N p n l t z r r0 => (h _ B.top 0 {0, 1 / 2} (T.marked_main c B p l .zero)
    (fun ζ => (T.norm_main_le ..).trans (B.strength_le ..)) (by simp) (fun ζ r r0 k => ?_) t z r r0).trans ?_⟩
  · rw [main, natural, B.strength_mul _ (by rw [Box.map_real]; exact one_mem _) (by clear h; simp [Z.pos_mul] at k ⊢; grind), map_mul, Box.map_real, mul_one]; rfl
  · grw [T.total_main_le c B p l .zero]; norm_num
    nlinarith [mul_nonneg t0.le (mul_nonneg C0.le r0), mul_pos t0 (exp_pos (-Z.pos z / 4))]

end GaussianFoundations.SlidingFunctions.Tower
end
end

-- SlidingFunctions/Levels/Staircase.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function Matrix
open Motives.Arithmetic (numeral numeral_modEq)
variable {L : Lin} [World L] {ℓ r s j n t : ℕ} (R : Digits L ℓ) {γ : Gate Digit (Fin ℓ)} {J J' : ℕ → ℕ}

def stairs (r s n : ℕ) (J : ℕ → ℕ) : Digit → ℕ
  | .inl (r', i, a) => if r' = r ∧ i < s ∧ a < n then a + 1 - J i else 0
  | .inr _ => 0

def stair (r s n : ℕ) (J : ℕ → ℕ) : Digit →₀ ℝ := .onFinset (block r s 0 n) (stairs r s n J ·) <| by
  rintro (⟨_, _, _⟩ | _) <;> simp only [ne_eq, Nat.cast_eq_zero] <;> simp +contextual [stairs]

theorem stair_apply (i) : stair r s n J i = stairs r s n J i := rfl

abbrev full (s j n : ℕ) : L.SubspaceFlag := R.q (stair 1 s n fun _ => j)

abbrev short (s j n b : ℕ) : L.SubspaceFlag := R.q (stair 1 s n fun i => if i = b then j + 1 else j)

abbrev low (r s j n : ℕ) : L.SubspaceFlag := R.q (ones (block r s j n))

theorem centred_q {c : Digit →₀ ℝ} {S : Set Digit} (h : ↑c.support ⊆ S) : Centred (R.site '' S) (R.q c) :=
  Centred.mono ⟨R.on_q c, R.mean_q c⟩ (image_mono h)

theorem centred_stair : Centred (R.site '' block r s 0 n) (R.q (stair r s n J)) := centred_q R (Finset.coe_subset.2 Finsupp.support_onFinset_subset)

theorem stair_succ : stair r s n (fun _ => j) = stair r s n (fun _ => j + 1) + ones (block r s j n) := by
  ext (⟨_, _, _⟩ | _) <;> simp only [Finsupp.add_apply, stair_apply, ones_apply] <;> norm_cast <;> simp [stairs]; grind

theorem sum_stair : ones (block 1 s j n) + ∑ b : Fin s, stair 1 s n (fun i => if i = b then j + 1 else j) = (s : ℝ) • stair 1 s n fun _ => j := by
  ext (⟨r, i, a⟩ | _)
  swap; · simp [stair_apply, stairs]
  have (b : ℕ) : stair 1 s n (fun i => if i = b then j + 1 else j) (.inl (r, i, a)) =
      stair 1 s n (fun _ => j) (.inl (r, i, a)) - if i = b then ones (block 1 s j n) (.inl (r, i, a)) else 0 := by
    simp only [stair_apply, ones_apply, eq_sub_iff_add_eq]; norm_cast; simp [stairs]; grind
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply,
    Fin.sum_univ_eq_sum_range fun b => stair 1 s n (fun i => if i = b then j + 1 else j) (.inl (r, i, a))]
  by_cases h : i < s <;> simp [this, h]

theorem gate_smul_q_of_nat_levels {c c' : Digit →₀ ℝ} (f f' : Digit → ℕ) (e : ∀ i, c i = f i) (e' : ∀ i, c' i = f' i)
    (h : ∀ k x y, EqOn (pull γ x) (pull γ y) {i | k < f i} ↔ EqOn x y {i | k < f' i}) : R.gate γ • R.q c = R.q c' := R.gate_q fun τ x y => by
  simp only [e, e', ← Nat.ceil_le]
  cases ⌈τ⌉₊; · simp
  exact Iff.trans (by simp [pull, Nat.succ_le_iff]) (h ..)

variable [Fact ℓ.Prime] {x y : State ℓ}

def diff (r n i : ℕ) (x y : State ℓ) : ZMod (ℓ ^ n) := number r n i x - number r n i y

theorem diff_eq (i : Fin s) : diff r n i x y = (register ℓ r s n).read x i - (register ℓ r s n).read y i := rfl

theorem pow_mul_diff {i} : ℓ ^ t * diff r n i x y = 0 ↔ ∀ a, t ≤ a → a < n → x (.inl (r, i, a)) = y (.inl (r, i, a)) := by
  obtain l | l := le_total n t
  · exact iff_of_true (mul_eq_zero_of_left (pow_eq_zero_of_le l (by rw [← Nat.cast_pow, ZMod.natCast_self])) _) (by omega)
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  rw [diff, mul_sub, sub_eq_zero, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, pow_add,
    Nat.ModEq.mul_left_cancel_iff' (NeZero.ne _), number, number, numeral_modEq]
  exact ⟨fun h k l _ => Nat.add_sub_cancel' l ▸ h (k - t) (by omega), fun h k _ => h _ (by omega) (by omega)⟩

theorem eqOn_low : EqOn x y (block r s j n) ↔ ∀ i : Fin s, ℓ ^ j * diff r n i x y = 0 := by simp only [pow_mul_diff, eqOn_block]

theorem eqOn_stairs : EqOn x y {d | t < stairs r s n J d} ↔ ∀ i : Fin s, ℓ ^ (t + J i) * diff r n i x y = 0 := by
  simp only [pow_mul_diff]
  refine ⟨fun h i a _ _ => h (by grind [stairs]), ?_⟩
  rintro h (⟨r', i, a⟩ | _) (l : t < _)
  · obtain ⟨rfl, e⟩ : r' = r ∧ i < s := by grind [stairs]
    apply h ⟨i, e⟩ <;> grind [stairs]
  · cases l

variable (ℓ s) in
abbrev congruent : Subgroup (GL (Fin s) ℤ_[ℓ]) := ((PadicInt.toZModPow 1).mapMatrix.toMonoidHom.comp (Units.coeHom _)).ker

theorem diff_linear (g : GL (Fin s) ℤ_[ℓ]) (i : Fin s) :
    diff r n i (pull (linear r n g) x) (pull (linear r n g) y) = ∑ k, PadicInt.toZModPow n (g⁻¹.1 i k) * diff r n k x y := by
  simp [-coe_units_inv, diff_eq, read_linear, mulVec, dotProduct, mul_sub]

theorem linear_iff (H : Subgroup (GL (Fin s) ℤ_[ℓ])) (P : State ℓ → State ℓ → Prop)
    (h : ∀ g ∈ H, ∀ x y, P x y → P (pull (linear r n g) x) (pull (linear r n g) y)) {g} (m : g ∈ H) (x y) :
    P (pull (linear r n g) x) (pull (linear r n g) y) ↔ P x y := ⟨fun e => by simpa using h g⁻¹ (inv_mem m) _ _ e, h g m x y⟩

theorem linear_low_iff (g : GL (Fin s) ℤ_[ℓ]) (x y) :
    (∀ i : Fin s, ℓ ^ t * diff r n i (pull (linear r n g) x) (pull (linear r n g) y) = 0) ↔ ∀ i : Fin s, ℓ ^ t * diff r n i x y = 0 :=
  linear_iff ⊤ (fun x y => ∀ i : Fin s, ℓ ^ t * diff r n i x y = 0)
    (fun g _ x y h i => by simp [diff_linear, Finset.mul_sum, mul_left_comm (_ ^ t), h]) trivial x y

@[simp] theorem linear_low (g : GL (Fin s) ℤ_[ℓ]) : R.gate (linear r n g) • low R r s j n = low R r s j n := by
  rw [low, ← R.flag_digits, R.digits_lemma1 (.digits _)]
  exact R.flag_congr fun x y => by simp only [restrict_eq_iff_eqOn, eqOn_low, linear_low_iff]

@[simp] theorem linear_full (g : GL (Fin s) ℤ_[ℓ]) : R.gate (linear 1 n g) • full R s j n = full R s j n :=
  gate_smul_q_of_nat_levels R _ _ stair_apply stair_apply fun k x y => by simp only [eqOn_stairs, linear_low_iff]

theorem linear_short {g} (m : g ∈ congruent ℓ s) (b) : R.gate (linear 1 n g) • short R s j n b = short R s j n b := by
  refine gate_smul_q_of_nat_levels R _ _ stair_apply stair_apply fun t => linear_iff _ (EqOn · · _) (fun g m x y => ?_) m
  simp only [eqOn_stairs, diff_linear, Finset.mul_sum]
  refine fun h i => Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨c, e⟩ : (ℓ : ℤ_[ℓ]) ^ 1 ∣ g⁻¹.1 i k - if i = k then 1 else 0 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
    have : (PadicInt.toZModPow 1).mapMatrix g⁻¹.1 = 1 := inv_mem m
    exact (Matrix.ext_iff.2 this i k).trans (by simp [Matrix.one_apply])
  have : ℓ ^ ((t + if i = b then j + 1 else j) + 1) * diff 1 n k x y = 0 :=
    zero_dvd_iff.1 (h k ▸ mul_dvd_mul_right (pow_dvd_pow _ (by split_ifs <;> omega)) _)
  rw [eq_add_of_sub_eq e, map_add, map_mul, map_pow, map_natCast]
  obtain rfl | d := eq_or_ne i k
  · simp only [↓reduceIte, map_one]; linear_combination PadicInt.toZModPow n c * this + h i
  · simp only [d, ↓reduceIte, map_zero]; linear_combination PadicInt.toZModPow n c * this

def spare (j n : ℕ) (x : State ℓ) : ℕ := ((register ℓ 2 1 n).read x 0).val % ℓ ^ (n - j)

theorem digitRegister_off_spare_digits : (register ℓ 1 s n).Off (spare j n) := (off_register (r' := 2) (by simp)).comp fun v : Fin 1 → ZMod (ℓ ^ n) => (v 0).val % _

theorem pow_mul_spare (l : j ≤ t) : (ℓ ^ t * spare j n x : ZMod (ℓ ^ n)) = ℓ ^ t * (register ℓ 2 1 n).read x 0 := by
  rw [← ZMod.natCast_zmod_val ((register ℓ 2 1 n).read x 0), ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact ((Nat.mod_modEq ..).mul_left' _).of_dvd (by rw [← pow_add]; exact pow_dvd_pow _ (by omega))

def test (j n : ℕ) : AddChar (Fin s → ℤ_[ℓ]) (Gate Digit (Fin ℓ)) :=
  ((register ℓ 1 s n).push (digitRegister_off_spare_digits (j := j))).compAddMonoidHom (residue n)

theorem pull_test (e : Fin s → ℤ_[ℓ]) (x) : pull (test j n e) x = ((register ℓ 1 s n).add _ ((digitRegister_off_spare_digits (j := j)).comp (· • residue n e))).1 x := by
  rw [pull, test, AddChar.compAddMonoidHom_apply, Boxes.Register.push_inv]

theorem read_test (e : Fin s → ℤ_[ℓ]) (x) :
    (register ℓ 1 s n).read (pull (test j n e) x) = (register ℓ 1 s n).read x + spare j n x • residue n e := by
  rw [pull_test, Boxes.Register.read_add]

theorem test_apply (e : Fin s → ℤ_[ℓ]) (x) {i} (h : i ∉ block 1 s 0 n) : pull (test j n e) x i = x i := by
  rw [pull_test]; exact Boxes.Register.add_apply _ _ _ _ h

theorem linear_mul_test (g : GL (Fin s) ℤ_[ℓ]) (e) : linear 1 n g * test j n e = test j n (g.1 *ᵥ e) * linear 1 n g :=
  gate_ext fun x => (register ℓ 1 s n).ext (by
    simp only [pull_mul, read_test, read_linear, mulVec_add, mulVec_smul, ← residue_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec,
      (digitRegister_off_spare_digits (s := s)).eq fun _ => linear_apply g x]) fun i h => by simp only [pull_mul, test_apply _ _ h, linear_apply _ _ h]

theorem diff_test (l : j ≤ t) (e : Fin s → ℤ_[ℓ]) (i : Fin s) :
    ℓ ^ t * diff 1 n i (pull (test j n e) x) (pull (test j n e) y) = ℓ ^ t * diff 1 n i x y + ℓ ^ t * diff 2 n 0 x y * residue n e i := by
  rw [show diff 2 n 0 x y = _ from diff_eq (0 : Fin 1)]
  simp only [diff_eq, read_test, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul _ (residue n e i)]
  linear_combination residue n e i * (pow_mul_spare (x := x) (n := n) l - pow_mul_spare (x := y) (n := n) l)

theorem diff_test_spare (e : Fin s → ℤ_[ℓ]) : diff 2 n 0 (pull (test j n e) x) (pull (test j n e) y) = diff 2 n 0 x y := by
  simp [diff, number, test_apply]

theorem gate_smul_q_stair_add {a a' : ℕ} (h : ∀ t x y,
    (∀ i : Fin s, ℓ ^ (t + J i) * diff 1 n i (pull γ x) (pull γ y) = 0) ∧ ℓ ^ (t + a) * diff 2 n 0 (pull γ x) (pull γ y) = 0 ↔
      (∀ i : Fin s, ℓ ^ (t + J' i) * diff 1 n i x y = 0) ∧ ℓ ^ (t + a') * diff 2 n 0 x y = 0) :
    R.gate γ • (R.q (stair 1 s n J) + R.q (stair 2 1 n fun _ => a)) = R.q (stair 1 s n J') + R.q (stair 2 1 n fun _ => a') := by
  rw [← R.q_add, ← R.q_add]
  refine gate_smul_q_of_nat_levels R (stairs 1 s n J + stairs 2 1 n fun _ => a) (stairs 1 s n J' + stairs 2 1 n fun _ => a') (by simp [stair_apply])
    (by simp [stair_apply]) fun t x y => ?_
  have (J J' : ℕ → ℕ) : {i | t < (stairs 1 s n J + stairs 2 1 n J') i} = {i | t < stairs 1 s n J i} ∪ {i | t < stairs 2 1 n J' i} := by
    ext (⟨_, _, _⟩ | _) <;> simp [stairs]; grind
  simpa only [this, eqOn_union, eqOn_stairs, Fin.forall_fin_one, Fin.val_zero] using h t x y

structure Inner (s n : ℕ) (y : L.SubspaceFlag) : Prop extends Centred (R.site '' block 1 s 0 n) y where
  fix {δ} : (∀ x, (register ℓ 1 s n).read (pull δ x) = (register ℓ 1 s n).read x) → R.gate δ • y = y

variable {R} {y y' : L.SubspaceFlag} {d : L.SubspaceFlag → L.SubspaceFlag → ℝ} {Φ : L.SubspaceFlag → L.SubspaceFlag → L.SubspaceFlag → ℝ}

theorem Inner.linear (h : Inner R s n y) (g : GL (Fin s) ℤ_[ℓ]) : Inner R s n (R.gate (linear 1 n g) • y) :=
  ⟨⟨h.on.aut (R.on_gate (linear_on g)), by simp [h.mean]⟩, fun {δ} e => by
    simpa [mul_smul, inv_smul_eq_iff] using h.fix (δ := (SlidingFunctions.linear 1 n g)⁻¹ * δ * SlidingFunctions.linear 1 n g) fun x => by
      rw [pull_mul, pull_mul, read_linear, e, ← read_linear, pull_pull_inv]⟩

theorem Pairs.short_le_single (h : Pairs d Φ) (a : Inner R s n y) (a' : Inner R s n y') (b : Fin s) {c : ℤ_[ℓ]} (u : IsUnit c) :
    Φ y y' (full R s j n) - Φ y y' (short R s j n b) ≤
      (d (R.gate (test j n (Pi.single b c)) • y) y + d (R.gate (test j n (Pi.single b c)) • y') y') / 2 * √(n - j : ℕ) := by
  obtain ⟨c', inv⟩ := (u.map (PadicInt.toZModPow n)).exists_left_inv
  let δ := (register ℓ 2 1 n).move fun x _ => -(c' * (register ℓ 1 s n).read x b)
  have one (x) : (register ℓ 1 s n).read (pull δ x) = _ := (off_register (by simp)).move ..
  have two (x) : (register ℓ 2 1 n).read (pull δ x) = _ :=
    Boxes.Register.read_move ((off_register (r' := 1) (by simp)).comp fun (v : Fin s → ZMod (ℓ ^ n)) _ => -(c' * v b)) x
  have out (J) := (centred_stair R (r := 2) (s := 1) (n := n) (J := J)).mono
    (R.disjoint_sites (Finset.disjoint_coe.2 (disjoint_block (r' := 1) (s' := s) (j' := 0) (n' := n) (by simp)))).subset_compl_right
  refine (h.sub_le (u := R.q (stair 2 1 n fun _ => j + 1)) (u' := R.q (stair 2 1 n fun _ => j)) (γ := R.gate (test j n (Pi.single b c))) a.1 a'.1
    (by simp [centred_stair, R.neutral_q]) (by simp [out, R.neutral_q]) ?_ ?_ (a.fix one) (a'.fix one)).trans_eq ?_
  · refine gate_smul_q_stair_add R fun t x y => ?_
    simp +contextual [diff_test, diff_test_spare]
  · rw [smul_smul, ← map_mul]
    refine gate_smul_q_stair_add R fun t x y => ?_
    have one (i : Fin s) : diff 1 n i (pull δ x) (pull δ y) = diff 1 n i x y := by simp only [diff_eq, one]
    have two : diff 2 n (0 : Fin 1) (pull δ x) (pull δ y) = diff 2 n (0 : Fin 1) x y - c' * diff 1 n b x y := by
      simp only [diff_eq, two, Pi.add_apply]; ring
    have split (P : Fin s → Prop) (Q) : (∀ a, P a) ∧ Q ↔ (∀ a ≠ b, P a) ∧ P b ∧ Q := by clear * -; grind
    rw [split, Iff.comm, split, Iff.comm]
    simp only [pull_mul, diff_test (Nat.le_add_left j t), diff_test_spare, one, show diff 2 n 0 _ _ = _ from two, residue_apply, Fin.val_zero,
      Pi.single_eq_same, ↓reduceIte]
    refine and_congr (forall₂_congr fun i n => by simp [n, Fin.val_inj]) ?_
    rw [sub_eq_zero.1 (show _ + _ - ℓ ^ (t + j) * diff 2 n 0 x y * PadicInt.toZModPow n c = 0 by
      linear_combination (-(ℓ ^ (t + j) * diff 1 n b x y)) * inv :
        ℓ ^ (t + j) * diff 1 n b x y + ℓ ^ (t + j) * (diff 2 n 0 x y - c' * diff 1 n b x y) * PadicInt.toZModPow n c - _ = 0),
      (u.map (PadicInt.toZModPow n)).mul_left_eq_zero, and_comm]
    refine and_congr_left fun e => ⟨fun k => ?_, fun k => by linear_combination ℓ * e - c' * k⟩
    linear_combination PadicInt.toZModPow n c * (ℓ * e - k) - ℓ ^ (t + j + 1) * diff 1 n b x y * inv
  · rw [d2_comm, ← R.q_add, ← R.q_add, R.d2_q, add_sub_add_left_eq_sub, stair_succ, add_sub_cancel_left, R.norm_ones, card_block, one_mul]

theorem Pairs.short_le (h : Pairs d Φ) (a : Inner R s n y) (a' : Inner R s n y') (k : ∀ (τ : Aut L) y z, d (τ • y) (τ • z) = d y z)
    (g : GL (Fin s) ℤ_[ℓ]) (b : Fin s) {c : ℤ_[ℓ]} (u : IsUnit c) :
    Φ y y' (full R s j n) - Φ y y' (R.gate (linear 1 n g) • short R s j n b) ≤
      (d (R.gate (test j n (c • g.1.col b)) • y) y + d (R.gate (test j n (c • g.1.col b)) • y') y') / 2 * √(n - j : ℕ) := by
  have := h.short_le_single (j := j) (a.linear g⁻¹) (a'.linear g⁻¹) b u
  have e (y : L.SubspaceFlag) : d (R.gate (test j n (Pi.single b c)) • R.gate (linear 1 n g⁻¹) • y) (R.gate (linear 1 n g⁻¹) • y) =
      d (R.gate (test j n (c • g.1.col b)) • y) y := by
    rw [← k (R.gate (linear 1 n g)), smul_smul, ← map_mul, linear_mul_test]; simp [mul_smul]
  rw [e, e, ← h.aut (R.gate (linear 1 n g)), ← h.aut (R.gate (linear 1 n g)) _ _ (short ..)] at this
  simpa using this

variable (R) in
theorem Pairs.low_le (h : Pairs d Φ) (g : GL (Fin s) ℤ_[ℓ]) (y y') :
    Φ y y' (low R 1 s j n) ≤ ∑ b : Fin s, (Φ y y' (full R s j n) - Φ y y' (R.gate (linear 1 n g) • short R s j n b)) := by
  let F c := Φ y y' (R.gate (linear 1 n g) • R.q c)
  have add (c c') : F c + F c' ≤ F (c + c') := by
    simp only [F, R.q_add, aut_add]; exact h.le_add _ _ ((in_neutral_aut _).2 (R.neutral_q c)) ((in_neutral_aut _).2 (R.neutral_q c'))
  have sum := Finset.le_sum_of_subadditive (-F ·) (by simp [F, h.zero_right]) (fun c c' => by linarith [add c c'])
    .univ fun b : Fin s => stair 1 s n fun i => if i = b then j + 1 else j
  have := (add _ _).trans_eq (congrArg F (sum_stair (s := s) (j := j) (n := n)))
  simp only [F, R.q_smul _ s.cast_nonneg, aut_smul, h.smul _ _ _ s.cast_nonneg, linear_low, linear_full, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this sum ⊢
  linarith

theorem exists_basis (M : Coefs ℓ) : ∃ g : GL (Fin M.s) ℤ_[ℓ], ∀ b, ∃ σ, (M.act σ * g.1).col b = M.f := by
  obtain ⟨κ, σ, b, e⟩ := Module.exists_basis_of_span_of_flat _ M.span_f
  let i := b.indexEquiv (Pi.basisFun ℤ_[ℓ] (Fin M.s))
  let := (Pi.basisFun ℤ_[ℓ] (Fin M.s)).invertibleToMatrix (b.reindex i)
  refine ⟨unitOfInvertible ((Pi.basisFun ℤ_[ℓ] (Fin M.s)).toMatrix (b.reindex i)), fun k => ⟨(σ (i.symm k))⁻¹, ?_⟩⟩
  have : ((Pi.basisFun ℤ_[ℓ] (Fin M.s)).toMatrix (b.reindex i)).col k = M.act (σ (i.symm k)) *ᵥ M.f := by
    ext; simp [Module.Basis.toMatrix_apply, e]
  rw [← mulVec_single_one, ← mulVec_mulVec, mulVec_single_one, val_unitOfInvertible, this, mulVec_mulVec, ← map_mul]; simp

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
end
end

-- SlidingFunctions/MaximumPrinciple/GateDisplacement.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window HoldsForMostPlaces)
variable {L : Lin} [World L] {ℓ N n s : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R)

def err (N : ℕ) : ℝ := (4 * c.C + 6) / √N

omit [Fact ℓ.Prime] in
theorem err_pos (p : 0 < N) : 0 < err c N := by have := c.C_pos; unfold err; positivity

omit [Fact ℓ.Prime] in
theorem err_small (K : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ N in atTop, K * err c N ≤ ε :=
  ((tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul K).eventually_le_const (by simpa)

theorem d2_mark_le_err {b : Fin s → ℤ_[ℓ]} {δ : Controls ℓ → UnitAddCircle} {δ' : Controls ℓ → ℝ} {E : Set (Controls ℓ)} (h : Ample N n b) (F : Finitary δ) (F' : Finitary δ')
    (rare : unif.real E ≤ (N : ℝ)⁻¹) (e : ∀ u ∉ E, ∃ t : ℝ, δ u = t ∧ |t - δ' u| ≤ ((ℓ : ℝ) ^ N)⁻¹) :
    d2 (c.mark N n b δ) (c.mark N n b fun u => ↑(δ' u)) ≤ err c N := by
  refine (c.d2_mark_le_of_rare h F (F'.map _) rare fun u m => ?_).trans ?_
  · obtain ⟨t, e, l⟩ := e u m
    rw [e, dist_eq_norm, ← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm.trans l
  · rw [sqrt_inv, ← div_eq_mul_inv, ← add_div, err]; gcongr ?_ / _; linarith [c.C_pos]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {M : Coefs ℓ} (B : Frame M)
  {δ : Z → Controls ℓ → ℝ} (v : L.Place) (a : ℝ) {τ τ' : Aut L}

def moved (τ : Aut L) (Y : L.SubspaceFlag) : ℝ := rampDist v a (τ • Y) Y

theorem moved_mul (τ τ' Y) : moved v a (τ * τ') Y ≤ moved v a τ Y + moved v a τ' Y := by
  have := rampDist_triangle v a (τ • τ' • Y) (τ • Y) Y
  rwa [rampDist_aut, add_comm, ← mul_smul] at this

theorem moved_inv (τ Y) : moved v a τ⁻¹ Y = moved v a τ Y := by
  rw [moved, ← rampDist_aut v a τ, smul_inv_smul, rampDist_comm, moved]

theorem moved_le (τ Y Y') : moved v a τ Y ≤ d2 (τ • Y') Y' + 2 * rampDist v a Y' Y := by
  unfold moved
  linarith [rampDist_triangle v a (τ • Y) (τ • Y') Y, rampDist_triangle v a (τ • Y') Y' Y, rampDist_aut v a τ Y Y', rampDist_comm v a Y Y',
    rampDist_le_l2Dist v a (τ • Y') Y']

variable [Averaging L] {T c B}

theorem aut_box (h : Marked (T.main c B N n δ)) (τ : Aut L) (t z) : τ • T.box c B N n δ t z = T.avg (fun ζ => τ • T.main c B N n δ ζ) t z :=
  (T.avg_aut h t z τ).symm

theorem aut_box_congr (h : Marked (T.main c B N n δ)) (e : ∀ ζ, τ • T.natural c M N n δ 0 ζ = τ' • T.natural c M N n δ 0 ζ) (t z) :
    τ • T.box c B N n δ t z = τ' • T.box c B N n δ t z := by
  simp only [aut_box h, Tower.main, aut_smul, e]

omit [Averaging L] in
theorem on_aut_main {S} (e : ∀ ζ, (τ • T.natural c M N n δ 0 ζ).In (On S ·)) (ζ) : (τ • T.main c B N n δ ζ).In (On S ·) := by
  rw [Tower.main, aut_smul]; exact (e ζ).smul (isLat_class _) _

theorem on_aut_box {S} (h : Marked (T.main c B N n δ)) (e : ∀ ζ, (τ • T.natural c M N n δ 0 ζ).In (On S ·)) (t z) :
    (τ • T.box c B N n δ t z).In (On S ·) := aut_box h τ t z ▸ T.on_avg (h.aut τ) t z (on_aut_main e)

omit [Averaging L] in
theorem total_le_of_most {f : Z → ℝ} {z} {η : ℝ} {P : PrimePlace L → Prop} (p : 0 ≤ η) (l : ∀ ζ, f ζ ∈ Icc 0 4)
    (few : window D 1 (Z.pos z) {ω | ¬P ω} ≤ .ofReal η) (e : ∀ ω, P ω → Z.pos (T.θ ω * z⁻¹) ∈ Ioo 0 (1 / 2) → f (T.θ ω * z⁻¹) ≤ η) :
    T.total (fun ζ => B.strength T.galois ζ * f ζ) z ≤ 8 * B.top * η := by
  set μ := window D 1 (Z.pos z) with hμ
  have m := measurableSet_toMeasurable μ {ω | ¬P ω}
  have i : Integrable ((toMeasurable μ {ω | ¬P ω}).indicator fun _ => (4 : ℝ)) μ := (integrable_const _).indicator m
  have top := B.top_pos
  calc _ = ∫ ω, B.strength T.galois (T.θ ω * z⁻¹) * f (T.θ ω * z⁻¹) ∂μ := by
        rw [hμ, window_eq_restrict]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω k => by_contra fun e => k ?_).symm
        have := Frame.pos_mem (left_ne_zero_of_mul e)
        rw [T.pos_θ_mul_inv] at this; grind
    _ ≤ ∫ ω, B.top * (η + (toMeasurable μ {ω | ¬P ω}).indicator (fun _ => 4) ω) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (B.strength_nonneg _ _) (l _).1) (((integrable_const _).add i).const_mul _) (.of_forall fun ω => ?_)
        have : 0 ≤ (toMeasurable μ {ω | ¬P ω}).indicator (fun _ => (4 : ℝ)) ω := indicator_nonneg (by simp) _
        by_cases k : B.strength T.galois (T.θ ω * z⁻¹) = 0
        · simp only [k, zero_mul]; positivity
        refine mul_le_mul (B.strength_le _ _) ?_ (l _).1 top.le
        by_cases h : P ω
        · linarith [e ω h (Frame.pos_mem k)]
        · rw [indicator_of_mem (subset_toMeasurable μ {ω | ¬P ω} h)]; linarith [(l (T.θ ω * z⁻¹)).2]
    _ ≤ _ := by
        rw [integral_const_mul, integral_add (integrable_const _) i, integral_indicator_const _ m, integral_const, smul_eq_mul, smul_eq_mul]
        have a : μ.real univ ≤ 4 := ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using window_one_le D _)
        have b : μ.real (toMeasurable μ {ω | ¬P ω}) ≤ η := ENNReal.toReal_le_of_le_ofReal p (by rwa [measure_toMeasurable])
        grw [a, b]; linarith

theorem d2_box_le {t z} {η : ℝ} {P : PrimePlace L → Prop} (h : Marked (T.main c B N n δ)) (p : 0 ≤ η)
    (few : window D 1 (Z.pos z) {ω | ¬P ω} ≤ .ofReal η) (e : ∀ ω, P ω → Z.pos (T.θ ω * z⁻¹) ∈ Ioo 0 (1 / 2) →
      d2 (τ • T.natural c M N n δ 0 (T.θ ω * z⁻¹)) (T.natural c M N n δ 0 (T.θ ω * z⁻¹)) ≤ η) :
    d2 (τ • T.box c B N n δ t z) (T.box c B N n δ t z) ≤ 8 * B.top * η := by
  rw [aut_box h]
  refine (T.d2_avg_le (h.aut τ) h t z).trans ?_
  simp only [Tower.main, aut_smul, Flag.d2_smul _ _ (B.strength_nonneg _ _)]
  refine total_le_of_most p (fun ζ => ⟨d2_nonneg _ _, (d2_le_norm_add _ _).trans ?_⟩) few e
  have : ‖T.natural c M N n δ 0 ζ‖ ≤ 1 := c.norm_mark_le ..
  rw [norm_aut]; linarith

theorem moved_push_le {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} {S : Finset ℕ} (hY : Marked (T.main c B N n δ)) (hX : Marked (T.main c B N n 0)) (p : 0 < N)
    (l : N + M.slack ≤ n) (dδ : ∀ ζ, DependsOn (δ ζ) S) (fe : Finitary e) (de : DependsOn e (↑S)ᶜ) (t z) :
    moved v a (R.gate (push 0 n e)) (T.box c B N n δ t z) ≤ 16 * B.top * err c N + 2 * moved v a (R.gate (push 0 n e)) (T.box c B N n 0 t z) := by
  set P := R.gate (push 0 n e)
  set P' := R.gate (push 1 n e)
  set E := R.gate (exchange ℓ M.s n)
  set A := R.gate (mix ℓ M.s n)
  let U (S : Set ℕ) := R.site '' (block 0 M.s 0 n ∪ .inr '' S)
  have copy (b : Fin M.s → ℤ_[ℓ]) (δ) : E • c.mark N n b δ = c.flag N fun x => coefficient 1 n b x + δ (x ∘ .inr) := by simp [E, Lead.mark, c.digits_lemma1]
  have off (b : Fin M.s → ℤ_[ℓ]) {δ S} (d : DependsOn δ Sᶜ) : (E • c.mark N n b δ).In (On (U S)ᶜ ·) := fun t => by
    rw [copy]
    refine On.mono (c.on N (dependsOn_map (dependsOn_union (dependsOn_coefficient 1 n b) (dependsOn_controls d)) fun x => x.1 + x.2) t)
      (R.disjoint_sites (Set.disjoint_left.2 ?_)).subset_compl_right
    rintro (⟨r, i, a⟩ | a) <;> simp +contextual
  have onY (ζ) : ((1 : Aut L) • T.natural c M N n δ 0 ζ).In (On (U S) ·) := by rw [one_smul]; exact c.on_mark _ _ _ (dependsOn_map (dδ ζ) _)
  have onX (S ζ) : (E • T.natural c M N n 0 0 ζ).In (On (U S)ᶜ ·) := off _ fun _ _ _ => rfl
  set Y := T.box c B N n δ t z
  set X := T.box c B N n 0 t z
  have h1 : moved v a P (Y + E • X) = moved v a P Y := by
    rw [moved, aut_add, ← mul_smul, aut_box_congr (τ' := E) hX fun ζ => by
      simp [mul_smul, Tower.natural, copy, P, c.digits_lemma1, coefficient_push_ne]]
    refine rampDist_add_apart v a (S := U univ) (on_aut_box hY (fun ζ => ?_) t z) (one_smul (Aut L) Y ▸ on_aut_box hY (fun ζ => ?_) t z) (on_aut_box hX (onX _) t z)
    · rw [Tower.natural, c.push_mark fe]; exact c.on_mark _ _ _ (dependsOn_univ _)
    · rw [one_smul]; exact c.on_mark _ _ _ (dependsOn_univ _)
  have h2 : moved v a P' (Y + E • X) = moved v a P X := by
    rw [moved, aut_add, ← mul_smul, aut_box_congr (τ' := 1) hY fun ζ => (c.push_mark_ne e one_ne_zero).trans (one_smul ..).symm,
      aut_box_congr (τ' := E * P) hX fun ζ => by simp [mul_smul, Tower.natural, P, P', c.push_mark fe, copy, c.digits_lemma1, coefficient_push fe],
      one_smul, add_comm, add_comm Y, rampDist_add_apart v a (S := (U S)ᶜ) (on_aut_box hX (fun ζ => ?_) t z) (on_aut_box hX (onX _) t z)
        (by simpa using on_aut_box hY onY t z), mul_smul, rampDist_aut, moved]
    rw [mul_smul, Tower.natural, c.push_mark fe]
    exact off _ fun x y k => by simp [de k]
  have h3 : moved v a A (Y + E • X) ≤ 8 * B.top * err c N := by
    have m := hY.add (hX.aut E)
    rw [aut_box hX, ← T.avg_add_apart (S := U S) hY (hX.aut E) t z (by simpa using on_aut_main (B := B) onY) (on_aut_main (onX _))]
    refine (rampDist_le_l2Dist ..).trans ?_
    rw [← T.avg_aut m]
    refine (T.d2_avg_le (m.aut A) m t z).trans ?_
    simp only [Tower.main, aut_smul, ← Flag.smul_add _ _ (B.strength_nonneg _ _), Flag.d2_smul _ _ (B.strength_nonneg _ _)]
    refine total_le_of_most (P := fun _ => True) (err_pos c p).le (fun ζ => ⟨d2_nonneg _ _, (d2_le_norm_add _ _).trans ?_⟩) (by simp) fun ω _ _ => ?_
    · have le (δ) : ‖T.natural c M N n δ 0 ζ‖ ≤ 1 := c.norm_mark_le ..
      grw [norm_aut, Flag.norm_add_le, norm_aut, le, le]; norm_num
    generalize T.θ ω * z⁻¹ = ζ
    have am := M.ample p l 0 (T.galois ζ)
    have := c.d2_add_known (am.variesOn_shift (r := 0) le_rfl ((dependsOn_coefficient 1 n (M.form 0 (T.galois ζ))).mono
      (Finset.disjoint_coe.2 (disjoint_block (by simp))).subset_compl_right) (Finitary.map ⟨S, dδ ζ⟩ ((↑) : ℝ → UnitAddCircle)))
      (am.variesOn (k := fun _ => ()) le_rfl fun _ _ _ => rfl)
    refine le_trans (le_of_eq ?_) (this.trans (by rw [err]; gcongr; norm_num))
    rw [Tower.natural, Tower.natural, copy]
    simp [aut_add, A, Lead.mark, c.digits_lemma1, add_right_comm]
  have : P = (A * P')⁻¹ * (P' * A) := by rw [eq_inv_mul_iff_mul_eq]; simp only [P, P', A, ← map_mul, push_mul_mix fe]
  have k := moved_mul v a (A * P')⁻¹ (P' * A) (Y + E • X)
  rw [← this, moved_inv] at k
  linarith [moved_mul v a A P' (Y + E • X), moved_mul v a P' A (Y + E • X)]

end GaussianFoundations.SlidingFunctions.Max
end
end

-- SlidingFunctions/Levels/Marks.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag hiding round
open GaussianFoundations.Motives Set Function Matrix MeasureTheory Real
variable {L : Lin} [World L] {ℓ s j n m k N a : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} {α : Type} {x y : State ℓ → UnitAddCircle} {κ t : ℝ}

theorem unif_lead_ne (h : IsVariable (m + k) x) (p : 0 < k) (e : ∀ ω, ℓ ^ (m + k + 1) * dist (y ω) (x ω) < 1) :
    unif.real {ω | lead (ℓ ^ m) (x ω) ≠ lead (ℓ ^ m) (y ω)} ≤ (ℓ ^ k : ℝ)⁻¹ := by
  have l2 : (2 : ℝ) ≤ ℓ := mod_cast hℓ.out.two_le
  have v : IsVariable k fun ω => ℓ ^ m • x ω + ↑(2 * ℓ ^ k : ℝ)⁻¹ := ⟨p, h.2.map (ℓ ^ m • · + _), h.3.imp fun γ a ω => ⟨rfl, by
    rw [(a ω).2, smul_add, add_right_comm, ← AddCircle.coe_nsmul]; congr 2; simp only [nsmul_eq_mul]; push_cast; field_simp; ring⟩⟩
  refine (measureReal_mono fun ω ne => ?_).trans ((v.reads_lead.law (by simp) 0).trans_le (by simp))
  have near := not_lt.1 (mt (Motives.Digit.lead_eq _) ne)
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (ℓ ^ m • x ω)
  rw [← hs, UnitAddCircle.norm_eq] at near
  have : |2 * ℓ ^ k * (s - round s)| < 1 := by
    refine lt_of_le_of_lt ?_ (e ω)
    rw [abs_mul, abs_of_pos (by positivity)]; grw [near]; push_cast
    exact le_trans (by gcongr) (by ring : (ℓ * ℓ ^ k * (ℓ ^ m * dist (y ω) (x ω)) : ℝ) = _).le
  have half : (ℓ : ℝ) ^ k * (2 * ℓ ^ k : ℝ)⁻¹ = 2⁻¹ := by field_simp
  rw [abs_lt] at this
  rw [mem_ofPred, ← hs, ← AddCircle.coe_add, Motives.Digit.lead_coe,
    (Int.floor_eq_iff (z := (ℓ ^ k : ℕ) * round s)).2 (by push_cast; constructor <;> linarith),
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

variable (M : Coefs ℓ) {σ : GalQ}

def wideRead (n m : ℕ) (σ : GalQ) (x : State ℓ) (i : M.TypeIndex) : ZMod (ℓ ^ m) := lead _ (coefficient 1 n (M.form i σ) x)

theorem dependsOn_wide : DependsOn (wideRead M n m σ) (block 1 M.s 0 n) := fun _ _ e =>
  funext fun _ => congrArg _ (dependsOn_coefficient _ _ _ e)

theorem reads_wide_with (l : m + M.slack ≤ j) (l' : j ≤ n) {k : State ℓ → α} (r : Reads k a) (d : DependsOn k (↑(block 1 M.s 0 j))ᶜ) :
    Reads (fun x => (k x, wideRead M n m σ x)) (a + m * (M.t + 1)) := by
  refine reads_of_gates r ⟨_, dependsOn_wide M⟩ (by simp [pow_mul]) fun w => ?_
  obtain ⟨g, rfl⟩ := exists_add_of_le l
  obtain ⟨v, e⟩ := M.exists_values σ fun i => ℓ ^ g * (w i).val
  refine ⟨(push 1 (m + M.slack + g) fun _ => v)⁻¹, fun x => ⟨d fun _ => push_apply x, funext fun i => ?_⟩⟩
  have := dependsOn_coefficient_sub (r := 1) (b := M.form i σ) l' fun _ h =>
    push_apply (r := 1) (n := m + M.slack + g) (e := fun _ => v) x (Finset.disjoint_left.1 (disjoint_block (by simp)) h)
  dsimp only at this
  rw [coefficient_push (.const _), e, ← mul_assoc, ← pow_add, add_assoc m, fracPow_pow_mul, fracPow_natCast] at this
  rw [Pi.add_apply, wideRead, wideRead, ← lead_add_toAddCircle, ZMod.toAddCircle_apply, ← pull, add_assoc m, eq_add_of_sub_eq this]
  congr 1; push_cast; abel

theorem reads_wide (l : m + M.slack ≤ n) (σ) : Reads (wideRead M n m σ) (m * (M.t + 1)) := by
  simpa using (reads_wide_with M (σ := σ) l le_rfl (reads_const ()) fun _ _ _ => rfl).congr (by simp)

theorem pair_wide_low (l : m + M.slack ≤ j) (l' : j ≤ n) : pair (R.flag (wideRead M n m σ)) (low R 1 M.s j n) = 0 := by
  rw [Flag.pair_comm, low, ← R.flag_digits]
  exact (R.flag_indep (.digits _) (reads_wide M (l.trans l') σ) (reads_wide_with M l l' (.digits _)
    ((dependsOn_digits _).mono (Finset.disjoint_coe.2 (disjoint_block (by simp))).subset_compl_right))).2

theorem gate_smul_flag_wideRead (l : m + M.slack ≤ n) (g) : R.gate (M.gate 1 n g) • R.flag (wideRead M n m σ) = R.flag (wideRead M n m (σ * g⁻¹)) := by
  rw [R.digits_lemma1 (reads_wide M l σ)]; unfold wideRead; simp only [M.coefficient_gate]

theorem d2_test_wide {e} (p : 0 < k) (l : m + k + M.slack ≤ n) (l' : j ≤ n)
    (h : ∀ i, ∃ a : ℤ, M.form i σ ⬝ᵥ e = a ∧ ℓ ^ (m + k + 1) * |(a : ℝ)| < ℓ ^ j) :
    d2 (R.gate (test j n e) • R.flag (wideRead M n m σ)) (R.flag (wideRead M n m σ)) ≤
      2 * √((m * (M.t + 1) : ℕ) + 6) * ((M.t + 1) * (ℓ ^ k : ℝ)⁻¹) ^ (3⁻¹ : ℝ) := by
  have r := reads_wide M (show m + M.slack ≤ n by omega) σ
  have := hℓ.out.pos
  rw [R.digits_lemma1 r, d2_comm]
  refine R.readings.d2_le_of_rare r (r.gate _) (by simp [pow_mul]) ?_
  simp only [ne_iff, ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => unif_lead_ne
    ((M.ample (by omega) l i σ).variesOn le_rfl fun _ _ _ => rfl) p fun x => ?_).trans (by simp))
  obtain ⟨a, e, h⟩ := h i
  rw [coefficient_eq_read, coefficient_eq_read, read_test, dotProduct_add, map_add, dist_self_add_left, dotProduct_smul, map_nsmul,
    residue_dot, ← fracPow_apply, e, fracPow_intCast]
  grw [norm_nsmul_le, QuotientAddGroup.norm_mk_le_norm, spare, (Nat.mod_lt _ (by positivity)).le]
  rw [← div_lt_one (by positivity)] at h
  convert h using 1
  obtain ⟨g, rfl⟩ := exists_add_of_le l'
  simp [pow_add, field]

variable (c : Lead R)

def markDigitError (k : ℕ) : ℝ := c.C * (2 * (ℓ ^ k : ℝ)⁻¹) ^ (3⁻¹ : ℝ)

omit hℓ in
theorem markDigitError_nonneg (k) : 0 ≤ markDigitError c k := mul_nonneg c.C_pos.le (by positivity)

theorem d2_carry {u : State ℓ → α} {S} (h : IsVariable (N + k) x) (h' : IsVariable N y) (r : Reads u a) (d : DependsOn x S) (d' : DependsOn u Sᶜ)
    (e : ∀ ω ω', u ω = u ω' → dist (y ω - x ω) (y ω' - x ω') ≤ ((ℓ ^ (N + k) : ℕ) : ℝ)⁻¹) (p : 0 ≤ κ) (l : κ / √N ≤ t) :
    d2 (κ • c.flag N y + t • R.flag u) (κ • c.flag N x + t • R.flag u) ≤ κ * markDigitError c k := by
  obtain rfl | q := p.eq_or_lt
  · simp
  choose f near using fun a => Motives.Digit.exists_round (ℓ ^ (N + k)) (y (invFun u a) - x (invFun u a))
  have v : VariesOn (N + k) u x := (h.apart (.const _) (fun _ _ _ => rfl) d d').of_factors fun _ _ => congrArg Prod.fst
  have F := r.finitary.pair h.2
  obtain ⟨T, s⟩ := id F
  obtain ⟨γ, -, g⟩ := exists_gate_of_law_eq s (dependsOn_map s fun a => (a.1, a.2 + (f a.1).toAddCircle)) fun a => by
    obtain ⟨γ, g⟩ := v.exists_gate (f a.1)
    rw [← unif_real_comp_gate (F.map (· = a)) γ]; congr; ext; simp +contextual [g, Prod.ext_iff]
  have w := v.mono h'.pos le_self_add
  have g : ∀ ω, u (γ.1 ω) = u ω ∧ x (γ.1 ω) = x ω + (f (u ω)).toAddCircle := by simpa using g
  have fix := c.carry (t := t / κ) (fun a => (f a).toAddCircle) r w.isVariable d d' g (by rwa [le_div_iff₀' q])
  rw [← mul_div_cancel₀ t q.ne', ← Flag.smul_smul _ p (div_nonneg (le_trans (by positivity) l) p), ← Flag.smul_add _ _ p, ← Flag.smul_add _ _ p,
    d2_smul _ _ p, eq_inv_smul_iff.2 fix, ← map_inv, aut_add, aut_smul, c.digits_lemma1, R.digits_lemma1 r]
  simp only [pull_inv, g]
  grw [d2_add_add_le, d2_self, add_zero]
  refine mul_le_mul_of_nonneg_left (c.d2_le h' (w.add (r.1.map fun a => (f a).toAddCircle) fun _ _ e => by simp [e]).isVariable fun ω => ?_) p
  rw [dist_eq_norm, ← sub_sub, ← dist_eq_norm]
  refine (dist_triangle_right ..).trans ((add_le_add (e _ _ (invFun_eq ⟨ω, rfl⟩).symm) (near _)).trans_eq ?_)
  push_cast; ring

variable {δ : Controls ℓ → UnitAddCircle} (i : M.TypeIndex) (σ)

theorem dependsOn_arg (b : Fin s → ℤ_[ℓ]) : DependsOn (fun x => coefficient 0 n b x + δ (x ∘ .inr)) (block 0 s 0 n ∪ range .inr) :=
  dependsOn_map (dependsOn_union (dependsOn_coefficient 0 n b) (dependsOn_inr δ)) fun a => a.1 + a.2

theorem d2_mark_low (h : 0 < N) (l : N + k + M.slack ≤ j) (l' : j ≤ n) (F : Finitary δ) (p : 0 ≤ κ) :
    d2 (κ • c.mark N n (M.form i σ) δ + κ • low R 0 M.s j n) (κ • c.mark N j (M.form i σ) δ + κ • low R 0 M.s j n) ≤ κ * markDigitError c k := by
  rw [low, ← R.flag_digits]
  refine d2_carry c ((M.ample (by omega) l i σ).isVariable F) ((M.ample h (by omega) i σ).isVariable F) (.digits _) (dependsOn_arg _)
    ((dependsOn_digits _).mono (by rintro (⟨_, _, _⟩ | _) <;> simp +contextual)) (fun x y e => ?_) p (div_le_self p (by simpa))
  have := dependsOn_coefficient_sub (b := M.form i σ) l' (restrict_eq_iff_eqOn.1 e)
  simp only [add_sub_add_right_eq_sub, this, dist_self]; positivity

theorem d2_mix_mark (h : 0 < N) (l : N + k + M.slack ≤ n) (F : Finitary δ) (p : 0 ≤ κ) (q : κ / √N ≤ t) :
    let y := κ • c.mark N n (M.form i σ) δ + t • R.flag (wideRead M n (N + k) σ); d2 (R.gate (mix ℓ M.s n) • y) y ≤ κ * markDigitError c k := by
  have e : (fun x => wideRead M n (N + k) σ (pull (mix ℓ M.s n) x)) = wideRead M n (N + k) σ := by unfold wideRead; simp
  simp only [aut_add, aut_smul, R.digits_lemma1 (reads_wide M l σ), Lead.mark, c.digits_lemma1, e]
  refine d2_carry c ((M.ample (by omega) l i σ).isVariable F) (((M.ample h (by omega) i σ).isVariable F).comp _) (reads_wide M l σ) (dependsOn_arg _)
    ((dependsOn_wide M).mono (by rintro (⟨_, _, _⟩ | _) <;> simp +contextual)) (fun x y e => ?_) p q
  simpa using Boxes.dist_le_of_lead (congrFun e i)

variable (R) in
theorem low_add_mix : low R 0 s j n + R.gate (mix ℓ s n) • low R 0 s 0 n = R.gate (mix ℓ s n) • (low R 0 s 0 n + low R 1 s j n) := by
  have r (r j) := Reads.digits (A := Fin ℓ) (block r s j n)
  have both := (r 0 0).pair (r 1 j) (dependsOn_digits _)
    ((dependsOn_digits _).mono (Finset.disjoint_coe.2 (disjoint_block (by simp))).subset_compl_right)
  have same (x y) : let F (x : State ℓ) := ((block 0 s j n).restrict x, (block 0 s 0 n).restrict (pull (mix ℓ s n) x))
      let G x := ((block 0 s 0 n).restrict (pull (mix ℓ s n) x), (block 1 s j n).restrict (pull (mix ℓ s n) x)); F x = F y ↔ G x = G y := by
    have a (i : Fin s) : diff 0 n i (pull (mix ℓ s n) x) (pull (mix ℓ s n) y) = diff 0 n i x y + diff 1 n i x y := by
      simp only [diff_eq, read_mix, Pi.add_apply]; ring
    have b (i) : diff 1 n i (pull (mix ℓ s n) x) (pull (mix ℓ s n) y) = diff 1 n i x y := by simp [diff, number, mix_apply]
    simp only [Prod.mk.injEq, restrict_eq_iff_eqOn, eqOn_low, a, b]
    rw [and_comm]; simp +contextual [add_eq_zero_iff_eq_neg]
  simp only [low, ← R.flag_digits]
  rw [← (R.flag_indep (r 0 0) (r 1 j) both).1, R.digits_lemma1 both, R.digits_lemma1 (r 0 0), ← R.flag_congr same]
  exact (R.flag_indep (r 0 j) ((r 0 0).gate _) (by simpa [add_comm] using! (both.gate _).congr same)).1.symm

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
end
end

-- SlidingFunctions/MaximumPrinciple/Shifts.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window HoldsForMostPlaces most)
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R)

theorem exists_escape [Scrambling c] (C : ℝ) : ∀ᶠ N in atTop, ∀ {Λ n s} {b : Fin s → ℤ_[ℓ]} {δ : Controls ℓ → ℝ} {S : Finset ℕ}, IsPairing C Λ →
    Ample N n b → DependsOn δ S → ∃ (u : Controls ℓ → ℝ) (S' : Finset ℕ), Disjoint S' S ∧ DependsOn u S' ∧ (∀ x, |u x| ≤ 1) ∧
      ∀ y : L.SubspaceFlag, y.In (Neutral ·) → d2 y (c.mark N n b fun x => ↑(δ x + u x)) ≤ err c N → Λ y < 1 / 2 := by
  obtain ⟨d, h⟩ := Scrambling.offsets (c := c) C (1 / 4) (by norm_num)
  filter_upwards [h, err_small c |C| (ε := 1 / 4) (by norm_num)] with N h small Λ n s b δ S pa am dδ
  obtain ⟨J, out, dis⟩ := exists_controls (ℓ := ℓ) (m := N) (Fin (ℓ ^ N)) (by simp) S
  choose K e using fun i : Fin d => Control.exists_digits (ℓ := ℓ) (J i).digits
  obtain ⟨i, lt⟩ := h (δ := fun x => ↑(δ x)) K pa (am.variesOn le_rfl fun _ _ _ => rfl) (.map ⟨S, dδ⟩ _)
    (fun i j k => by simpa [Function.onFun, e] using dis (Fin.val_injective.ne k))
    (fun i => (dependsOn_map dδ _).mono (e i ▸ (Finset.disjoint_coe.2 (out i)).subset_compl_left))
    fun i => (Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le (by simpa [e] using (J i).card_eq)).le
  refine ⟨fun x => (K i).u x / (K i).U, _, e i ▸ out i, dependsOn_map (K i).dependsOn_u (· / (K i).U), fun x => ?_, fun y ne near => ?_⟩
  · rw [abs_div, abs_of_pos (K i).U_pos, div_le_one (K i).U_pos, Nat.abs_cast, Control.U]; exact_mod_cast ((K i).u_lt x).le
  · have : (fun x => (δ x : UnitAddCircle)) + (K i).offset = fun x => ↑(δ x + (K i).u x / (K i).U) := by
      ext x; simp [Control.offset, ZMod.toAddCircle_natCast, Control.U]
    have k := (pa.lipschitz ne (c.neutral_mark _ _ _ _)).trans (mul_le_mul (le_abs_self C) near (d2_nonneg _ _) (abs_nonneg C))
    rw [this] at lt; linarith

theorem tendsto_log_primes : Tendsto (fun p : Nat.Primes => log p) cofinite atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite))

theorem eventually_good (M : Coefs ℓ) : ∀ᶠ P in atTop, ∀ p : Nat.Primes, P ≤ log p → M.Good p := by
  obtain ⟨a, h⟩ := eventually_atTop.1 (M.unramified.and (eventually_ne_atTop ℓ))
  filter_upwards [eventually_ge_atTop (a : ℝ)] with P l p k
  have := h p (mod_cast l.trans (k.trans (log_le_self (Nat.cast_nonneg _))))
  exact ⟨p.2, this.2, this.1 p.2⟩

variable (ℓ) in
theorem pow_pos' (n : ℕ) : (0 : ℝ) < ℓ ^ n := pow_pos (mod_cast (Fact.out : ℓ.Prime).pos) n

variable (ℓ) in
theorem rounding_small (A : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ k : ℕ in atTop, exp (A * k) / ℓ ^ k ^ 2 ≤ ε := by
  have l : 0 < log ℓ := log_pos (mod_cast (Fact.out : ℓ.Prime).one_lt)
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(tendsto_exp_neg_atTop_nhds_zero.comp (t.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-A) (t.atTop_mul_const l)))).eventually_le_const p] with k h
  rw [← exp_log (pow_pos' ℓ _), ← exp_sub, log_pow]
  exact (exp_le_exp.2 (by push_cast; linarith)).trans h

theorem abs_floor_div_sub_le {q : ℝ} (p : 0 < q) (a : ℝ) : |⌊q * a⌋ / q - a| ≤ 1 / q := by
  rw [div_sub' p.ne', abs_div, abs_of_pos p, abs_sub_comm, Int.self_sub_floor, Int.abs_fract]; gcongr; exact (Int.fract_lt_one _).le

theorem eventually_high {P : ℝ} (p : 0 < P) (a : ℝ) : ∀ᶠ k : ℕ in atTop, High (k ^ 2) (k * P - a) := by
  have t := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(t.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-1) (t.atTop_mul_const p))).eventually_ge_atTop a] with k h
  have : ((k ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = √k := by rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul k.cast_nonneg, sqrt_eq_rpow]; norm_num
  simp only [Function.comp, mul_add, ← mul_assoc, mul_self_sqrt k.cast_nonneg] at h
  rw [High, this]; linarith

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {M : Coefs ℓ} {x : Fin M.s → ℤ_[ℓ]} {p : Nat.Primes}

theorem ae_frobenius (g : M.Good p) : ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ M.act (T.galois (T.θ (p, v))) = M.act σ := by
  filter_upwards [T.isFrobenius p] with v ⟨σ, h, k⟩
  exact ⟨σ, h, by rw [← mul_inv_cancel_left σ (T.galois _), map_mul, g.unramified _ k, mul_one]⟩

theorem ae_small (h : M.IsIntegral x) : ∃ C : ℕ, ∀ᶠ p : Nat.Primes in cofinite, M.Good p ∧ ∀ᵐ v ∂placesOver D p, M.Small x (T.galois (T.θ (p, v))) (p ^ C) := by
  refine h.imp fun C h => ?_
  filter_upwards [tendsto_log_primes.eventually (eventually_good M)] with p g
  refine ⟨g p le_rfl, (ae_frobenius T (g p le_rfl)).mono fun v ⟨σ, f, e⟩ => ?_⟩
  unfold Coefs.Small Coefs.int Coefs.form
  rw [e]; exact h p σ (g p le_rfl) f

theorem most_int (h : M.IsIntegral x) : ∀ᶠ ω in most D, M.form 0 (T.galois (T.θ ω)) ⬝ᵥ x = M.int x 0 (T.galois (T.θ ω)) := by
  obtain ⟨C, h⟩ := ae_small T h
  refine .filter_mono Integers.most_le_likely (Integers.likely_iff.2 (tendsto_const_nhds.congr' (h.mono fun p h => ?_)))
  exact (ae_iff.1 (h.2.mono fun v k => (k 0).1)).symm

def vec (x : Fin M.s → ℤ_[ℓ]) (z : Z) : Fin M.s → ℤ_[ℓ] := M.act (T.galois z) *ᵥ x

variable {T} {ζ z : Z} {F : ℤ}

theorem fracPow_vec (h : M.form 0 (T.galois (ζ * z)) ⬝ᵥ x = F) (b : ℤ) : fracPow n (M.form 0 (T.galois ζ) ⬝ᵥ b • vec T x z) = ↑(b / ℓ ^ n * F : ℝ) := by
  rw [Coefs.form, map_mul, map_mul, ← vecMul_vecMul] at h
  rw [dotProduct_smul, vec, dotProduct_mulVec, Coefs.form, h, zsmul_eq_mul, ← Int.cast_mul, fracPow_intCast, Int.cast_mul, mul_div_right_comm]

theorem d2_push_le {b : Controls ℓ → ℤ} {σ : Controls ℓ → ℝ} (p : 0 < N) (l : N + M.slack ≤ n) (h : M.form 0 (T.galois (ζ * z)) ⬝ᵥ x = F) (fb : Finitary b)
    (fσ : Finitary σ) (e : ∀ u, |b u / ℓ ^ n * F - σ u| ≤ ((ℓ : ℝ) ^ N)⁻¹) :
    d2 (R.gate (push 0 n (b · • vec T x z)) • T.natural c M N n 0 0 ζ) (c.mark N n (M.form 0 (T.galois ζ)) fun u => ↑(σ u)) ≤ err c N := by
  rw [T.push_natural c (fb.map (· • vec T x z))]
  simp only [fracPow_vec h, Pi.zero_apply, AddCircle.coe_zero, zero_add]
  exact d2_mark_le_err c (E := ∅) (M.ample p l _ _) (fb.map fun b : ℤ => ((b / ℓ ^ n * F : ℝ) : UnitAddCircle)) fσ (by simp) fun u _ => ⟨_, rfl, e u⟩

end GaussianFoundations.SlidingFunctions.Max
end
end

-- SlidingFunctions/Levels/WideAverage.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology MeasureTheory Real
open Matrix hiding mul_inv_rev
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ℓ J : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow}

structure Wide (T : Tower D Z) (R : Digits L ℓ) (M : Coefs ℓ) where
  n : ℕ
  m : ℕ
  j : ℕ
  φ : ℝ → ℝ

structure Large (M : Coefs ℓ) (J : ℕ) : Prop where
  large : 16 ≤ log J
  slack : M.slack ≤ log J
  rank : M.s ≤ log J
  types : M.t + 1 ≤ log J
  gauss : gauss4 ≤ log J
  pow : log J ^ 60 ≤ J

variable {T : Tower D Z} {R : Digits L ℓ} {M : Coefs ℓ}

variable (M) in
theorem eventually_large : ∀ᶠ J in atTop, Large M J := by
  filter_upwards [eventually_log_ge 16, eventually_log_ge M.slack, eventually_log_ge M.s, eventually_log_ge (M.t + 1), eventually_log_ge gauss4,
    eventually_log_pow_le 1 60] with J a b c d e f using ⟨a, b, c, d, e, by simpa using f⟩

theorem Large.pow_le (h : Large M J) (k : ℕ) (l : k ≤ 60 := by omega) : log J ^ k ≤ J := (pow_le_pow_right₀ (by linarith [h.large]) l).trans h.pow

theorem Large.one_le (h : Large M J) : (1 : ℝ) ≤ J := by simpa only [pow_zero] using h.pow_le 0

variable (T) in
theorem galois_real (x) : T.galois (Z.real x) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous (fun x => T.galois (Z.real x)) ((map_continuous T.galois).comp Z.continuous_real) x 0

variable (T) in
theorem exists_colour (σ) : ∃ u, Z.pos u = 0 ∧ T.galois u = σ :=
  let ⟨z, e⟩ := T.surjective σ; ⟨Z.phase z, by simp, by simp [Z.phase_apply, galois_real, e]⟩

namespace Wide
variable (W : Wide T R M) {t : ℝ} {z u : Z}

def flag (σ : GalQ) : L.SubspaceFlag := R.flag (wideRead M W.n W.m σ)

def mark (ζ : Z) : L.SubspaceFlag := W.φ (Z.pos ζ) • W.flag (T.galois ζ)

abbrev avg (t : ℝ) (z : Z) : L.SubspaceFlag := T.avg W.mark t z

abbrev low : L.SubspaceFlag := BlindLevelPairingComparison.low R 1 M.s W.j W.n

def gal : GalQ →* Aut L := R.gate.comp (M.gate 1 W.n)

theorem gal_eq (σ) : W.gal σ = R.gate (linear 1 W.n (M.act.toMonoidHom.toHomUnits σ)) := rfl

@[simp] theorem gal_low (σ) : W.gal σ • W.low = W.low := linear_low ..

structure Fits (J : ℕ) : Prop extends Large M J where
  level : W.n ≤ log J ^ 9
  gap : W.m + log J ^ 3 ≤ W.j
  le : W.j ≤ W.n
  mem (x) : W.φ x ∈ Icc 0 (log J)
  lipschitz (x y) : |W.φ x - W.φ y| ≤ log J * |x - y|
  support {x} : W.φ x ≠ 0 → |x| ≤ log J

namespace Fits
variable {W} (h : W.Fits J)
include h

theorem ample : W.m + M.slack ≤ W.j := by
  have := le_self_pow₀ (a := log J) (n := 3) (by linarith [h.large]) (by simp)
  rify; linarith [h.gap, h.slack]

theorem reads (σ) : Reads (wideRead M W.n W.m σ) (W.m * (M.t + 1)) := reads_wide M (h.ample.trans h.le) σ

theorem entropy : (W.m * (M.t + 1) : ℕ) ≤ log J ^ 10 := by
  have := h.ample.trans h.le
  push_cast; grw [show W.m ≤ W.n by omega, h.level, h.types, ← pow_succ]

theorem norm_flag (σ) : ‖W.flag σ‖ ≤ log J ^ 5 := by
  rw [flag, R.norm_flag (h.reads σ), sqrt_le_left (by positivity), ← pow_mul]; exact h.entropy

theorem gal_flag (g σ) : W.gal g • W.flag σ = W.flag (σ * g⁻¹) := gate_smul_flag_wideRead M (h.ample.trans h.le) g

theorem flag_mul {g} (m : g ∈ M.level W.n) (σ) : W.flag (σ * g) = W.flag σ := by
  simpa [gal, M.gate_eq_one m] using (h.gal_flag g⁻¹ σ).symm

theorem isMarking : IsMarking J (log J) W.mark where
  measurable := by
    have c : Continuous W.φ := (LipschitzWith.of_dist_le' h.lipschitz).continuous
    refine SqMeasurable.smul (Continuous.stronglyMeasurable (IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_)))
      ((c.comp Z.continuous_pos).measurable)
    filter_upwards [((M.isOpen_level W.n).preimage (f := fun x => (T.galois z)⁻¹ * T.galois x) (continuous_const.mul (map_continuous T.galois))).mem_nhds (x := z) (by simp)] with x m
    simpa using h.flag_mul m (T.galois z)
  neutral ζ := (R.neutral_flag (h.reads _)).smul (isLat_class _) _
  mean_eq ζ := by simp [mark, mean_smul _ (h.mem _).1, flag, R.mean_flag (h.reads _)]
  moment ζ := by
    obtain ⟨γ, S, e, k⟩ := R.exists_flag (h.reads (T.galois ζ))
    obtain ⟨a, b⟩ := h.mem (Z.pos ζ)
    have := gauss4_nonneg
    rw [MomentLE, mark, flag, k, ← aut_smul, law_aut, ← R.q_smul _ a, R.law_q, Boxes.lintegral_gauss4, ← R.norm_q_sq, coe_toNNReal _ (sq_nonneg _),
      R.q_smul _ a, Flag.norm_smul _ a, R.norm_ones, mul_pow, sq_sqrt (by positivity), e]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h.pow_le 25))
    grw [h.entropy, b, h.gauss]; apply le_of_eq; ring
  support k := h.support fun e => k (by simp [mark, e])

theorem marked : Marked W.mark := h.isMarking.marked

theorem d2_mark_le (l : |Z.pos u| ≤ 1) (m : T.galois u ∈ M.level W.n) (ζ) :
    d2 (W.mark (ζ * u)) (W.mark ζ) ≤ (Z.pos ⁻¹' Icc (-(log J + 1)) (log J + 1)).indicator (fun _ => log J ^ 6 * |Z.pos u|) ζ := by
  rw [mark, mark, map_mul, h.flag_mul m, d2_smul_smul _ (h.mem _).1 (h.mem _).1, Z.pos_mul]
  by_cases k : ζ ∈ Z.pos ⁻¹' Icc (-(log J + 1)) (log J + 1)
  · grw [indicator_of_mem k, h.norm_flag, h.lipschitz, add_sub_cancel_left]; apply le_of_eq; ring
  · have a := @h.support (Z.pos ζ); have b := @h.support (Z.pos ζ + Z.pos u)
    rw [indicator_of_notMem k, show W.φ (Z.pos ζ + Z.pos u) - W.φ (Z.pos ζ) = 0 by clear * - a b k l; grind]; simp

theorem pair_mark (ζ) : 0 ≤ pair (W.mark ζ) W.low := by simp [mark, pair_smul_left _ _ (h.mem _).1, flag, pair_wide_low M h.ample h.le]

theorem total_le (z) : T.total (‖W.mark ·‖) z ≤ log J ^ 8 := by
  refine (T.total_le (B := log J * log J ^ 5) (ξ := log J) (fun ζ => ?_) (by positivity) (fun ζ k => h.isMarking.support (by simpa using k)) z).trans ?_
  · grw [abs_of_nonneg (Flag.norm_nonneg _), mark, Flag.norm_smul _ (h.mem _).1, (h.mem _).2, h.norm_flag]; simp
  · grw [show 8 * log J + 4 ≤ log J ^ 2 by nlinarith [h.large]]; apply le_of_eq; ring

variable [Averaging L]

theorem norm_avg (t z) : ‖W.avg t z‖ ≤ J := (T.norm_avg_le h.marked t z).trans ((h.total_le z).trans (h.pow_le 8))

theorem pair_avg (t z) : 0 ≤ pair (W.avg t z) W.low := (T.total_nonneg h.pair_mark z).trans (T.le_pair_avg h.marked t z (R.neutral_q _))

theorem inner (t z) : Inner R M.s W.n (W.avg t z) where
  on := T.on_avg h.marked t z fun _ => (R.on_flag (h.reads _) (dependsOn_wide M)).smul (isLat_class _) _
  mean := by simp [T.mean_avg h.marked, h.isMarking.mean_eq]
  fix e := by
    rw [← T.avg_aut h.marked]; congr; funext ζ
    rw [mark, aut_smul, flag, R.digits_lemma1 (h.reads _)]; unfold wideRead; simp only [coefficient_eq_read, e]

theorem avg_mul (e : Z.pos u = 0) (t z) : W.avg t (u * z) = W.gal (T.galois u) • W.avg t z := by
  rw [← T.avg_aut h.marked]
  simpa [mark, aut_smul, h.gal_flag, Z.pos_mul, e] using (T.avg_translate W.mark u⁻¹ t z).symm

theorem d2_avg {δ : ℝ} (m : δ ∈ Icc 0 1) (t z) : d2 (W.avg t (Z.real δ * z)) (W.avg t z) ≤ J * δ := by
  obtain ⟨p, l⟩ := m
  have k := h.d2_mark_le (u := (Z.real δ)⁻¹) (by simpa [Z.pos_real, abs_of_nonneg p]) (by simp [galois_real])
  simp only [Z.pos_inv, Z.pos_real, abs_neg, abs_of_nonneg p] at k
  have := T.total_le (f := fun ζ => d2 (W.mark (ζ * (Z.real δ)⁻¹)) (W.mark ζ)) (B := log J ^ 6 * δ) (ξ := log J + 1)
    (fun ζ => (abs_of_nonneg (d2_nonneg ..)).trans_le ((k ζ).trans (indicator_le_self' (fun _ _ => by positivity) _))) (by positivity)
    (fun ζ n => by_contra fun e => n (le_antisymm ((k ζ).trans (indicator_of_notMem (by exact mt abs_le.2 e) _).le) (d2_nonneg ..))) z
  simp only [Frobenius.total, mul_assoc _ z⁻¹, ← mul_inv_rev, d2_comm _ (W.mark (_ * z⁻¹))] at this
  grw [d2_comm, T.d2_avg_move h.marked h.marked, this, h.total_le, show 8 * (log J + 1) + 4 ≤ log J ^ 2 by nlinarith [h.large]]
  simp only [Z.pos_mul, Z.pos_real, sub_sub_sub_cancel_right, sub_add_cancel_right, abs_neg, abs_of_nonneg p]
  linarith [mul_le_mul_of_nonneg_right (h.pow_le 9) p, mul_le_mul_of_nonneg_right (show 3 ≤ log J by linarith [h.large])
    (show 0 ≤ log J ^ 8 * δ by positivity)]

theorem slow {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {K : Subgroup Z} {C b : ℝ} (ω : Ω → PrimePlace L) (θ : Ω → Z)
    (G : L.Place → ℝ → L.SubspaceFlag → L.SubspaceFlag → ℝ) (p : 0 ≤ C) (q : 0 < b) (mass : μ.real univ ≤ 4) (ord : ∀ᵐ x ∂μ, 0 < D.ord (ω x).1 (ω x).2)
    (aut : ∀ u ∈ K, ∀ v a y y', G v a (W.gal (T.galois u) • y) (W.gal (T.galois u) • y') = G v a y y') (zero : ∀ v a, G v a 0 0 = 0)
    (smul : ∀ (v a) (c : ℝ) (y y'), 0 < a → 0 < c → G v a (c • y) (c • y') = c * G v (c * a) y y')
    (lip : ∀ v a y y' w w', |G v a y y' - G v a w w'| ≤ (d2 y w + d2 y' w') * C)
    (int : ∀ z, Integrable (fun x => G (ω x).2 (D.thick b (Z.pos z - t) (ω x)) (W.avg t z) (W.avg t (z * θ x))) μ) :
    Slow K (40 * J * C) fun z => ∫ x, G (ω x).2 (D.thick b (Z.pos z - t) (ω x)) (W.avg t z) (W.avg t (z * θ x)) ∂μ := by
  refine ⟨fun z u m e => by simp [mul_assoc, h.avg_mul e, aut u m, Z.pos_mul, e], fun z δ m => ?_⟩
  have := m.1
  rw [← integral_sub (int _) (int _), ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 10 * J * C * δ) (ord.mono fun x o => ?_)).trans (by grw [mass]; linarith)
  have a : 0 < D.thick b (Z.pos z - t) (ω x) := mul_pos (mul_pos (mul_pos q (Integers.log_prime_pos _)) (exp_pos _)) o
  rw [show D.thick b (Z.pos (Z.real δ * z) - t) (ω x) = exp δ * D.thick b (Z.pos z - t) (ω x) by
    simp only [PrimeDivisors.thick, Z.pos_mul, Z.pos_real, add_sub_assoc, exp_add]; ring, mul_assoc _ z]
  generalize D.thick b _ _ = r, (ω x).2 = v at *
  have A := lip v r (W.avg t (Z.real δ * z)) (W.avg t (Z.real δ * (z * θ x))) (W.avg t z) (W.avg t (z * θ x))
  grw [h.d2_avg m, h.d2_avg m] at A
  have n := h.norm_avg t (Z.real δ * z); have n' := h.norm_avg t (Z.real δ * (z * θ x))
  generalize W.avg t (Z.real δ * z) = y, W.avg t (Z.real δ * (z * θ x)) = y' at *
  have c : |exp δ - 1| ≤ 2 * δ := by simpa [abs_of_nonneg m.1] using abs_exp_sub_one_le (x := δ) (by simpa [abs_of_nonneg m.1] using m.2)
  have e (y : L.SubspaceFlag) : d2 (exp δ • y) y = |exp δ - 1| * ‖y‖ := by simpa using d2_smul_smul y (exp_nonneg δ) zero_le_one
  have B := lip v r (exp δ • y) (exp δ • y') y y'
  grw [smul _ _ _ _ _ a (exp_pos _), e, e, n, n', c] at B
  have E : |(exp δ - 1) * G v (exp δ * r) y y'| ≤ 2 * δ * ((J + J) * C) := by
    have := lip v (exp δ * r) y y' 0 0
    simp only [zero, sub_zero, d2_zero] at this
    grw [abs_mul, c, this, n, n']
  simp only [norm_eq_abs, abs_le] at A B E ⊢
  constructor <;> linarith

end Fits

variable (T R M) in
theorem eventually_fine : ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → T.Fine J (M.level W.n) W.mark := by
  obtain ⟨C, -, tame⟩ := M.tame_level
  filter_upwards [eventually_log_pow_le C 9, eventually_log_pow_le 2 1] with J big half W h
  have := h.large
  refine ⟨h.isMarking, tame _ (lt_of_lt_of_le (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) h.gap)) h.le) _ (by grw [h.level, big]),
    (Z.pos ⁻¹' Icc (-(log J + 1)) (log J + 1)).indicator fun _ => log J ^ 6 * exp (-J),
    (integrableOn_const (Z.isCompact_preimage_pos isCompact_Icc).measure_ne_top).integrable_indicator (Z.measurable_pos measurableSet_Icc), ?_,
    fun ζ u (l : _ ≤ _) m => (h.d2_mark_le (l.trans (by simp)) m ζ).trans (indicator_le_indicator (by gcongr))⟩
  rw [integral_indicator_const _ (Z.measurable_pos measurableSet_Icc), Measure.real, Z.volume_preimage_pos measurableSet_Icc, volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, ← mul_assoc]
  grw [show log J + 1 - -(log J + 1) ≤ log J ^ 2 by nlinarith, ← pow_add, (h.pow_le _).trans (le_exp_log J), ← exp_add, exp_le_exp]
  have : √J ≤ J / 2 := (sqrt_le_left (by positivity)).2 (by nlinarith)
  linarith

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison.Wide
end
end

-- SlidingFunctions/Levels/Comparison.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology Matrix MeasureTheory Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ℓ J : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : Tower D Z}
  {R : Digits L ℓ} {M : Coefs ℓ}

open Motives.RampLaws in
theorem midRampPairing_smul (v : L.Place) {a c : ℝ} (y y' z : L.SubspaceFlag) (q : 0 < a) (h : 0 < c) :
    midRampPairing v a (c • y) (c • y') z = c * midRampPairing v (c * a) y y' z := by
  (apply eq_of_limits; exact tendsto_midRampPairing ..; apply Tendsto.mul; exact tendsto_const_nhds; exact tendsto_midRampPairing ..; intro N p; beta_reduce)
  simp only [unit_eq q, unit_eq (mul_pos h q), ramp_smul_eq_smul_ramp p q h, mid, ← Flag.smul_add _ _ h.le, pair_smul_left _ _ h.le,
    pair_smul_left _ _ (inv_nonneg.2 zero_le_two)]
  ring

variable (D) in
theorem window_mass (P) : (window D 1 P).real univ ≤ 4 := ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using window_one_le D P)

theorem ae_window {P} {Q : PrimePlace L → Prop} (h : ∀ p, ∀ᵐ v ∂placesOver D p, Q (p, v)) : ∀ᵐ ω ∂window D 1 P, Q ω :=
  window_eq_restrict D 1 P ▸ ae_restrict_of_ae (ae_weights.2 h)

namespace Wide
variable (W : Wide T R M)

def midMean (t h P : ℝ) (y : L.SubspaceFlag) (z : Z) : ℝ :=
  ∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (W.avg t z) (W.avg t (z * T.θ ω)) y ∂window D 1 P

structure Tests (J : ℕ) (y : L.SubspaceFlag) : Prop where
  neutral : y.In (Neutral ·)
  mean : y.mean = 0
  moment : y.MomentLE J
  norm : ‖y‖ ≤ J
  fix {σ} : σ ∈ M.level 1 → W.gal σ • y = y

namespace Fits
variable {W} (h : W.Fits J)
include h

theorem tests_linear_action {c : Digit →₀ ℝ} (s : c.support ⊆ block 1 M.s 0 W.n) (l : ∀ i, c i ∈ Icc 0 (W.n : ℝ))
    (fix : ∀ g ∈ congruent ℓ M.s, R.gate (linear 1 W.n g) • R.q c = R.q c) (g : GL (Fin M.s) ℤ_[ℓ]) : W.Tests J (R.gate (linear 1 W.n g) • R.q c) := by
  have n : ‖R.q c‖ ≤ log J ^ 14 := le_of_sq_le_sq (by
    rw [R.norm_q_sq]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => pow_le_pow_left₀ (l i).1 (l i).2 2).trans ?_
    grw [nsmul_eq_mul, Finset.card_le_card s, card_block, Nat.sub_zero, Nat.cast_mul, h.rank, h.level, h.level]; apply le_of_eq; ring) (by positivity)
  refine ⟨(in_neutral_aut _).2 (R.neutral_q _), by simp, ?_, by simpa using n.trans (h.pow_le _), fun {σ} m => ?_⟩
  · rw [MomentLE, law_aut, R.law_q, Boxes.lintegral_gauss4, ← R.norm_q_sq, coe_toNNReal _ (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h.pow_le 57))
    have := (R.q c).norm_nonneg
    grw [h.gauss, n]; apply le_of_eq; ring
  · simpa only [gal_eq, map_mul, map_inv, mul_smul, inv_smul_eq_iff] using
      fix _ (Subgroup.Normal.conj_mem' inferInstance (M.act.toMonoidHom.toHomUnits σ) m g)

theorem low_tests : W.Tests J W.low := by
  rw [low, ← linear_low R 1]
  refine h.tests_linear_action (by simpa using block_mono (Nat.zero_le _) le_rfl) ?_ (fun g _ => linear_low R g) 1
  rintro (⟨_, _, _⟩ | _) <;> simp only [ones_apply, mem_Icc] <;> norm_cast <;> simp; grind

theorem tests_gate_smul_short (g : GL (Fin M.s) ℤ_[ℓ]) (b) : W.Tests J (R.gate (linear 1 W.n g) • short R M.s W.j W.n b) := by
  refine h.tests_linear_action Finsupp.support_onFinset_subset ?_ (fun _ m => linear_short R m b) g
  rintro (⟨_, _, _⟩ | _) <;> refine ⟨Nat.cast_nonneg _, Nat.cast_le.2 ?_⟩ <;> grind [stairs]

theorem integrable_mid [Averaging L] (t b P y z) :
    Integrable (fun ω => midRampPairing ω.2 (D.thick b (Z.pos z - t) ω) (W.avg t z) (W.avg t (z * T.θ ω)) y) (window D 1 P) :=
  ((BddFlags.const (W.avg t z)).midRampPairing
    (T.bddFlags_avg h.marked (measurable_const (a := t)) ((measurable_const (a := z)).mul T.measurable_θ)) measurable_snd
    (measurable_thick_comp (D := D) (measurable_const (a := b)) (measurable_const (a := Z.pos z - t)) measurable_id) (.const y)).integrable

end Fits

variable (T R M) [Averaging L] [Values T]

omit [Averaging L] [Values T] in
theorem isOpen_colours : IsOpen ((M.level 1).comap T.galois.toMonoidHom : Set Z) := (M.isOpen_level 1).preimage T.galois.2

theorem pair_alike : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t y, W.Tests J y → ∀ z z' σ, log J ^ 2 ≤ Z.pos z →
    log J ^ 2 ≤ Z.pos z' → pair (W.avg t z) (W.gal σ • y) ≤ pair (W.avg t z') y + ε J := by
  obtain ⟨ε, hε, alike⟩ := Values.pairing (T := T)
  obtain ⟨η, hη, point⟩ := exists_tiny_point (isOpen_colours T M) (Moderate.index.mul .index) hε
  refine ⟨_, hη.add hη, ?_⟩
  filter_upwards [alike, point, eventually_fine T R M] with J alike point fine W h t y k z z' σ far far'
  obtain ⟨a, alike⟩ := alike _ _ (fine W h) t y k.neutral k.mean k.moment
  replace point (z far) := abs_le.1 <| point _ (Slow.sub (f := fun z => pair (W.avg t z) y)
    ⟨fun z u m e => by rw [h.avg_mul e, ← pair_aut (W.gal (T.galois u)) (W.avg t z), k.fix (σ := T.galois u) m],
      fun z δ m => by grw [abs_pair_sub_le, k.norm, h.d2_avg m, mul_right_comm]; simp⟩ a) z (alike _ far)
  obtain ⟨u, e, rfl⟩ := exists_colour T σ
  rw [← mul_inv_cancel_left u z, h.avg_mul e, pair_aut]
  linarith [(point (u⁻¹ * z) (by simpa [Z.pos_mul, e])).2, (point z' far').1]

theorem mid_alike : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t y, W.Tests J y → ∀ h ∈ Icc (J : ℝ)⁻¹ J, ∀ z z' σ,
    log J ^ 2 ≤ Z.pos z → log J ^ 2 ≤ Z.pos z' → ∀ P ≥ log J ^ 2, ∀ P' ≥ log J ^ 2,
      W.midMean t h P (W.gal σ • y) z ≤ W.midMean t h P' y z' + ε J := by
  obtain ⟨ε, hε, alike⟩ := Values.midpoint (T := T)
  obtain ⟨η, hη, point⟩ := exists_tiny_point (isOpen_colours T M) (A := fun J => 40 * J * (J / 2)) (by (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div)) hε
  refine ⟨_, hη.add hη, ?_⟩
  filter_upwards [alike, point, eventually_fine T R M] with J alike point fine W h t y k b hb z z' σ far far' P hP P' hP'
  obtain ⟨a, alike⟩ := alike _ _ (fine W h) t y k.neutral k.mean k.moment b hb
  have one := h.one_le
  have slow (P) : Slow ((M.level 1).comap T.galois.toMonoidHom) (40 * J * (J / 2)) (W.midMean t b P y) :=
    h.slow id T.θ (midRampPairing · · · · y) (by positivity) (lt_of_lt_of_le (by positivity) hb.1) (window_mass D P) (ae_window (ae_ord_pos D))
      (fun u m v a w w' => by rw [← midRampPairing_aut v a (W.gal (T.galois u)) w, k.fix (σ := T.galois u) m]) (by simp) (fun v _ _ w w' => midRampPairing_smul v w w' y)
      (fun v a x x' w w' => by
        grw [abs_midRampPairing_sub_left, k.norm, rampDist_le_l2Dist, rampDist_le_l2Dist]; exacts [by linarith, by simp [add_nonneg, div_nonneg]])
      (h.integrable_mid t b P y)
  replace point (z far P hP) := abs_le.1 (point _ ((slow P).sub a) z (alike _ far P hP))
  obtain ⟨u, e, rfl⟩ := exists_colour T σ
  have (z : Z) : W.midMean t b P (W.gal (T.galois u) • y) (u * z) = W.midMean t b P y z := by simp [midMean, mul_assoc, h.avg_mul e, Z.pos_mul, e]
  rw [← mul_inv_cancel_left u z, this]
  linarith [(point (u⁻¹ * z) (by simpa [Z.pos_mul, e]) P hP).2, (point z' far' P' hP').1]

def Agrees {T : Tower D Z} {R M} (W : Wide T R (ℓ := ℓ) M) (t ξ : ℝ) (p : Nat.Primes) (k : ℕ) (h ε : ℝ) : Prop := InMean (placesOver D p) ε fun v η =>
  ∀ z, Z.pos z = ξ → ∀ a > 0, a ≤ D.thick h (ξ - t) (p, v) → rampDist v a (W.avg t z) (W.avg t (z * T.θ (p, v) ^ k)) ≤ η

theorem agrees (A : ℕ) : ∃ C : ℕ, ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → ∀ k,
    W.Agrees t ξ p k ((J : ℝ) ^ C)⁻¹ ((J : ℝ) ^ A)⁻¹ := by
  obtain ⟨C, thin⟩ := Values.thin (T := T) (2 * A + 3)
  obtain ⟨B, point⟩ := exists_point (Z := Z) (K := ⊤) isOpen_univ
  refine ⟨C, ?_⟩
  filter_upwards [thin, eventually_fine T R M, eventually_cast_ge (40 + B)] with J thin fine big W h t ξ far p g k
  have one := h.one_le
  have := h.marked
  have int (z) : Integrable (fun v => rampDist v (D.thick ((J : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (W.avg t z) (W.avg t (z * T.θ (p, v) ^ k)))
    (placesOver D p) := ((BddFlags.const (W.avg t z)).rampDist
      (T.bddFlags_avg h.marked (measurable_const (a := t)) ((measurable_const (a := z)).mul ((T.measurable_θ.comp (measurable_prodMk_left (x := p))).pow_const k)))
      measurable_id (measurable_thick_comp (D := D) (measurable_const (a := ((J : ℝ) ^ C)⁻¹)) (measurable_const (a := Z.pos z - t)) (measurable_prodMk_left (x := p)))).integrable
  refine ⟨_, int (Z.real ξ), le_of_abs_le ((point _ _ (h.slow (Prod.mk p) (fun v => T.θ (p, v) ^ k) rampDist zero_le_one (by positivity) (by simp)
    (ae_ord_pos D p) (by simp) (by simp) (fun v _ _ => rampDist_smul v) (fun v a y y' w w' => ?_) int) (Z.real ξ) ((J : ℝ) ^ (A + 2))⁻¹
      ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one)⟩).trans ?_), .of_forall ?_⟩
  · have k (y y' w w' : L.SubspaceFlag) : rampDist v a y y' ≤ d2 y w + (rampDist v a w w' + d2 w' y') := by
      grw [← rampDist_le_l2Dist v a, ← rampDist_le_l2Dist v a, ← rampDist_triangle, ← rampDist_triangle]
    rw [abs_le]; constructor <;> linarith [k y y' w w', k w w' y y', d2_comm y w, d2_comm y' w']
  · simp (disch := exact integral_nonneg fun _ => rampDist_nonneg _ _ _ _) only [Z.pos_real, abs_of_nonneg]
    grw [thin _ _ (fine W h) t ξ far p (g.inertia_le_level _) k]
    rw [← div_le_one (by positivity)] at big ⊢
    convert big using 1; field_simp; ring
  rintro v z rfl a a0 l
  refine (rampDist_mono v _ _ a0 l).trans_eq (.trans ?_ (rampDist_aut _ _ (W.gal (T.galois (Z.phase z))) _ _))
  simp only [← h.avg_mul (Z.pos_phase z), ← mul_assoc, ← Z.real_comm, Z.real_mul_phase, Z.pos_real]

theorem agrees_tiny : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → ∀ k,
    W.Agrees t ξ p k (J * exp (-log J ^ 2)) (ε J) := by
  refine (exists_tiny (P := fun J ε => ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → ∀ k,
    W.Agrees t ξ p k (J * exp (-log J ^ 2)) ε) fun A => ?_).imp fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  obtain ⟨C, thin⟩ := agrees T R M A
  filter_upwards [thin, tiny_exp_sq.mul_left .index C] with J thin small W h t ξ far p g k
  refine (thin W h t ξ far p g k).mono le_rfl ((ae_ord_pos D p).mono fun v o η h z e a a0 l => h z e a a0 (l.trans ?_))
  unfold PrimeDivisors.thick; gcongr ?_ * _ * _ * _; exact le_of_abs_le small

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison.Wide
end
end

-- SlidingFunctions/MaximumPrinciple/Cube.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window HoldsForMostPlaces most)
variable {ℓ N n m : ℕ} [Fact ℓ.Prime] {Z : Flow} {Φ : Z → ℝ} {β K : ℝ}

variable (ℓ) in
structure Cube (E : Chart Φ) (β K : ℝ) (m N : ℕ) where
  side : ℕ
  reg : Register ℕ (Fin ℓ) (Fin E.d → ZMod side)
  grid : ℝ
  pos : 0 < grid
  fine {ζ} : |Z.pos ζ| ≤ 2 → (m + 1) * grid * ∑ j, |E.φ j ζ| ≤ ((ℓ : ℝ) ^ N)⁻¹ / 2
  edge : Set (Controls ℓ)
  rare : unif.real edge ≤ (N : ℝ)⁻¹
  add {u z a j} {k : ℤ} : u ∉ edge → |a| * exp (β * Z.pos z) ≤ K → |grid * k + a * Φ (E.pt j * z)| ≤ (m + 1) * grid →
    ((reg.read u j + k).val : ℝ) = (reg.read u j).val + k

variable (ℓ) in
theorem exists_wide (d A : ℕ) {ε : ℝ} (p : 0 < ε) : ∃ (q : ℕ) (K : Register ℕ (Fin ℓ) (Fin d → ZMod q)) (E : Set (Controls ℓ)), unif.real E ≤ ε ∧
    ∀ u ∉ E, ∀ j (k : ℤ), |k| ≤ A → ((K.read u j + k).val : ℤ) = (K.read u j).val + k := by
  have t : Tendsto (fun q : ℕ => 1 - (1 - 2 * A / q : ℝ) ^ d) atTop (𝓝 0) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat (2 * A : ℝ)).const_sub 1).pow d).const_sub 1
  obtain ⟨S, small, big⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (Fact.out : ℓ.Prime).one_lt).eventually
    ((t.eventually_le_const p).and (eventually_gt_atTop (2 * A)))).exists
  obtain ⟨K, -⟩ := exists_register (I := ℕ) (ℓ := ℓ) (m := S * d) (Fin d → ZMod (ℓ ^ S)) (by simp [pow_mul]) ∅
  generalize ℓ ^ S = q at *
  have : NeZero q := ⟨by omega⟩
  let G : Finset (ZMod q) := (Finset.Ico A (q - A)).image (↑)
  have card : G.card = q - 2 * A := by
    rw [Finset.card_image_of_injOn ((CharP.natCast_injOn_Iio _ q).mono (by grind)), Nat.card_Ico]; omega
  refine ⟨q, K, {u | K.read u ∈ (Fintype.piFinset fun _ : Fin d => G : Set _)}ᶜ, ?_, fun u h j k l => ?_⟩
  · rw [probReal_compl_eq_one_sub (K.finitary.map (· ∈ _)).measurableSet, K.unif_mem, ncard_coe_finset]
    simpa [card, big.le, ← div_pow, sub_div, this.out] using small
  · obtain ⟨a, m, e⟩ := Finset.mem_image.1 (Fintype.mem_piFinset.1 (not_not.1 h) j)
    rw [Finset.mem_Ico] at m
    rw [abs_le] at l
    rw [← e, ZMod.val_cast_of_lt (by omega), ← Int.cast_natCast a, ← Int.cast_add, ZMod.val_intCast, Int.emod_eq_of_lt] <;> omega

theorem nonempty_cube (E : Chart Φ) (g : Grows β Φ) (K m) (p : 0 < N) : Nonempty (Cube ℓ E β K m N) := by
  obtain ⟨C, C0, hΦ, hφ⟩ := ((eventually_gt_atTop 0).and (g.eventually.and (eventually_all.2 fun j => (g.of_mem (E.mem j)).eventually))).exists
  obtain ⟨grid, pos, fine⟩ := exists_pos_mul_lt (half_pos (inv_pos.2 (pow_pos' ℓ N))) ((m + 1) * (E.d * (C * exp (|β| * 2))))
  obtain ⟨A, hA⟩ := Finite.exists_le fun j => ⌈((m + 1) * grid + C * exp (β * Z.pos (E.pt j)) * K) / grid⌉₊
  obtain ⟨q, reg, edge, rare, add⟩ := exists_wide ℓ E.d A (ε := (N : ℝ)⁻¹) (by positivity)
  refine ⟨q, reg, grid, pos, fun {ζ} l => ?_, edge, rare, fun {u z a j k} h l near => ?_⟩
  · have le (j) : |E.φ j ζ| ≤ C * exp (|β| * 2) := by grw [hφ, le_abs_self (β * _), abs_mul, l]
    grw [← fine, Finset.sum_le_sum fun j _ => le j]; simp [mul_right_comm]
  · refine mod_cast add u h j k (Int.cast_le (R := ℝ) |>.1 (le_trans ?_ ((Nat.ceil_le.1 (hA j)).trans_eq (Int.cast_natCast _).symm)))
    have : |a * Φ (E.pt j * z)| ≤ C * exp (β * Z.pos (E.pt j)) * K := by
      grw [abs_mul, hΦ, ← l, Z.pos_mul, mul_add, exp_add]; linarith
    have k' := abs_sub (grid * k + a * Φ (E.pt j * z)) (a * Φ (E.pt j * z))
    rw [add_sub_cancel_right, abs_mul grid, abs_of_pos pos] at k'
    rw [le_div_iff₀ pos]; push_cast; linarith

variable {L : Lin} [World L] {R : Digits L ℓ} (c : Lead R) {E : Chart Φ} (C : Cube ℓ E β K m N) {s : ℕ}

abbrev Change (ℓ s d : ℕ) [Fact ℓ.Prime] := (Fin s → ℤ_[ℓ]) × (Fin d → ℤ)

variable {g g' : Controls ℓ → Change ℓ s E.d}

namespace Cube

def shift (ζ : Z) (u : Controls ℓ) : ℝ := ∑ j, C.grid * (C.reg.read u j).val * E.φ j ζ

theorem dependsOn_shift (ζ) : DependsOn (C.shift ζ) C.reg.digits := fun _ _ h => by simp only [shift, C.reg.dependsOn h]

theorem shift_mem (u) : (C.shift · u) ∈ translates Φ := by
  convert Submodule.sum_mem _ (t := .univ) fun j _ => Submodule.smul_mem _ (C.grid * (C.reg.read u j).val) (E.mem j)
  simp only [shift, Finset.sum_apply]; rfl

def gate (n : ℕ) (g : Controls ℓ → Change ℓ s E.d) : Gate Digit (Fin ℓ) := push 0 n (fun u => (g u).1) * control (C.reg.move fun u j => (g u).2 j)

theorem gate_eq_push_zero (e : Controls ℓ → Fin s → ℤ_[ℓ]) : C.gate n (fun u => (e u, 0)) = push 0 n e := by
  rw [gate, mul_eq_left, ← map_one control, ← C.reg.move_zero]; congr 2; ext; simp

variable {C}

theorem gate_add_eq_mul (h : C.reg.Off g) (h' : C.reg.Off g') : C.gate n (fun u => g u + g' u) = C.gate n g * C.gate n g' := by
  have a := push_add (r := 0) (n := n) (h.comp (·.1)).finitary (h'.comp (·.1)).finitary
  have b := Motives.Boxes.Register.move_add (h.comp fun g j => (g.2 j : ZMod C.side)) (h'.comp fun g j => (g.2 j : ZMod C.side))
  rw [gate, gate, gate, mul_assoc, ← mul_assoc (control _), control_mul_push (h'.comp (·.1)).finitary]
  simp only [h'.move]
  rw [mul_assoc, ← map_mul, ← b, ← mul_assoc, ← a]
  congr 3; ext; simp

variable (C) [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) {M : Coefs ℓ} (x : Fin M.s → ℤ_[ℓ])

structure Rounds (z : Z) (a : ℝ) (b : ℤ) (g : Change ℓ M.s E.d) : Prop where
  le : |a| * exp (β * Z.pos z) ≤ K
  fst : g.1 = b • vec T x z
  snd (j) : |C.grid * g.2 j + a * Φ (E.pt j * z)| ≤ (m + 1) * C.grid

variable {C T x}

theorem l2Dist_gate_le {g : Controls ℓ → Change ℓ M.s E.d} {σ : Controls ℓ → ℝ} {ζ z} {F : ℤ} (p : 0 < N) (l : N + M.slack ≤ n) (off : C.reg.Off g) (fσ : Finitary σ)
    (near : |Z.pos ζ| ≤ 2) (h : M.form 0 (T.galois (ζ * z)) ⬝ᵥ x = F)
    (e : ∀ u, ∃ a b, C.Rounds T x z a b (g u) ∧ |b / ℓ ^ n * F - a * Φ (ζ * z) - σ u| ≤ ((ℓ : ℝ) ^ N)⁻¹ / 2) :
    d2 (R.gate (C.gate n g) • T.natural c M N n C.shift 0 ζ) (c.mark N n (M.form 0 (T.galois ζ)) fun u => ↑(C.shift ζ u + σ u)) ≤ err c N := by
  have fδ : Finitary (C.shift ζ) := ⟨_, C.dependsOn_shift ζ⟩
  rw [gate, map_mul, mul_smul, Tower.natural, c.control_mark, c.push_mark (off.comp (·.1)).finitary]
  refine d2_mark_le_err c (M.ample p l _ _) (((fδ.gate _).pair off.finitary).map fun y => ↑y.1 + fracPow n (_ ⬝ᵥ y.2.1))
    ((fδ.pair fσ).map fun y => y.1 + y.2) C.rare fun u k => ?_
  obtain ⟨a, b, r, e⟩ := e u
  rw [r.fst, fracPow_vec h]
  refine ⟨_, (AddCircle.coe_add ..).symm, ?_⟩
  have : |∑ j, (C.grid * (g u).2 j + a * Φ (E.pt j * z)) * E.φ j ζ| ≤ ((ℓ : ℝ) ^ N)⁻¹ / 2 := by
    grw [← C.fine near, Finset.abs_sum_le_sum_abs, Finset.mul_sum]
    gcongr with j; grw [abs_mul, r.snd]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_add_le _ _).trans ((add_le_add e this).trans (add_halves _).le))
  simp only [shift, Motives.Boxes.Register.read_move (off.comp fun g j => (g.2 j : ZMod C.side)), Pi.add_apply, C.add k r.le (r.snd _), E.expand z ζ,
    mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

end Cube

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) {M : Coefs ℓ} (B : Frame M) (x : Fin M.s → ℤ_[ℓ])

variable (Φ β) in
structure Agrees : Prop where
  integral : M.IsIntegral x
  grows : Grows β Φ
  most : ∀ ε > 0, HoldsForMostPlaces D fun ω => |M.int x 0 (T.galois (T.θ ω)) - Φ (T.θ ω)| ≤ ε * (ω.1 : ℝ) ^ β

structure Still (η ξ : ℝ) (n : ℕ) : Prop where
  box {z g} : ξ ≤ Z.pos z → C.reg.Off g → (∀ u, ∃ a b, C.Rounds T x z a b (g u) ∧ |b / ℓ ^ n - a| * exp (β * Z.pos z) ≤ η) →
    d2 (R.gate (C.gate n g) • T.box c B N n C.shift 0 z) (T.box c B N n C.shift 0 z) ≤ 8 * B.top * err c N
  plain {z} {b : Controls ℓ → ℤ} : ξ ≤ Z.pos z → Finitary b → (∀ u, |(b u : ℝ) / ℓ ^ n| * exp (β * Z.pos z) ≤ η) →
    d2 (R.gate (push 0 n (b · • vec T x z)) • T.box c B N n 0 0 z) (T.box c B N n 0 0 z) ≤ 8 * B.top * err c N

variable {T x}

theorem Agrees.most_small (h : Agrees Φ β T x) (K : ℝ) {κ : ℝ} (p : 0 < κ) : ∃ η > 0, HoldsForMostPlaces D fun ω => ∃ F : ℤ, M.form 0 (T.galois (T.θ ω)) ⬝ᵥ x = F ∧
    ∀ {z a b}, Z.pos (T.θ ω * z⁻¹) ∈ Ioo 0 (1 / 2) → |a| * exp (β * Z.pos z) ≤ K → |b - a| * exp (β * Z.pos z) ≤ η → |b * F - a * Φ (T.θ ω)| ≤ κ := by
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and h.grows.eventually).exists
  obtain ⟨η, η0, small⟩ := ((Continuous.tendsto (f := fun η => exp |β| * (K * η + η * (η + C))) (by fun_prop) 0).eventually_le_const (u := κ) (by simpa)).exists_gt
  refine ⟨η, η0, Integers.most_iff.2 ?_⟩
  filter_upwards [most_int T h.integral, Integers.most_iff.1 (h.most η η0)] with ω int near
  refine ⟨_, int, fun {z a b} m la lb => ?_⟩
  generalize (M.int x 0 (T.galois (T.θ ω)) : ℝ) = F at near ⊢
  rw [rpow_def_of_pos (Integers.prime_pos _), mul_comm _ β, ← T.pos_θ] at near
  have : exp (β * Z.pos (T.θ ω)) ≤ exp |β| * exp (β * Z.pos z) := by
    rw [Z.pos_mul, Z.pos_inv] at m
    rw [← exp_add]; gcongr; nlinarith [m.1, m.2, le_abs_self β, abs_nonneg β]
  calc _ = |a * (F - Φ (T.θ ω)) + (b - a) * (F - Φ (T.θ ω) + Φ (T.θ ω))| := by ring_nf
    _ ≤ exp |β| * (|a| * exp (β * Z.pos z) * η + |b - a| * exp (β * Z.pos z) * (η + C)) := by
      grw [abs_add_le, abs_mul, abs_mul, abs_add_le, near, hC, this]; linarith
    _ ≤ _ := by grw [la, lb, small]

theorem Agrees.still [Averaging L] (h : Agrees Φ β T x) (p : 0 < N) (K0 : 0 ≤ K) (r : RealShift C.shift) :
    ∃ η > 0, ∃ ξ, ∀ n, N + M.slack ≤ n → Still c C T B x η ξ n := by
  have q := inv_pos.2 (pow_pos' ℓ N)
  obtain ⟨η, η0, most⟩ := h.most_small K (half_pos q)
  obtain ⟨ξ, few⟩ := eventually_atTop.1 ((most 1).eventually_le_const (ENNReal.ofReal_pos.2 (err_pos c p)))
  refine ⟨η, η0, ξ, fun n l => ⟨fun {z g} far off e => ?_, fun {z b} far fb e => ?_⟩⟩
  · refine d2_box_le (T.marked_main c B p l r) (err_pos c p).le (few _ far) fun ω ⟨F, int, small⟩ m => ?_
    simpa only [add_zero, Tower.natural] using Cube.l2Dist_gate_le c (σ := fun _ => 0) (ζ := T.θ ω * z⁻¹) (z := z) p l off (.const 0) (by grind)
      (by rwa [inv_mul_cancel_right]) fun u => (e u).imp fun a => .imp fun b k => ⟨k.1, by simpa using small m k.1.le k.2⟩
  · refine d2_box_le (T.marked_main c B p l .zero) (err_pos c p).le (few _ far) fun ω ⟨F, int, small⟩ m => ?_
    exact d2_push_le c (σ := 0) p l (by rwa [inv_mul_cancel_right]) fb (.const 0) fun u => by
      simpa using (small (a := 0) (b := b u / ℓ ^ n) m (by simpa) (by simpa using e u)).trans (half_le_self q.le)

end GaussianFoundations.SlidingFunctions.Max
end
end

-- SlidingFunctions/MaximumPrinciple/LocalEstimate.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Finset Real Matrix Polynomial
variable {L : Lin} [World L] {ℓ N n m : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {Φ : Z → ℝ} {β K K' η ξ : ℝ} {E : Chart Φ} (C : Cube ℓ E β K m N) (T : Tower D Z) {c : Lead R} {M : Coefs ℓ} {B : Frame M} (x : Fin M.s → ℤ_[ℓ])
  {θ z : Z} {Q : ℤ[X]} {U : ℕ → ℝ} {a : Controls ℓ → ℝ}

def Cube.step (z : Z) (a : ℝ) (b : ℤ) : Change ℓ M.s E.d := (b • vec T x z, fun j => ⌊C.grid⁻¹ * -(a * Φ (E.pt j * z))⌋)

def Cube.γ (n : ℕ) (a : Controls ℓ → ℝ) (z : Z) : Gate Digit (Fin ℓ) := C.gate n fun u => C.step T x z (a u) ⌊ℓ ^ n * a u⌋

theorem Cube.step_snd (z a b j) : |C.grid * (C.step T x z a b).2 j + a * Φ (E.pt j * z)| ≤ C.grid := by
  simpa only [sub_neg_eq_add, div_inv_eq_mul, one_mul, mul_comm C.grid, step] using abs_floor_div_sub_le (inv_pos.2 C.pos) (-(a * Φ (E.pt j * z)))

theorem Cube.rounds_step {a} (h : |a| * exp (β * Z.pos z) ≤ K) (b) : C.Rounds T x z a b (C.step T x z a b) :=
  ⟨h, rfl, fun j => (C.step_snd T x z a b j).trans (le_mul_of_one_le_left C.pos.le (by simp))⟩

variable {C T x}

theorem sum_vec (h : aeval (M.act (T.galois θ)) Q = 0) (d : Q.natDegree ≤ m) : ∑ i ∈ range (m + 1), Q.coeff i • vec T x (z * θ ^ i) = 0 := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le d)] at h
  simpa only [sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, vec, map_mul, map_pow, ← mulVec_mulVec, zero_mulVec, mulVec_zero]
    using congr(M.act (T.galois z) *ᵥ $h *ᵥ x)

theorem Still.moved_le [Averaging L] (st : Still c C T B x η ξ n) (rel : Relation Φ β m K' θ Q U) (kills : aeval (M.act (T.galois θ)) Q = 0)
    (r : RealShift C.shift) (p : 0 < N) (l : N + M.slack ≤ n) (far : ξ ≤ Z.pos z) (θ0 : 0 ≤ Z.pos θ) (K1 : 1 ≤ K') (off : C.reg.Off a)
    (le : ∀ u, K' * (|a u| * exp (β * Z.pos z)) ≤ K) (fine : ∀ i ≤ m, K' * exp (K' * |Z.pos θ|) / ℓ ^ n * exp (β * Z.pos (z * θ ^ i)) ≤ η / 2) (v d) :
    let Y := T.box c B N n C.shift 0
    moved v d (R.gate (C.γ T x n a z)) (Y (z * θ)) ≤ (8 * m + 40) * B.top * err c N +
      2 * ∑ i ∈ range m, rampDist v d (Y (z * θ ^ (i + 1))) (Y (z * θ)) + 4 * rampDist v d (T.box c B N n 0 0 z) (T.box c B N n 0 0 (z * θ)) := by
  intro Y
  have n0 := pow_pos' ℓ n
  choose P dvd deg near using fun t => rel.round (ℓ ^ n * t)
  have far' (i : ℕ) : ξ ≤ Z.pos (z * θ ^ i) := by rw [Z.pos_mul, Z.pos_pow]; exact le_add_of_le_of_nonneg far (by positivity)
  replace near (t i) (k : i ≤ m) : |(P t).coeff i / ℓ ^ n - t * U i| * exp (β * Z.pos (z * θ ^ i)) ≤ η / 2 := by
    grw [div_sub' n0.ne', abs_div, abs_of_pos n0, ← mul_assoc, near t i k, fine i k]
  have η0 : 0 ≤ η / 2 := le_trans (by positivity) (near 0 0 m.zero_le)
  let g (i : ℕ) (t : ℝ) := C.step T x (z * θ ^ i) (t * U i) ((P t).coeff i)
  let ν (g : ℝ → Change ℓ M.s E.d) := moved v d (R.gate (C.gate n fun u => g (a u))) (Y (z * θ))
  have higher (i) (k : i ≤ m) : ν (g i) ≤ 8 * B.top * err c N + 2 * rampDist v d (Y (z * θ ^ i)) (Y (z * θ)) := by
    refine (Max.moved_le v d _ _ (Y (z * θ ^ i))).trans (add_le_add (st.box (far' i) (off.comp (g i))
      fun u => ⟨_, _, C.rounds_step T x ?_ _, (near _ i k).trans (by linarith)⟩) le_rfl)
    grw [← le u, abs_mul, rel.le k, Z.pos_mul, mul_add, exp_add, exp_neg]; field_simp; rfl
  have part (k) (h : k ≤ m) : ν (g 0) ≤ ν (∑ i ∈ range (k + 1), g i ·) + k * (8 * B.top * err c N) + 2 * ∑ i ∈ range k, rampDist v d (Y (z * θ ^ (i + 1))) (Y (z * θ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have : ν (∑ i ∈ range (k + 1), g i ·) ≤ ν (∑ i ∈ range (k + 1 + 1), g i ·) + ν (g (k + 1)) := by
        simp only [ν, sum_range_succ _ (k + 1)]
        grw [Cube.gate_add_eq_mul (off.comp (∑ i ∈ range (k + 1), g i ·)) (off.comp (g _)), ← moved_inv v d (R.gate (C.gate n fun u => g (k + 1) (a u))), ← moved_mul,
          map_mul, mul_inv_cancel_right]
      rw [sum_range_succ _ k]; push_cast; linarith [ih (by omega), higher _ h]
  have total : ν (∑ i ∈ range (m + 1), g i ·) ≤ 8 * B.top * err c N := by
    refine (rampDist_le_l2Dist ..).trans (st.box (pow_one θ ▸ far' 1) (off.comp (∑ i ∈ range (m + 1), g i ·)) fun u => ⟨0, 0, ⟨?_, ?_, fun j => ?_⟩, ?_⟩)
    · grw [← le u, abs_zero, zero_mul]; positivity
    · rw [zero_smul, Prod.fst_sum]
      exact sum_vec (by obtain ⟨V, e⟩ := dvd (a u); rw [e, map_mul, kills, zero_mul]) (deg _)
    · have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := range (m + 1)) fun i _ => C.step_snd T x (z * θ ^ i) (a u * U i) ((P (a u)).coeff i) j)
      simp only [sum_add_distrib, mul_assoc (a u), ← mul_sum, ← mul_assoc (E.pt j), rel.kills] at this
      simpa [Prod.snd_sum] using this
    · simpa using show 0 ≤ η by linarith
  let b (t : ℝ) := ⌊ℓ ^ n * t⌋ - (P t).coeff 0
  have split : C.γ T x n a z = (C.gate n fun u => g 0 (a u)) * push 0 n fun u => b (a u) • vec T x z := by
    convert Cube.gate_add_eq_mul (n := n) (off.comp (g 0)) (off.comp fun t => (b t • vec T x z, 0)) using 2
    · simp only [Cube.γ, g, b, Cube.step, rel.zero, pow_zero, mul_one, Prod.mk_add_mk, ← add_smul, add_sub_cancel, add_zero]
    · exact (C.gate_eq_push_zero _).symm
  have plain := st.plain far (off.comp b).finitary fun u => by
    have h1 := near (a u) 0 m.zero_le
    have h2 := fine 0 m.zero_le
    simp only [rel.zero, pow_zero, mul_one] at h1 h2
    grw [← one_le_mul_of_one_le_of_one_le K1 (one_le_exp (x := K' * |Z.pos θ|) (by positivity)), ← abs_floor_div_sub_le n0 (a u)] at h2
    grw [Int.cast_sub, sub_div, abs_sub_le _ (a u), abs_sub_comm (a u)]; linarith
  have ⟨S, out, dep⟩ := off.comp (b · • vec T x z)
  grw [split, map_mul, moved_mul, moved_push_le v d (T.marked_main c B p l r) (T.marked_main c B p l .zero) p l C.dependsOn_shift ⟨S, dep⟩ (dep.mono out),
    Max.moved_le v d _ (T.box c B N n 0 0 (z * θ)) (T.box c B N n 0 0 z), plain]
  linarith [part m le_rfl]

end GaussianFoundations.SlidingFunctions.Max
end
end

-- SlidingFunctions/RationalRelations/Controls.lean
section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Set Real
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_coordinate {L : Lin} [World L] {R : Digits L ℓ} (c : Lead R) (N s) {n} (K : Register ℕ (Fin ℓ) (ZMod (ℓ ^ n))) :
    ∃ γ, ∀ (b : Fin s → ℤ_[ℓ]) (a : ℤ) (δ), K.Off δ →
      R.gate γ • c.mark N n b (fun u => a • (K.read u).toAddCircle + δ u) = c.mark N n (Fin.snoc b a) fun u => a • (K.read u).toAddCircle + δ u := by
  have o : K.lift.Off (register ℓ 0 (s + 1) n).read := Boxes.Register.off_read (by simp [Finset.disjoint_left])
  let e (x) := (register ℓ 0 (s + 1) n).read x (.last s)
  refine ⟨K.lift.move e, fun b a δ off => (c.gate ..).trans (congrArg _ (funext fun x => ?_))⟩
  change coefficient 0 n b (pull _ x) + (a • (K.read (pull _ x ∘ .inr)).toAddCircle + δ (pull _ x ∘ .inr)) = _
  have r : K.read (pull (K.lift.move e) x ∘ .inr) = K.read (x ∘ .inr) + e x := Boxes.Register.read_move (o.comp (· (.last s))) x
  rw [r, dependsOn_coefficient 0 n b (y := x) fun i m => Boxes.Register.move_apply e x (by cases i <;> simp_all),
    off.eq (x := pull (K.lift.move e) x ∘ .inr) (y := x ∘ .inr) fun i m => K.lift.move_apply e x (by simpa), coefficient_eq_read, coefficient_eq_read]
  simp [dotProduct, Fin.sum_univ_castSucc, residue_apply, digitRegister_read, e, ← map_zsmul]
  abel

theorem norm_exp_sub_le (α : ℂ) {s t r : ℝ} (h : |s| ≤ r) (k : |t| ≤ r) : ‖(α * s).exp - (α * t).exp‖ ≤ exp (‖α‖ * r) * ‖α‖ * |s - t| := by
  refine (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => (α * t).exp)
    (fun x _ => ((hasDerivAt_id x).ofReal_comp.const_mul α).cexp.hasDerivWithinAt) (fun x m => ?_) (abs_le.1 k) (abs_le.1 h)
  grw [norm_mul, Complex.norm_exp_le_exp_norm, ← abs_le.2 m]; simp

theorem exists_shift (Z : Flow) (α : ℂ) {B : ℝ} (one : 1 ≤ B) : ∀ᶠ n : ℕ in atTop, ∀ u : ZMod (ℓ ^ n) → ℂ, (∀ y, ‖u y‖ ≤ B ^ n) →
    ∃ U : Controls ℓ → ℂ, Finitary U ∧ (∀ β : ℂ, ‖β‖ ≤ 1 → IsPlain n fun (ζ : Z) x => (U x * (β * (α * Z.pos ζ).exp)).re) ∧
      ∀ t ∈ Ico (log n ^ 4) (log n ^ 4 + 1), ∃ (K : Register ℕ (Fin ℓ) (ZMod (ℓ ^ n))) (U' : _ → ℂ), K.Off U' ∧
        ∀ x, B ^ n * ‖U x / (α * t).exp - (u (K.read x) + U' x)‖ ≤ 1 := by
  obtain ⟨G, hG⟩ := exists_nat_ge (2 * B ^ 2)
  have G0 : (0 : ℝ) < G := by nlinarith
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [t.eventually (((isLittleO_pow_log_id_atTop (n := 4)).add (Asymptotics.isLittleO_const_id_atTop 1)).eventuallyLE),
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually ((eventually_ge_atTop (exp ‖α‖ * ‖α‖)).and (eventually_ge_atTop ‖α‖)),
    (tendsto_exp_atTop.comp t).eventually_ge_atTop (G * B * exp ‖α‖ ^ 2 * 2)] with n low ⟨big, big'⟩ huge u le
  obtain ⟨K, -, apart⟩ := exists_controls (ℓ := ℓ) (m := n) (ZMod (ℓ ^ n)) (by simp) ∅
  have ξ0 : 0 ≤ log n ^ 4 := by positivity
  generalize log n ^ 4 = ξ at *
  let f (i : ℕ) (x) := u ((K i).read x) * (α * ↑(ξ + i / G ^ n)).exp
  have dep (s : Finset ℕ) : DependsOn (fun x => ∑ i ∈ s, f i x) (s.biUnion fun i => (K i).digits) := fun x y e =>
    Finset.sum_congr rfl fun i m => by simp only [f, (K i).dependsOn fun a k => e a (Finset.mem_biUnion.2 ⟨i, m, k⟩)]
  refine ⟨_, ⟨_, dep (.range (G ^ n))⟩, fun β β1 ζ ζ' x h k => ?_, fun t ⟨l, r⟩ => ?_⟩
  · have s : √n ≤ n := sqrt_le_iff.2 ⟨by simp, mod_cast Nat.le_self_pow two_ne_zero n⟩
    have : ‖∑ i ∈ .range (G ^ n), f i x‖ ≤ ∑ _ ∈ .range (G ^ n), B ^ n * exp (‖α‖ * n) := norm_sum_le_of_le _ fun i m => by
      have : (i / G ^ n : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast (Finset.mem_range.1 m).le) (by positivity)
      simp only [f]
      grw [norm_mul, le, Complex.norm_exp_le_exp_norm, norm_mul, Complex.norm_of_nonneg (by positivity), this, (le_norm_self _).trans low]; simp
    beta_reduce
    grw [← Complex.sub_re, Complex.abs_re_le_norm, ← mul_sub, ← mul_sub, norm_mul, norm_mul, β1, norm_exp_sub_le α (h.trans s) (k.trans s), this,
      sq, exp_nat_mul, ← show _ ≤ exp n from huge]
    simp only [mul_comm ‖α‖ n, exp_nat_mul]
    have := exp_pos ‖α‖
    generalize exp ‖α‖ = E at this
    grw [big']
    exact le_of_eq (by simp; ring)
  let i := ⌊G ^ n * (t - ξ)⌋₊
  have p : 0 ≤ G ^ n * (t - ξ) := mul_nonneg (by positivity) (sub_nonneg.2 l)
  have m : i ∈ Finset.range (G ^ n) := Finset.mem_range.2 ((Nat.floor_lt p).2 (by push_cast; exact mul_lt_of_lt_one_right (by positivity) (by linarith)))
  have near : G ^ n * |ξ + i / G ^ n - t| ≤ 1 := by
    refine le_of_eq_of_le ?_ (Nat.abs_floor_sub_le p)
    rw [← abs_of_pos (pow_pos G0 n), ← abs_mul, abs_of_pos (pow_pos G0 n)]; congr 1; change _ = (i : ℝ) - _; field_simp; ring
  refine ⟨K i, _, .comp ⟨_, fun a m => ?_, dep ((Finset.range (G ^ n)).erase i)⟩ (· / (α * t).exp), fun x => ?_⟩
  · obtain ⟨j, n, m⟩ := Finset.mem_biUnion.1 m
    exact Finset.disjoint_left.1 (apart (Finset.ne_of_mem_erase n)) m
  have e := norm_exp_sub_le α (t := 0) ((le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by nlinarith))).trans near) (by simp)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero, mul_one, Complex.ofReal_sub, mul_sub α, Complex.exp_sub] at e
  simp only [← Finset.add_sum_erase _ _ m, add_div, add_sub_add_right_eq_sub, f, mul_div_assoc]
  refine le_trans ?_ near
  grw [← mul_sub_one, norm_mul, le, e, big]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hG n) (abs_nonneg _))

end GaussianFoundations.SlidingFunctions.Relations
end

-- SlidingFunctions/MaximumPrinciple/Spikes.lean
section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window HoldsForMostPlaces most)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) [Averaging L] [Scrambling c]

theorem noSpikes (h : M.IsIntegral M.f) (max : Maximum T c B) : TraceLocalUpperBound T M := by
  obtain ⟨N, max, escape, small, N0, slack⟩ := (max.out.and <| (exists_escape c (8 * B.top)).and <| (err_small c (8 * B.top) (ε := 1 / 4) (by norm_num)).and <|
    (eventually_gt_atTop 0).and (eventually_ge_atTop M.slack)).exists
  obtain ⟨C, hC⟩ := ae_small T h
  have e0 := err_pos c N0
  have q0 := pow_pos' ℓ N
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, δ ≤ err c N / 2 ∧ δ ≤ ((ℓ : ℝ) ^ N)⁻¹ / 2 := ⟨_, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, δ0, ?_⟩
  have q1 := inv_le_one_of_one_le₀ (one_le_pow₀ (n := N) ((Nat.one_le_cast (α := ℝ)).2 (Fact.out : ℓ.Prime).pos))
  have δ3 : δ < 1 := by linarith
  have s := tendsto_atTop_add_const_right _ (-1) tendsto_log_primes
  have t := tendsto_nat_ceil_atTop.comp tendsto_log_primes
  filter_upwards [hC, t.eventually (eventually_high one_pos 3), t.eventually_ge_atTop (10 * N), t.eventually (rounding_small ℓ C (inv_pos.2 q0)),
    s.eventually ((Integers.most_iff.2 (most_int T h) 1).eventually_le_const (ENNReal.ofReal_pos.2 δ0)),
    s.eventually ((PrimeWeights.tendsto_window D zero_le_one).eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 δ3))]
    with p ⟨good, hC⟩ high big round few full
  simp only [Function.comp, ← sub_eq_add_neg] at high big round few full
  set n := ⌈log p⌉₊ ^ 2
  have n10 : 10 * N ≤ n := big.trans (Nat.le_self_pow two_ne_zero _)
  have l : N + M.slack ≤ n := by omega
  have n0 := pow_pos' ℓ n
  filter_upwards [hC, max n n10 0 p 1 good (le_trans high (by push_cast; linarith [Nat.ceil_lt_add_one (Integers.log_prime_pos p).le]))] with v hC max
  obtain ⟨a, max⟩ := max.exists
  obtain ⟨int, le⟩ := hC 0
  simp only [Nat.cast_one, one_mul, pow_one] at max
  generalize M.int M.f 0 (T.galois (T.θ (p, v))) = F at int le ⊢
  replace le : 1 / ℓ ^ n * |(F : ℝ)| ≤ ((ℓ : ℝ) ^ N)⁻¹ := by
    grw [le, ← round, one_div_mul_eq_div, ← Nat.le_ceil, exp_nat_mul, exp_log (Integers.prime_pos p)]
  by_contra! lt
  have F0 : (F : ℝ) ≠ 0 := fun e => lt.not_ge (by simpa [e] using full)
  set z := Z.real (log p - 1)
  obtain ⟨u, S, -, du, u1, out⟩ := escape (δ := 0) (S := ∅) (BesselInequality.isPairing_response v a (T.norm_box_le c B N0 l .zero 0 z))
    (M.ample N0 l 0 (T.galois (T.θ (p, v)))) fun _ _ _ => rfl
  let b (x) := ⌊ℓ ^ n * (u x / F)⌋
  have fb : Finitary b := .map ⟨S, du⟩ fun t : ℝ => ⌊ℓ ^ n * (t / F)⌋
  have near (x) : |b x / ℓ ^ n * F - u x| ≤ ((ℓ : ℝ) ^ N)⁻¹ := by
    grw [← le, ← abs_floor_div_sub_le n0 (u x / F), ← abs_mul, sub_mul, div_mul_cancel₀ _ F0]
  set τ := R.gate (push 0 n (b · • vec T M.f 1))
  have hidden := out (τ • T.natural c M N n 0 0 (T.θ (p, v))) ((in_neutral_aut τ).2 (T.neutral_natural c _ _ _ _ _))
    (by simpa only [Pi.zero_apply, zero_add] using d2_push_le c (z := 1) N0 l (by rwa [mul_one]) fb ⟨S, du⟩ near)
  have still := d2_box_le (τ := τ) (t := 0) (z := z) (T.marked_main c B N0 l .zero) e0.le
    (P := fun ω => M.form 0 (T.galois (T.θ ω)) ⬝ᵥ M.f = M.int M.f 0 (T.galois (T.θ ω)) ∧ |(M.int M.f 0 (T.galois (T.θ ω)) : ℝ)| < δ * |(F : ℝ)|)
    (by
      simp only [not_and_or, not_lt, ofPred_or, z, Z.pos_real]
      grw [measure_union_le, few, lt, ← ENNReal.ofReal_add δ0.le δ0.le]; gcongr; linarith)
    fun ω ⟨int, lt⟩ _ => d2_push_le c (σ := 0) N0 l (by simpa [z, Box.map_real] using int) fb (.const 0) fun x => by
      have : |b x / ℓ ^ n * (F : ℝ)| ≤ 2 := by
        linarith [abs_sub_abs_le_abs_sub (b x / ℓ ^ n * (F : ℝ)) (u x), near x, u1 x]
      rw [abs_mul] at this
      grw [Pi.zero_apply, sub_zero, abs_mul, lt, mul_left_comm, this]; linarith
  have := BesselInequality.response_le_moved v a τ (T.box c B N n 0 0 z) (T.natural c M N n 0 0 (T.θ (p, v)))
  grw [T.norm_natural_le, rampDist_le_l2Dist, still] at this
  · linarith
  · simp

end GaussianFoundations.SlidingFunctions.Max
end

