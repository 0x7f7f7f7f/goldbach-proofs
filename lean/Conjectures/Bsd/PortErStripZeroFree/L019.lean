import Conjectures.Bsd.PortErStripZeroFree.L001

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Statement/Category.lean
section
noncomputable section
namespace GaussianFoundations.Statement
open CategoryTheory Limits MonoidalCategory MeasureTheory

class Numbers (C : Type) where
  rank : C → ℝ
  degree : C → ℝ
  slopes : C → Measure ℝ

export Numbers (rank degree slopes)

variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Numbers C] {W : C}

def IsBundle (E : C) : Prop := ∀ T : Subobject E, rank (T : C) = 0 → T = ⊥

def IsSubbundle (Y : Subobject W) : Prop := IsBundle (cokernel Y.arrow)

def IsConstant (E : C) : Prop := IsBundle E ∧ ∀ᵐ s ∂slopes E, s = 0

variable (C) in
class Rules [SymmetricCategory C] : Prop where
  rank_nonneg (E : C) : 0 ≤ rank E
  rank_add {S : ShortComplex C} : S.ShortExact → rank S.X₂ = rank S.X₁ + rank S.X₃
  degree_add {S : ShortComplex C} : S.ShortExact → degree S.X₂ = degree S.X₁ + degree S.X₃
  length_pos {E : C} : rank E = 0 → ¬IsZero E → 0 < degree E
  exists_torsion (E : C) : ∃ T, IsGreatest {T : Subobject E | rank (T : C) = 0} T
  right_exact (E : C) : PreservesFiniteColimits (tensorLeft E)
  left_exact {E : C} : IsBundle E → PreservesFiniteLimits (tensorLeft E)
  bundle_unit : IsBundle (𝟙_ C)
  bundle_tensor {E F : C} : IsBundle E → IsBundle F → IsBundle (E ⊗ F)
  rank_tensor {E : C} (F : C) : IsBundle E → rank (E ⊗ F) = rank E * rank F
  degree_tensor {E : C} (F : C) : IsBundle E → degree (E ⊗ F) = rank E * degree F + rank F * degree E
  slopes_mass {E : C} : IsBundle E → slopes E .univ = .ofReal (rank E)
  slopes_moment {E : C} : IsBundle E → Integrable id (slopes E) ∧ ∫ s, s ∂slopes E = degree E
  slopes_max {E : C} (w : ℝ) : IsBundle E →
    IsGreatest (.range fun Y : Subobject E => degree (Y : C) + w * rank (Y : C)) (∫ s, max (s + w) 0 ∂slopes E)
  slopes_tensor {E F : C} : IsBundle E → IsBundle F → slopes (E ⊗ F) = slopes E ∗ slopes F
  exists_constant {r : ℝ} : 0 ≤ r → ∃ E : C, IsConstant E ∧ rank E = r

def twist (I : Subobject (𝟙_ C)) (Y : Subobject W) : Subobject W := imageSubobject ((I.arrow ⊗ₘ Y.arrow) ≫ (λ_ W).hom)

variable (C) in
structure Twists (P : Type) where
  O : P → ℝ → Subobject (𝟙_ C)
  length (p) {Δ} : 0 < Δ → rank (cokernel (O p Δ).arrow) = 0 ∧ degree (cokernel (O p Δ).arrow) = Δ
  add (p) {Δ Δ'} : 0 < Δ → 0 < Δ' → twist (O p Δ) (O p Δ') = O p (Δ + Δ')
  sup {p q Δ Δ'} : p ≠ q → 0 < Δ → 0 < Δ' → O p Δ ⊔ O q Δ' = ⊤

def height (Y : Subobject W) : ℝ := -degree (Y : C)

def distance (Y Y' : Subobject W) : ℝ := rank ((Y ⊔ Y' : Subobject W) : C) - rank ((Y ⊓ Y' : Subobject W) : C)

def Twists.distance {P : Type} (τ : Twists C P) (p : P) (Δ : ℝ) (Y Y' : Subobject W) : ℝ :=
  let X := Y ⊔ twist (τ.O p Δ) ⊤
  let X' := Y' ⊔ twist (τ.O p Δ) ⊤
  (degree ((X ⊔ X' : Subobject W) : C) - degree ((X ⊓ X' : Subobject W) : C)) / Δ

end GaussianFoundations.Statement
end
end

-- Statement/TameSequences.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Statement

def h₀ {C : Type} [Numbers C] (E : C) (w : ℝ) : ℝ := ∫ s, max (s + w) 0 ∂slopes E
def h₁ {C : Type} [Numbers C] (E : C) (w : ℝ) : ℝ := ∫ s, max (-s - w) 0 ∂slopes E

variable (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, Numbers (C n)]

def IsTame (ξ : ℕ → ℝ) : ObjectProperty (∀ n, C n) := fun E =>
  (∀ n, IsBundle (E n)) ∧ (∃ r, ∀ᶠ n in hyperfilter ℕ, rank (E n) ≤ r) ∧
    ∀ ε > 0, ∃ a, ∀ᶠ n in hyperfilter ℕ, h₀ (E n) (-(a * (ξ n).exp)) + h₁ (E n) (a * (ξ n).exp) ≤ ε * (ξ n).exp

def AreConstants : ObjectProperty (∀ n, C n) := fun U => (∀ n, IsConstant (U n)) ∧ ∃ r, ∀ᶠ n in hyperfilter ℕ, rank (U n) ≤ r

abbrev TameSeq (ξ : ℕ → ℝ) := (IsTame C ξ).FullSubcategory
abbrev ConstSeq := (AreConstants C).FullSubcategory

end GaussianFoundations.Cat
end
end

-- Hecke/LFunctions/ExponentialGrowth.lean
section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Set Filter Topology

variable {f g : ℂ → ℂ}

theorem bounded_of_far {g : ℂ → ℝ} {a b T C : ℝ} (c : ContinuousOn g (re ⁻¹' Icc a b))
    (h : ∀ s : ℂ, s.re ∈ Icc a b → T ≤ |s.im| → g s ≤ C) : ∃ C, ∀ s : ℂ, s.re ∈ Icc a b → g s ≤ C := by
  obtain ⟨D, k⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := -T) (b := T))).bddAbove_image (c.mono inter_subset_left)
  exact ⟨max C D, fun s m => le_max_iff.2 ((le_total T |s.im|).imp (h s m) fun l => k ⟨s, ⟨m, abs_le.1 l⟩, rfl⟩)⟩

theorem entire_dslope (h : Differentiable ℂ f) (z) : Differentiable ℂ (dslope f z) :=
  differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 h.differentiableOn)

structure Mild (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  bound (b : ℝ) : ∃ C ≥ 0, ∀ s : ℂ, |s.re| ≤ b → ‖f s‖ ≤ Real.exp (C * (1 + ‖s‖))

namespace Mild

theorem of_far (d : Differentiable ℂ f)
    (h : ∀ b, ∃ T B C, ∀ s : ℂ, |s.re| ≤ b → T ≤ |s.im| → ‖f s‖ ≤ B * Real.exp (C * ‖s‖)) : Mild f := by
  refine ⟨d, fun b => ?_⟩
  obtain ⟨T, B, C, k⟩ := h b
  obtain ⟨B, k⟩ := bounded_of_far (g := fun s => ‖f s‖ / Real.exp (C * ‖s‖))
    (d.continuous.norm.div (by fun_prop) (by simp)).continuousOn fun s m l =>
      (div_le_iff₀ (Real.exp_pos _)).2 (k s (abs_le.2 m) l)
  refine ⟨|B| + |C|, by positivity, fun s m => ?_⟩
  have := (k s (abs_le.1 m)).trans (by linarith [Real.add_one_le_exp B] : B ≤ Real.exp B)
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at this
  exact this.trans (Real.exp_le_exp.2 (by nlinarith [le_abs_self B, le_abs_self C, abs_nonneg B, abs_nonneg C, norm_nonneg s]))

theorem const (c : ℂ) : Mild fun _ => c := of_far (by fun_prop) fun _ => ⟨0, ‖c‖, 0, by simp⟩

theorem id : Mild fun s => s := of_far (by fun_prop) fun _ => ⟨0, 1, 1, fun s _ _ => by simp; linarith [Real.add_one_le_exp ‖s‖]⟩

theorem exp (c : ℂ) : Mild fun s => exp (c * s) :=
  of_far (by fun_prop) fun _ => ⟨0, 1, ‖c‖, fun s _ _ => by simpa using norm_exp_le_exp_norm (c * s)⟩

theorem mul (h : Mild f) (k : Mild g) : Mild fun s => f s * g s := ⟨h.1.mul k.1, fun b =>
  have ⟨C, c, x⟩ := h.2 b; have ⟨D, d, y⟩ := k.2 b
  ⟨C + D, add_nonneg c d, fun s m => (norm_mul_le_of_le (x s m) (y s m)).trans_eq (by rw [add_mul, Real.exp_add])⟩⟩

theorem add (h : Mild f) (k : Mild g) : Mild fun s => f s + g s := of_far (h.1.add k.1) fun b => by
  obtain ⟨⟨C, c, x⟩, D, d, y⟩ := And.intro (h.2 b) (k.2 b)
  refine ⟨0, 2 * Real.exp (C + D), C + D, fun s m _ => (norm_add_le_of_le (x s m) (y s m)).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add, ← mul_one_add, two_mul]; gcongr <;> linarith

theorem sub (h : Mild f) (k : Mild g) : Mild fun s => f s - g s := by simpa [sub_eq_add_neg] using h.add ((const (-1)).mul k)

theorem prod {ι : Type*} (t : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i, Mild (f i)) : Mild fun s => ∏ i ∈ t, f i s := by
  rw [← Finset.prod_fn]; exact t.prod_induction f Mild (fun _ _ => mul) (const 1) fun i _ => h i

theorem congr (h : Mild f) (e : ∀ s, f s = g s) : Mild g := funext e ▸ h

theorem near (h : Mild f) (b r : ℝ) : ∃ B C, ∀ s z : ℂ, |s.re| ≤ b → dist z s ≤ r → ‖f z‖ ≤ B * Real.exp (C * ‖s‖) := by
  obtain ⟨C, c, k⟩ := h.2 (b + r)
  refine ⟨Real.exp (C * (1 + r)), C, fun s z m d => (k z ?_).trans ?_⟩
  · have := (abs_re_le_norm _).trans (dist_eq_norm z s ▸ d); rw [sub_re] at this; grind
  · rw [← Real.exp_add, ← mul_add]; gcongr Real.exp (C * ?_); linarith [norm_le_of_mem_closedBall d]

theorem translate (h : Mild f) (c : ℂ) : Mild fun s => f (s + c) := of_far (h.1.comp (by fun_prop)) fun b =>
  have ⟨B, C, k⟩ := h.near b ‖c‖; ⟨0, B, C, fun s m _ => k s _ m (by simp)⟩

theorem deriv (h : Mild f) : Mild (deriv f) := of_far h.1.deriv fun b =>
  have ⟨B, C, k⟩ := h.near b 1
  ⟨0, B, C, fun s m _ =>
    (norm_deriv_le_of_forall_mem_sphere_norm_le one_pos h.1.diffContOnCl fun z e => k s z m (le_of_eq e)).trans_eq (div_one _)⟩

theorem dslope (h : Mild f) (z : ℂ) : Mild (dslope f z) := of_far (entire_dslope h.1 z) fun b => by
  obtain ⟨B, C, k⟩ := (h.sub (const (f z))).near b 0
  refine ⟨‖z‖ + 1, B, C, fun s m l => .trans ?_ (k s s m (by simp))⟩
  rw [← sub_smul_dslope, norm_smul]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_im_le_norm s, norm_sub_norm_le s z])

theorem factor (h : Mild f) {w : ℂ} (ne : f w ≠ 0) (z : ℂ) : ∃ (n : ℕ) (g : _), Mild g ∧ g z ≠ 0 ∧ f = fun s => (s - z) ^ n * g s := by
  by_contra! H
  have key (n : ℕ) : ∃ g, Mild g ∧ f = fun s => (s - z) ^ n * g s := by
    induction n with
    | zero => exact ⟨f, h, by simp⟩
    | succ n ih =>
      obtain ⟨g, k, e⟩ := ih
      refine ⟨_, k.dslope z, e.trans (funext fun s => ?_)⟩
      rw [pow_succ, mul_assoc, ← smul_eq_mul (s - z), sub_smul_dslope, not_not.1 (H n g k · e), sub_zero]
  have : analyticOrderAt f z = ⊤ := ENat.eq_top_iff_forall_ge.2 fun n => (natCast_le_analyticOrderAt (h.1.analyticAt z)).2 <|
    (key n).imp fun g k => ⟨k.1.1.analyticAt z, .of_forall (congrFun k.2)⟩
  exact ne (congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h.1.analyticAt z) analyticOnNhd_const
    (analyticOrderAt_eq_top.1 this)) w)

end Mild

theorem norm_gamma_le {s : ℂ} (h : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral h, Real.Gamma_eq_integral h]
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
    (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x p => by simp [norm_cpow_eq_rpow_re_of_pos p, norm_exp])

theorem mild_gamma : Mild fun s => (Gamma s)⁻¹ := .of_far differentiable_one_div_Gamma fun b => by
  obtain ⟨N, hN⟩ := exists_nat_ge b
  obtain ⟨B, k⟩ := (isCompact_Icc (a := 1) (b := 1 + N + b)).bddAbove_image
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x h => zero_lt_one.trans_le h.1)
  refine ⟨1, B * Real.exp (Real.pi * N) / Real.pi, Real.pi, fun s m l => ?_⟩
  have ne (z : ℂ) (h : |z.im| = |s.im|) : Gamma z ≠ 0 := Gamma_ne_zero fun n e => by simp [e] at h; linarith
  have down (n : ℕ) : ‖(Gamma s)⁻¹‖ ≤ ‖(Gamma (s - n))⁻¹‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s - _), norm_mul, show s - (n + 1 : ℕ) + 1 = s - n by push_cast; ring]
      exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) (.trans (by simpa) (abs_im_le_norm _)))
  have e : (Gamma (s - N))⁻¹ = Gamma (1 - (s - N)) * sin (Real.pi * (s - N)) / Real.pi := by
    rw [mul_div_assoc, ← inv_div, ← Gamma_mul_Gamma_one_sub, mul_inv_rev, mul_inv_cancel_left₀ (ne _ (by simp))]
  have sn (z : ℂ) : ‖sin z‖ ≤ Real.exp ‖z‖ := by
    have := norm_sub_le_of_le (norm_exp_le_exp_norm (-z * I)) (norm_exp_le_exp_norm (z * I))
    simp [sin] at this ⊢; linarith
  refine (down N).trans ?_
  rw [e, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, ← mul_add]
  gcongr
  refine norm_mul_le_of_le ((norm_gamma_le (by simp; grind)).trans (k ⟨_, by simp; grind, rfl⟩)) ((sn _).trans ?_)
  exact Real.exp_le_exp.2 (norm_mul_le_of_le (by simp [abs_of_pos Real.pi_pos]) (by simpa [add_comm] using norm_sub_le s N))

theorem mild_gammaℝ : Mild fun s => (Gammaℝ s)⁻¹ := by
  have : Mild fun s => (Gamma (s / 2))⁻¹ := ⟨mild_gamma.1.comp (by fun_prop), fun b =>
    have ⟨C, c, k⟩ := mild_gamma.2 b; ⟨C, c, fun s m => (k _ (by simp; grind)).trans (by gcongr; simp)⟩⟩
  refine ((Mild.exp (log Real.pi / 2)).mul this).congr fun s => ?_
  rw [Gammaℝ_def, mul_inv, cpow_def_of_ne_zero (by simp), ← exp_neg]; ring_nf

end GaussianFoundations.HeckeCharacters₂
end

-- Hecke/CompactDual.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory Set InnerProductSpace ComplexConjugate

variable {G : Type} [CommGroup G] [TopologicalSpace G] {a : G}

theorem exists_char_of_commute {A : Type} [CStarAlgebra A] (L : G →* A) (u : ∀ g, star (L g) = L g⁻¹) {T : A} (sa : star T = T)
    (comm : ∀ g, L g * T = T * L g) (c : Continuous (L · * T)) (n : L a * T ≠ T) : ∃ χ : G →ₜ* Circle, χ a ≠ 1 := by
  let S := insert T (range L)
  have st : ∀ x ∈ S, star x ∈ S := by rintro _ (rfl | ⟨g, rfl⟩) <;> simp [S, sa, u]
  let B : StarSubalgebra ℂ A := ⟨Subalgebra.centralizer ℂ S.centralizer, star_mem_centralizer' fun _ => star_mem_centralizer' st⟩
  have : IsClosed (B : Set A) := Set.isClosed_centralizer _
  let _ : CommCStarAlgebra B := { mul_comm x y := Subtype.ext (centralizer_centralizer_comm_of_comm (S := S) (by
    rintro _ (rfl | ⟨g, rfl⟩) _ (rfl | ⟨h, rfl⟩) <;> simp [commute_iff_eq, comm, ← map_mul, mul_comm]) _ x.2 _ y.2) }
  let t : B := ⟨T, subset_centralizer_centralizer (.inl rfl)⟩
  let l : G →* B := L.codRestrict B fun g => subset_centralizer_centralizer (.inr ⟨g, rfl⟩)
  obtain ⟨φ, h⟩ := DFunLike.ne_iff.1 ((gelfandTransform_bijective B).1.ne (show l a * t ≠ t from fun e => n congr($e.1)))
  have h : φ (l a) * φ t ≠ φ t := map_mul φ _ _ ▸ h
  have z : φ t ≠ 0 := fun e => h (by simp [e])
  have one (g) : ‖φ (l g)‖ = 1 := CStarRing.norm_of_mem_unitary <| Unitary.mem_iff_star_mul_self.2 <| by
    rw [← map_star, show star (l g) = l g⁻¹ from Subtype.ext (u g), ← map_mul, ← map_mul]; simp
  have : Continuous fun g => φ (l g * t) / φ t := ((map_continuous φ).comp (c.subtype_mk _)).div_const _
  exact ⟨⟨.mk' (fun g => ⟨φ (l g), mem_sphere_zero_iff_norm.2 (one g)⟩) fun x y => Circle.ext ((congrArg φ (l.map_mul x y)).trans (map_mul ..)),
    .subtype_mk (by simpa [z] using this) _⟩, fun e => h (by rw [show φ (l a) = 1 from congr($e.1), one_mul])⟩

variable [IsTopologicalGroup G]

theorem exists_char_of_rep [CompactSpace G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : G →* H →L[ℂ] H) (u : ∀ g x y, ⟪L g x, L g y⟫_ℂ = ⟪x, y⟫_ℂ) {v : H} (c : Continuous (L · v)) (n : L a v ≠ v) :
    ∃ χ : G →ₜ* Circle, χ a ≠ 1 := by
  borelize G
  let μ : Measure G := .haar
  have mul (g h x) : L g (L h x) = L (g * h) x := by simp
  have adj (g x y) : ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ := by rw [← u g, mul]; simp
  have k : Continuous fun p : G × G => rankOne ℂ (L (p.1 * p.2) v) (L p.2 v) :=
    Continuous.clm_apply (f := fun p : G × G => (ContinuousLinearMap.smulRightL ℂ H H) (innerSL ℂ (L p.2 v)))
      ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp ((innerSL ℂ).continuous.comp (c.comp continuous_snd))) (c.comp continuous_mul)
  let T (h : G) : H →L[ℂ] H := ∫ g, rankOne ℂ (L (h * g) v) (L g v) ∂μ
  have eq (h x y) : ⟪x, T h y⟫_ℂ = ∫ g, ⟪x, L (h * g) v⟫_ℂ * ⟪L g v, y⟫_ℂ ∂μ := by
    have i : Integrable (fun g => rankOne ℂ (L (h * g) v) (L g v)) μ :=
      (k.comp (.prodMk_right h)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [ContinuousLinearMap.integral_apply i, ← integral_inner (i.apply_continuousLinearMap y)]
    simp only [inner_right_rankOne_apply]
  have cT : Continuous T := continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ k.continuousOn (by simp))
  clear_value T
  have left (h) : L h * T 1 = T h := ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => by
    rw [mul_apply_eq_comp, ← adj, eq, eq]; simp only [adj, mul, one_mul]
  refine exists_char_of_commute L (T := T 1) (fun g => ((ContinuousLinearMap.eq_adjoint_iff ..).2 (adj g)).symm)
    ((ContinuousLinearMap.eq_adjoint_iff ..).2 fun x y => ?_).symm
    (fun h => ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_) (by simpa only [left]) fun e => ?_
  · rw [← inner_conj_symm, eq, eq, ← integral_conj]; simp [mul_comm]
  · rw [left, mul_apply_eq_comp, eq, eq, eq_comm, ← integral_mul_left_eq_self _ h]; simp [u]
  let x := L a⁻¹ (L a v - v) - (L a v - v)
  have hx (y) : ⟪x, y⟫_ℂ = ⟪L a v - v, L a y - y⟫_ℂ := by rw [inner_sub_left, adj, ← inner_sub_right]
  have := eq 1 x x
  rw [hx, ← mul_apply_eq_comp, e] at this
  simp only [sub_self, inner_zero_right, one_mul, ← inner_conj_symm _ x, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at this
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (f := fun g => ‖⟪x, L g v⟫_ℂ‖ ^ 2) (x := 1)
    ((continuous_const.inner c).norm.pow 2) (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa [hx, sub_eq_zero])).ne (mod_cast this)

theorem exists_char [CompactSpace G] [T2Space G] (n : a ≠ 1) : ∃ χ : G →ₜ* Circle, χ a ≠ 1 := by
  borelize G
  let μ : Measure G := .haar
  let l (g : G) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (measurePreserving_mul_left μ g)
  let L : G →* Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ⟨⟨fun g => (l g).toContinuousLinearMap, ContinuousLinearMap.ext (one_smul Gᵈᵐᵃ)⟩,
    fun g h => ContinuousLinearMap.ext fun f => .trans (by
      change Lp.compMeasurePreserving _ _ f = _; congr 2; ext; simp [mul_assoc, mul_left_comm])
      (Lp.compMeasurePreserving_comp_apply f (measurePreserving_mul_left μ h) (measurePreserving_mul_left μ g))⟩
  obtain ⟨f, c : Continuous f, h⟩ := separatesPoints_continuous_of_t35Space n
  let F : C(G, C(G, ℂ)) := .curry ⟨fun p => f (p.1 * p.2), by fun_prop⟩
  have e (g) : L g ((F 1).toLp 2 μ ℂ) = (F g).toLp 2 μ ℂ :=
    congrArg (ContinuousMap.toLp 2 μ ℂ) (show (F 1).comp (.mulLeft g) = F g by ext; simp [F])
  refine exists_char_of_rep L (v := (F 1).toLp 2 μ ℂ) (fun g => (l g).inner_map_map) (by simp only [e]; fun_prop) fun k => h ?_
  simpa [F] using (let hCongr1 := ContinuousMap.toLp_injective μ ((e a).symm.trans k); congr(($hCongr1) 1))

theorem exists_bounded_trigPolynomial_approx (sep : ∀ a ≠ (1 : G), ∃ χ : G →ₜ* Circle, χ a ≠ 1) {g : G → ℂ} (c : Continuous g) {B ε : ℝ} (pos : 0 < B)
    (le : ∀ u, ‖g u‖ ≤ B) {K : Set G} (k : IsCompact K) (ε₀ : 0 < ε) :
    ∃ P ∈ Submodule.span ℂ (range fun (χ : G →ₜ* Circle) u => (χ u : ℂ)), (∀ u, ‖P u‖ ≤ B + ε) ∧ ∀ u ∈ K, ‖g u - P u‖ ≤ ε := by
  let ι (u : G) (χ : G →ₜ* Circle) : Circle := χ u
  have inj : ι.Injective := fun u v e => by_contra fun n =>
    (sep _ (div_ne_one.2 n)).elim fun χ h => h (by simpa [div_eq_one] using congrFun e χ)
  have := isCompact_iff_compactSpace.1 k
  have := Metric.instTietzeExtensionClosedBall.{0} ℂ (0 : ℂ) pos
  obtain ⟨F, b, e⟩ := ContinuousMap.exists_extension_forall_mem (t := Metric.closedBall 0 B)
    (Continuous.isClosedEmbedding (f := fun u : K => ι u) (by fun_prop) (inj.comp Subtype.val_injective)) ⟨(g ·), by fun_prop⟩ (by simp [le])
  let S : Set C((G →ₜ* Circle) → Circle, ℂ) := range fun χ => ⟨(· χ), by fun_prop⟩
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (StarAlgebra.adjoin ℂ S) fun x y n =>
    have ⟨χ, h⟩ := Function.ne_iff.1 n
    ⟨_, ⟨_, StarAlgebra.subset_adjoin _ _ ⟨χ, rfl⟩, rfl⟩, fun e => h (Circle.ext e)⟩
  obtain ⟨P, m, d⟩ := Metric.mem_closure_iff.1 (top.ge (x := F) trivial) ε ε₀
  have d (u) := (ContinuousMap.dist_apply_le_dist (ι u)).trans d.le
  refine ⟨P ∘ ι, ?_, fun u => (norm_le_of_mem_closedBall (Metric.mem_closedBall'.2 (d u))).trans (by simpa using b _), fun u h => ?_⟩
  swap; rw [← dist_eq_norm, ← show F (ι u) = g u from congr($e ⟨u, h⟩)]; exact d u
  refine Submodule.span_induction (p := fun (P : C((G →ₜ* Circle) → Circle, ℂ)) _ => ⇑P ∘ ι ∈ Submodule.span ℂ _) (fun P m => Submodule.subset_span ?_) (Submodule.zero_mem _)
    (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ => Submodule.smul_mem _ c) ((StarAlgebra.adjoin_eq_span (R := ℂ) S).le m)
  induction m using Submonoid.closure_induction with
  | mem P m =>
    obtain ⟨χ, rfl⟩ | ⟨χ, e⟩ := m
    · exact ⟨χ, rfl⟩
    rw [eq_star_of_eq_star e]
    exact ⟨χ⁻¹, funext fun u => Circle.coe_inv_eq_conj (χ u)⟩
  | one => exact ⟨1, rfl⟩
  | mul P Q _ _ a b => exact a.elim fun χ a => b.elim fun η b => ⟨χ * η, congr($a * $b)⟩

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/Residues.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
end GaussianFoundations.HeckeCharacters₂
section
open GaussianFoundations GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set

def GaussianFoundations.HeckeCharacters₂.Residues (F r : ℂ → ℂ) : Prop := ∃ G : ℂ → ℂ, (∀ s, 1 < s.re → G s = F s) ∧
  ∀ ρ, 1 / 2 < ρ.re → ∃ B, AnalyticAt ℂ B ρ ∧ B ρ = r ρ ∧ G =ᶠ[𝓝[≠] ρ] fun s => B s / (s - ρ)

theorem GaussianFoundations.HeckeCharacters₂.eventually_re {β : ℝ} {ρ : ℂ} (h : β < ρ.re) : ∀ᶠ s in 𝓝 ρ, β < s.re := continuous_re.continuousAt.eventually (lt_mem_nhds h)

theorem GaussianFoundations.HeckeCharacters₂.eq_of_punctured {F G : ℂ → ℂ} {s} (f : ContinuousAt F s) (g : ContinuousAt G s) (e : F =ᶠ[𝓝[≠] s] G) : F s = G s :=
  ((f.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE g).1 e).eq_of_nhds

theorem GaussianFoundations.HeckeCharacters₂.eventually_punctured {P : ℂ → Prop} {ρ : ℂ} (h : ∀ᶠ s in 𝓝[≠] ρ, P s) : ∀ᶠ s in 𝓝 ρ, ∀ᶠ w in 𝓝[≠] s, P w := by
  filter_upwards [eventually_nhdsWithin_iff.1 (eventually_nhdsNE_eventually_nhds_iff.2 h)] with s k
  obtain rfl | n := eq_or_ne s ρ
  exacts [h, nhdsWithin_le_nhds (k n)]

namespace GaussianFoundations.HeckeCharacters₂.Residues
end GaussianFoundations.HeckeCharacters₂.Residues
section
open GaussianFoundations GaussianFoundations.HeckeCharacters₂ GaussianFoundations.HeckeCharacters₂.Residues
variable {F F' H r r' : ℂ → ℂ} {β : ℝ} {ρ : ℂ}

theorem GaussianFoundations.HeckeCharacters₂.Residues.congr (h : Residues F r) (e : ∀ s, 1 < s.re → F s = F' s) (k : ∀ ρ, 1 / 2 < ρ.re → r ρ = r' ρ) : Residues F' r' :=
  h.imp fun _ h => ⟨fun s l => (h.1 s l).trans (e s l), fun ρ l => k ρ l ▸ h.2 ρ l⟩

theorem GaussianFoundations.HeckeCharacters₂.Residues.of_analytic (h : ∀ s, 1 / 2 < s.re → AnalyticAt ℂ F s) : Residues F fun _ => 0 :=
  ⟨F, by simp, fun ρ l => ⟨fun s => (s - ρ) * F s, .mul (by fun_prop) (h ρ l), by simp,
    eventually_nhdsWithin_of_forall fun s n => (mul_div_cancel_left₀ _ (sub_ne_zero.2 n)).symm⟩⟩

theorem GaussianFoundations.HeckeCharacters₂.Residues.add : Residues F r → Residues F' r' → Residues (fun s => F s + F' s) fun s => r s + r' s
  | ⟨G, e, h⟩, ⟨G', e', h'⟩ => ⟨G + G', fun s l => by simp [e s l, e' s l], fun ρ l => by
    obtain ⟨B, a, b, c⟩ := h ρ l
    obtain ⟨B', a', b', c'⟩ := h' ρ l
    exact ⟨B + B', a.add a', by simp [b, b'], (c.add c').trans (.of_forall (by simp [add_div]))⟩⟩

theorem GaussianFoundations.HeckeCharacters₂.Residues.mul (an : ∀ s, AnalyticAt ℂ H s) : Residues F r → Residues (fun s => H s * F s) fun s => H s * r s
  | ⟨G, e, h⟩ => ⟨H * G, fun s l => by simp [e s l], fun ρ l =>
    have ⟨B, a, b, c⟩ := h ρ l
    ⟨H * B, (an ρ).mul a, by simp [b], c.mono fun s k => by simp [k, mul_div_assoc]⟩⟩

theorem GaussianFoundations.HeckeCharacters₂.Residues.const_mul (h : Residues F r) (c : ℂ) : Residues (fun s => c * F s) fun s => c * r s := h.mul fun _ => analyticAt_const

theorem GaussianFoundations.HeckeCharacters₂.Residues.sub (h : Residues F r) (k : Residues F' r') : Residues (fun s => F s - F' s) fun s => r s - r' s := by
  simpa [sub_eq_add_neg] using h.add (k.const_mul (-1))

theorem GaussianFoundations.HeckeCharacters₂.Residues.pole (a : ℂ) : Residues (fun s => (s - a)⁻¹) fun s => if s = a then 1 else 0 := ⟨_, fun _ _ => rfl, fun ρ _ => by
  obtain rfl | n := eq_or_ne ρ a
  · exact ⟨1, analyticAt_const, by simp, by simp⟩
  exact ⟨fun s => (s - ρ) * (s - a)⁻¹, .mul (by fun_prop) (.inv (by fun_prop) (sub_ne_zero.2 n)), by simp [n],
    eventually_nhdsWithin_of_forall fun s n => (mul_div_cancel_left₀ _ (sub_ne_zero.2 n)).symm⟩⟩

theorem GaussianFoundations.HeckeCharacters₂.logDeriv_local (d : AnalyticAt ℂ F ρ) (ne : analyticOrderAt F ρ ≠ ⊤) :
    ∃ B, AnalyticAt ℂ B ρ ∧ B ρ = (analyticOrderNatAt F ρ : ℂ) ∧ logDeriv F =ᶠ[𝓝[≠] ρ] fun s => B s / (s - ρ) := by
  obtain ⟨g, a, z, e⟩ := d.analyticOrderAt_ne_top.1 ne
  refine ⟨fun s => analyticOrderNatAt F ρ + (s - ρ) * (deriv g s / g s), .add analyticAt_const (.mul (by fun_prop) (a.deriv.div a z)),
    by simp, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [logDeriv_congr_nhds e, a.eventually_analyticAt, a.continuousAt.eventually_ne z] with s e a z n
  have n : s - ρ ≠ 0 := sub_ne_zero.2 n
  simp only [e, smul_eq_mul]
  rw [logDeriv_fun_mul (f := fun w => (w - ρ) ^ analyticOrderNatAt F ρ) s (pow_ne_zero _ n) z (by fun_prop) a.differentiableAt,
    logDeriv_fun_pow (by fun_prop)]
  simp [logDeriv_apply]; field_simp

theorem GaussianFoundations.HeckeCharacters₂.Residues.logDeriv (d : Differentiable ℂ F) (ne : ∀ s, analyticOrderAt F s ≠ ⊤) :
    Residues (logDeriv F) fun s => analyticOrderNatAt F s := ⟨_, fun _ _ => rfl, fun ρ _ => logDeriv_local (d.analyticAt ρ) (ne ρ)⟩

theorem GaussianFoundations.HeckeCharacters₂.Residues.exists_local (h : Residues F r) (half : 1 / 2 ≤ β) (an : ∀ s, β < s.re → AnalyticAt ℂ F s) (l : 1 / 2 < ρ.re) :
    ∃ B, AnalyticAt ℂ B ρ ∧ B ρ = r ρ ∧ ∀ᶠ s in 𝓝 ρ, β < s.re → (s - ρ) * F s = B s := by
  obtain ⟨G, e, h⟩ := h
  have me : MeromorphicOn (F - G) {s | β < s.re} := fun s l =>
    have ⟨B, a, _, c⟩ := h s (half.trans_lt l)
    (an s l).meromorphicAt.sub ((a.meromorphicAt.fun_div (by fun_prop)).congr c.symm)
  obtain ⟨B, a, b, c⟩ := h ρ l
  refine ⟨B, a, b, ?_⟩
  filter_upwards [a.eventually_analyticAt, eventually_punctured (c.and self_mem_nhdsWithin)] with s a c l
  obtain ⟨x, lt⟩ := exists_gt (max β 1)
  rw [max_lt_iff] at lt
  have : meromorphicOrderAt (F - G) s = ⊤ := by_contra fun n =>
    me.meromorphicOrderAt_ne_top_of_isPreconnected (y := x) (convex_halfSpace_re_gt _).isPreconnected l lt.1 n
      (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds ((eventually_re (ρ := x) lt.2).mono fun s l => sub_eq_zero.2 (e s l).symm)))
  refine eq_of_punctured (F := fun s => (s - ρ) * F s) (.mul (by fun_prop) (an s l).continuousAt) a.continuousAt ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 this, c] with w x y
  rw [sub_eq_zero.1 x, y.1, mul_div_cancel₀ _ (sub_ne_zero.2 y.2)]

theorem GaussianFoundations.HeckeCharacters₂.Residues.eq_zero (h : Residues F r) (half : 1 / 2 ≤ β) (an : ∀ s, β < s.re → AnalyticAt ℂ F s) (l : β < ρ.re) : r ρ = 0 := by
  obtain ⟨B, -, b, c⟩ := h.exists_local half an (half.trans_lt l)
  simp [← b, ← c.self_of_nhds l]

theorem GaussianFoundations.HeckeCharacters₂.Residues.unique (h : Residues F r) (k : Residues F r') (l : 1 / 2 < ρ.re) : r ρ = r' ρ :=
  sub_eq_zero.1 ((h.sub k).eq_zero le_rfl (by simp [analyticAt_const]) l)

theorem GaussianFoundations.HeckeCharacters₂.Residues.nonneg (h : Residues F r) (half : 1 / 2 < β) (an : ∀ s, β < s.re → AnalyticAt ℂ F s) (pos : ∀ σ : ℝ, 0 ≤ (F σ).re) :
    0 ≤ (r β).re := by
  obtain ⟨B, a, b, c⟩ := h.exists_local (ρ := β) half.le an half
  have t : Tendsto ofReal (𝓝[>] β) (𝓝 β) := continuous_ofReal.continuousWithinAt
  refine b ▸ ge_of_tendsto ((continuous_re.continuousAt.comp a.continuousAt).tendsto.comp t) ?_
  filter_upwards [t.eventually c, self_mem_nhdsWithin] with σ e (l : β < σ)
  simpa [← e l] using mul_nonneg (sub_pos.2 l).le (pos σ)

theorem GaussianFoundations.HeckeCharacters₂.Residues.eventually_zero (h : Residues F r) (l : 1 / 2 < ρ.re) : ∀ᶠ s in 𝓝 ρ, s ≠ ρ → r s = 0 := by
  obtain ⟨G, -, h⟩ := h
  obtain ⟨B, a, -, c⟩ := h ρ l
  filter_upwards [a.eventually_analyticAt, eventually_punctured c, eventually_re l] with s a c l n
  obtain ⟨B', a', b', c'⟩ := h s l
  refine b'.symm.trans ((eq_of_punctured (G := fun w => (w - s) * (B w / (w - ρ))) a'.continuousAt
    (.mul (by fun_prop) (a.continuousAt.div (by fun_prop) (sub_ne_zero.2 n))) ?_).trans (by simp))
  filter_upwards [c, c', self_mem_nhdsWithin] with w x y z
  rw [← x, y, mul_div_cancel₀ _ (sub_ne_zero.2 z)]

theorem GaussianFoundations.HeckeCharacters₂.analyticAt_dslope (a : AnalyticAt ℂ F ρ) : AnalyticAt ℂ (dslope F ρ) ρ :=
  a.elim fun _ h => ⟨_, h.has_fpower_series_dslope_fslope⟩

theorem GaussianFoundations.HeckeCharacters₂.Residues.exists_analytic (h : Residues F r) (an : ∀ s, 1 < s.re → ContinuousAt F s) :
    ∃ G : ℂ → ℂ, (∀ s, 1 < s.re → G s = F s) ∧ ∀ ρ, 1 / 2 < ρ.re → r ρ = 0 → AnalyticAt ℂ G ρ := by
  obtain ⟨G, e, h⟩ := h
  have lim {A s} (a : ContinuousAt A s) (e : G =ᶠ[𝓝[≠] s] A) : limUnder (𝓝[≠] s) G = A s :=
    ((a.mono_left nhdsWithin_le_nhds).congr' e.symm).limUnder_eq
  refine ⟨fun s => limUnder (𝓝[≠] s) G, fun s l => lim (an s l) (nhdsWithin_le_nhds ((eventually_re l).mono e)), fun ρ l z => ?_⟩
  obtain ⟨B, a, b, c⟩ := h ρ l
  refine (analyticAt_dslope a).congr ?_
  filter_upwards [(analyticAt_dslope a).eventually_analyticAt, eventually_punctured (c.and self_mem_nhdsWithin)] with s a c
  exact (lim a.continuousAt (c.mono fun w k => by rw [k.1, dslope_of_ne _ k.2, slope_def_field, b, z, sub_zero])).symm

end
end
end
end

-- Hecke/Landau.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (F : Ω → ℂ) (β : ℝ)

def laplace (s : ℂ) : ℂ := ∫ z, exp (-s * X z) * F z ∂μ

def Converges : Prop := ∀ s : ℂ, β < s.re → Integrable (fun z => exp (-s * X z) * F z) μ

variable {μ X F β} {s : ℂ}

theorem integrable_of_hasSum {ι E : Type*} [Countable ι] [NormedAddCommGroup E] {f : ι → Ω → E} {g : Ω → E}
    (i : ∀ n, Integrable (f n) μ) (sum : Summable fun n => ∫ z, ‖f n z‖ ∂μ) (h : ∀ z, HasSum (f · z) (g z)) : Integrable g μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun T : Finset ι => T.aestronglyMeasurable_fun_sum fun n _ => (i n).1)
    (.of_forall h), (lintegral_mono fun z => (h z).tsum_eq ▸ enorm_tsum_le_tsum_enorm).trans_lt ?_⟩
  rw [lintegral_tsum fun n => (i n).1.enorm]
  simpa only [ofReal_integral_norm_eq_lintegral_enorm (i _)] using sum.tsum_ofReal_lt_top

theorem re_integral_pos [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {f : Ω → ℝ} {w : Ω → ℂ} (c : Continuous f) (k : HasCompactSupport f) (p : 0 ≤ f) (n : f ≠ 0) (d : Continuous w)
    (h : ∀ z, f z ≠ 0 → 0 < (w z).re) : 0 < (∫ z, w z * f z ∂μ).re := by
  obtain ⟨z, n⟩ := Function.ne_iff.1 n
  refine lt_of_lt_of_eq ?_ (integral_re (f := fun z => w z * f z)
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (k.comp_left ofReal_zero).mul_left))
  simp only [RCLike.re_to_complex, re_mul_ofReal]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (by fun_prop) k.mul_left (fun u => ?_) (mul_ne_zero (h z n).ne' n)
  by_cases e : f u = 0
  exacts [by simp [e], mul_nonneg (h u e).le (p u)]

theorem Converges.mul (h : Converges μ X F β) {w : Ω → ℂ} {C} (m : Measurable w) (le : ∀ z, ‖w z‖ ≤ C) :
    Converges μ X (fun z => w z * F z) β := fun s l => by
  simpa only [mul_left_comm] using (h s l).bdd_mul m.aestronglyMeasurable (.of_forall le)

theorem laplace_ofReal (R : Ω → ℝ) (σ : ℝ) : laplace μ X (R ·) σ = (∫ z, Real.exp (-σ * X z) * R z ∂μ : ℝ) := by
  simp [laplace, ← integral_complex_ofReal]

variable (m : Measurable X)
include m

theorem Converges.deriv (h : Converges μ X F β) : Converges μ X (fun z => -X z * F z) β := fun s l => by
  obtain ⟨δ, p, lt⟩ := exists_between (sub_pos.2 l)
  refine (((h (s - δ) (by simp; linarith)).norm.add (h (s + δ) (by simp; linarith)).norm).const_mul δ⁻¹).mono' ?_ (.of_forall fun z => ?_)
  · simp only [mul_left_comm (exp _)]; exact .mul (by fun_prop) (h s l).1
  have : δ * |X z| ≤ Real.exp (δ * X z) + Real.exp (-(δ * X z)) := by
    obtain e | e := abs_choice (X z) <;> rw [e] <;>
      linarith [Real.add_one_le_exp (δ * X z), Real.add_one_le_exp (-(δ * X z)), Real.exp_pos (δ * X z), Real.exp_pos (-(δ * X z))]
  rw [le_inv_mul_iff₀ p]
  convert mul_le_mul_of_nonneg_right this (norm_nonneg (exp (-s * X z) * F z)) using 1 <;>
    simp [norm_exp, sub_eq_add_neg, add_mul, Real.exp_add] <;> ring

theorem Converges.hasDerivAt (h : Converges μ X F β) (l : β < s.re) :
    HasDerivAt (laplace μ X F) (laplace μ X (fun z => -X z * F z) s) s := by
  obtain ⟨δ, p, lt⟩ := exists_between (sub_pos.2 l)
  have k := h.deriv m
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s z => exp (-s * X z) * (-X z * F z)) (Metric.ball_mem_nhds s p)
    ((eventually_re l).mono fun s l => (h s l).1) (h s l) (k s l).1 (.of_forall fun z w b => ?_)
    ((k (s - δ) (by simp; linarith)).norm.add (k (s + δ) (by simp; linarith)).norm) (.of_forall fun z w _ => ?_)).2
  · have b := abs_lt.1 ((abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 b))
    simp only [Pi.add_apply, norm_mul (exp _), ← add_mul, norm_exp, re_mul_ofReal, neg_re, sub_re, add_re, ofReal_re] at b ⊢
    gcongr
    obtain c | c := le_total 0 (X z)
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_nonneg _)
    · exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.2 (by nlinarith))
  · exact (((hasDerivAt_neg w).mul_const (X z : ℂ)).cexp.mul_const (F z)).congr_deriv (by ring)

theorem Converges.analyticAt (h : Converges μ X F β) (s : ℂ) (l : β < s.re) : AnalyticAt ℂ (laplace μ X F) s :=
  analyticAt_iff_eventually_differentiableAt.2 ((eventually_re l).mono fun _ l => (h.hasDerivAt m l).differentiableAt)

theorem Converges.iterate (h : Converges μ X F β) (n : ℕ) : Converges μ X (fun z => (-X z) ^ n * F z) β ∧
    ∀ s, β < s.re → iteratedDeriv n (laplace μ X F) s = laplace μ X (fun z => (-X z) ^ n * F z) s := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simp only [pow_succ', mul_assoc, iteratedDeriv_succ]
    exact ⟨ih.1.deriv m, fun s l => ((ih.1.hasDerivAt m l).congr_of_eventuallyEq ((eventually_re l).mono ih.2)).deriv⟩

variable {R : Ω → ℝ} (X₀ : ∀ᵐ z ∂μ, 0 ≤ X z) (R₀ : ∀ z, 0 ≤ R z)
include X₀ R₀

theorem landau (h : Converges μ X (R ·) β) {A : ℂ → ℂ} (a : AnalyticAt ℂ A β)
    (e : ∀ᶠ s in 𝓝 (β : ℂ), β < s.re → A s = laplace μ X (R ·) s) : ∃ γ < β, Converges μ X (R ·) γ := by
  obtain ⟨δ, p, b⟩ := Metric.eventually_nhds_iff.1 (a.eventually_analyticAt.and e.eventually_nhds)
  have l : β < ((β + δ / 4 : ℝ) : ℂ).re := by simpa
  have d : dist ((β + δ / 4 : ℝ) : ℂ) β = δ / 4 := by simp [p.le]
  have T := (hasSum_taylorSeries_on_ball (f := A) (c := (β + δ / 4 : ℝ)) (r := 3 * δ / 4) (z := (β + δ / 4 : ℝ) - δ / 2)
    (fun s k => (b (by linarith [dist_triangle s (β + δ / 4 : ℝ) β, Metric.mem_ball.1 k])).1.differentiableWithinAt)
    (by simp [abs_of_pos p]; linarith)).summable
  have E : A =ᶠ[𝓝 ((β + δ / 4 : ℝ) : ℂ)] laplace μ X (R ·) := (eventually_re l).mp (b (by linarith)).2
  let f (n : ℕ) (z) : ℝ := (δ / 2 * X z) ^ n / n.factorial * (Real.exp (-(β + δ / 4) * X z) * R z)
  have eq (n z) : (f n z : ℂ) = (n.factorial : ℂ)⁻¹ * ((-(δ / 2)) ^ n * (exp (-(β + δ / 4 : ℝ) * X z) * ((-X z) ^ n * R z))) := by
    simp only [f]; rw [← neg_mul_neg (δ / 2), mul_pow]; push_cast; ring
  have i (n) : Integrable (fun z => (f n z : ℂ)) μ := by
    simp only [eq]; exact (((h.iterate m n).1 _ l).const_mul _).const_mul _
  have sum : Summable fun n => ((∫ z, ‖f n z‖ ∂μ : ℝ) : ℂ) := T.congr fun n => by
    rw [integral_congr_ae (g := f n) (X₀.mono fun z k => Real.norm_of_nonneg (by have := R₀ z; positivity)), ← integral_complex_ofReal,
      E.iteratedDeriv_eq, (h.iterate m n).2 _ l]
    simp only [eq, integral_const_mul, sub_sub_cancel_left, laplace, smul_eq_mul]
  have H (z) : HasSum (f · z) _ := (NormedSpace.expSeries_div_hasSum_exp (δ / 2 * X z)).mul_right (Real.exp (-(β + δ / 4) * X z) * R z)
  have i := integrable_of_hasSum (fun n => by simpa using (i n).re) (summable_ofReal.1 sum) H
  refine ⟨β - δ / 4, by linarith, fun s k => i.mono' ?_ (X₀.mono fun z c => ?_)⟩
  · refine (AEStronglyMeasurable.mul (f := fun z => exp (((β + δ / 4 : ℝ) - s) * X z)) (by fun_prop) (h _ l).1).congr (.of_forall fun z => ?_)
    simp only [Pi.mul_apply, ← mul_assoc, ← exp_add]; ring_nf
  · rw [norm_mul, Complex.norm_of_nonneg (R₀ z), norm_exp, ← Real.exp_eq_exp_ℝ, ← mul_assoc, ← Real.exp_add, re_mul_ofReal, neg_re]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (R₀ z)

theorem Residues.converges {r : ℂ → ℂ} (h : Residues (laplace μ X (R ·)) r) (c : Converges μ X (R ·) 1) (half : 1 / 2 ≤ β)
    (z : ∀ σ > β, r σ = 0) : Converges μ X (R ·) β := fun s l => by
  by_contra n
  let S := {γ | Converges μ X (R ·) γ}
  have low : s.re ∈ lowerBounds S := fun γ k => not_lt.1 fun l => n (k s l)
  have lt : β < sInf S := l.trans_le (le_csInf ⟨1, c⟩ low)
  have k : Converges μ X (R ·) (sInf S) := fun w l => (exists_lt_of_csInf_lt (s := S) ⟨1, c⟩ l).elim fun _ k => k.1 w k.2
  obtain ⟨B, a, b, e⟩ := h.exists_local (ρ := (sInf S : ℝ)) (half.trans lt.le) (k.analyticAt m) (half.trans_lt lt)
  obtain ⟨γ, x, y⟩ := landau m X₀ R₀ k (analyticAt_dslope a) (e.mono fun w e l => by
    have n : w ≠ (sInf S : ℝ) := fun e => l.ne' (congrArg re e)
    rw [dslope_of_ne _ n, slope_def_field, b, z _ lt, sub_zero, ← e l, mul_div_cancel_left₀ _ (sub_ne_zero.2 n)])
  exact x.not_ge (csInf_le ⟨_, low⟩ y)

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/WienerIkehara.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set MeasureTheory
open scoped Real FourierTransform SchwartzMap

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {X : Ω → ℝ} {F : Ω → ℂ}

theorem laplace_fourier [SFinite μ] (m : Measurable X) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) {σ : ℝ} (i : Integrable (fun z => exp (-σ * X z) * F z) μ) :
    Integrable (fun t : ℝ => exp (2 * π * t * y * I) * ψ t * laplace μ X F (σ + 2 * π * t * I)) ∧
    ∫ t : ℝ, exp (2 * π * t * y * I) * ψ t * laplace μ X F (σ + 2 * π * t * I) = laplace μ X (fun z => F z * 𝓕 ψ (X z - y)) σ := by
  have k : AEStronglyMeasurable F μ := (AEStronglyMeasurable.mul (f := fun z => (exp (-σ * X z))⁻¹) (by fun_prop) i.1).congr (.of_forall (by simp))
  have i : Integrable (Function.uncurry fun (t : ℝ) z => exp (2 * π * t * y * I) * ψ t * (exp (-(σ + 2 * π * t * I) * X z) * F z))
      (volume.prod μ) := (ψ.integrable.mul_prod i).mono
    (.mul (ψ.continuous.measurable.comp measurable_fst |> Measurable.mul (by fun_prop)).aestronglyMeasurable
      (.mul (Measurable.aestronglyMeasurable (by fun_prop)) k.comp_snd)) (.of_forall fun p => by simp [Function.uncurry, norm_exp])
  simp only [laplace, ← integral_const_mul]
  refine ⟨i.integral_prod_left, (integral_integral_swap i).trans ?_⟩
  simp only [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, smul_eq_mul]
  congr! 4 with z t
  rw [mul_mul_mul_comm, mul_left_comm (F z), ← mul_assoc (exp _) (exp _), ← exp_add, ← exp_add]; push_cast; ring_nf

variable (μ X) in
structure Tame : Prop where
  sfinite : SFinite μ
  measurable : Measurable X
  nonneg : ∀ᵐ z ∂μ, 0 ≤ X z
  window : ∃ C ≠ ⊤, ∀ a, μ (X ⁻¹' Icc a (a + 1)) ≤ C

namespace Tame
variable (h : Tame μ X)
include h

theorem lintegral_le : ∃ C ≠ ⊤, ∀ y, ∫⁻ z, .ofReal (1 + (X z - y) ^ 2)⁻¹ ∂μ ≤ C := by
  obtain ⟨_, m, -, C, fin, le⟩ := h
  let w (a : ℝ) := ENNReal.ofReal (3 * (1 + a ^ 2)⁻¹)
  refine ⟨(∫⁻ a, w a) * C, ENNReal.mul_ne_top (integrable_inv_one_add_sq.const_mul 3).lintegral_lt_top.ne fin, fun y => ?_⟩
  calc _ ≤ ∫⁻ z, (∫⁻ a, (Icc (X z - y - 1) (X z - y)).indicator w a) ∂μ := lintegral_mono fun z => by
        rw [lintegral_indicator measurableSet_Icc]
        refine le_trans (by simp) (setLIntegral_mono' (f := fun _ => .ofReal (1 + (X z - y) ^ 2)⁻¹) measurableSet_Icc fun a k =>
          ENNReal.ofReal_le_ofReal ?_)
        field_simp; nlinarith [k.1, k.2, sq_nonneg (2 * (X z - y) - a), sq_nonneg (X z - y)]
    _ = ∫⁻ a, ∫⁻ z, (Icc (X z - y - 1) (X z - y)).indicator w a ∂μ := lintegral_lintegral_swap <| Measurable.aemeasurable <|
        .ite (by simp only [mem_Icc]; measurability) (by fun_prop) (by fun_prop)
    _ ≤ ∫⁻ a, w a * C := lintegral_mono fun a => by
        grw [← le (a + y), ← lintegral_indicator_const (m measurableSet_Icc)]
        exact (lintegral_congr fun z => by simp only [indicator]; grind).le
    _ = _ := lintegral_mul_const' _ _ fin

theorem bound : ∃ C ≥ 0, ∀ {f : Ω → ℂ} {M} (y), Measurable f → 0 ≤ M → (∀ z, ‖f z‖ ≤ M * (1 + (X z - y) ^ 2)⁻¹) →
    Integrable f μ ∧ ‖∫ z, f z ∂μ‖ ≤ M * C := by
  obtain ⟨C, fin, le⟩ := h.lintegral_le
  have := h.measurable
  refine ⟨C.toReal, C.toReal_nonneg, fun {f M} y m p b => ?_⟩
  have pos : 0 ≤ᵐ[μ] fun z => (1 + (X z - y) ^ 2)⁻¹ := .of_forall fun z => by positivity
  have i := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) pos).1 (ne_top_of_le_ne_top fin (le y))
  refine ⟨(i.const_mul M).mono' m.aestronglyMeasurable (.of_forall b), (norm_integral_le_of_norm_le (i.const_mul M) (.of_forall b)).trans ?_⟩
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae pos i.1]
  gcongr; exact le y

variable (m : Measurable F) (one : ∀ z, ‖F z‖ ≤ 1)
include m one

theorem converges : Converges μ X F 0 := fun s l => by
  obtain ⟨C, fin, le⟩ := h.lintegral_le
  have := h.measurable
  have i := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun z => by positivity)).1 (ne_top_of_le_ne_top fin (le 0))
  refine (i.const_mul (1 + 2 / s.re ^ 2)).mono' (by fun_prop) (h.nonneg.mono fun z p => ?_)
  grw [norm_mul, one, norm_exp, re_mul_ofReal, neg_re, neg_mul, Real.exp_neg, ← Real.quadratic_le_exp_of_nonneg (by positivity)]
  field_simp; rw [← sub_nonneg]; ring_nf; positivity

theorem integrable (φ : 𝓢(ℝ, ℂ)) (y) : Integrable (fun z => F z * φ (X z - y)) μ := by
  obtain ⟨C, -, b⟩ := h.bound
  obtain ⟨A, _, a⟩ := φ.decay 0 0
  obtain ⟨B, _, c⟩ := φ.decay 2 0
  refine (b (M := A + B) y (m.mul (φ.continuous.measurable.comp (h.measurable.sub_const y))) (by positivity) fun z =>
    (norm_mul_le_of_le (one z) le_rfl).trans ?_).1
  rw [le_mul_inv_iff₀ (by positivity), mul_comm, add_mul]
  simpa using add_le_add (a (X z - y)) (c (X z - y))

theorem continuousOn (φ : 𝓢(ℝ, ℂ)) (y : ℝ) : ContinuousOn (fun σ : ℝ => laplace μ X (fun z => F z * φ (X z - y)) σ) (Ici 0) :=
  have i := h.integrable m one φ y
  have := h.measurable
  continuousOn_of_dominated (fun _ _ => .mul (by fun_prop) i.1) (fun σ p => h.nonneg.mono fun z q => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [norm_exp] using mul_nonneg p q)) i.norm (.of_forall fun _ => by fun_prop)

theorem wiener_ikehara_of_bounded_spectrum (k : Tame ν X) {G : ℂ → ℂ} (c : ContinuousOn G {s | 0 ≤ s.re}) (e : ∀ s, 0 < s.re → G s = laplace μ X F s - laplace ν X F s)
    {ψ : 𝓢(ℝ, ℂ)} (supp : HasCompactSupport ψ) :
    Tendsto (fun y => ∫ z, F z * 𝓕 ψ (X z - y) ∂μ - ∫ z, F z * 𝓕 ψ (X z - y) ∂ν) atTop (𝓝 0) := by
  refine ((Real.zero_at_infty_fourier fun t => ψ t * G (2 * π * t * I)).comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)).congr fun y => ?_
  have a : ContinuousOn (fun σ : ℝ => ∫ t : ℝ, exp (2 * π * t * y * I) * ψ t * G (σ + 2 * π * t * I)) (Ici 0) :=
    continuousOn_integral_of_compact_support supp (.mul (by fun_prop) (c.comp (by fun_prop) fun p k => by simpa using k.1))
      fun _ t _ n => by simp [image_eq_zero_of_notMem_tsupport n]
  have := EqOn.of_subset_closure (s := Ioi 0) (fun σ (p : 0 < σ) => ?_) a ((h.continuousOn m one (𝓕 ψ) y).sub (k.continuousOn m one (𝓕 ψ) y))
    Ioi_subset_Ici_self (by simp) self_mem_Ici
  · rw [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul]
    simpa [laplace, mul_assoc] using this
  have := h.sfinite
  have := k.sfinite
  have a := laplace_fourier h.measurable ψ y (h.converges m one σ p)
  have b := laplace_fourier h.measurable ψ y (k.converges m one σ p)
  rw [Pi.sub_apply, ← a.2, ← b.2, ← integral_sub a.1 b.1]
  exact integral_congr_ae (.of_forall fun t => by dsimp only; rw [e _ (by simpa), mul_sub])

end Tame

theorem exists_kernel {R : ℝ} (pos : 0 < R) : ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧
    Function.support ψ ⊆ Metric.ball 0 (1 / (4 * R)) ∧ (∀ x, (𝓕 ψ x).im = 0) ∧ ∀ x, |x| ≤ R → 𝓕 ψ x ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / (4 * R) / 2, 1 / (4 * R), by positivity, half_lt_self (by positivity)⟩
  have k := b.hasCompactSupport.comp_left ofReal_zero
  refine ⟨k.toSchwartzMap (ofRealCLM.contDiff.comp b.contDiff), k, fun t n => b.support_eq.le (ofReal_ne_zero.1 n),
    fun x => conj_eq_iff_im.1 ?_, fun x l => ne_zero_of_re_pos ?_⟩ <;> rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  · change starRingEnd ℂ (∫ t : ℝ, exp ((-2 * π * t * x : ℝ) * I) * b t) = ∫ t : ℝ, exp ((-2 * π * t * x : ℝ) * I) * b t
    rw [← integral_conj, ← integral_neg_eq_self]; simp [← exp_conj, b.neg, map_ofNat]
  refine re_integral_pos b.continuous b.hasCompactSupport b.nonneg' (fun e => by simpa [e] using b.integral_pos (μ := volume))
    (by fun_prop) fun t n => ?_
  have : |t| < 1 / (4 * R) := mem_ball_zero_iff.1 (b.support_eq.le n)
  rw [exp_ofReal_mul_I_re]
  refine Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_)
  calc _ = 2 * π * |t| * |x| := by simp [Real.pi_nonneg]
    _ ≤ 2 * π * |t| * R := by gcongr
    _ < 2 * π * (1 / (4 * R)) * R := by gcongr
    _ = _ := by field_simp; norm_num

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/WeylCriterion.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set MeasureTheory
open scoped FourierTransform SchwartzMap

theorem schwartz_le (φ : 𝓢(ℝ, ℂ)) : ∃ A > 0, ∀ x, (1 + x ^ 2) * ‖φ x‖ ≤ A * (1 + x ^ 2)⁻¹ := by
  choose A p h using (φ.decay · 0)
  refine ⟨A 0 + 2 * A 2 + A 4, by linarith [p 0, p 2, p 4], fun x => (le_mul_inv_iff₀ (by positivity)).2 ?_⟩
  have h (k) : x ^ k * ‖φ x‖ ≤ A k := by grw [le_abs_self (x ^ k)]; simpa using h k x
  linarith [h 0, h 2, h 4]

variable {Ω : Type} [CommGroup Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ ν : Measure Ω} {X : Ω → ℝ} {f : Ω → ℂ} (sep : ∀ a ≠ (1 : Ω), ∃ χ : Ω →ₜ* Circle, χ a ≠ 1) (cX : Continuous X)
include sep cX

theorem exists_approx (c : Continuous f) (k : HasCompactSupport f) (proper : ∀ a b, IsCompact (X ⁻¹' Icc a b)) {ε : ℝ} (pos : 0 < ε) :
    ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧ ∃ P ∈ Submodule.span ℂ (range fun (χ : Ω →ₜ* Circle) u => (χ u : ℂ)),
      ∀ u, ‖f u - P u * 𝓕 ψ (X u)‖ ≤ ε * (1 + X u ^ 2)⁻¹ := by
  obtain ⟨R, R₀, le⟩ := (k.image cX).isBounded.exists_pos_norm_le
  obtain ⟨ψ, supp, -, -, ne⟩ := exists_kernel R₀
  refine ⟨ψ, supp, ?_⟩
  generalize 𝓕 ψ = φ at ne ⊢
  have ne {u} (m : u ∈ tsupport f) := ne _ (le _ ⟨u, m, rfl⟩)
  have cg : Continuous fun u => f u * (φ (X u))⁻¹ := continuous_of_tsupport fun u m =>
    c.continuousAt.mul ((φ.continuous.comp cX).continuousAt.inv₀ (ne (tsupport_mul_subset_left m)))
  obtain ⟨B, B₀, b⟩ := (k.mul_right.isCompact_range cg).isBounded.exists_pos_norm_le
  have b (u) : ‖f u * (φ (X u))⁻¹‖ ≤ B := b _ ⟨u, rfl⟩
  obtain ⟨A, A₀, a⟩ := schwartz_le φ
  let T := (B + (B + ε / A)) / (ε / A)
  obtain ⟨P, m, far, near⟩ := exists_bounded_trigPolynomial_approx sep cg B₀ b (proper (-T) T) (div_pos pos A₀)
  refine ⟨P, m, fun u => ?_⟩
  have : ‖f u * (φ (X u))⁻¹ - P u‖ ≤ ε / A * (1 + X u ^ 2) := by
    obtain l | l := le_total |X u| T
    · exact (near u (abs_le.1 l)).trans (le_mul_of_one_le_right (by positivity) (by simp [sq_nonneg]))
    exact (norm_sub_le_of_le (b u) (far u)).trans ((div_le_iff₀' (by positivity)).1 (l.trans (by nlinarith [sq_abs (X u)])))
  calc _ = ‖f u * (φ (X u))⁻¹ - P u‖ * ‖φ (X u)‖ := by
        rw [← norm_mul, sub_mul, ← div_eq_mul_inv, div_mul_cancel_of_imp fun z => image_eq_zero_of_notMem_tsupport (ne · z)]
    _ ≤ ε / A * (A * (1 + X u ^ 2)⁻¹) := by grw [this, mul_assoc, a]
    _ = _ := by field_simp

theorem weyl (proper : ∀ a b, IsCompact (X ⁻¹' Icc a b)) (hom : ∀ u z, X (u * z⁻¹) = X u - X z) (a : Tame μ X) (b : Tame ν X)
    (h : ∀ χ : Ω →ₜ* Circle, ∃ G : ℂ → ℂ, ContinuousOn G {s | 0 ≤ s.re} ∧ ∀ s, 0 < s.re → G s = laplace μ X (χ ·) s - laplace ν X (χ ·) s)
    (c : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun z => ∫ u, f (u * z⁻¹) ∂μ - ∫ u, f (u * z⁻¹) ∂ν) (comap X atTop) (𝓝 0) := by
  obtain ⟨A, A₀, ha⟩ := a.bound
  obtain ⟨B, B₀, hb⟩ := b.bound
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, δ₀, lt⟩ := exists_pos_mul_lt (half_pos pos) (A + B)
  obtain ⟨ψ, supp, P, m, le⟩ := exists_approx sep cX c k proper δ₀
  let g (P : Ω → ℂ) (z u) := P (u * z⁻¹) * 𝓕 ψ (X u - X z)
  obtain ⟨cP, i, t⟩ : Continuous P ∧ (∀ {μ}, Tame μ X → ∀ z, Integrable (g P z) μ) ∧
      Tendsto (fun z => ∫ u, g P z u ∂μ - ∫ u, g P z u ∂ν) (comap X atTop) (𝓝 0) := by
    clear le
    induction m using Submodule.span_induction with
    | mem P m =>
      obtain ⟨χ, rfl⟩ := m
      obtain ⟨G, c, e⟩ := h χ
      have d : Continuous fun u => (χ u : ℂ) := by fun_prop
      simp only [g, mul_comm _ (_ : Ω)⁻¹, map_mul, Circle.coe_mul, mul_assoc, integral_const_mul, ← mul_sub]
      refine ⟨d, fun a z => (a.integrable d.measurable (by simp) _ _).const_mul _, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
      simpa using ((a.wiener_ikehara_of_bounded_spectrum d.measurable (by simp) b c e supp).comp (tendsto_comap (f := X))).norm
    | zero => simp [g, continuous_zero, tendsto_const_nhds]
    | add P Q _ _ p q =>
      have e (z) : g (P + Q) z = g P z + g Q z := funext fun _ => add_mul ..
      refine ⟨p.1.add q.1, fun a z => e z ▸ (p.2.1 a z).add (q.2.1 a z), ?_⟩
      simpa only [e, integral_add' (p.2.1 a _) (q.2.1 a _), integral_add' (p.2.1 b _) (q.2.1 b _), add_sub_add_comm, add_zero] using p.2.2.add q.2.2
    | smul r P _ p =>
      have e (z) : g (r • P) z = (r * g P z ·) := funext fun _ => mul_assoc ..
      exact ⟨p.1.const_smul r, fun a z => e z ▸ (p.2.1 a z).const_mul r, by simpa [e, integral_const_mul, mul_sub] using p.2.2.const_mul r⟩
  filter_upwards [Metric.tendsto_nhds.1 t _ (half_pos pos)] with z l
  have m : Measurable fun u => f (u * z⁻¹) - g P z u := Continuous.measurable (by fun_prop)
  have x := ha (X z) m δ₀.le fun u => by simpa only [hom] using le (u * z⁻¹)
  have y := hb (X z) m δ₀.le fun u => by simpa only [hom] using le (u * z⁻¹)
  have p := integral_add x.1 (i a z)
  have q := integral_add y.1 (i b z)
  simp only [sub_add_cancel, dist_zero_right] at p q l ⊢
  grw [p, q, add_sub_add_comm, norm_add_le, norm_sub_le_of_le x.2 y.2]
  linarith

end GaussianFoundations.HeckeCharacters₂
end
end

-- Galois/CompactGroups/PeterWeyl.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open MeasureTheory Set Filter Topology InnerProductSpace ComplexConjugate
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (G) in
theorem exists_haar [MeasurableSpace G] [BorelSpace G] : ∃ μ : Measure G, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ :=
  ⟨.haarMeasure ⊤, inferInstance, ⟨Measure.haarMeasure_self⟩⟩

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : G →* H →ₗ[ℂ] H)
  (u : ∀ g x y, ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ) (c : ∀ v, Continuous (L · v))
include u c

theorem eq_zero_of_orthogonal {v : H} (h : ∀ W : Submodule ℂ H, FiniteDimensional ℂ W → (∀ g, ∀ w ∈ W, L g w ∈ W) → v ∈ Wᗮ) : v = 0 := by
  borelize G
  obtain ⟨μ, _, _⟩ := exists_haar G
  have i : Integrable (fun g => rankOne ℂ (L g v) (L g v)) μ :=
    (Continuous.clm_apply (f := fun g => ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ (L g v)))
      ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp ((innerSL ℂ).continuous.comp (c v))) (c v)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  let T : H →L[ℂ] H := ∫ g, rankOne ℂ (L g v) (L g v) ∂μ
  have eq (x y) : ⟪x, T y⟫_ℂ = ∫ g, ⟪x, L g v⟫_ℂ * ⟪L g v, y⟫_ℂ ∂μ := by
    rw [ContinuousLinearMap.integral_apply i, ← integral_inner (i.apply_continuousLinearMap y)]
    simp only [inner_right_rankOne_apply]
  have k : IsCompactOperator T := ((compactOperator (.id ℂ) H H).restrictScalars ℝ).convex.integral_mem isClosed_setOfPred_isCompactOperator
    (.of_forall fun g => (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (L g v))).clm_comp (.toSpanSingleton ℂ (L g v))) i
  clear_value T
  have s (x y) : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by rw [← inner_conj_symm, eq, eq, ← integral_conj]; simp [mul_comm]
  have comm (g y) : T (L g y) = L g (T y) := ext_inner_left ℂ fun x => by
    rw [← u, eq, eq, ← integral_mul_left_eq_self _ g]
    congr with k
    rw [← u g _ y, u g x]; simp [← Module.End.mul_apply, ← map_mul]
  have : T v ∈ (⨆ r, Module.End.eigenspace (T : Module.End ℂ H) r)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro r y m
    rw [← s, show T y = r • y by simpa using m, inner_smul_left]
    rcases eq_or_ne r 0 with rfl | n
    · simp
    rw [h _ (ContinuousLinearMap.finite_dimensional_eigenspace k r n) (by simp +contextual [comm]) y m, mul_zero]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot k s, Submodule.mem_bot] at this
  have e := eq v v
  simp only [this, inner_zero_right, ← inner_conj_symm (L _ v) v, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at e
  by_contra n
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (f := fun g => ‖⟪v, L g v⟫_ℂ‖ ^ 2) (x := 1)
    ((continuous_const.inner (c v)).norm.pow 2) (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa)).ne (mod_cast e)

theorem exists_invariant (faithful : ∀ g, (∀ v, L g⁻¹ v = v) → g = 1) {V : Set G} (n : V ∈ 𝓝 1) :
    ∃ W : Submodule ℂ H, (FiniteDimensional ℂ W ∧ ∀ g, W ≤ W.comap (L g)) ∧ ∀ g, (∀ w ∈ W, L g w = w) → g ∈ V := by
  let I := {W : Submodule ℂ H // FiniteDimensional ℂ W ∧ ∀ g, W ≤ W.comap (L g)}
  have : Nonempty I := ⟨⊥, inferInstance, fun _ => bot_le⟩
  obtain ⟨W, h⟩ := (isOpen_interior (s := V)).isClosed_compl.isCompact.elim_directed_cover (fun W : I => ⋃ w ∈ W.1, {g | L g w ≠ w})
    (fun _ => isOpen_biUnion fun w _ => isOpen_ne_fun (c w) continuous_const) (fun g m => by_contra fun h => m <| by
      simp only [mem_iUnion, not_exists] at h
      rwa [faithful g fun v => sub_eq_zero.1 <| eq_zero_of_orthogonal L u c fun W f i => (W.mem_orthogonal' _).2 fun w m => by
        rw [inner_sub_left, u, not_not.1 (h ⟨W, f, i⟩ w m), sub_self], mem_interior_iff_mem_nhds])
    fun ⟨A, _, a⟩ ⟨B, _, b⟩ => ⟨⟨A ⊔ B, inferInstance, fun g => (sup_le_sup (a g) (b g)).trans
      (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))⟩,
      biUnion_subset_biUnion_left (le_sup_left (a := A)), biUnion_subset_biUnion_left (le_sup_right (b := B))⟩
  exact ⟨W, W.2, fun g e => interior_subset (by_contra fun n => absurd (h n) (by simpa using e))⟩

end

theorem exists_rep [T2Space G] {V : Set G} (n : V ∈ 𝓝 1) :
    ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ), Continuous ρ ∧ (∀ g, star (ρ g) = ρ g⁻¹) ∧ ∀ g, ρ g = 1 → g ∈ V := by
  borelize G
  obtain ⟨μ, _, _⟩ := exists_haar G
  let l (g : G) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (measurePreserving_mul_left μ g⁻¹)
  have act (g f) : l g f = DomMulAct.mk g⁻¹ • f := rfl
  let L : G →* Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := ⟨⟨fun g => (l g).toLinearMap, LinearMap.ext fun f => by simp [act]⟩,
    fun g h => LinearMap.ext fun f => .trans (by change Lp.compMeasurePreserving _ _ f = _; congr 2; ext; simp [mul_assoc])
      (Lp.compMeasurePreserving_comp_apply f (measurePreserving_mul_left μ h⁻¹) (measurePreserving_mul_left μ g⁻¹))⟩
  have u (g x y) : ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ := by rw [← (l g).inner_map_map]; simp [L, act]
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have c (v) : Continuous (L · v) := (DomMulAct.continuous_mk.comp (continuous_inv (G := G))).smul (continuous_const (y := v))
  obtain ⟨W, ⟨_, i⟩, h⟩ := exists_invariant L u c (fun g h => by_contra fun n => by
    obtain ⟨f, c : Continuous f, n⟩ := separatesPoints_continuous_of_t35Space n
    let F : C(G, ℂ) := ⟨(f ·), by fun_prop⟩
    have : F.comp (.mulLeft g⁻¹⁻¹) = F := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ (h (F.toLp 2 _ ℂ))
    exact n (by simpa [F] using congr($this 1))) n
  let R := Representation.subrepresentation L W i
  let e := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ W)
  have k : Continuous fun g => e (R g) := continuous_matrix fun i j => by
    simp only [e, LinearMap.toMatrixOrthonormal_apply_apply]; exact continuous_const.inner ((c _).subtype_mk _)
  clear_value e
  exact ⟨_, ⟨⟨fun g => e (R g), by simp⟩, by simp⟩, k,
    fun g => (map_star e _).symm.trans (congrArg e ((LinearMap.eq_adjoint_iff (R g⁻¹) (R g)).2 fun x y => u g x y).symm),
    fun g k => h g fun w m => (let hCongr1 := e.injective (k.trans (map_one e).symm); congr((($hCongr1) ⟨w, m⟩).1))⟩

end GaussianFoundations.Galois
end
end

-- Galois/CompactGroups/NearlyInnerAutomorphisms.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open MeasureTheory Set Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {A : Type} [CStarAlgebra A] [FiniteDimensional ℂ A]

structure IsTrace (τ : A →L[ℝ] ℝ) : Prop where
  comm (x y) : τ (x * y) = τ (y * x)
  map_star (x) : τ (star x) = τ x
  eq_zero (x) : τ (x * star x) ≤ 0 → x = 0

open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem exists_isTrace (n : ℕ) : ∃ τ, IsTrace (A := Matrix (Fin n) (Fin n) ℂ) τ :=
  ⟨Complex.reCLM.comp (Matrix.traceLinearMap _ ℝ ℂ).toContinuousLinearMap, fun x y => (let hCongr1 := x.trace_mul_comm y; congr(($hCongr1).re)),
    fun x => (let hCongr1 := x.trace_conjTranspose; congr(($hCongr1).re)), fun x h =>
      have p := x.posSemidef_self_mul_conjTranspose.trace_nonneg
      Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 (le_antisymm (Complex.le_def.2 ⟨h, (Complex.le_def.1 p).2.symm⟩) p)⟩

variable {τ : A →L[ℝ] ℝ} (t : IsTrace τ) (ρ : G →* A) (c : Continuous ρ) (u : ∀ g, star (ρ g) = ρ g⁻¹)
include t c u

theorem IsTrace.unique_max :
    ∀ᶠ T in 𝓝 1, ∀ a b, (∀ g, τ (T * ρ g) ≤ τ (T * ρ a)) → (∀ g, τ (T * ρ g) ≤ τ (T * ρ b)) → ρ a = ρ b := by
  by_contra n
  obtain ⟨T, one, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 n)
  push Not at h
  choose a b ha hb ne using h
  obtain ⟨U, l⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  replace one := one.mono_left l
  have tr {f : ℕ → A} {x} (h : Tendsto f U (𝓝 x)) : Tendsto (fun n => τ (f n)) U (𝓝 (τ x)) := (τ.continuous.tendsto _).comp h
  have lim {a : ℕ → G} (h : ∀ n g, τ (T n * ρ g) ≤ τ (T n * ρ (a n))) : Tendsto (fun n => ρ (a n)) U (𝓝 1) := by
    obtain ⟨g, -, l⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map a) univ_mem
    have l : Tendsto (fun n => ρ (a n)) U _ := (c.tendsto g).comp l
    have := le_of_tendsto_of_tendsto' (tr one) (tr (one.mul l)) fun n => by simpa using h n 1
    rwa [sub_eq_zero.1 (t.eq_zero (ρ g - 1) ?_)] at l
    have e : ρ g * star (ρ g) = 1 := by simp [u, ← map_mul]
    simp [mul_sub, sub_mul, e, t.map_star] at this ⊢; linarith
  let D (n) := ‖ρ (a n) - ρ (b n)‖⁻¹ • (ρ (a n) - ρ (b n))
  obtain ⟨X, m, l : Tendsto D U (𝓝 X)⟩ := (isCompact_sphere (0 : A) 1).ultrafilter_le_nhds' (U.map D)
    (univ_mem' (f := U.1) fun n => by simp [D, norm_smul, sub_eq_zero, ne])
  have orth {S : A} {k : G} (h : ∀ g, τ (S * ρ g) ≤ τ (S * ρ k)) : τ (S * ρ k * star X) = 0 := by
    have e (n g) : τ (S * ρ k * star (D n) * ρ g) = ‖ρ (a n) - ρ (b n)‖⁻¹ * (τ (S * ρ (k * (a n)⁻¹ * g)) - τ (S * ρ (k * (b n)⁻¹ * g))) := by
      simp [D, u, mul_sub, sub_mul, mul_assoc]
    rw [← mul_one (_ * star X)]
    refine le_antisymm (le_of_tendsto' (tr ((l.star.const_mul _).mul (lim hb))) fun n => ?_)
      (ge_of_tendsto' (tr ((l.star.const_mul _).mul (lim ha))) fun n => ?_) <;> rw [e, inv_mul_cancel_right]
    exacts [mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (h _)), mul_nonneg (by positivity) (sub_nonneg.2 (h _))]
  have := le_of_tendsto' (b := 0) (tr ((one.mul l).mul_const (star X))) fun n => by simp [D, mul_sub, sub_mul, orth (ha n), orth (hb n)]
  simp [t.eq_zero X (by simpa using this)] at m

theorem IsTrace.eventually_inner [IsTopologicalGroup G] {X : Type} [TopologicalSpace X] (α : X → G →* G)
    (k : Continuous fun p : X × G => α p.1 p.2) {o : X} (e : ∀ x, α o x = x) : ∀ᶠ z in 𝓝 o, ∃ a, ∀ x, ρ (α z x) = ρ (a⁻¹ * x * a) := by
  borelize G
  obtain ⟨μ, _, _⟩ := exists_haar G
  let T (z) := ∫ y, ρ (α z y * y⁻¹) ∂μ
  have k : Continuous fun p : X × G => ρ (α p.1 p.2 * p.2⁻¹) := c.comp (k.mul continuous_snd.inv)
  have : Continuous T := continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ k.continuousOn (by simp))
  filter_upwards [(this.tendsto' o 1 (by simp [T, e, -map_mul])).eventually (t.unique_max ρ c u)] with z h
  have i : Integrable (fun y => ρ (α z y * y⁻¹)) μ := (k.comp (.prodMk_right z)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have comm (x) : T z * ρ x = ρ (α z x) * T z := by
    rw [← integral_mul_const_of_integrable i, ← integral_const_mul_of_integrable i, ← integral_mul_left_eq_self _ x]
    simp only [← ρ.map_mul]; simp [mul_assoc]
  obtain ⟨a, -, m⟩ := isCompact_univ.exists_isMaxOn (f := fun g => τ (T z * ρ g)) univ_nonempty (by fun_prop)
  rw [isMaxOn_univ_iff] at m
  refine ⟨a, fun x => ?_⟩
  have := h a (x * a * (α z x)⁻¹) m fun g => (m g).trans_eq <| by
    rw [ρ.map_mul, ρ.map_mul, ← mul_assoc, ← mul_assoc, comm x, t.comm _ (ρ _⁻¹), ← mul_assoc, ← mul_assoc, ← ρ.map_mul]; simp
  simpa only [← ρ.map_mul, mul_assoc, inv_mul_cancel, mul_one, one_mul] using congr(ρ a⁻¹ * $this * ρ (α z x))

end GaussianFoundations.Galois
end
end

-- Galois/CompactGroups/SplitExtension.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Set Filter Topology Function Multiplicative Subgroup
open scoped Pointwise

section
variable {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]

theorem isProperMap_of_ker {Γ : Type} [Group Γ] [TopologicalSpace Γ] (p : Z →* Γ) (c : Continuous p) (o : IsOpenMap p) (s : Surjective p)
    (k : IsCompact (p.ker : Set Z)) : IsProperMap p := by
  have e (C : Set Z) : p ⁻¹' (p '' C) = C * p.ker := Set.ext fun z =>
    ⟨fun ⟨x, m, e⟩ => ⟨x, m, x⁻¹ * z, by simp [e], by simp⟩, fun ⟨x, m, g, (k : p g = 1), e⟩ => ⟨x, m, by simp [← e, k]⟩⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨c, fun C h => ?_, s.forall.2 fun z => ?_⟩
  · rw [← (o.isQuotientMap c s).isClosed_preimage, e]; exact h.mul_right_of_isCompact k
  · rw [← image_singleton, e]; exact isCompact_singleton.mul k

variable [T2Space Z] (p : Z →* Multiplicative ℝ) (h : IsProperMap p) (s : Surjective p)
include h s

open scoped Matrix.Norms.L2Operator in
theorem exists_centralizes (t) : ∃ z, p z = t ∧ ∀ g, p g = 1 → Commute z g := by
  have : CompactSpace p.ker := isCompact_iff_compactSpace.1 (h.isCompact_preimage (isCompact_singleton (x := 1)))
  let α : Z →* MulAut p.ker := MulAut.conjNormal
  have k : Continuous fun q : Z × p.ker => α q.1 q.2 := continuous_induced_rng.2 (by simp only [comp_def, α, MulAut.conjNormal_apply]; fun_prop)
  let I := {V : Set p.ker // V ∈ 𝓝 1 ∧ IsClosed V}
  have : Nonempty I := ⟨univ, univ_mem, isClosed_univ⟩
  by_contra! n
  obtain ⟨V, cover⟩ := (h.isCompact_preimage (isCompact_singleton (x := t))).elim_directed_cover (fun V : I => ⋃ x, {z | α z x * x⁻¹ ∈ V.1ᶜ})
    (fun V => isOpen_iUnion fun x => V.2.2.isOpen_compl.preimage ((k.comp (.prodMk_left x)).mul continuous_const)) (fun z m => by
      obtain ⟨g, e, n⟩ := n z m
      obtain ⟨V, a, b, l⟩ := exists_mem_nhds_isClosed_subset (compl_singleton_mem_nhds (y := 1) (x := α z ⟨g, e⟩ * (⟨g, e⟩ : p.ker)⁻¹)
        fun e => n (commutatorElement_eq_one_iff_commute.1 congr($e.symm.1)))
      exact mem_iUnion₂.2 ⟨⟨V, a, b⟩, ⟨g, e⟩, fun m => l m rfl⟩)
    fun V W => ⟨⟨V ∩ W, inter_mem V.2.1 W.2.1, V.2.2.inter W.2.2⟩, iUnion_mono fun _ _ n m => n m.1, iUnion_mono fun _ _ n m => n m.2⟩
  obtain ⟨d, ρ, c, u, small⟩ := exists_rep V.2.1
  obtain ⟨τ, tr⟩ := exists_isTrace d
  let C : Subgroup Z := ⟨⟨⟨{z | ∀ x, ρ (α z x) = ρ x}, fun a b x => by rw [α.map_mul, MulAut.mul_apply, a, b]⟩, fun x => by simp⟩,
    fun a x => by rw [← a]; simp⟩
  have : IsOpen (C.map p : Set (Multiplicative ℝ)) := isOpen_of_mem_nhds _ <| mem_of_superset
    ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (h.isClosedMap.isQuotientMap h.continuous s)).isOpenMap.image_mem_nhds
      (tr.eventually_inner ρ c u (fun z => α z) k (o := 1) (by simp))) <| by
    rintro _ ⟨z, ⟨a, e⟩, rfl⟩
    refine ⟨z * a, fun x => ?_, by simp [p.mem_ker.1 a.2]⟩
    rw [α.map_mul, MulAut.conjNormal_val]
    exact (e _).trans (congrArg ρ (by simp [mul_assoc]))
  have _ : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  obtain ⟨z, m, e⟩ := (IsClopen.eq_univ ⟨isClosed_of_isOpen _ this, this⟩ ⟨1, one_mem _⟩).ge (mem_univ t)
  obtain ⟨x, n⟩ := mem_iUnion.1 (cover e)
  exact n (small _ (by rw [map_mul, m, ← map_mul]; simp))

theorem exists_central (t) : ∃ z ∈ Subgroup.center Z, p z = t := by
  rcases eq_or_ne t.toAdd 0 with e | n
  · exact ⟨1, one_mem _, p.map_one.trans e.symm⟩
  obtain ⟨z, rfl, c⟩ := exists_centralizes p h s t
  have (r : ℝ) : ofAdd (r * (p z).toAdd) ∈ p '' {w | Commute z w} := by
    refine Rat.denseRange_cast.induction_on r
      ((h.isClosedMap _ (isClosed_eq (continuous_const_mul z) (continuous_mul_const z))).preimage (by fun_prop)) fun q => ?_
    obtain ⟨w, e, k⟩ := exists_centralizes p h s (ofAdd ((p z).toAdd / q.den))
    have := (k (z / w ^ q.den) (toAdd.injective (by simp [e, mul_div_cancel₀]))).mul_right (.self_pow w q.den)
    exact ⟨w ^ q.num, .zpow_right (by simpa using this.symm) _, toAdd.injective (by simp [e, Rat.cast_def]; ring)⟩
  refine ⟨z, mem_center_iff.2 fun y => ?_, rfl⟩
  obtain ⟨w, k, e⟩ := this ((p y).toAdd / (p z).toAdd)
  rw [div_mul_cancel₀ _ n] at e
  simpa using ((c (y / w) (by simp [e])).mul_right k).eq.symm

end

section
variable {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] (p : Z →* Multiplicative ℝ)
  (h : IsProperMap p) (s : Surjective p)
include h s

theorem exists_char_of_ker {a : Z} (k : p a = 1) (n : a ≠ 1) : ∃ χ : Z →* Circle, Continuous χ ∧ χ a ≠ 1 := by
  obtain ⟨z, e⟩ := s (ofAdd 1)
  have h : IsProperMap fun z => (p z).toAdd := h
  have : IsClosed (zpowers z : Set Z) := (isProperMap_of_comp_of_t2 (f := fun n : ℤ => z ^ n) continuous_of_discreteTopology h.continuous
    (by simpa [comp_def, e] using Int.isClosedEmbedding_coe_real.isProperMap)).isClosed_range
  have : CompactSpace (Z ⧸ zpowers z) := ⟨((h.isCompact_preimage (isCompact_Icc (a := 0) (b := 1))).image
    QuotientGroup.continuous_mk).of_isClosed_subset isClosed_univ <| QuotientGroup.forall_mk.2 fun w _ =>
      ⟨w / z ^ ⌊(p w).toAdd⌋, by simp [e, (Int.fract_lt_one _).le], by simp [(QuotientGroup.eq_one_iff z).2 (mem_zpowers z)]⟩⟩
  obtain ⟨χ, n⟩ := HeckeCharacters₂.exists_char (a := (a : Z ⧸ zpowers z)) fun m => by
    obtain ⟨i, rfl⟩ := (QuotientGroup.eq_one_iff a).1 m
    simp [show i = 0 by simpa [e] using congr(toAdd $k)] at n
  exact ⟨χ.toMonoidHom.comp (QuotientGroup.mk' _), χ.continuous.comp QuotientGroup.continuous_mk, n⟩

theorem injective_of_minimal (min : ∀ S : Subgroup Z, IsClosed (S : Set Z) → (∀ t, ∃ z ∈ S, p z = t) → ∀ z, z ∈ S) : Injective p := by
  refine (injective_iff_map_eq_one p).2 fun a k => by_contra fun n => ?_
  obtain ⟨χ, c, n⟩ := exists_char_of_ker p h s k n
  let B : AddSubgroup ℝ := (p.ker.map χ).toAddSubgroup.comap Circle.expHom
  have closed : IsClosed (B : Set ℝ) := ((h.isCompact_preimage (isCompact_singleton (x := 1))).image c).isClosed.preimage Circle.exp.continuous
  obtain d | cyc := B.dense_or_cyclic
  · refine n (min χ.ker (isClosed_eq c continuous_const) (s.forall.2 fun z => ?_) a)
    obtain ⟨g, k : p g = 1, e : χ g = Circle.exp _⟩ := closed.closure_subset (d (χ z : ℂ).arg)
    exact ⟨z / g, by simp [e], by simp [k]⟩
  obtain ⟨b, e⟩ := B.isAddCyclic_iff_exists_zmultiples_eq.mp cyc
  have mul {x : ℝ} {g} (k : p g = 1) (m : χ g = .exp x) : ∃ i : ℤ, i • b = x := AddSubgroup.mem_zmultiples_iff.1 (e.ge ⟨g, k, m⟩)
  obtain ⟨i, e⟩ := mul (x := 2 * Real.pi) p.map_one (by simp)
  have ne : (i : ℝ) ≠ 0 := fun z => by simp [z, Real.pi_ne_zero] at e
  have h : IsProperMap fun z => (p z).toAdd := h
  obtain ⟨g, rfl : g ^ i = a⟩ := min (zpowGroupHom i : Z →* Z).range (isProperMap_of_comp_of_t2 (continuous_zpow i) h.continuous
    (by simpa [comp_def] using (Homeomorph.mulLeft₀ _ ne).isProperMap.comp h)).isClosed_range (fun t =>
      have ⟨z, e⟩ := s (ofAdd (t.toAdd / i))
      ⟨z ^ i, ⟨z, rfl⟩, toAdd.injective (by simp [e, mul_div_cancel₀ _ ne])⟩) a
  obtain ⟨j, f⟩ := mul (g := g) (toAdd.injective (mul_left_cancel₀ ne (by simpa using congr(toAdd $k)))) (Circle.exp_arg _).symm
  exact n (by rw [map_zpow, ← Circle.exp_arg (χ g), ← f, ← Circle.exp_zsmul, smul_comm, e, Circle.exp_zsmul]; simp)

end

open scoped IsMulCommutative in
theorem exists_section {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] (p : Z →* Multiplicative ℝ)
    (h : IsProperMap p) (s : Surjective p) : ∃ s : Multiplicative ℝ →* Z, Continuous s ∧ (∀ t, p (s t) = t) ∧ ∀ t z, Commute (s t) z := by
  let P (S : Subgroup Z) := IsClosed (S : Set Z) ∧ ∀ t, ∃ z ∈ S, p z = t
  obtain ⟨H, le, ⟨closed, onto⟩, min⟩ : ∃ H ≤ Subgroup.center Z, Minimal P H := by
    refine zorn_le_nonempty₀ (α := (Subgroup Z)ᵒᵈ) {S | P S} (fun (C : Set (Subgroup Z)) sub chain S m => ?_) (center Z)
      ⟨centralizer_univ (G := Z) ▸ Set.isClosed_centralizer _, exists_central p h s⟩
    refine ⟨(sInf C : Subgroup Z), ⟨isClosed_biInter fun _ m => (sub m).1, fun t => ?_⟩, fun _ m => sInf_le (s := C) m⟩
    have : Nonempty C := ⟨S, m⟩
    have k (S : C) := (h.isCompact_preimage (isCompact_singleton (x := t))).inter_left (sub S.2).1
    obtain ⟨z, e⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun S : C => (S.1 : Set Z) ∩ p ⁻¹' {t}) (fun S T : C =>
      have ⟨U, m, a, b⟩ := chain.directedOn S.1 S.2 T.1 T.2
      ⟨⟨U, m⟩, inter_subset_inter_left _ a, inter_subset_inter_left _ b⟩) (fun S => (sub S.2).2 t) k fun S => (k S).isClosed
    replace e := mem_iInter.1 e
    exact ⟨z, mem_sInf.2 fun S m => (e ⟨S, m⟩).1, (e ⟨S, m⟩).2⟩
  have : IsMulCommutative H := ⟨⟨fun a b => Subtype.ext (mem_center_iff.1 (le b.2) a)⟩⟩
  let q := p.comp H.subtype
  have h : IsProperMap q := h.restrict closed
  have s : Surjective q := fun t => have ⟨z, m, e⟩ := onto t; ⟨⟨z, m⟩, e⟩
  let e := MulEquiv.ofBijective q ⟨injective_of_minimal q h s fun S c o z => (mem_map_iff_mem H.subtype_injective).1 <|
    min (y := S.map H.subtype) ⟨closed.isClosedMap_subtype_val _ c, fun t => have ⟨z, m, e⟩ := o t; ⟨z, ⟨z, m, rfl⟩, e⟩⟩
      (map_subtype_le S) z.2, s⟩
  exact ⟨H.subtype.comp e.symm, continuous_subtype_val.comp ((h.isClosedMap.isQuotientMap h.continuous s).continuous_iff.2
    (continuous_id.congr fun z => (e.symm_apply_apply z).symm)), e.apply_symm_apply, fun t z => (mem_center_iff.1 (le (e.symm t).2) z).symm⟩

end GaussianFoundations.Galois
end
end

-- Galois/NormalBasis/NearlyHaar.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Normal
open Filter Topology Set Metric MeasureTheory
variable {G : Type*} [Group G]

theorem exists_metric (G : Type*) [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] :
    ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧ IsIsometricSMul G G ∧ IsIsometricSMul Gᵐᵒᵖ G := by
  let _ := TopologicalSpace.metrizableSpaceMetric G
  let f : C(G, C(G × G, G)) := .curry ⟨fun p => p.2.1 * p.1 * p.2.2, by fun_prop⟩
  have l (a b x y : G) : dist (f (a * x * b)) (f (a * y * b)) ≤ dist (f x) (f y) := (ContinuousMap.dist_le dist_nonneg).2 fun p => by
    simpa [f, mul_assoc] using ContinuousMap.dist_apply_le_dist (f := f x) (g := f y) (p.1 * a, b * p.2)
  have e (a b x y : G) := (l a b x y).antisymm (by simpa [mul_assoc] using l a⁻¹ b⁻¹ (a * x * b) (a * y * b))
  have i : IsEmbedding f := (f.continuous.isClosedEmbedding fun x y h => by simpa [f] using congr($h 1)).isEmbedding
  have left (a x y : G) : dist (f (a * x)) (f (a * y)) = dist (f x) (f y) := by simpa using e a 1 x y
  have right (a x y : G) : dist (f (x * a)) (f (y * a)) = dist (f x) (f y) := by simpa using e 1 a x y
  let m := i.comapMetricSpace f
  exact ⟨m, rfl, ⟨fun a => .of_dist_eq (left a)⟩, ⟨fun a => .of_dist_eq (right a.unop)⟩⟩

theorem exists_haar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant ∧ μ.IsMulRightInvariant := by
  let μ : Measure G := .haarMeasure ⊤
  have p : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  refine ⟨μ, p, inferInstance, ⟨fun g => ?_⟩⟩
  have : IsProbabilityMeasure (μ.map (· * g)) := ⟨by simp [Measure.map_apply (measurable_mul_const g)]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ..

variable [MetricSpace G] {m : Set G → ℝ} {δ ε η : ℝ}

structure NearAdditive (δ : ℝ) (m : Set G → ℝ) : Prop where
  mono : Monotone m
  empty : m ∅ = 0
  univ : m univ = 1
  union (V V') : m (V ∪ V') ≤ m V + m V'
  mul (V g) : m ((· * g) ⁻¹' V) = m V
  add {V V' U} : V ⊆ U → V' ⊆ U → (∀ g ∈ V, ∀ g' ∈ V', δ ≤ dist g g') → m V + m V' ≤ m U + δ

theorem NearAdditive.nonneg (h : NearAdditive δ m) (V) : 0 ≤ m V := h.empty ▸ h.mono (empty_subset V)
theorem NearAdditive.le_one (h : NearAdditive δ m) (V) : m V ≤ 1 := h.univ ▸ h.mono (subset_univ V)

theorem exists_ball (p : 0 < ε) (q : 0 < η) : ∃ δ > 0, ∀ m : Set G → ℝ, NearAdditive δ m → ∀ c, ∃ B, ball c (ε / 2) ⊆ B ∧ B ⊆ ball c ε ∧
    ∀ V, m (V ∩ B) + m (V \ B) ≤ m V + η := by
  obtain ⟨N, big⟩ := exists_lt_nsmul (half_pos q) 1
  obtain ⟨δ, d, thin, small⟩ := (show ∀ᶠ δ in 𝓝 (0 : ℝ), 2 * N * δ < ε / 2 ∧ 2 * δ < η / 2 from .and
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)) (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  refine ⟨δ, d, fun m h c => ?_⟩
  let f (k : ℕ) := m (ball c (ε / 2 + 2 * k * δ - δ))
  obtain ⟨k, l, light⟩ := Finset.exists_lt_of_sum_lt (s := .range N) (f := fun k => f (k + 1) - f k) (g := fun _ => η / 2) <| by
    rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range]; exact ((sub_le_self _ (h.nonneg _)).trans (h.le_one _)).trans_lt big
  have l : (k : ℝ) < N := by simpa using l
  simp only [f] at light
  set r := ε / 2 + 2 * k * δ with e
  refine ⟨ball c r, ball_subset_ball (le_add_of_nonneg_right (by positivity)), ball_subset_ball (by nlinarith), fun V => ?_⟩
  have far {r s g g'} (l : r + δ ≤ s) (a : g ∈ ball c r) (b : g' ∉ ball c s) : δ ≤ dist g g' := by
    rw [mem_ball] at a b; linarith [dist_triangle_left g' c g]
  have a := h.add (V := ball c (r - δ)) (V' := ball c (r + δ) \ ball c r) (U := ball c (ε / 2 + 2 * ↑(k + 1) * δ - δ))
    (ball_subset_ball (by push_cast; linarith)) (sdiff_le.trans (ball_subset_ball (by push_cast; linarith))) fun _ a _ b => far (by simp) a b.2
  have b := h.add (V := V ∩ ball c r) (V' := V \ ball c (r + δ)) inter_subset_left sdiff_le fun _ a _ b => far le_rfl a.2 b.2
  have := (h.mono (show V \ ball c r ⊆ _ by grind)).trans (h.union (V \ ball c (r + δ)) (ball c (r + δ) \ ball c r))
  linarith

theorem exists_uniform [IsTopologicalGroup G] [CompactSpace G] [IsIsometricSMul Gᵐᵒᵖ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (p : 0 < ε) :
    ∃ δ > 0, ∀ m : Set G → ℝ, NearAdditive δ m → ∀ V, m V ≤ μ.real (cthickening ε V) + ε := by
  obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun c : G => ball c (ε / 2)) fun _ => ball_mem_nhds _ (half_pos p)
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p s.card
  refine (exists_ball (G := G) p q).imp fun δ ⟨d, H⟩ => ⟨d, fun m h V => ?_⟩
  have key (s : Finset G) : ∀ U ⊆ ⋃ c ∈ s, ball c (ε / 2), ∃ f : G → ℝ, Integrable f μ ∧
      ∫ g, f g ∂μ ≤ μ.real (cthickening ε V) * (m U + s.card * η) ∧ ∀ g, m (U ∩ (· * g) ⁻¹' V) ≤ f g := by
    induction s using Finset.cons_induction with
    | empty => exact fun U l => ⟨0, integrable_zero .., by simp [show U = ∅ by simpa using l, h.empty]⟩
    | cons c s _ ih =>
      intro U l
      obtain ⟨B, lo, hi, cut⟩ := H m h c
      obtain ⟨f, i, int, le⟩ := ih (U \ B) fun g k => by simpa [mt (@lo g) k.2, -mem_ball] using l k.1
      have ms : MeasurableSet (cthickening ε V) := isClosed_cthickening.measurableSet
      have j := ((integrable_const (μ := μ) (m (U ∩ B))).indicator ms).comp_mul_left c
      refine ⟨_, i.add j, ?_, fun g => ?_⟩
      · rw [integral_add' i j, integral_mul_left_eq_self ((cthickening ε V).indicator _), integral_indicator_const _ ms, smul_eq_mul]
        grw [int, ← mul_add]; gcongr _ * ?_; rw [Finset.card_cons]; push_cast; linarith [cut U]
      refine (h.mono (by grind)).trans ((h.union _ (U ∩ B ∩ (· * g) ⁻¹' V)).trans (add_le_add (le g) ?_))
      obtain e | ⟨x, a, b⟩ := (U ∩ B ∩ (· * g) ⁻¹' V).eq_empty_or_nonempty
      · rw [e, h.empty]; exact indicator_nonneg (fun _ _ => h.nonneg _) _
      · simpa [mem_cthickening_of_dist_le (c * g) _ ε V b (by simpa using (mem_ball'.1 (hi a.2)).le)] using h.mono inter_subset_left
  obtain ⟨f, i, int, le⟩ := key s univ cover.ge
  have : m V ≤ ∫ g, f g ∂μ := by simpa using integral_mono (integrable_const (m V)) i fun g => by simpa [h.mul] using le g
  rw [h.univ] at int
  linarith [mul_le_of_le_one_left (by positivity : 0 ≤ s.card * η) (measureReal_le_one (μ := μ) (s := cthickening ε V))]

end GaussianFoundations.Galois.Normal
end
end

-- Galois/NormalBasis/Cell.lean
section
namespace GaussianFoundations.Galois.Normal
open Filter Topology Set Metric MeasureTheory
variable {T : Type*} [MetricSpace T] [m : MeasurableSpace T] {μ : Measure T} {U V : Set T}

structure Cell (μ : Measure T) (V : Set T) : Prop where
  measurable : MeasurableSet V
  null : μ (frontier V) = 0

namespace Cell

theorem empty : Cell μ ∅ := ⟨.empty, by simp⟩
theorem compl (h : Cell μ V) : Cell μ Vᶜ := ⟨h.1.compl, by simpa using h.2⟩
theorem inter (h : Cell μ U) (k : Cell μ V) : Cell μ (U ∩ V) := ⟨h.1.inter k.1, null_frontier_inter h.2 k.2⟩
theorem union (h : Cell μ U) (k : Cell μ V) : Cell μ (U ∪ V) := by simpa [compl_inter] using (h.compl.inter k.compl).compl

variable [BorelSpace T]

theorem mul [Group T] [IsTopologicalGroup T] [μ.IsMulRightInvariant] (h : Cell μ V) (g : T) : Cell μ ((· * g) ⁻¹' V) :=
  ⟨measurable_mul_const g h.1, measure_mono_null ((continuous_mul_const g).frontier_preimage_subset V) (by simpa using h.2)⟩

variable [IsFiniteMeasure μ]

theorem tendsto (h : Cell μ V) : Tendsto (fun δ => μ.real (cthickening δ V)) (𝓝 0) (𝓝 (μ.real V)) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ V)).comp <|
    measure_closure_of_null_frontier h.2 ▸ tendsto_measure_cthickening ⟨1, one_pos, measure_ne_top _ _⟩

end Cell

variable [BorelSpace T] (μ) [IsFiniteMeasure μ]

theorem exists_cell {t : T} (h : U ∈ 𝓝 t) : ∃ V ⊆ U, t ∈ V ∧ IsOpen V ∧ Cell μ V := by
  obtain ⟨ε, p, l⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨r, m, z⟩ := exists_null_frontier_thickening μ {t} p
  exact ⟨ball t r, (ball_subset_ball m.2.le).trans l, mem_ball_self m.1, isOpen_ball, measurableSet_ball, by simpa using z⟩

theorem generateFrom_cell [SecondCountableTopology T] : m = .generateFrom {V | Cell μ V} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ => Cell.measurable)
  have b := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s := {V | IsOpen V ∧ Cell μ V}) (fun _ h => h.1) fun _ _ h o =>
    (exists_cell μ (o.mem_nhds h)).imp fun _ h => ⟨h.2.2, h.2.1, h.1⟩
  exact (BorelSpace.measurable_eq.trans b.borel_eq_generateFrom).trans_le (MeasurableSpace.generateFrom_mono fun _ h => h.2)

end GaussianFoundations.Galois.Normal
end

-- Galois/CompactGaloisGroups/PermutationApproximationSample.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Example
open MeasureTheory ProbabilityTheory Filter Topology Set
variable {C A T J : Type}

def share (s : Set C) : ℝ := s.ncard / Nat.card C

theorem share_mono [Finite C] {s t : Set C} (l : s ⊆ t) : share s ≤ share t := by unfold share; gcongr; exact toFinite _

theorem share_fst [Finite A] [Nonempty A] (s : Set C) : share (Prod.fst ⁻¹' s : Set (C × A)) = share s := by
  simp [share, ← prod_univ, mul_div_mul_right, Nat.card_pos.ne']

theorem exists_matching [Finite C] [Fintype A] (a b : C → A) :
    ∃ π : Equiv.Perm C, share {x | a (π x) ≠ b x} ≤ ∑ k, |share (a ⁻¹' {k}) - share (b ⁻¹' {k})| := by
  classical
  obtain ⟨π, best⟩ := Finite.exists_min fun π : Equiv.Perm C => {x | a (π x) ≠ b x}.ncard
  let D := {x | a (π x) ≠ b x}
  have key {x y} (p : x ∈ D) (q : y ∈ D) : a (π y) ≠ b x := fun e =>
    (best (π * .swap x y)).not_gt (ncard_lt_ncard ⟨fun z => by simp only [mem_ofPred_eq, Equiv.Perm.mul_apply, D] at *; grind,
      fun h => h p (by simpa)⟩)
  have h k : ((D ∩ b ⁻¹' {k}).ncard : ℝ) ≤ |((a ⁻¹' {k}).ncard : ℝ) - (b ⁻¹' {k}).ncard| := by
    obtain e | ⟨x, p, rfl⟩ := (D ∩ b ⁻¹' {k}).eq_empty_or_nonempty
    · simp [e]
    have l : (a ⁻¹' {b x}).ncard ≤ (b ⁻¹' {b x} \ D).ncard := ncard_le_ncard_of_injOn π.symm
      (fun y (e : a y = b x) => by have := @key x (π.symm y) p; simp_all [D]) π.symm.injective.injOn
    rw [abs_sub_comm, ← ncard_inter_add_ncard_sdiff_eq_ncard (b ⁻¹' _) D, inter_comm]
    exact le_trans (by push_cast; linarith [(Nat.cast_le (α := ℝ)).2 l]) (le_abs_self _)
  refine ⟨π, ?_⟩
  simp only [share, ← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_div]; gcongr
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => h k)
  norm_cast; convert ncard_iUnion_le_of_fintype (fun k => D ∩ b ⁻¹' {k}) using 2; ext; simp [D]

variable [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]

theorem ae_tendsto_share {V : Set T} (m : MeasurableSet V) :
    ∀ᵐ t ∂Measure.infinitePi fun _ : ℕ => μ, Tendsto (fun n => share {x : Fin n | t x ∈ V}) atTop (𝓝 (μ.real V)) := by
  classical
  have p := measurePreserving_eval_infinitePi fun _ : ℕ => μ
  have f : Measurable (V.indicator (1 : T → ℝ)) := measurable_one.indicator m
  filter_upwards [strong_law_ae_real (μ := .infinitePi fun _ : ℕ => μ) (fun n t => V.indicator 1 (t n))
    ((p 0).integrable_comp_of_integrable ((integrable_const (1 : ℝ)).indicator m))
    (fun _ _ => (iIndepFun_infinitePi fun _ => f).indepFun)
    fun n => IdentDistrib.comp ⟨(p n).aemeasurable, (p 0).aemeasurable, (p n).map_eq.trans (p 0).map_eq.symm⟩ f] with t h
  convert h using 2 with n
  · rw [Finset.sum_range]; simp [share, indicator_apply, ncard_eq_toFinset_card']
  · rw [← integral_indicator_one m, ← integral_map (p 0).aemeasurable f.aestronglyMeasurable, (p 0).map_eq]

theorem exists_sample (𝒱 : Finset {V : Set T // MeasurableSet V}) (s : Finset J) {f : J → T → T} (h : ∀ j, MeasurePreserving (f j) μ μ)
    {ε : ℝ} (e : 0 < ε) : ∃ (n : ℕ) (t : Fin (n + 1) → T), (∀ V ∈ 𝒱, |share (t ⁻¹' V) - μ.real V| ≤ ε) ∧
      ∀ j, ∃ π : Equiv.Perm (Fin (n + 1)), j ∈ s → share {x | ¬∀ V ∈ 𝒱, t (π x) ∈ V.1 ↔ f j (t x) ∈ V.1} ≤ ε := by
  classical
  let c (x : T) (V : 𝒱) := x ∈ V.1.1
  have m k : MeasurableSet (c ⁻¹' {k}) := (Measurable.of_eval fun V : 𝒱 => V.1.2.mem : Measurable c) (.singleton k)
  obtain ⟨t, t1, t2, t3⟩ := ((𝒱.eventually_all.2 fun V _ => ae_tendsto_share μ V.2).and <|
    (eventually_all.2 fun k => ae_tendsto_share μ (m k)).and <|
    s.eventually_all.2 fun j _ => eventually_all.2 fun k => ae_tendsto_share μ ((h j).measurable (m k))).exists
  obtain ⟨n, a, b⟩ := ((tendsto_add_atTop_nat 1).eventually <|
    (𝒱.eventually_all.2 fun V v => (t1 V v).eventually (Metric.closedBall_mem_nhds _ e)).and <|
    s.eventually_all.2 fun j i => (tendsto_finsetSum .univ fun k _ => ((t2 k).sub (t3 j i k)).abs).eventually_le_const (u := ε)
      (by simpa [(h j).measureReal_preimage (m _).nullMeasurableSet])).exists
  refine ⟨n, fun x => t x, a, fun j => ?_⟩
  obtain ⟨π, l⟩ := exists_matching (fun x : Fin (n + 1) => c (t x)) fun x => c (f j (t x))
  exact ⟨π, fun i => by simpa [c, funext_iff] using l.trans (b j i)⟩

end GaussianFoundations.Galois.Example
end
end

-- CostComplexityMeasures/Ladders/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter

section Near
variable {α β R : Type} [Fintype α] [Fintype β] [CommRing R]

def Bdd {α β : Type} (B : ℝ) (T : Matrix α β ℤ) : Prop := ∀ i j, |(T i j : ℝ)| ≤ B

def pair (ℓ : Matrix α β ℤ) (T : Matrix α β R) : R := ∑ i, ∑ j, (ℓ i j : R) * T i j

def Near (H : ℝ) (F : Finset (Matrix α β ℤ)) (T : Matrix α β R) : Prop :=
  ∀ ℓ, Bdd H ℓ → (∀ f ∈ F, pair ℓ f = 0) → pair ℓ T = 0

end Near

abbrev Arr (A B A' B' R : Type) := Matrix (A' × B') (A × B) R

variable {A B A' B' C D C' D' R : Type} [CommRing R]

def tens (T : Arr A B A' B' R) (S : Arr C D C' D' R) : Arr (A × C) (B × D) (A' × C') (B' × D') R :=
  .of fun i j => T (i.1.1, i.2.1) (j.1.1, j.2.1) * S (i.1.2, i.2.2) (j.1.2, j.2.2)

def power (k : ℕ) (T : Arr A B A' B' R) :
    Arr (Fin k → A) (Fin k → B) (Fin k → A') (Fin k → B') R :=
  .of fun i j => ∏ t, T (i.1 t, i.2 t) (j.1 t, j.2 t)

def spare (n : ℕ) (T : Arr A B A' B' R) : Arr (A × Fin n) (B × Fin n) (A' × Fin n) (B' × Fin n) R :=
  tens T 1

def HasTwoPartyFactorization (b : ℝ) (s : ℕ) (U : Arr A B A' B' ℤ) : Prop :=
  ∃ (f : Fin s → Matrix A' A ℤ) (g : Fin s → Matrix B' B ℤ), (∀ t, Bdd b (f t)) ∧
    (∀ t, Bdd b (g t)) ∧ ∀ i j, U i j = ∑ t, f t i.1 j.1 * g t i.2 j.2

def Ladder (b : ℝ) (p q s s' : ℕ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ (U : Arr A B (Fin p) (Fin q) ℤ) (O : Arr (Fin p) (Fin q) A' B' ℤ),
    HasTwoPartyFactorization b s U ∧ HasTwoPartyFactorization b s' O ∧ T = O * U

def Net (τ ρ ρ' b x : ℝ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ p q s s' : ℕ, 0 < p ∧ 0 < q ∧ 0 < s ∧ 0 < s' ∧ (p * q * s * s' : ℝ) ≤ b ∧ Ladder b p q s s' T ∧
    τ * (Real.log p + Real.log q) + ρ * Real.log s + ρ' * Real.log s' ≤ x

variable [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

def Shot (ρ ρ' b H d x : ℝ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ b ∧ ∃ F, Near H F (spare n T) ∧ F.card ≤ Real.exp d ∧
    ∀ f ∈ F, Net 1 ρ ρ' b (x + 2 * Real.log n + d) f

def IsBuiltFromBoundedLadders (ρ ρ' x : ℝ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ C' : ℝ, ∀ C : ℝ, ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    Shot ρ ρ' (Real.exp (C' * k)) (Real.exp (C * k)) (δ * k) (x * k) (power k T)

def Rough (ρ ρ' x : ℝ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ C' : ℝ, ∀ C : ℝ, ∀ δ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ᶠ k : ℕ in atTop,
    Shot ρ ρ' (Real.exp (C' * (Λ * k))) (Real.exp (C * (Λ * k))) (δ * k) (x * k) (power k T)

variable (X : Type) [DecidableEq X]

def swapArray : Arr X X X X ℤ := .of fun i j => if i = j.swap then 1 else 0

def mergeArray (n : ℕ) :
    Arr (Equiv.Perm (Fin n ⊕ Fin n) × (Fin n → X)) (Fin n → X) (Fin n → X) (Fin n → X) ℤ :=
  .of fun i j => if Sum.elim i.1 i.2 = Sum.elim j.1.2 j.2 ∘ j.1.1 then 1 else 0

def partialSwapArray (n r : ℕ) :
    Arr ({Z : Finset (Fin n) // Z.card = r} × (Fin n → X)) (Fin n → X) (Fin n → X) (Fin n → X) ℤ :=
  .of fun i j => if ∀ t, (i.1 t, i.2 t) = if t ∈ j.1.1.1 then (j.2 t, j.1.2 t) else (j.1.2 t, j.2 t)
    then 1 else 0

def SwapArrayLowerBound : Prop := ∃ c > (0 : ℝ), ∀ ρ₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo 0 ρ₀, ∀ x,
  IsBuiltFromBoundedLadders ρ ρ (2 * Real.log 2 + x) (swapArray Bool) → c * ρ ^ 2 ≤ x

def FreeMerging : Prop := ∀ (n : ℕ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 δ,
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (r : ℕ) (y : ℝ), r ≤ n →
  IsBuiltFromBoundedLadders (4 * ρ) 0 (2 * n * Real.log (Fintype.card X) + δ) (mergeArray X n) →
  IsBuiltFromBoundedLadders ρ ρ (2 * Real.log (Fintype.card X) + y) (swapArray X) →
  IsBuiltFromBoundedLadders ρ ρ (2 * n * Real.log (Fintype.card X) + (r * y + η)) (partialSwapArray X n r)

def Batches : Prop := ∀ (A B A' B' : Type) [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Nonempty A] [Nonempty B] [Nonempty A'] [Nonempty B'] (T : Arr A B A' B' ℤ) (ρ x x' : ℝ), 0 < ρ →
  Real.log (Fintype.card A') + Real.log (Fintype.card B') ≤ x → x < x' →
  Rough (2 * ρ) 0 x T → IsBuiltFromBoundedLadders ρ 0 x' T

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/Ladders/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Fintype (card)
open Real (log)

variable {A B A' B' C D C' D' J : Type} {b b' c x y τ ρ ρ' : ℝ} {p q s s' p₁ q₁ s₁ s₁' : ℕ}

lemma abs_sum_le_card [Fintype J] {f : J → ℤ} (h : ∀ j, |(f j : ℝ)| ≤ b) (hb : 0 ≤ b)
    (hc : card J ≤ c) : |((∑ j, f j : ℤ) : ℝ)| ≤ b * c := by
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; nlinarith

lemma abs_mul_le {m n : ℤ} (h : |(m : ℝ)| ≤ b) (h' : |(n : ℝ)| ≤ b') :
    |((m * n : ℤ) : ℝ)| ≤ b * b' := by
  push_cast; rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

lemma Bdd.mono {T : Matrix A B ℤ} (h : Bdd b T) (hb : b ≤ b') : Bdd b' T :=
  fun i j => (h i j).trans hb

open Classical in
def pull {R : Type} [Zero R] (P : C → Prop) (P' : C' → Prop) (f : C → A) (g : D → B) (f' : C' → A')
    (g' : D' → B') (T : Arr A B A' B' R) : Arr C D C' D' R :=
  .of fun i j => if P' i.1 ∧ P j.1 then T (f' i.1, g' i.2) (f j.1, g j.2) else 0

namespace HasTwoPartyFactorization
variable {U : Arr A B A' B' ℤ}

lemma intro [Fintype J] (f : J → A' → A → ℤ) (g : J → B' → B → ℤ) (hs : card J = s)
    (hf : ∀ t i j, |(f t i j : ℝ)| ≤ b) (hg : ∀ t i j, |(g t i j : ℝ)| ≤ b)
    (h : ∀ i j, U i j = ∑ t, f t i.1 j.1 * g t i.2 j.2) : HasTwoPartyFactorization b s U := by
  let e := (Fintype.equivFinOfCardEq hs).symm
  exact ⟨fun t => f (e t), fun t => g (e t), fun t => hf _, fun t => hg _,
    fun i j => (h i j).trans (e.sum_comp _).symm⟩

lemma mono (h : HasTwoPartyFactorization b s U) (hb : b ≤ b') : HasTwoPartyFactorization b' s U :=
  let ⟨f, g, hf, hg, e⟩ := h
  ⟨f, g, fun t => (hf t).mono hb, fun t => (hg t).mono hb, e⟩

lemma bdd (h : HasTwoPartyFactorization b s U) (hs : s ≤ c) : Bdd (b * b * c) U := fun i j => by
  obtain ⟨f, g, hf, hg, e⟩ := h
  rw [e]
  exact abs_sum_le_card (fun t => abs_mul_le (hf _ _ _) (hg _ _ _)) (mul_self_nonneg _) (by simpa)

lemma one [DecidableEq A] [DecidableEq B] (hb : 1 ≤ b) : HasTwoPartyFactorization b 1 (1 : Arr A B A B ℤ) := by
  refine intro (J := Unit) (fun _ i j => if i = j then 1 else 0)
    (fun _ i j => if i = j then 1 else 0) rfl ?_ ?_ ?_
  · intros; split_ifs <;> simp <;> linarith
  · intros; split_ifs <;> simp <;> linarith
  · rintro ⟨a, b⟩ ⟨c, d⟩; by_cases h : a = c <;> simp [Matrix.one_apply, h]

protected lemma pull (h : HasTwoPartyFactorization b s U) (P : C → Prop) (P' : C' → Prop) (u : C → A) (v : D → B)
    (u' : C' → A') (v' : D' → B') : HasTwoPartyFactorization b s (pull P P' u v u' v' U) := by
  classical
  obtain ⟨f, g, hf, hg, e⟩ := h
  refine intro (fun t i j => if P' i ∧ P j then f t (u' i) (u j) else 0)
    (fun t i j => g t (v' i) (v j)) (by simp) (fun t i j => ?_) (fun t i j => hg _ _ _) fun i j => ?_
  · split_ifs
    · exact hf _ _ _
    · simpa using (abs_nonneg _).trans (hf t (u' i) (u j))
  · simp only [pull, Matrix.of_apply]; split_ifs <;> simp [e]

protected lemma tens {V : Arr C D C' D' ℤ} (h : HasTwoPartyFactorization b s U) (h' : HasTwoPartyFactorization b' s' V) :
    HasTwoPartyFactorization (b * b') (s * s') (tens U V) := by
  obtain ⟨f, g, hf, hg, e⟩ := h
  obtain ⟨f', g', hf', hg', e'⟩ := h'
  refine intro (J := Fin s × Fin s') (fun t i j => f t.1 i.1 j.1 * f' t.2 i.2 j.2)
    (fun t i j => g t.1 i.1 j.1 * g' t.2 i.2 j.2) (by simp)
    (fun _ _ _ => abs_mul_le (hf _ _ _) (hf' _ _ _))
    (fun _ _ _ => abs_mul_le (hg _ _ _) (hg' _ _ _)) fun i j => ?_
  simp only [tens, Matrix.of_apply, e, e', Finset.sum_mul_sum, Fintype.sum_prod_type]
  congr! 2; ring

lemma mul [Fintype A] [Fintype B] {V : Arr C D A B ℤ} (h : HasTwoPartyFactorization b s U) (h' : HasTwoPartyFactorization b' s' V)
    (hb : 0 ≤ b * b') (hA : card A ≤ c) (hB : card B ≤ c) : HasTwoPartyFactorization (b * b' * c) (s * s') (U * V) := by
  obtain ⟨f, g, hf, hg, e⟩ := h
  obtain ⟨f', g', hf', hg', e'⟩ := h'
  refine intro (J := Fin s × Fin s') (fun t i j => ∑ a, f t.1 i a * f' t.2 a j)
    (fun t i j => ∑ a, g t.1 i a * g' t.2 a j) (by simp)
    (fun _ _ _ => abs_sum_le_card (fun _ => abs_mul_le (hf _ _ _) (hf' _ _ _)) hb hA)
    (fun _ _ _ => abs_sum_le_card (fun _ => abs_mul_le (hg _ _ _) (hg' _ _ _)) hb hB) fun i j => ?_
  simp only [Matrix.mul_apply, e, e', Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => by simp; ring

end HasTwoPartyFactorization

namespace Ladder
variable {T : Arr A B A' B' ℤ}

lemma intro [Fintype C] [Fintype D] {U : Arr A B C D ℤ} {O : Arr C D A' B' ℤ} (hU : HasTwoPartyFactorization b s U)
    (hO : HasTwoPartyFactorization b s' O) (hp : card C = p) (hq : card D = q) (h : T = O * U) :
    Ladder b p q s s' T := by
  let e := (Fintype.equivFinOfCardEq hp).symm
  let e' := (Fintype.equivFinOfCardEq hq).symm
  refine ⟨_, _, hU.pull ⊤ ⊤ id id e e', hO.pull ⊤ ⊤ e e' id id, ?_⟩
  ext i j
  simpa [h, pull, Matrix.mul_apply, Prod.map] using
    ((e.prodCongr e').sum_comp fun k => O i k * U k j).symm

lemma mono (h : Ladder b p q s s' T) (hb : b ≤ b') : Ladder b' p q s s' T :=
  let ⟨U, O, hU, hO, e⟩ := h
  ⟨U, O, hU.mono hb, hO.mono hb, e⟩

protected lemma pull (h : Ladder b p q s s' T) (P : C → Prop) (P' : C' → Prop) (u : C → A)
    (v : D → B) (u' : C' → A') (v' : D' → B') : Ladder b p q s s' (pull P P' u v u' v' T) := by
  obtain ⟨U, O, hU, hO, rfl⟩ := h
  refine ⟨_, _, hU.pull P ⊤ u v id id, hO.pull ⊤ P' id id u' v', ?_⟩
  ext i j
  by_cases h : P' i.1 <;> by_cases h' : P j.1 <;> simp [pull, Matrix.mul_apply, h, h']

protected lemma tens {S : Arr C D C' D' ℤ} (h : Ladder b p q s s' T) (h' : Ladder b' p₁ q₁ s₁ s₁' S) :
    Ladder (b * b') (p * p₁) (q * q₁) (s * s₁) (s' * s₁') (tens T S) := by
  obtain ⟨U, O, hU, hO, rfl⟩ := h
  obtain ⟨U', O', hU', hO', rfl⟩ := h'
  refine intro (hU.tens hU') (hO.tens hO') (by simp) (by simp) ?_
  ext i j
  simp only [tens, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _) _ _ fun _ => by simp; ring

lemma sum [Fintype J] {T : J → Arr A B A' B' ℤ} (h : ∀ u, Ladder b p q s s' (T u)) (hb : 0 ≤ b) :
    Ladder b (card J * p) q (card J * s) (card J * s') (∑ u, T u) := by
  classical
  choose U O hU hO e using h
  choose f g hf hg eU using hU
  choose f' g' hf' hg' eO using hO
  refine intro (C := J × Fin p) (U := .of fun i j => U i.1.1 (i.1.2, i.2) j)
    (O := .of fun i j => O j.1.1 i (j.1.2, j.2)) ?_ ?_ (by simp) (by simp) ?_
  · refine .intro (J := J × Fin s) (fun t i j => if t.1 = i.1 then f t.1 t.2 i.2 j else 0)
      (fun t => g t.1 t.2) (by simp) (fun _ _ _ => ?_) (fun _ => hg _ _) ?_
    · split_ifs; exacts [hf _ _ _ _, by simpa]
    · simp [Fintype.sum_prod_type, eU]
  · refine .intro (J := J × Fin s') (fun t i j => if t.1 = j.1 then f' t.1 t.2 i j.2 else 0)
      (fun t => g' t.1 t.2) (by simp) (fun _ _ _ => ?_) (fun _ => hg' _ _) ?_
    · split_ifs; exacts [hf' _ _ _ _, by simpa]
    · simp [Fintype.sum_prod_type, eO]
  · ext i j; simp [Matrix.sum_apply, e, Matrix.mul_apply, Fintype.sum_prod_type]

end Ladder

namespace Net
variable {T : Arr A B A' B' ℤ}

lemma one_le (h : Net τ ρ ρ' b x T) : 1 ≤ b := by
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, -⟩ := h
  exact le_trans (by exact_mod_cast Nat.succ_le_of_lt (by positivity)) hb

lemma mono (h : Net τ ρ ρ' b x T) (hb : b ≤ b') (hx : x ≤ y) : Net τ ρ ρ' b' y T :=
  let ⟨p, q, s, s', hp, hq, hs, hs', h1, h2, h3⟩ := h
  ⟨p, q, s, s', hp, hq, hs, hs', h1.trans hb, h2.mono hb, h3.trans hx⟩

lemma scale {τ₁ ρ₁ ρ₁' : ℝ} (h : Net τ ρ ρ' b x T) (hc : 0 ≤ c) (h1 : τ₁ ≤ c * τ) (h2 : ρ₁ ≤ c * ρ)
    (h3 : ρ₁' ≤ c * ρ') : Net τ₁ ρ₁ ρ₁' b (c * x) T := by
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, hx⟩ := h
  refine ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, ?_⟩
  calc _ ≤ c * τ * (log p + log q) + c * ρ * log s + c * ρ' * log s' := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx hc]

protected lemma tens {S : Arr C D C' D' ℤ} (h : Net τ ρ ρ' b x T) (h' : Net τ ρ ρ' b' y S) :
    Net τ ρ ρ' (b * b') (x + y) (tens T S) := by
  have := h.one_le
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, hx⟩ := h
  obtain ⟨p₁, q₁, s₁, s₁', hp₁, hq₁, hs₁, hs₁', hb₁, hL₁, hy⟩ := h'
  refine ⟨p * p₁, q * q₁, s * s₁, s' * s₁', by positivity, by positivity, by positivity,
    by positivity, ?_, hL.tens hL₁, ?_⟩
  · push_cast; linarith [mul_le_mul hb hb₁ (by positivity) (by linarith)]
  · simp (disch := positivity) only [Nat.cast_mul, Real.log_mul]; linarith

lemma sum_pull [Fintype J] [Nonempty J] (h : Net τ ρ ρ' b x T) (P : J → C → Prop)
    (P' : J → C' → Prop) (f : J → C → A) (g : J → D → B) (f' : J → C' → A') (g' : J → D' → B') :
    Net τ ρ ρ' (card J ^ 3 * b) (x + (τ + ρ + ρ') * log (card J))
      (∑ u, pull (P u) (P' u) (f u) (g u) (f' u) (g' u) T) := by
  have := h.one_le
  have hJ : 0 < card J := Fintype.card_pos
  have hJ' : (1 : ℝ) ≤ card J ^ 3 := one_le_pow₀ (by exact_mod_cast hJ)
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, hx⟩ := h
  refine ⟨card J * p, q, card J * s, card J * s', by positivity, hq, by positivity, by positivity,
    ?_, (Ladder.sum (fun u => hL.pull ..) (by linarith)).mono (by nlinarith), ?_⟩
  · push_cast; linarith [mul_le_mul_of_nonneg_left hb (zero_le_one.trans hJ')]
  · simp (disch := positivity) only [Nat.cast_mul, Real.log_mul]; linarith

lemma ladder_of_rung [Fintype A'] [Fintype B'] [Nonempty A'] [Nonempty B'] (h : HasTwoPartyFactorization b s T) (hb : 1 ≤ b)
    (hs : 0 < s) :
    Net τ ρ ρ' (card A' * card B' * s * b) (τ * (log (card A') + log (card B')) + ρ * log s) T := by
  classical
  have h1 : (1 : ℝ) ≤ card A' * card B' * s := by exact_mod_cast Nat.succ_le_of_lt (by positivity)
  exact ⟨card A', card B', s, 1, Fintype.card_pos, Fintype.card_pos, hs, one_pos,
    by push_cast; nlinarith, (Ladder.intro h (.one hb) rfl rfl (by simp)).mono (by nlinarith),
    by simp⟩

lemma one [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B] :
    Net τ ρ ρ' (card A * card B) (τ * (log (card A) + log (card B))) (1 : Arr A B A B ℤ) := by
  simpa using ladder_of_rung (τ := τ) (ρ := ρ) (ρ' := ρ') (.one (A := A) (B := B) le_rfl) le_rfl one_pos

lemma rung (h : Net τ ρ ρ' b x T) : ∃ p q s s' : ℕ, 0 < p ∧ 0 < q ∧ 0 < s ∧ 0 < s' ∧
    (p * q * s * s' : ℝ) ≤ b ∧ (s' * s : ℝ) ≤ b ∧ Ladder b p q s s' T ∧ HasTwoPartyFactorization (b * b * b) (s' * s) T ∧
    τ * (log p + log q) + ρ * log s + ρ' * log s' ≤ x := by
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, hx⟩ := h
  have key (n : ℕ) (h : n ∣ p * q * s * s') : n ≤ b :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (by positivity) h) hb
  refine ⟨p, q, s, s', hp, hq, hs, hs', hb, by exact_mod_cast key _ ⟨p * q, by ring⟩, hL, ?_, hx⟩
  obtain ⟨U, O, hU, hO, rfl⟩ := hL
  exact hO.mul hU (mul_self_nonneg _) (key _ ⟨q * s * s', by simp; ring⟩)
    (key _ ⟨p * s * s', by simp; ring⟩)

lemma bdd (h : Net τ ρ ρ' b x T) : Bdd (b ^ 7) T := by
  obtain ⟨p, q, s, s', -, -, -, -, -, h1, -, h2, -⟩ := h.rung
  exact (h2.bdd (c := b) (by simpa)).mono (le_of_eq (by ring))

end Net

def Joins (τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ' : ℝ) : Prop :=
  ∀ w₁ s₁ s₁' w₂ s₂ s₂' : ℝ, 0 ≤ s₁ → 0 ≤ s₁' → 0 ≤ s₂ → 0 ≤ s₂' →
    min (τ * w₁ + ρ * (s₁ + s₂ + s₂') + ρ' * s₁') (τ * w₂ + ρ * s₂ + ρ' * (s₁ + s₁' + s₂')) ≤
      τ₁ * w₁ + ρ₁ * s₁ + ρ₁' * s₁' + (τ₂ * w₂ + ρ₂ * s₂ + ρ₂' * s₂')

lemma Net.mul [Fintype A] [Fintype B] {T : Arr A B A' B' ℤ} {S : Arr C D A B ℤ}
    {τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ} (h : Net τ₁ ρ₁ ρ₁' b x T) (h' : Net τ₂ ρ₂ ρ₂' b y S)
    (hj : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ') (hA : card A ≤ b) (hB : card B ≤ b) :
    Net τ ρ ρ' (b ^ 5) (x + y) (T * S) := by
  have b1 := h.one_le
  have b5 : b ≤ b ^ 5 := le_self_pow₀ b1 (by simp)
  have b2 : b ^ 2 ≤ b ^ 5 := pow_le_pow_right₀ b1 (by simp)
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hc, ⟨U, O, hU, hO, e⟩, hR, hx⟩ := h.rung
  obtain ⟨p₁, q₁, s₁, s₁', hp₁, hq₁, hs₁, hs₁', hb₁, hc₁, ⟨U₁, O₁, hU₁, hO₁, e₁⟩, hR₁, hy⟩ := h'.rung
  have l := Real.log_natCast_nonneg
  rcases min_le_iff.1 (hj (log p + log q) _ _ (log p₁ + log q₁) _ _ (l s) (l s') (l s₁) (l s₁'))
    with h | h
  · refine ⟨p, q, s * (s₁' * s₁), s', hp, hq, by positivity, hs', ?_, ⟨_, _,
      (hU.mul hR₁ (by positivity) hA hB).mono (le_of_eq (by ring)), hO.mono b5,
      by rw [e, Matrix.mul_assoc]⟩, ?_⟩
    · push_cast; linarith [mul_le_mul hb hc₁ (by positivity) (by linarith)]
    · simp (disch := positivity) only [Nat.cast_mul, Real.log_mul]; linarith
  · refine ⟨p₁, q₁, s₁, s' * s * s₁', hp₁, hq₁, hs₁, by positivity, ?_, ⟨_, _, hU₁.mono b5,
      (hR.mul hO₁ (by positivity) hA hB).mono (le_of_eq (by ring)),
      by rw [e₁, Matrix.mul_assoc]⟩, ?_⟩
    · push_cast; linarith [mul_le_mul hb₁ hc (by positivity) (by linarith)]
    · simp (disch := positivity) only [Nat.cast_mul, Real.log_mul]; linarith

end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/AuxiliaryRegisters/FunnelsWithGap.lean
section
namespace GaussianFoundations.Cost.Batch
open Fintype (card)
open Real (log)
open Matrix

variable {A B A' B' C D C' D' X Y X' Y' J : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype C] [Fintype D] [Fintype C'] [Fintype D'] [Fintype X] [Fintype Y] [Fintype X']
  [Fintype Y'] [Fintype J] {b b' c H H' M M' ρ y : ℝ} {s s' : ℕ}

lemma bdd_mul {S : Matrix A B ℤ} {T : Matrix B C ℤ} (h : Bdd b S) (h' : Bdd b' T) (hb : 0 ≤ b * b')
    (hc : card B ≤ c) : Bdd (b * b' * c) (S * T) :=
  fun i j => abs_sum_le_card (fun k => abs_mul_le (h i k) (h' k j)) hb hc

lemma abs_ite_le {p : Prop} [Decidable p] (hb : 1 ≤ b) : |((if p then 1 else 0 : ℤ) : ℝ)| ≤ b := by
  split_ifs <;> simp <;> linarith

def Gen (H M : ℝ) (P : Matrix A B ℤ → Prop) (Z : Matrix A B ℤ) : Prop :=
  ∃ F, Near H F Z ∧ F.card ≤ M ∧ ∀ f ∈ F, P f

namespace Gen
variable {P Q : Matrix A B ℤ → Prop} {Z : Matrix A B ℤ}

lemma self (h : P Z) (hM : 1 ≤ M) : Gen H M P Z := ⟨{Z}, by simp [Near], by simpa, by simpa⟩

lemma mono (h : Gen H M P Z) (hH : H' ≤ H) (hM : M ≤ M') (hP : ∀ f, P f → Q f) : Gen H' M' Q Z :=
  h.imp fun _ h => ⟨fun ℓ hℓ => h.1 ℓ (hℓ.mono hH), h.2.1.trans hM, fun f hf => hP f (h.2.2 f hf)⟩

lemma bind (h : Gen H M P Z) (hM : 0 ≤ M') (hP : ∀ f, P f → Gen H M' Q f) : Gen H (M * M') Q Z := by
  obtain ⟨F, h1, h2, h3⟩ := h
  choose! G g1 g2 g3 using fun f hf => hP f (h3 f hf)
  refine ⟨F.biUnion G, fun ℓ hℓ h => h1 ℓ hℓ fun f hf => g1 f hf ℓ hℓ fun g hg =>
    h g (Finset.mem_biUnion.2 ⟨f, hf, hg⟩), ?_, fun g hg => ?_⟩
  · refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    refine (Finset.sum_le_card_nsmul _ _ _ g2).trans ?_
    rw [nsmul_eq_mul]; gcongr
  · obtain ⟨f, hf, hg⟩ := Finset.mem_biUnion.1 hg; exact g3 f hf g hg

def pairHom (ℓ : Matrix A B ℤ) : Matrix A B ℤ →+ ℤ :=
  .mk' (pair ℓ) fun _ _ => by simp [pair, mul_add, Finset.sum_add_distrib]

lemma sum (a : J → ℤ) (f : J → Matrix A B ℤ) (h : ∀ j, P (f j)) :
    Gen H (card J) P (∑ j, a j • f j) := by
  refine ⟨Finset.univ.image f, fun ℓ _ hℓ => ?_, Nat.cast_le.2 Finset.card_image_le, by simpa⟩
  have h0 (j : J) : pairHom ℓ (f j) = 0 := hℓ _ (by simp)
  change pairHom ℓ _ = 0
  simp only [map_sum, map_zsmul, h0, smul_zero, Finset.sum_const_zero]

lemma map {Q : Matrix C D ℤ → Prop} (h : Gen H' M P Z) (Φ : Matrix A B ℤ → Matrix C D ℤ)
    (ha : ∀ f g, Φ (f + g) = Φ f + Φ g) (hb : ∀ g, Bdd 1 g → Bdd b (Φ g)) (h0 : 0 ≤ H * b)
    (hc : card (C × D) ≤ c) (hH : H * b * c ≤ H') (hP : ∀ f, P f → Q (Φ f)) : Gen H M Q (Φ Z) := by
  classical
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨F.image Φ, fun ℓ hℓ hF => ?_, (Nat.cast_le.2 Finset.card_image_le).trans h2,
    Finset.forall_mem_image.2 fun f hf => hP f (h3 f hf)⟩
  let L := (pairHom ℓ).comp (.mk' Φ ha)
  have e (f) : pair (.of fun i j => L (single i j 1)) f = L f := by
    conv_rhs => rw [matrix_eq_sum_single f]
    simp only [map_sum, pair]
    congr! 2 with i _ j
    rw [mul_comm, of_apply, Int.cast_id, ← smul_eq_mul, ← map_zsmul, smul_single, smul_eq_mul, mul_one]
  refine (e Z).symm.trans (h1 _ (fun i j => le_trans ?_ hH) fun f hf =>
    (e f).trans (hF _ (Finset.mem_image_of_mem _ hf)))
  change |((pair ℓ (Φ (single i j 1)) : ℤ) : ℝ)| ≤ _
  rw [pair, ← Fintype.sum_prod_type']
  exact abs_sum_le_card (fun k => abs_mul_le (hℓ _ _) (hb _ (fun _ _ => abs_ite_le le_rfl) _ _)) h0 hc

end Gen

lemma exists_digits (n : ℕ) (z : ℤ) (h : |(z : ℝ)| < 2 ^ n) :
    ∃ d : Fin n → ℤ, (∀ i, |(d i : ℝ)| ≤ 1) ∧ z = ∑ i, 2 ^ i.1 * d i := by
  replace h : |z| < 2 ^ n := by exact_mod_cast h
  induction n generalizing z with
  | zero => exact ⟨0, by simp, by simpa using h⟩
  | succ n ih =>
    obtain ⟨w, h1, h2⟩ : ∃ w : ℤ, |w| < 2 ^ n ∧ |z - 2 * w| ≤ 1 := by
      simp only [abs_lt, abs_le, pow_succ] at h ⊢
      rcases le_total 0 z with hz | hz
      exacts [⟨z / 2, by omega⟩, ⟨(z + 1) / 2, by omega⟩]
    obtain ⟨d, hd, e⟩ := ih w h1
    refine ⟨Fin.cons (z - 2 * w) d, Fin.cases (by rw [Fin.cons_zero]; exact_mod_cast h2) hd, ?_⟩
    simp [Fin.sum_univ_succ, pow_succ', mul_assoc, ← Finset.mul_sum, ← e]

def Through (b : ℝ) (s : ℕ) (W : Arr A B A' B' ℤ) (Z : Arr X Y X' Y' ℤ) : Prop :=
  ∃ (O : Arr A' B' X' Y' ℤ) (U : Arr X Y A B ℤ), Bdd b O ∧ HasTwoPartyFactorization b s U ∧ Z = O * W * U

lemma tens_mul_tens (S : Arr A B A' B' ℤ) (T : Arr C D C' D' ℤ) (S' : Arr X Y A B ℤ)
    (T' : Arr X' Y' C D ℤ) : tens S T * tens S' T' = tens (S * S') (T * T') := by
  ext i j
  simp only [tens, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _) _ _ fun _ => mul_mul_mul_comm _ _ _ _

namespace Through
variable {W : Arr A B A' B' ℤ} {W' : Arr C D C' D' ℤ} {Z : Arr X Y X' Y' ℤ}

lemma mono (h : Through b s W Z) (hb : b ≤ b') : Through b' s W Z := by
  obtain ⟨O, U, hO, hU, e⟩ := h
  exact ⟨O, U, hO.mono hb, hU.mono hb, e⟩

lemma trans (h : Through 1 s W Z) (h' : Through b s' W' W) (hb : 0 ≤ b) (hA : card A ≤ c)
    (hB : card B ≤ c) (hc : card (A' × B') ≤ c) : Through (b * c) (s' * s) W' Z := by
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  obtain ⟨O', U', hO', hU', rfl⟩ := h'
  exact ⟨O * O', U' * U, by simpa using bdd_mul hO hO' (by simpa) hc,
    by simpa using hU'.mul hU (by simpa) hA hB, by simp only [Matrix.mul_assoc]⟩

lemma comp (h : Through b s W Z) (f : C → X) (g : D → Y) (u : C' × D' → X' × Y') :
    Through b s W (Z.submatrix u (Prod.map f g)) := by
  obtain ⟨O, U, hO, ⟨α, β, h1, h2, h3⟩, rfl⟩ := h
  exact ⟨O.submatrix u id, U.submatrix id (Prod.map f g), fun _ _ => hO _ _,
    ⟨fun t => (α t).submatrix id f, fun t => (β t).submatrix id g, fun _ _ _ => h1 _ _ _,
      fun _ _ _ => h2 _ _ _, fun _ _ => h3 _ _⟩, rfl⟩

lemma equiv (h : Through b s W Z) (f : C ≃ A) (g : D ≃ B) (u : C' × D' ≃ A' × B') :
    Through b s (W.submatrix u (f.prodCongr g)) Z := by
  obtain ⟨O, U, hO, ⟨α, β, h1, h2, h3⟩, rfl⟩ := h
  exact ⟨O.submatrix id u, U.submatrix (f.prodCongr g) id, fun _ _ => hO _ _,
    ⟨fun t => (α t).submatrix f id, fun t => (β t).submatrix g id, fun _ _ _ => h1 _ _ _,
      fun _ _ _ => h2 _ _ _, fun _ _ => h3 _ _⟩, by rw [submatrix_mul_equiv, submatrix_mul_equiv]; rfl⟩

protected lemma tens (h : Through b s W Z) (W' : Arr C D C' D' ℤ) :
    Through b s (tens W' W) (tens W' Z) := by
  classical
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  exact ⟨tens 1 O, tens 1 U, fun _ _ => (abs_mul_le (abs_ite_le le_rfl) (hO _ _)).trans (by simp),
    by simpa using (HasTwoPartyFactorization.one (A := C) (B := D) le_rfl).tens hU, by simp [tens_mul_tens]⟩

lemma digits (h : Through b s W Z) {n : ℕ} (hn : b < 2 ^ n) : Gen H (n ^ 3) (Through 1 s W) Z := by
  obtain ⟨O, U, hO, ⟨α, β, h1, h2, h3⟩, rfl⟩ := h
  choose o o1 o2 using fun i j => exists_digits n _ ((hO i j).trans_lt hn)
  choose f f1 f2 using fun t i j => exists_digits n _ ((h1 t i j).trans_lt hn)
  choose g g1 g2 using fun t i j => exists_digits n _ ((h2 t i j).trans_lt hn)
  let O' (d : Fin n) : Arr A' B' X' Y' ℤ := .of fun i j => o i j d
  let U' (d : Fin n × Fin n) : Arr X Y A B ℤ := .of fun i j => ∑ t, f t i.1 j.1 d.1 * g t i.2 j.2 d.2
  have eO : O = ∑ d, (2 ^ d.1 : ℤ) • O' d := by ext i j; simp [O', Matrix.sum_apply, ← o2]
  have eU : U = ∑ d, (2 ^ d.1.1 * 2 ^ d.2.1 : ℤ) • U' d := by
    ext i j
    simp only [U', Matrix.sum_apply, h3, Matrix.smul_apply, of_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr! 1 with t
    simp only [f2, g2, Finset.sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm]
  convert Gen.sum (H := H) (P := Through 1 s W)
    (fun d : Fin n × Fin n × Fin n => 2 ^ d.1.1 * (2 ^ d.2.1.1 * 2 ^ d.2.2.1))
    (fun d => O' d.1 * W * U' d.2) fun d => ⟨O' d.1, U' d.2, fun _ _ => o1 _ _ _,
      .intro (fun t i j => f t i j d.2.1) (fun t i j => g t i j d.2.2) (by simp)
        (fun _ _ _ => f1 _ _ _ _) (fun _ _ _ => g1 _ _ _ _) fun _ _ => rfl, rfl⟩ using 1
  · simp; ring
  rw [eO, Matrix.sum_mul, Matrix.sum_mul, Fintype.sum_prod_type, eU]
  simp only [Matrix.smul_mul]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]

end Through

lemma net_of_funnel [Nonempty A] [Nonempty B] [Nonempty Y'] {O : Arr A B X' Y' ℤ}
    {U : Arr X Y A B ℤ} (hO : Bdd b O) (hU : HasTwoPartyFactorization b s U) (h0 : 0 < s) (hA : card A ≤ b)
    (hB : card B ≤ b) (hs : s ≤ b) (hY : card Y' ≤ b)
    (hy : log (card A) + log (card B) + ρ * log s ≤ y) : Net 1 ρ 0 (b ^ 5) y (O * U) := by
  classical
  have hb : 1 ≤ b := le_trans (by exact_mod_cast h0) hs
  refine ⟨card A, card B, s, card (Y' × B), Fintype.card_pos, Fintype.card_pos, h0, Fintype.card_pos,
    ?_, .intro hU (.intro (fun (t : Y' × B) i j => O (i, t.1) (j, t.2))
      (fun t i j => if t = (i, j) then 1 else 0) rfl (fun _ _ _ => hO _ _)
      (fun _ _ _ => abs_ite_le hb) (U := O) (by simp)) rfl rfl rfl |> fun h =>
        Ladder.mono h (le_self_pow₀ hb (by simp)), by simpa using hy⟩
  rw [Fintype.card_prod, Nat.cast_mul, show b ^ 5 = b * b * b * (b * b) by ring]
  gcongr

lemma narrow {O : Matrix J (A × B) ℤ} {U : Arr X Y A B ℤ} (hO : Bdd b O) (hU : HasTwoPartyFactorization 1 s U)
    (hb : 0 ≤ b) (hB : card B ≤ c) : ∃ (O' : Matrix J ((A × Fin s) × Y) ℤ)
    (U' : Arr X Y (A × Fin s) Y ℤ),
    Bdd (b * c) O' ∧ HasTwoPartyFactorization 1 1 U' ∧ O * U = O' * U' := by
  classical
  obtain ⟨f, g, hf, hg, e⟩ := hU
  refine ⟨.of fun i j => ∑ z, O i (j.1.1, z) * g j.1.2 z j.2,
    .of fun i j => f i.1.2 i.1.1 j.1 * if i.2 = j.2 then 1 else 0,
    fun _ _ => abs_sum_le_card (fun _ => (abs_mul_le (hO _ _) (hg _ _ _)).trans (by simp)) hb hB,
    .intro (fun (_ : Unit) i j => f i.2 i.1 j) (fun _ i j => if i = j then 1 else 0) rfl
      (fun _ _ _ => hf _ _ _) (fun _ _ _ => abs_ite_le le_rfl) (by simp), ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, e, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  congr! 1 with a
  rw [Finset.sum_comm]
  congr! 2; ring

lemma rung_submatrix_swap {U : Arr X Y A B ℤ} (h : HasTwoPartyFactorization b s U) : HasTwoPartyFactorization b s (U.submatrix .swap .swap) := by
  obtain ⟨f, g, hf, hg, e⟩ := h
  exact ⟨g, f, hg, hf, fun _ _ => by simp [e, mul_comm]⟩

lemma narrow' {O : Matrix J (A × B) ℤ} {U : Arr X Y A B ℤ} (hO : Bdd b O) (hU : HasTwoPartyFactorization 1 s U)
    (hb : 0 ≤ b) (hA : card A ≤ c) : ∃ (O' : Matrix J (X × B × Fin s) ℤ)
    (U' : Arr X Y X (B × Fin s) ℤ),
    Bdd (b * c) O' ∧ HasTwoPartyFactorization 1 1 U' ∧ O * U = O' * U' := by
  obtain ⟨O', U', h1, h2, e⟩ := narrow (O := O.submatrix id .swap) (fun _ _ => hO _ _) (rung_submatrix_swap hU) hb hA
  refine ⟨O'.submatrix id .swap, _, fun _ _ => h1 _ _, rung_submatrix_swap h2, ?_⟩
  refine .trans ?_ (submatrix_mul_equiv O' U' id (.prodComm _ _) Prod.swap).symm
  rw [← e]
  exact (congrArg (·.submatrix id Prod.swap) (submatrix_mul_equiv O U id (.prodComm _ _) Prod.swap)).symm

end GaussianFoundations.Cost.Batch
end

-- CostComplexityMeasures/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter Matrix

structure Coeffs (K A : Type) [Field K] [Ring A] where
  U : Ultrafilter ℕ
  N : ℕ → ℕ
  tendsto : Tendsto N U atTop
  I : ℕ → Type
  [fin : ∀ n, Fintype (I n)]
  [dec : ∀ n, DecidableEq (I n)]
  card : ∃ L : ℕ, ∀ᶠ n in U, 1 ≤ Fintype.card (I n) ∧ Fintype.card (I n) ≤ N n ^ L
  val : A → ∀ n, Matrix (I n) (I n) K
  val_one : ∀ᶠ n in U, val 1 n = 1
  val_add : ∀ a b, ∀ᶠ n in U, val (a + b) n = val a n + val b n
  val_mul : ∀ a b, ∀ᶠ n in U, val (a * b) n = val a n * val b n

instance fgx446_1 : FoundationFieldType (@Coeffs.fin) := @Coeffs.fin
instance fgx446_2 : FoundationFieldType (@Coeffs.dec) := @Coeffs.dec

variable {K A : Type} [Field K] [Ring A]

def Coeffs.Small (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) (a : A) (b : ℝ) : Prop :=
  ∀ b' > b, ∀ᶠ n in Φ.U, ∀ i j, v (Φ.val a n i j) ≤ Real.exp (b' * Φ.N n)

def Coeffs.Bounded (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) : Prop := ∀ a, ∃ b, Φ.Small v a b

structure Coeffs.Covers (Φ : Coeffs K A) {P : Type} [Fintype P] (v : P → AbsoluteValue K ℝ) :
    Prop where
  nonempty : Nonempty P
  bounded : ∀ p, Φ.Bounded (v p)
  integral : ∃ O : Subring K, (∀ x ∈ O, x ≠ 0 → 1 ≤ ∏ p, v p x) ∧
    ∀ a, ∀ᶠ n in Φ.U, ∀ i j, Φ.val a n i j ∈ O

variable (K) in
open Classical in
def zero : AbsoluteValue K ℝ := AbsoluteValue.trivial

section Gates
variable {s : Type} [DecidableEq s]

abbrev State (s : Type) := (s → Bool) × (s → Bool)

def swapPerm (Z : Finset s) : Equiv.Perm (State s) :=
  Function.Involutive.toPerm
    (fun x => (fun i => if i ∈ Z then x.2 i else x.1 i, fun i => if i ∈ Z then x.1 i else x.2 i))
    (fun x => by ext i <;> by_cases h : i ∈ Z <;> simp [h])

variable (s) in
def Gam : Subgroup (Equiv.Perm (State s)) :=
  Subgroup.closure ({γ | ∃ g h : Equiv.Perm (s → Bool), γ = g.prodCongr h} ∪ Set.range swapPerm)

def loc (g h : Equiv.Perm (s → Bool)) : Gam s :=
  ⟨g.prodCongr h, Subgroup.subset_closure (.inl ⟨g, h, rfl⟩)⟩

def swap (Z : Finset s) : Gam s := ⟨swapPerm Z, Subgroup.subset_closure (.inr ⟨Z, rfl⟩)⟩

variable (A s) in
abbrev Lam := MonoidAlgebra A (Gam s × Multiplicative ℝ)

def term (a : A) (γ : Gam s) (e : ℝ) : Lam A s := MonoidAlgebra.single (γ, .ofAdd e) a

variable (A s) in
def shift (e : ℝ) : Lam A s := term 1 1 e

variable (s) in
def Coeffs.int (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) (ε : ℝ) : Subring (Lam A s) :=
  Subring.closure {x | ∃ a γ e, Φ.Small v a (e / ε) ∧ x = term a γ e}

variable (s) in
def Coeffs.intLoc (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) (ε : ℝ) : Subring (Lam A s) :=
  Subring.closure {x | ∃ a g h e, Φ.Small v a (e / ε) ∧ x = term a (loc g h) e}

variable (A) in
def mergeRow (Z : Finset s) (a : ℝ) : Matrix Unit Bool (Lam A s) :=
  .of fun _ b => if b then term 1 (swap Z) a else 1

end Gates

abbrev MatFun (Λ : Type) := ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → ℝ

structure IsComplexityMeasure {s : Type} [DecidableEq s] (O O' : Subring (Lam A s)) (c : MatFun (Lam A s)) :
    Prop where
  nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) : 0 ≤ c m
  one : c (1 : Matrix Unit Unit (Lam A s)) ≤ 1
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι (Lam A s))
    (m : Matrix ι κ (Lam A s)) : (∀ i j, f i j ∈ O) → c (f * m) ≤ c m
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ (Lam A s))
    (a : Matrix κ κ' (Lam A s)) : (∀ i j, a i j ∈ O') → c (m * a) ≤ c m
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (x : Matrix ι κ' (Lam A s)) (b : Matrix ι' κ' (Lam A s)) :
    c (fromBlocks a 0 0 b) ≤ c (fromBlocks a x 0 b)
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (b : Matrix ι' κ' (Lam A s)) : c (fromBlocks a 0 0 b) ≤ c a + c b
  unit {ι κ : Type} [Fintype ι] [Fintype κ] (z : Matrix ι κ (Lam A s)) : 0 < c z →
    1 + c z ≤ c (fromBlocks (1 : Matrix Unit Unit (Lam A s)) 0 0 z)
  smul {ι κ : Type} [Fintype ι] [Fintype κ] (e : ℝ) (m : Matrix ι κ (Lam A s)) :
    c (shift A s e • m) = Real.exp (-e) * c m
  copies {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (r : ℕ) (hr : 0 < r)
    (a : Matrix ι κ (Lam A s)) (z : Matrix ι' κ' (Lam A s)) :
    c (fromBlocks (blockDiagonal fun _ : Fin r => shift A s (Real.log r) • a) 0 0 z) =
      c (fromBlocks a 0 0 z)

variable (K) in
structure ComplexityMeasureFamily where
  cost {A : Type} [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s] (j : ℕ)
    (v : AbsoluteValue K ℝ) (ε : ℝ) : MatFun (Lam A s)
  isComplexityMeasure₂Cost {A : Type} [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s] (j : ℕ)
    (v : AbsoluteValue K ℝ) (ε : ℝ) : Φ.Bounded v → 0 < ε →
    IsComplexityMeasure (Φ.int s v ε) (Φ.intLoc s v ε) (cost Φ s j v ε)
  product {A : Type} [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s] (j : ℕ)
    {P : Type} [Fintype P] (v : P → AbsoluteValue K ℝ) (ε : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (m : Matrix ι κ (Lam A s)) : Φ.Covers v → 0 < ε →
    Fintype.card P * cost Φ s j (zero K) 1 m ≤ ∑ p, cost Φ s j (v p) ε m
  compare {A : Type} [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s] (j : ℕ)
    (v : AbsoluteValue K ℝ) (ε : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (m : Matrix ι κ (Lam A s)) (b : ι → ℝ) : Φ.Bounded v → 0 < ε → (∀ i, 0 ≤ b i) →
    (∀ i k, m i k ∈ AddSubgroup.closure {x | ∃ a γ e, Φ.Small v a (b i) ∧ x = term a γ e}) →
    cost Φ s j v ε m ≤ cost Φ s j (zero K) 1 (.of fun i k => shift A s (-(ε * b i)) * m i k)
  same {A A' : Type} [Ring A] [Ring A'] (Φ : Coeffs K A) (Φ' : Coeffs K A') {s s' : Type}
    [Fintype s] [DecidableEq s] [Fintype s'] [DecidableEq s'] (j j' : ℕ) (Z : Finset s)
    (Z' : Finset s') {n : Type} [Fintype n] [DecidableEq n] (a : n → ℝ) :
    Φ.U = Φ'.U → Φ.N = Φ'.N → Z.card * 4 ^ j' = Z'.card * 4 ^ j →
    cost Φ s j (zero K) 1 (blockDiagonal fun i => mergeRow A Z (a i)) ≤
      cost Φ' s' j' (zero K) 1 (blockDiagonal fun i => mergeRow A' Z' (a i))
  upper : ∃ C : ℝ, ∀ {A : Type} [Ring A] (Φ : Coeffs K A) (j : ℕ) (a : ℝ), 0 ≤ a →
    cost Φ Unit j (zero K) 1 (mergeRow A {()} a) ≤ 1 + C / 2 ^ j * Real.exp (-(2 ^ j * a))
  lower : ∀ {A : Type} [Ring A] (Φ : Coeffs K A), ∃ (L n : ℕ) (γ : Fin n → Gam (Fin L)),
    1 < cost Φ (Fin L) 0 (zero K) 1 (.of fun (_ : Unit) i => term 1 (γ i) 0)

end GaussianFoundations.Cost
end
end

-- Cube/Height/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology

abbrev RealShiftAlgebra (R : Type) [Ring R] := AddMonoidAlgebra R ℝ

def sh (R : Type) [Ring R] (e : ℝ) : RealShiftAlgebra R := AddMonoidAlgebra.single e 1

abbrev ConstFun (J Λ : Type) := ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → (κ → J) → ℝ

variable {R J : Type} [Ring R]

structure IsLength (O : Subring (RealShiftAlgebra R)) (ρ : ConstFun J R) (ℓ : ConstFun J (RealShiftAlgebra R)) : Prop where
  sh_mem (e : ℝ) : 0 ≤ e → sh R e ∈ O
  bounded (x : RealShiftAlgebra R) : ∃ e, sh R e * x ∈ O
  nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (RealShiftAlgebra R)) (C : κ → J) : 0 ≤ ℓ m C
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (a : Matrix ι' ι (RealShiftAlgebra R))
    (m : Matrix ι κ (RealShiftAlgebra R)) (C : κ → J) : (∀ i j, a i j ∈ O) → ℓ (a * m) C ≤ ℓ m C
  submod {ι ι' ι'' κ : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ]
    (m : Matrix ι κ (RealShiftAlgebra R)) (m' : Matrix ι' κ (RealShiftAlgebra R)) (n : Matrix ι'' κ (RealShiftAlgebra R)) (C : κ → J) :
    ℓ (fromRows m (fromRows m' n)) C + ℓ n C ≤ ℓ (fromRows m n) C + ℓ (fromRows m' n) C
  right {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (m : Matrix ι κ (RealShiftAlgebra R)) (n : Matrix ι' κ (RealShiftAlgebra R)) (a : Matrix κ κ' (RealShiftAlgebra R)) (C : κ → J)
    (C' : κ' → J) : (∀ k k', a k k' = 0 ∨ C k = C' k' ∧ ∃ e, 0 ≤ e ∧ a k k' = sh R e) →
    ℓ (fromRows (m * a) (n * a)) C' - ℓ (n * a) C' ≤ ℓ (fromRows m n) C - ℓ n C
  steep {κ : Type} [Fintype κ] [DecidableEq κ] (C : κ → J) (b : ℝ) : 0 ≤ b →
    ℓ (sh R (-b) • (1 : Matrix κ κ (RealShiftAlgebra R))) C = b * ρ (1 : Matrix κ κ R) C
  slope {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (C : κ → J) :
    Tendsto (fun b : ℝ => ℓ (f.map (AddMonoidAlgebra.single (-b))) C / b) atTop (𝓝 (ρ f C))

structure Lengths {P : Type} [Fintype P] (O : Option P → Subring (RealShiftAlgebra R)) (ρ : ConstFun J R) where
  ℓ : Option P → ConstFun J (RealShiftAlgebra R)
  isLength (p : Option P) : IsLength (O p) ρ (ℓ p)
  linear {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (C : κ → J) (b : ℝ) : 0 ≤ b →
    ℓ none (f.map (AddMonoidAlgebra.single (-b))) C = b * ρ f C
  defect {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (RealShiftAlgebra R)) (C : κ → J) :
    ∑ p, (ℓ none m C - ℓ (some p) m C) ≤ 0

end GaussianFoundations.Cube
end
end

