import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Twisted03
-- SPDX-License-Identifier: Apache-2.0

/- Source module RedTeamAHeckeMomentShadow.ShiftEstimate. -/
namespace SignedDelta
/-! The normalized row sum after interpolation gains seven powers of the row length. -/

namespace HeckeShadow.Rankin

open Complex Filter Polynomial Finset
open scoped UpperHalfPlane

noncomputable section

def domain : Set ℂ := {s | -(9/4) < s.re ∧ s.re < 7}
theorem domain_open : IsOpen domain :=
  (isOpen_lt (continuous_const (y := -(9/4:ℝ))) continuous_re).inter
    (isOpen_lt continuous_re (continuous_const (y := (7:ℝ))))

theorem base_bound {z : ℍ} (hz : z ∈ ModularGroup.fd) {r : Row} (hr : 1 ≤ ‖r‖)
    {s : ℂ} (hs : s ∈ domain) :
    ‖(base z r:ℂ)^(-s)‖ ≤ ‖r‖^(9/2:ℝ) * (4*Y z)^7 := by
  have hy := Y_one hz
  rw [norm_cpow_eq_rpow_re_of_pos (by unfold base; positivity),base,neg_re,
    Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ 4*Y z),
    div_inv_eq_mul,← Real.rpow_natCast_mul (norm_nonneg r)]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr ?_) ?_ (by positivity) (by positivity)
  · norm_num
    linarith [hs.1]
  · simpa only [Real.rpow_natCast] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 4*Y z)
        (by norm_num; linarith [hs.2] : s.re ≤ ((7:ℕ):ℝ)))

theorem kernel_approx {z : ℍ} (hz : z ∈ ModularGroup.fd) {r h : Row}
    {D : ℝ} (hD : 0 < D) (hr : 1 ≤ ‖r‖) (hr' : 2*D ≤ ‖r‖)
    {s : ℂ} (hs : s ∈ domain) :
    ∃ P : ℂ[X], P.natDegree ≤ 12 ∧ ∀ j : ℤ, ‖j • h‖ ≤ D →
      ‖K z s (r - j • h) - eval (j:ℂ) P‖ ≤
        (4^7 * (200*D)^7) * ‖jet s‖ * Y z ^ 21 * ‖r‖^(-(5/2):ℝ) := by
  have hy := Y_one hz
  have hp : 0 < ‖r‖ := by linarith
  have hu : 1 ≤ u z r r := by
    simpa using (u_min hz hp (w := 0) (by simp))
  let R := 100 * D * Y z ^ 2 / ‖r‖
  obtain ⟨P,hd,hp'⟩ := power_approx (s := s) (by linarith [hs.1]) hu
    (R := R) (by unfold R; positivity)
  refine ⟨C ((base z r:ℂ)^(-s)) * (P.comp (quad z r h)),?_,?_⟩
  · refine (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_comp]
    exact Nat.mul_le_mul hd (quad_deg z r h)
  intro j hj
  have h2 : 2*‖j • h‖ ≤ ‖r‖ := by linarith
  have hv := u_min hz hp h2
  have ht := hp' _ hv (u_move hz hp h2 hj)
  rw [K_scaled hz hp hv,eval_mul,eval_C,eval_comp,quad_eval,← mul_sub,norm_mul]
  refine (mul_le_mul (base_bound hz hr hs) ht (norm_nonneg _) (by positivity)).trans_eq ?_
  have he : ‖r‖^(-(5/2):ℝ) = ‖r‖^(9/2:ℝ) / ‖r‖^7 := by
    rw [← Real.rpow_sub_natCast hp.ne']
    norm_num
  rw [he]
  unfold R
  ring

variable {Q : ℕ} [NeZero Q]

theorem diff_bound {k : Row → ℂ} {r h : Row} {P : ℂ[X]} {B : ℝ}
    (hp : P.natDegree ≤ 12) (h0 : ‖k r - eval 0 P‖ ≤ B)
    (hi : ∀ i, ‖k (r - node Q i • h) - eval (node Q i:ℂ) P‖ ≤ B) :
    ‖diff Q k r h‖ ≤ (1 + ∑ i, ‖c Q i‖)*B := by
  have he : diff Q k r h = (k r - eval 0 P) -
      ∑ i, c Q i * (k (r - node Q i • h) - eval (node Q i:ℂ) P) := by
    simp only [diff,node_formula Q P hp,mul_sub,sum_sub_distrib]
    abel
  rw [he,add_mul,one_mul,sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add h0 ((norm_sum_le _ _).trans ?_))
  exact sum_le_sum (fun i _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hi _) (norm_nonneg _))

theorem diff_tail (Q : ℕ) [NeZero Q] (h : Row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : Row in cofinite, ∀ z ∈ ModularGroup.fd, ∀ s ∈ domain,
      ‖diff Q (K z s) r h‖ ≤ C * ‖jet s‖ * Y z ^ 21 * ‖r‖^(-(5/2):ℝ) := by
  obtain ⟨M,hM⟩ := (Set.finite_range fun i => ‖node Q i • h‖).bddAbove
  let D := |M|+1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(1+∑ i, ‖c Q i‖) * (4^7*(200*D)^7), by positivity,?_⟩
  filter_upwards [row_big.eventually (eventually_ge_atTop 1),
    row_big.eventually (eventually_ge_atTop (2*D))] with r hr hr'
  intro z hz s hs
  obtain ⟨P,hp,hk⟩ := kernel_approx (h := h) hz hD hr hr' hs
  have h0 := hk 0 (by simpa using hD.le)
  simp only [zero_smul,sub_zero,Int.cast_zero] at h0
  have hi (i : Index) := hk (node Q i)
    ((hM (Set.mem_range_self i)).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
  exact (diff_bound hp h0 hi).trans_eq (by ring)

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.KernelMajorant. -/
namespace SignedDelta
/-! A summable majorant for the corrected kernel, valid on the whole lattice. -/

namespace HeckeShadow.Rankin

open Complex Filter Finset
open scoped UpperHalfPlane

noncomputable section

def crude (r : Row) := (8*‖r‖^2 + 1)^7

theorem K_bound {z : ℍ} (hz : z ∈ ModularGroup.fd) (r : Row) {s : ℂ} (hs : s ∈ domain) :
    ‖K z s r‖ ≤ crude r * Y z ^ 21 := by
  have hy := Y_one hz
  by_cases hr : r = 0
  · simp only [K,hr,↓reduceIte,norm_zero]
    unfold crude
    positivity
  have hN := row_one hr
  have hp := DeltaRankin.qpos z hr
  have h1 : DeltaRankin.Q z r ≤ (8*‖r‖^2 + 1)*Y z := by
    change ‖Z z r‖^2 / z.im ≤ _
    rw [div_le_iff₀ z.im_pos]
    refine (pow_le_pow_left₀ (norm_nonneg _) (Z_le hz r) 2).trans ?_
    unfold Y
    nlinarith [sq_nonneg z.im]
  have h2 : (DeltaRankin.Q z r)⁻¹ ≤ (8*‖r‖^2 + 1)*Y z := by
    refine le_trans ?_ (le_mul_of_one_le_left (by linarith : 0 ≤ Y z)
      (by nlinarith [sq_nonneg ‖r‖] : 1 ≤ 8*‖r‖^2+1))
    rw [inv_le_iff_one_le_mul₀ hp,mul_comm (Y z)]
    change 1 ≤ ‖Z z r‖^2 / z.im * Y z
    have he : ‖Z z r‖^2 / z.im * Y z = 2*‖Z z r‖^2 := by
      unfold Y
      field_simp
    rw [he]
    nlinarith [Z_lb hz r]
  rw [K,ite_eq_right hr,one_div,← cpow_neg,norm_cpow_eq_rpow_re_of_pos hp,neg_re]
  have he : (8*‖r‖^2 + 1)^7 * Y z^7 ≤ crude r * Y z^21 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide : 7 ≤ 21)) (by positivity)
  refine le_trans ?_ he
  rw [← mul_pow]
  rcases le_total 1 (DeltaRankin.Q z r) with h|h
  · refine le_trans ?_ (pow_le_pow_left₀ hp.le h1 7)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num; linarith [hs.1])
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h2 7)
    rw [Real.rpow_neg hp.le,← Real.inv_rpow hp.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hp).mpr h) (by norm_num; linarith [hs.2])

def cost (Q : ℕ) (r h : Row) := crude r + ∑ i, ‖c Q i‖ * crude (r - node Q i • h)

theorem diff_crude (Q : ℕ) {z : ℍ} (hz : z ∈ ModularGroup.fd) (r h : Row)
    {s : ℂ} (hs : s ∈ domain) :
    ‖diff Q (K z s) r h‖ ≤ cost Q r h * Y z ^ 21 := by
  rw [diff,cost,add_mul,sum_mul]
  refine norm_sub_le_of_le (K_bound hz r hs) ((norm_sum_le _ _).trans ?_)
  exact sum_le_sum (fun i _ => by rw [norm_mul,mul_assoc]
                                  exact mul_le_mul_of_nonneg_left (K_bound hz _ hs) (norm_nonneg _))

theorem diff_majorant (Q : ℕ) [NeZero Q] (h : Row) :
    ∃ b : Row → ℝ, Summable b ∧ (∀ r, 0 ≤ b r) ∧
      ∀ r, ∀ z ∈ ModularGroup.fd, ∀ s ∈ domain,
        ‖diff Q (K z s) r h‖ ≤ (1+‖jet s‖) * Y z^21 * b r := by
  classical
  obtain ⟨C,hC,ht⟩ := diff_tail Q h
  let good (r : Row) := ∀ z ∈ ModularGroup.fd, ∀ s ∈ domain,
    ‖diff Q (K z s) r h‖ ≤ C * ‖jet s‖ * Y z ^ 21 * ‖r‖^(-(5/2):ℝ)
  let b := fun r : Row => if good r then C * ‖r‖^(-(5/2):ℝ) else cost Q r h
  have hb (r) : 0 ≤ b r := by
    unfold b
    split
    · positivity
    · unfold cost crude; positivity
  refine ⟨b,(row_sum.mul_left C).congr_cofinite ?_,hb,fun r z hz s hs => ?_⟩
  · filter_upwards [ht] with r hr
    exact (ite_eq_left hr).symm
  · have hy := Y_one hz
    have h1 : 1 ≤ 1+‖jet s‖ := le_add_of_nonneg_right (norm_nonneg _)
    by_cases hr : good r
    · unfold b
      rw [ite_eq_left hr]
      refine (hr z hz s hs).trans ?_
      calc
        _ = ‖jet s‖ * Y z ^ 21 * (C * ‖r‖^(-(5/2):ℝ)) := by ring
        _ ≤ _ := by gcongr; linarith
    · refine (diff_crude Q hz r h hs).trans ?_
      have hc : cost Q r h = b r := (ite_eq_right hr).symm
      rw [hc,mul_comm,mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (by positivity) (hb _)) h1

theorem regular_majorant (Q : ℕ) [NeZero Q] :
    ∃ b : Row → ℝ, Summable b ∧ (∀ r, 0 ≤ b r) ∧
      ∀ r, ∀ z ∈ ModularGroup.fd, ∀ s ∈ domain,
        ‖regularK Q (K z s) r‖ ≤ (1+‖jet s‖) * Y z ^ 21 * b r := by
  choose b hb hp hd using fun v : Cells Q => diff_majorant Q (offset v)
  refine ⟨fun r => ∑ v, b v r,summable_sum (fun v _ => hb v),
    fun r => sum_nonneg (fun v _ => hp v r),fun r z hz s hs => ?_⟩
  rw [regularK,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun v _ => hd v r z hz s hs))

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.IntegralHolomorphic. -/
namespace SignedDelta
/-! A Cauchy estimate permits differentiation under a locally dominated complex integral. -/

namespace HeckeShadow.Rankin
open MeasureTheory Filter Complex Metric
open scoped Topology

noncomputable section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integral_holo {F : ℂ → α → ℂ} {s : ℂ} {U : Set ℂ} (hU : IsOpen U) (hs : s ∈ U)
    (hmeas : ∀ w, AEStronglyMeasurable (F w) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun w => F w x) U)
    {B : α → ℝ} (hB : Integrable B μ)
    (hb : ∀ᵐ x ∂μ, ∀ w ∈ U, ‖F w x‖ ≤ B x) :
    DifferentiableAt ℂ (fun w => ∫ x, F w x ∂μ) s := by
  let g := fun w x => deriv (fun t => F t x) w
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hs)
  have hδ := half_pos hε
  have hcl (w : ℂ) (hw : w ∈ ball s (ε/2)) : closedBall w (ε/2) ⊆ U := by
    intro v hv
    apply he
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hv
    linarith [dist_triangle v w s]
  have hmeas' : AEStronglyMeasurable (g s) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
      (f := fun t x => t⁻¹ • (F (s+t) x - F s x))
      (fun t => ((hmeas _).sub (hmeas _)).const_smul t⁻¹) ?_
    filter_upwards [hd] with x hx
    exact (hx.differentiableAt (hU.mem_nhds hs)).hasDerivAt.tendsto_slope_zero
  have hi : Integrable (F s) μ := hB.mono' (hmeas s) (hb.mono (fun _ h => h _ hs))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := g) (ball_mem_nhds s hδ)
    (.of_forall hmeas) hi hmeas' ?_ (hB.div_const (ε/2)) ?_).2.differentiableAt
  · filter_upwards [hd,hb] with x hx hb'
    intro w hw
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hδ (hx.diffContOnCl_ball (hcl w hw)) ?_
    exact fun v hv => hb' v (hcl w hw (sphere_subset_closedBall hv))
  · filter_upwards [hd] with x hx
    intro w hw
    exact (hx.differentiableAt (hU.mem_nhds (hcl w hw (mem_closedBall_self hδ.le)))).hasDerivAt

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.LatticeHolo. -/
namespace SignedDelta
/-! Holomorphy of the corrected twisted lattice integral on a strip meeting a trivial zeta zero. -/

namespace HeckeShadow.Rankin

open Complex Filter MeasureTheory DRMeasure
open UpperHalfPlane hiding I
open scoped UpperHalfPlane MatrixGroups ModularForm Topology

noncomputable section

theorem K_differentiable (z : ℍ) (r : Row) : Differentiable ℂ (fun s => K z s r) := by
  by_cases hr : r = 0
  · simp only [K,hr,↓reduceIte]; exact differentiable_const _
  simp only [K,hr,↓reduceIte,one_div,← cpow_neg]
  exact differentiable_neg.const_cpow (.inl (ofReal_ne_zero.mpr (DeltaRankin.qpos z hr).ne'))

theorem K_continuous (s : ℂ) (r : Row) : Continuous (fun z => K z s r) := by
  by_cases hr : r = 0
  · simp only [K,hr,↓reduceIte]; exact continuous_const
  simp only [K,hr,↓reduceIte,one_div,← cpow_neg]
  have h : Continuous (fun z : ℍ => (DeltaRankin.Q z r:ℂ)) := by
    unfold DeltaRankin.Q
    fun_prop (disch := exact fun z => z.im_ne_zero)
  exact h.cpow continuous_const (fun z => ofReal_mem_slitPlane.mpr (DeltaRankin.qpos z hr))

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (f : CuspForm 𝒮ℒ 12)

theorem V_continuous (r : Row) : Continuous (V χ f r) := by
  have h (x : ℝ) : Continuous (slash f r x) :=
    (ModularFormClass.holo (CuspForm.translate f (U r x))).continuous
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_const.mul
    (petersson_continuous _ (ModularFormClass.holo f).continuous (h _)))

def summand (r : Row) (s : ℂ) (z : ℍ) := V χ f r z * regularK Q (K z s) r
def kernel (s : ℂ) (z : ℍ) := ∑' r, summand χ f r s z
def integral (s : ℂ) := ∫ z in ModularGroup.fdo, kernel χ f s z

theorem summand_cont (s : ℂ) (r : Row) : Continuous (summand χ f r s) := by
  unfold summand regularK diff
  exact (V_continuous χ f r).mul (continuous_finsetSum _ (fun v _ =>
    (K_continuous s r).sub (continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (K_continuous s _)))))

theorem summand_diff (z : ℍ) (r : Row) :
    Differentiable ℂ (fun s => summand χ f r s z) := by
  unfold summand regularK diff
  exact (differentiable_const _).mul (Differentiable.fun_sum (fun v _ =>
    (K_differentiable z r).sub (Differentiable.fun_sum (fun i _ =>
      (differentiable_const _).mul (K_differentiable z _)))))

theorem kernel_meas (s : ℂ) : Measurable (kernel χ f s) :=
  Measurable.tsum (fun r => (summand_cont χ f s r).measurable)

theorem integral_diff (s : ℂ) (hs : s ∈ domain) : DifferentiableAt ℂ (integral χ f) s := by
  let B := ‖jet s‖ + 1
  let U := domain ∩ {w | ‖jet w‖ < B}
  have hu : IsOpen U := domain_open.inter (isOpen_lt jet_cont.norm continuous_const)
  have hsu : s ∈ U := ⟨hs,lt_add_one ‖jet s‖⟩
  obtain ⟨a,C,ha,hC,hv⟩ := V_decay χ f
  obtain ⟨b,hb,hb0,hk⟩ := regular_majorant Q
  let g := fun z : ℍ => C * Real.exp (-a*z.im) * ((1+B) * Y z ^ 21)
  have hbound (z : ℍ) (hz : z ∈ ModularGroup.fd) (r : Row) (w : ℂ) (hw : w ∈ U) :
      ‖summand χ f r w z‖ ≤ g z * b r := by
    rw [summand,norm_mul]
    refine (mul_le_mul (hv r z) (hk r z hz w hw.1) (norm_nonneg _) (by positivity)).trans ?_
    unfold g
    rw [mul_assoc (C * _)]
    have hy := Y_one hz
    gcongr
    · exact hb0 r
    · exact le_of_lt hw.2
  have hint : IntegrableOn (fun z => g z * (∑' r, b r)) ModularGroup.fdo := by
    have hi := (fd_estimate ha (t := (21:ℕ)) (by norm_num)).integrable.const_mul
      (C * (1+B) * 2^21 * (∑' r, b r))
    refine hi.congr (.of_forall (fun z => ?_))
    simp only [g,Y,Real.rpow_natCast]
    ring
  refine integral_holo (F := kernel χ f) hu hsu
    (fun w => (kernel_meas χ f w).aestronglyMeasurable) ?_ hint ?_
  · filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz
    exact differentiableOn_tsum_of_summable_norm (hb.mul_left (g z))
      (fun r => (summand_diff χ f z r).differentiableOn) hu
      (hbound z (ModularGroup.fdo_subset_fd hz))
  · filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz
    exact fun w hw => tsum_of_norm_bounded (hb.hasSum.mul_left (g z))
      (fun r => hbound z (ModularGroup.fdo_subset_fd hz) r w hw)

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RankinContinuation. -/
namespace SignedDelta
/-! Continuation of the full twisted Rankin product. -/

namespace HeckeShadow.Rankin
open Complex MeasureTheory
open scoped UpperHalfPlane Real

noncomputable section

theorem M_ne {s : ℂ} (hs : 0 < (s+11).re) : DeltaRankin.M s ≠ 0 := by
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl hp))
    (Gamma_ne_zero_of_re_pos hs)) (inv_ne_zero (cpow_ne_zero_iff.mpr (.inl (by norm_num))))

theorem M_diff {s : ℂ} (hs : 0 < (s+11).re) : DifferentiableAt ℂ DeltaRankin.M s := by
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h : ∀ n : ℕ, s+11 ≠ -↑n := by
    intro n hn
    rw [hn] at hs
    simp at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (((differentiableAt_id.add_const (11:ℂ)).neg.const_cpow (.inl hp)).mul
    ((differentiableAt_Gamma (s+11) h).comp s (differentiableAt_id.add_const _))).mul
    (((differentiableAt_id.add_const _).const_cpow (.inl (by norm_num : (4:ℂ)≠0))).inv
      (cpow_ne_zero_iff.mpr (.inl (by norm_num))))

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

def L (s : ℂ) := integral χ CuspForm.discriminant s /
    ((Fintype.card (Cells Q):ℂ) * (2 * DeltaRankin.M s))

theorem cardinal_ne : (Fintype.card (Cells Q):ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem L_diff {s : ℂ} (hs : s ∈ domain) : DifferentiableAt ℂ (L χ) s := by
  have h : 0 < (s+11).re := by norm_num; linarith [hs.1]
  exact (integral_diff χ CuspForm.discriminant s hs).div
    ((M_diff h).const_mul (2:ℂ) |>.const_mul _) (mul_ne_zero cardinal_ne (mul_ne_zero two_ne_zero (M_ne h)))

theorem L_eq_R [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    L χ s = R χ s := by
  have h : 0 < (s+11).re := by norm_num; linarith
  have he (z : ℍ) : kernel χ CuspForm.discriminant s z =
      (Fintype.card (Cells Q):ℂ) * ∑' r, V χ CuspForm.discriminant r z * K z s r :=
    regular_eq χ _ hχ z (K_sum z hs)
  unfold L integral
  simp_rw [he,integral_const_mul,lattice_integral χ hs]
  rw [div_eq_iff (mul_ne_zero cardinal_ne (mul_ne_zero two_ne_zero (M_ne h)))]
  ring

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RankinLocal. -/
namespace SignedDelta
-- Uses the verified recurrence and generating function from DeltaRankin.

/-! The Euler factor of the twisted square, with no unramified-prime restriction. -/

namespace HeckeShadow.Rankin

open Complex MordellHecke ShimuraPos
open HeckeShadow.Twist (char)
open HeckeShadow.Linear (beta norm_beta)
open scoped ComplexConjugate

noncomputable section

variable {Q : ℕ} (χ : DirichletCharacter ℂ Q)

def left (p : Nat.Primes) := char χ p * beta p
def right (p : Nat.Primes) := char χ p * conj (beta p)
def fac (p : Nat.Primes) (s : ℂ) :=
  lin (char χ) p s * lin (char χ) p s * lin (left χ) p s * lin (right χ) p s

theorem char_bd (p : Nat.Primes) : ‖char χ p‖ ≤ 1 := χ.norm_le_one _

theorem left_bd (p : Nat.Primes) : ‖left χ p‖ ≤ 1 := by
  rw [left,norm_mul,norm_beta,mul_one]
  exact char_bd χ p

theorem right_bd (p : Nat.Primes) : ‖right χ p‖ ≤ 1 := by
  rw [right,norm_mul,norm_conj,norm_beta,mul_one]
  exact char_bd χ p

theorem ep {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' k, coef χ s (p.val^k)) (series χ s) := by
  have h (m n : ℕ) (hc : m.Coprime n) : coef χ s (m*n) = coef χ s m * coef χ s n := by
    rw [coef,Nat.cast_mul,map_mul,DeltaRankin.cm s hc,coef,coef,mul_mul_mul_comm]
  exact EulerProduct.eulerProduct_hasProd (f := coef χ s) (by simp [coef,DeltaRankin.coef])
    (fun hc => h _ _ hc) (csum χ hs).norm (by simp [coef,DeltaRankin.coef])

theorem local_coef {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    let t := char χ p * q p s
    (∑' k, coef χ s (p.val^k)) * ((1-t)*(1-traceP p.val*t+t^2)) = 1+t := by
  let b (k : ℕ) := a (p.val^k)
  let x := char χ p * ((p.val:ℂ)^(s+11))⁻¹
  have hf : (fun k => coef χ s (p.val^k)) = fun k => b k ^ 2 * x^k := by
    funext k
    simp only [coef,DeltaRankin.coef,b,x,char,Nat.cast_pow,← natCast_cpow_natCast_mul,cpow_nat_mul,
      inv_pow,div_eq_mul_inv,mul_pow,map_pow]
    ring
  have h := (csum χ hs).comp_injective (pow_right_strictMono₀ p.property.one_lt).injective
  change Summable (fun k => coef χ s (p.val^k)) at h
  rw [hf] at h ⊢
  have he := DeltaRankin.gen b (a p.val) ((p.val:ℂ)^11) x (by simp [b]) (by simp [b]) (Linear.prime_rec p) h
  have hp := ppos p
  have hu : (p.val:ℂ)^11 * x = char χ p * q p s := by
    unfold x q
    rw [cpow_add _ _ hp,cpow_neg,show (11:ℂ) = ((11:ℕ):ℂ) by norm_num,cpow_natCast,
      mul_inv_rev,mul_left_comm,← mul_assoc ((p.val:ℂ)^11),mul_inv_cancel₀ (pow_ne_zero _ hp),one_mul]
  have hh := DeltaRankin.alg _ _ _ _ _ (pow_ne_zero _ hp) hu he
  rw [DeltaRankin.aeq p.val p.property.pos] at hh
  exact hh

theorem fac_eq (p : Nat.Primes) (s : ℂ) :
    let t := char χ p * q p s
    fac χ p s = (1-t) * ((1-t) * (1-traceP p.val*t+t^2)) := by
  have h : beta p * conj (beta p) = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,norm_beta,one_pow,ofReal_one]
  have e : beta p + conj (beta p) = traceP p.val := Linear.alpha_trace p
  simp only [fac,left,right,lin,← e]
  linear_combination ((1-char χ p*q p s)*(char χ p*q p s))^2 * h

theorem fac_prod {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    (1 - (χ^2) p.val * (p.val:ℂ)^(-(2*s)))⁻¹ * (∑' k, coef χ s (p.val^k)) * fac χ p s = 1 := by
  let t := char χ p*q p s
  have hn : 1 - (χ^2) p.val * (p.val:ℂ)^(-(2*s)) ≠ 0 :=
    Twist.Local.nz (char_bd (χ^2)) (s := 2*s) (by change 1 < (2*s).re; simp; linarith) p
  have he : (χ^2) p.val * (p.val:ℂ)^(-(2*s)) = t^2 := by
    unfold t char q
    rw [MulChar.pow_apply' _ two_ne_zero,mul_pow,← cpow_mul_nat,
      show -(2*s) = -s * ((2:ℕ):ℂ) by push_cast; ring]
  rw [mul_assoc,← div_eq_inv_mul,div_eq_iff hn,one_mul,he,fac_eq,mul_left_comm (∑' k, coef χ s (p.val^k)),local_coef χ hs]
  unfold t
  ring

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RankinEuler. -/
namespace SignedDelta
/-! Euler product identities, and extension to the half-plane containing the Taylor disk. -/

namespace HeckeShadow.Rankin

open Complex ShimuraPos Filter
open HeckeShadow.Twist (char)
open scoped Topology

noncomputable section

def H : Set ℂ := {s | -(9/4) < s.re}

theorem H_open : IsOpen H := isOpen_lt continuous_const continuous_re

variable {Q : ℕ} (χ : DirichletCharacter ℂ Q)

def invL (s : ℂ) := P (char χ) s * P (char χ) s * P (left χ) s * P (right χ) s

theorem invL_prod {s : ℂ} (hs : s ∈ ShimuraPos.U) :
    HasProd (fun p => fac χ p s) (invL χ s) := by
  have hc := (Twist.Local.loc (char_bd χ)).hasProd hs
  exact ((hc.mul hc).mul ((Twist.Local.loc (left_bd χ)).hasProd hs)).mul
    ((Twist.Local.loc (right_bd χ)).hasProd hs)

theorem invL_diff {s : ℂ} (hs : s ∈ ShimuraPos.U) : DifferentiableAt ℂ (invL χ) s := by
  have hc := Twist.Local.dp (char_bd χ) hs
  exact ((hc.fun_mul hc).fun_mul (Twist.Local.dp (left_bd χ) hs)).fun_mul
    (Twist.Local.dp (right_bd χ) hs)

variable [NeZero Q] [Nontrivial (ZMod Q)]

theorem euler (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    L χ s * invL χ s = 1 := by
  rw [L_eq_R χ hχ hs,R,L2]
  have ht : 1 < (2*s).re := by simp; linarith
  rw [DirichletCharacter.LFunction_eq_LSeries _ ht]
  have he := (((χ^2).LSeries_eulerProduct_hasProd ht).mul (ep χ hs)).mul (invL_prod χ hs)
  exact (he.congr_fun (g := fun _ => 1) (fun p => (fac_prod χ hs p).symm)).unique hasProd_one

theorem nonzero_open (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    L χ s ≠ 0 ∧ invL χ s ≠ 0 :=
  mul_ne_zero_iff.mp ((euler χ hχ hs).trans_ne one_ne_zero)

theorem invL_near (hχ : χ.IsPrimitive) {s : ℂ} (hs : s ∈ ShimuraPos.U) :
    L χ =ᶠ[𝓝 s] (invL χ)⁻¹ := by
  filter_upwards [op.mem_nhds hs] with w hw
  exact eq_inv_of_mul_eq_one_left (euler χ hχ hw)

theorem L_holo (hχ : χ.IsPrimitive) {s : ℂ} (hs : s ∈ H) :
    DifferentiableAt ℂ (L χ) s := by
  rcases lt_or_ge s.re 7 with h|h
  · exact L_diff χ ⟨hs,h⟩
  have hu : s ∈ ShimuraPos.U := by change 1 < s.re; linarith
  exact (invL_near χ hχ hu).differentiableAt_iff.mpr
    ((invL_diff χ hu).inv (nonzero_open χ hχ hu).2)

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.LandauDisk. -/
namespace SignedDelta
-- Extends Shimura1975BoundaryNonvanishing.Cone to a half-plane of holomorphy.

/-! A local form of Landau's nonvanishing argument. -/

namespace HeckeShadow.Rankin
open Complex Filter ShimBoundary
open scoped Topology ComplexOrder

noncomputable section

theorem good_alt {F : ℂ → ℂ} (h : Good 1 (fun x => F x)) (hf : DifferentiableOn ℂ F H)
    (n : ℕ) : Good 1 (fun x => (-1)^n * iteratedDeriv n F x) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine .lim (l := 𝓝[>] (0 : ℝ))
      (u := fun d x => (↑d : ℂ)⁻¹ * ((-1)^n * iteratedDeriv n F x -
        (-1)^n * iteratedDeriv n F (↑(x+d)))) (P := fun d => 0 < d) self_mem_nhdsWithin ?_ ?_
    · intro d hd
      exact (Good.const (inv_nonneg.mpr (by rw [zero_le_real]; exact le_of_lt hd))).mul
        (ih.shiftDiff hd).2
    intro x hx
    have hx' : (x:ℂ) ∈ H := by unfold H; simp; linarith
    have han (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k F) (x:ℂ) := by
      induction k with
      | zero => simpa using (hf.analyticOnNhd H_open _ hx')
      | succ k hi => rw [iteratedDeriv_succ]; exact hi.deriv
    have ht := ((han n).differentiableAt.hasDerivAt.comp_ofReal.const_mul
      ((-1 : ℂ)^n)).tendsto_slope_zero_right.neg
    rw [iteratedDeriv_succ,pow_succ,mul_neg_one,neg_mul]
    apply ht.congr'
    filter_upwards with d
    simp only [real_smul,ofReal_inv,← mul_neg,neg_sub]

theorem ball_subset_H : Metric.ball (2:ℂ) (17/4) ⊆ H := by
  intro z hz
  rw [Metric.mem_ball,dist_eq] at hz
  have hh := (abs_lt.mp ((abs_re_le_norm (z-2)).trans_lt hz)).1
  norm_num [H] at hh ⊢
  linarith

theorem landau {F : ℂ → ℂ} (h : Good 1 (fun x => F x)) (hf : DifferentiableOn ℂ F H)
    (hn : F 2 ≠ 0) (hz : F (-2) = 0) : False := by
  have hd := hf.mono ball_subset_H
  have hm : (-2:ℂ) ∈ Metric.ball 2 (17/4) := by
    rw [Metric.mem_ball,dist_eq,show (-2:ℂ)-2 = -(4:ℂ) by ring,norm_neg]
    norm_num
  have hh := hasSum_taylorSeries_on_ball hd hm
  have hpos (n : ℕ) : 0 ≤ (n.factorial:ℂ)⁻¹ • ((-2:ℂ)-2)^n • iteratedDeriv n F 2 := by
    have ha : (0:ℂ) ≤ (-1)^n * iteratedDeriv n F 2 := by
      simpa only [ofReal_ofNat] using (good_alt h hf n).nonneg 2 one_lt_two
    rw [smul_eq_mul,smul_eq_mul,show (-2:ℂ)-2 = 4 * (-1:ℂ) by ring,mul_pow,mul_assoc]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg (by norm_num) _) ha)
  have hs := hh.summable.le_tsum 0 (fun j _ => hpos j)
  rw [hh.tsum_eq,hz] at hs
  have h0 : 0 ≤ F 2 := by simpa only [ofReal_ofNat] using h.nonneg 2 one_lt_two
  exact hn (le_antisymm (by simpa using hs) h0)

theorem remove_pole {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F H) (h1 : F 1 = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G H ∧ ∀ z, z ≠ 1 → G z = riemannZeta z * F z := by
  obtain ⟨E,hE,_,he⟩ := regular (fun _ => 1) (differentiable_const _)
  have hd := (differentiableOn_dslope (H_open.mem_nhds (by norm_num [H] : (1:ℂ) ∈ H))).mpr hf
  refine ⟨_,hE.differentiableOn.mul hd,fun z hz => ?_⟩
  rw [Pi.mul_apply,he z hz,mul_one,mul_comm (z-1),mul_assoc,← smul_eq_mul (z-1),sub_smul_dslope,h1,sub_zero]

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.Sixteen. -/
namespace SignedDelta
/-! Sixteen local parameters with nonnegative power sums. -/

namespace HeckeShadow.Rankin
open Complex ShimBoundary Finset
open scoped ComplexOrder ComplexConjugate

noncomputable section

def four (a : ℂ) : Fin 4 → ℂ := ![1,1,a,conj a]
def sixteen (a w : ℂ) (i : Fin 4 × Fin 4) := four w i.1 * four a i.2

theorem four_bound {a : ℂ} (ha : ‖a‖ ≤ 1) (i : Fin 4) : ‖four a i‖ ≤ 1 := by
  fin_cases i <;> simp [four,ha]

theorem four_pos {a : ℂ} (ha : ‖a‖ ≤ 1) (k : ℕ) :
    0 ≤ ∑ i, four a i ^ k := by
  have hh : ‖a^k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
  have hr := (abs_le.mp ((abs_re_le_norm _).trans hh)).1
  rw [Fin.sum_univ_four]
  change 0 ≤ (1:ℂ)^k + 1^k + a^k + (conj a)^k
  rw [one_pow,add_assoc (1+1:ℂ),← map_pow (starRingEnd ℂ) a,add_conj,← ofReal_one,
    ← ofReal_add,← ofReal_add,zero_le_real]
  linarith

theorem sixteen_pos {a w : ℂ} (ha : ‖a‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    0 ≤ ∑ i, sixteen a w i ^ k := by
  rw [Fintype.sum_prod_type]
  simp only [sixteen,mul_pow,← mul_sum,← sum_mul]
  exact mul_nonneg (four_pos hw k) (four_pos ha k)

theorem sixteen_good (p : Nat.Primes) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Good 1 (fun x => Twist.block (sixteen (Linear.beta p) w) (((p.val:ℝ)^(-x):ℝ):ℂ)) := by
  have ha := (Linear.norm_beta p).le
  exact Twist.good_block _ (fun i => by
    rw [sixteen,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (four_bound hw _)).trans (four_bound ha _))
    (sixteen_pos ha hw) p

def quartic (a w z : ℂ) :=
  (1-w*z)*(1-w*z)*(1-w*a*z)*(1-w*conj a*z)

theorem sixteen_eq (a w : ℂ) (z : ℝ) :
    (quartic a 1 z * quartic a 1 z * quartic a w z * conj (quartic a w z))⁻¹ =
      Twist.block (sixteen a w) (z:ℂ) := by
  have he (i : Fin 4) : (∏ j, (1 - sixteen a w (i,j) * (z:ℂ))) = quartic a (four w i) z := by
    rw [Fin.prod_univ_four]
    simp only [sixteen]
    change (1-four w i * 1 * z)*(1-four w i * 1 * z)*(1-four w i * a * z)*
      (1-four w i * conj a * z) = _
    rw [mul_one]
    rfl
  have hc : conj (quartic a w z) = quartic a (conj w) z := by
    simp only [quartic,map_mul,map_sub,map_one,conj_conj,conj_ofReal]
    rw [mul_right_comm]
  rw [Twist.block,Fintype.prod_prod_type]
  simp_rw [he]
  rw [Fin.prod_univ_four,hc]
  rfl

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RankinPositive. -/
namespace SignedDelta
/-! Complete monotonicity of the product used to exclude a shifted zero. -/

namespace HeckeShadow.Rankin

open Complex ShimuraPos ShimBoundary Filter
open HeckeShadow.Linear (beta norm_beta alpha_trace)
open HeckeShadow.Twist (char)
open scoped ComplexOrder ComplexConjugate

noncomputable section

def ordinary (p : Nat.Primes) (s : ℂ) :=
  lin 1 p s * lin 1 p s * lin beta p s * lin (ca beta) p s

theorem ordinary_prod {s : ℂ} (hs : s ∈ ShimuraPos.U) :
    HasProd (fun p => ordinary p s) (whole beta s) := by
  have h := (loc unit1).hasProd hs
  exact ((h.mul h).mul ((loc norm_beta).hasProd hs)).mul ((loc (unitc norm_beta)).hasProd hs)

variable {Q : ℕ} (χ : DirichletCharacter ℂ Q)

def den (y : ℂ) (p : Nat.Primes) (x : ℝ) :=
  ordinary p x * ordinary p x * fac χ p ((x:ℂ)+y) * conj (fac χ p ((x:ℂ)+y))

theorem den_eq (y : ℂ) (p : Nat.Primes) (x : ℝ) :
    (den χ y p x)⁻¹ = Twist.block (sixteen (beta p) (Twist.w χ y p)) (((p.val:ℝ)^(-x):ℝ):ℂ) := by
  have hq : q p x = (((p.val:ℝ)^(-x):ℝ):ℂ) := by
    rw [ofReal_cpow (by positivity),ofReal_neg,ofReal_natCast]; rfl
  have ho : ordinary p x = quartic (beta p) 1 (q p x) := by
    simp only [ordinary,quartic,lin,ca,Pi.one_apply,one_mul]
  have hf : fac χ p ((x:ℂ)+y) = quartic (beta p) (Twist.w χ y p) (q p x) := by
    simp only [fac,quartic,Twist.w,lin,qadd,left,right]
    congr 1 <;> ring
  rw [den,ho,hf,hq,sixteen_eq]

variable [NeZero Q]
def aux (D : ℂ → ℂ) (y : ℂ) (x : ℝ) :=
  (riemannZeta x * D x) * (riemannZeta x * D x) * L χ ((x:ℂ)+y) * conj (L χ ((x:ℂ)+y))

variable [Nontrivial (ZMod Q)]

theorem aux_prod (hχ : χ.IsPrimitive) {D : ℂ → ℂ}
    (he : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraPos.fac s) (D s))
    {y : ℂ} (hy : y.re = 0) (x : ℝ) (hx : 1 < x) :
    HasProd (fun p => (den χ y p x)⁻¹) (aux χ D y x) ∧ aux χ D y x ≠ 0 := by
  have h : (x:ℂ) ∈ ShimuraPos.U := hx
  have h' : (x:ℂ)+y ∈ ShimuraPos.U := by simp [ShimuraPos.U,hy,hx]
  have hd := ordinary_prod h
  have hf := invL_prod χ h'
  let V := whole beta x * whole beta x * invL χ ((x:ℂ)+y) * conj (invL χ ((x:ℂ)+y))
  have hh : HasProd (fun p => den χ y p x) V :=
    ((hd.mul hd).mul hf).mul (hf.map _ continuous_conj)
  have hv : aux χ D y x * V = 1 := by
    have h1 := ShimuraPos.euler he norm_beta alpha_trace h
    have h2 := euler χ hχ (s := (x:ℂ)+y) h'
    rw [show aux χ D y x * V =
      (riemannZeta x * D x * whole beta x)^2 * (L χ ((x:ℂ)+y) * invL χ ((x:ℂ)+y)) *
        conj (L χ ((x:ℂ)+y) * invL χ ((x:ℂ)+y)) by
      rw [map_mul]; unfold aux V; ring,h1,h2,map_one]
    simp
  obtain ⟨hn,hv'⟩ := mul_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  exact ⟨(eq_inv_of_mul_eq_one_left hv).symm ▸ (hh.inv₀ hv'),hn⟩

theorem good_aux (hχ : χ.IsPrimitive) {D : ℂ → ℂ}
    (he : ∀ s : ℂ, 1 < s.re → HasProd (ShimuraPos.fac s) (D s))
    {y : ℂ} (hy : y.re = 0) : Good 1 (aux χ D y) := by
  refine Good.lim (l := atTop (α := Finset Nat.Primes)) (P := fun _ => True)
    (u := fun S x => ∏ p ∈ S, (den χ y p x)⁻¹) (.of_forall fun _ => trivial)
    (fun S _ => Good.prod S (u := fun p x => (den χ y p x)⁻¹) ?_)
    (fun x hx => (aux_prod χ hχ he hy x hx).1)
  intro p
  simp only [den_eq]
  exact sixteen_good p _ (Twist.w_bd χ hy p)

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RankinBoundary. -/
namespace SignedDelta
/-! Nonvanishing of the twisted Rankin product on the closed half-plane. -/

namespace HeckeShadow.Rankin
open Complex Filter ShimBoundary
open scoped ComplexOrder ComplexConjugate

noncomputable section
variable {Q : ℕ} [NeZero Q] [Nontrivial (ZMod Q)] (χ : DirichletCharacter ℂ Q)

theorem nonzero_shift (hχ : χ.IsPrimitive) {y : ℂ} (hy : y.re = 0) : L χ (1+y) ≠ 0 := by
  intro hz
  let F := fun z : ℂ => L χ (z+y)
  let Fc := conj ∘ F ∘ conj
  have hd (z : ℂ) (h : z ∈ H) : DifferentiableAt ℂ F z := by
    have hh : z+y ∈ H := by simpa [H,hy] using h
    exact (L_holo χ hχ hh).comp z (differentiableAt_id.add_const y)
  have hr : DifferentiableOn ℂ Fc H := fun z h =>
    (differentiableAt_conj_conj_iff.mpr (hd (conj z) (by simpa [H] using h))).differentiableWithinAt
  have h1 : Fc 1 = 0 := by simp [Fc,F,hz]
  obtain ⟨D,hD,he,_⟩ := Square.analytic_input
  obtain ⟨J,hJ,ej⟩ := remove_pole (fun z h => (hd z h).differentiableWithinAt) hz
  obtain ⟨K,hK,ek⟩ := remove_pole hr h1
  let G := fun z => J z * K z * D z * D z
  have hg : DifferentiableOn ℂ G H :=
    ((hJ.mul hK).mul hD.differentiableOn).mul hD.differentiableOn
  have haux (x : ℝ) (hx : 1 < x) : G x = aux χ D y x := by
    have hn : (x:ℂ) ≠ 1 := ofReal_ne_one.mpr hx.ne'
    unfold G aux
    rw [ej _ hn,ek _ hn]
    simp only [Fc,F,Function.comp_apply,conj_ofReal]
    ring
  have hgood : Good 1 (fun x => G x) := by
    refine Good.lim (l := atTop (α := ℕ)) (u := fun _ => aux χ D y)
      (P := fun _ => True) (.of_forall fun _ => trivial)
      (fun _ _ => good_aux χ hχ he hy) (fun x hx => ?_)
    rw [haux _ hx]
    exact tendsto_const_nhds
  have h0 : G (-2) = 0 := by
    have h : riemannZeta (-2) = 0 := by simpa using riemannZeta_neg_two_mul_nat_add_one 0
    unfold G
    rw [ej _ (by norm_num),h,zero_mul,zero_mul,zero_mul,zero_mul]
  have h2 : G 2 ≠ 0 := by
    simpa only [← haux 2 one_lt_two,ofReal_ofNat] using (aux_prod χ hχ he hy 2 one_lt_two).2
  exact landau hgood hg h2 h0

theorem nonzero_closed (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 ≤ s.re) : L χ s ≠ 0 := by
  rcases hs.eq_or_lt with e|h
  · simpa using nonzero_shift χ hχ (y := s-1) (by simp [← e])
  exact (nonzero_open χ hχ h).1

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RankinLog. -/
namespace SignedDelta
/-! Logarithmic derivatives with primitive twists. -/

namespace HeckeShadow.Rankin

open Complex Filter ArithmeticFunction ShimuraPos
open HeckeShadow.Square (power power_injective)
open HeckeShadow.Twist (char)
open HeckeShadow.Linear (beta norm_beta)
open scoped ComplexConjugate

noncomputable section
variable {Q : ℕ} (χ : DirichletCharacter ℂ Q)

def tw (n : ℕ) := χ n * (Square.coeff beta n:ℂ)

theorem tw_bound (n : ℕ) : ‖tw χ n‖ ≤ 4 * vonMangoldt n := by
  rw [tw,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Square.bounds norm_beta n).1]
  exact (mul_le_of_le_one_left (Square.bounds norm_beta n).1 (χ.norm_le_one _)).trans
    (Square.bounds norm_beta n).2

theorem tw_sum {s : ℂ} (hs : 1 < s.re) : Summable (LSeries.term (tw χ) s) := by
  refine Summable.of_norm_bounded (Square.summable norm_beta hs).norm ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div,tw,norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    (norm_nonneg _)

theorem term_power (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    LSeries.term (tw χ) s (power (p,k)) =
    coeff (char χ p) p s k + coeff (char χ p) p s k +
    coeff (left χ p) p s k + coeff (right χ p) p s k := by
  have hp : power (p,k) ≠ 0 := pow_ne_zero _ p.property.ne_zero
  rw [LSeries.term_of_ne_zero hp,tw,mul_div_assoc,
    ← LSeries.term_of_ne_zero hp (fun i => (Square.coeff beta i:ℂ)),Square.term_power]
  simp only [power,Nat.cast_pow,map_pow,ShimuraPos.four,coeff,char,left,right,mul_pow,one_pow]
  ring

def logs (s : ℂ) (p : Nat.Primes) := logDeriv (lin (char χ) p) s +
  logDeriv (lin (char χ) p) s + logDeriv (lin (left χ) p) s + logDeriv (lin (right χ) p) s

variable [NeZero Q] [Nontrivial (ZMod Q)]

theorem logs_sum (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    HasSum (logs χ s) (-logDeriv (L χ) s) := by
  have hu : s ∈ ShimuraPos.U := hs
  have hc := Twist.Local.dp (char_bd χ) hu
  have hl := Twist.Local.dp (left_bd χ) hu
  have hr := Twist.Local.dp (right_bd χ) hu
  obtain ⟨h3,h4⟩ := mul_ne_zero_iff.mp (nonzero_open χ hχ hs).2
  obtain ⟨h2,hL⟩ := mul_ne_zero_iff.mp h3
  have h1 := (mul_ne_zero_iff.mp h2).1
  rw [← Linear.invert_log (G := invL χ) (fun w hw => euler χ hχ (s := w) hw) hu (invL_diff χ hu)]
  unfold invL
  rw [logDeriv_fun_mul s h3 h4 ((hc.fun_mul hc).fun_mul hl) hr,
    logDeriv_fun_mul s h2 hL (hc.fun_mul hc) hl,logDeriv_fun_mul s h1 h1 hc hc]
  have h := Twist.Local.sumP (char_bd χ) hu h1
  exact ((h.add h).add (Twist.Local.sumP (left_bd χ) hu hL)).add (Twist.Local.sumP (right_bd χ) hu h4)

theorem logarithmic (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (tw χ) s) (-logDeriv (L χ) s) := by
  have h := (tw_sum χ hs).hasSum
  have hz (n) (hn : n ∉ Set.range power) : LSeries.term (tw χ) s n = 0 := by
    simp [LSeries.term,tw,Square.coeff_out _ hn]
  have hh := (power_injective.hasSum_iff hz).mpr h
  have h' := hh.prod_fiberwise (g := logs χ s) (fun p => by
    simp only [Function.comp_apply,term_power]
    have hc := Twist.Local.localSum (char_bd χ) hs p
    exact ((hc.add hc).add (Twist.Local.localSum (left_bd χ) hs p)).add
      (Twist.Local.localSum (right_bd χ) hs p))
  exact (h'.unique (logs_sum χ hχ hs)) ▸ h

theorem continuous_log (hχ : χ.IsPrimitive) :
    ContinuousOn (fun s => -logDeriv (L χ) s) {s | 1 ≤ s.re} := by
  intro z hz
  have hm : z ∈ H := by change 1 ≤ z.re at hz; change -(9/4) < z.re; linarith
  have hd : DifferentiableOn ℂ (L χ) H := fun _ h => (L_holo χ hχ h).differentiableWithinAt
  have ha := hd.analyticAt (H_open.mem_nhds hm)
  exact (ha.deriv.continuousAt.div ha.continuousAt (nonzero_closed χ hχ z hz)).neg.continuousWithinAt

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RankinPrimes. -/
namespace SignedDelta
/-! Prime number theorem for the nonprincipal character components of the second moment. -/

namespace HeckeShadow.Rankin

open Filter Finset Complex ArithmeticFunction DirichletCharacter
open scoped ComplexConjugate

noncomputable section

theorem re_pnt {f : ℕ → ℂ} {G : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, ‖f n‖ ≤ K * vonMangoldt n) (hc : ContinuousOn G {s | 1 ≤ s.re})
    (he : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term f s) (G s)) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, (f p).re) / (n:ℝ)) atTop (nhds 0) := by
  let F (s : ℂ) := (G s + conj (G (conj s))) * (2:ℂ)⁻¹
  have hcc : ContinuousOn F {s | 1 ≤ s.re} :=
    (hc.add (continuous_conj.comp_continuousOn
      (hc.comp continuous_conj.continuousOn (fun _ hz => by simpa using hz)))).mul continuousOn_const
  refine Twist.signed_pnt hK (fun i => (abs_re_le_norm _).trans (h i)) hcc (fun s hs => ?_)
  have ht := (he (conj s) (by simpa using hs)).map _ continuous_conj
  refine (((he s hs).add ht).mul_right (2:ℂ)⁻¹).congr_fun fun i => ?_
  by_cases hi : i = 0
  · simp [hi]
  have ha : (i:ℂ).arg ≠ Real.pi := by rw [natCast_arg]; exact Real.pi_ne_zero.symm
  simp only [Function.comp_apply,LSeries.term_of_ne_zero hi,map_div₀,← conj_cpow _ _ ha,map_natCast]
  rw [← add_div,add_conj,ofReal_mul,ofReal_ofNat]
  ring

theorem finite_transfer {f g : ℕ → ℝ} {x : ℝ} (Q : ℕ)
    (he : ∀ p : ℕ, p.Prime → Q < p → f p = g p)
    (ht : Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, f p) / (n:ℝ)) atTop (nhds x)) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, g p) / (n:ℝ)) atTop (nhds x) := by
  let k := ∑ p ∈ Q.primesLE, (g p - f p)
  have h := ht.add ((tendsto_const_nhds (x := k)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop Q] with n hn
  have hk : k = ∑ p ∈ n.primesLE, (g p - f p) := by
    apply sum_subset
    · intro p hp
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨hle.trans hn,hp⟩
    intro p hp hp'
    have hpr := (Nat.mem_primesLE.mp hp).2
    exact sub_eq_zero.mpr (he p hpr (lt_of_not_ge (fun hle =>
      hp' (Nat.mem_primesLE.mpr ⟨hle,hpr⟩)))).symm
  rw [hk,sum_sub_distrib,← add_div,add_sub_cancel]

variable {Q : ℕ} (χ : DirichletCharacter ℂ Q)

def realTw (w : ℂ) (p : ℕ) := (w * χ p).re * (wt p * val p ^ 2)

theorem prime_cancel [NeZero Q] [Nontrivial (ZMod Q)] (hχ : χ.IsPrimitive) (w : ℂ) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, realTw χ w p) / n) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, (w * tw χ p).re) / (n:ℝ)) atTop (nhds 0) := by
    refine re_pnt (f := fun i => w * tw χ i) (K := ‖w‖*4) (G := fun s => w * (-logDeriv (L χ) s)) (by positivity)
      (fun n => ?_) ((continuousOn_const (c := w)).mul (continuous_log χ hχ)) (fun s hs => ?_)
    · rw [norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (tw_bound χ n) (norm_nonneg _)
    refine ((logarithmic χ hχ hs).mul_left w).congr_fun fun i => ?_
    by_cases hi : i = 0
    · simp [hi]
    rw [LSeries.term_of_ne_zero hi,LSeries.term_of_ne_zero hi,mul_div_assoc]
  have ht := h.div_const 4
  rw [zero_div] at ht
  refine ht.congr (fun n => ?_)
  have he : (∑ p ∈ n.primesLE, (w * tw χ p).re) = 4 * ∑ p ∈ n.primesLE, realTw χ w p := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [tw,← mul_assoc,mul_re,ofReal_re,ofReal_im,
      Square.prime_value (a := Linear.beta) Linear.alpha_trace (Nat.mem_primesLE.mp hp).2,realTw]
    ring
  rw [he]
  ring

end

end HeckeShadow.Rankin
end SignedDelta

/- Source module RedTeamAHeckeMomentShadow.RankinAP. -/
namespace SignedDelta
namespace HeckeShadow.Rankin

open Filter Finset Complex DirichletCharacter

noncomputable section

variable {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)

theorem large_coprime {p : ℕ} (hp : p.Prime) (h : Q < p) : p.Coprime Q :=
  hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) (Nat.le_of_dvd Q.pos_of_neZero hd))

theorem nonprincipal (hχ : χ ≠ 1) (w : ℂ) :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, realTw χ w p) / n) atTop (nhds 0) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have : Nontrivial (ZMod χ.conductor) := ZMod.nontrivial_iff.mpr
    (fun he => hχ (eq_one_iff_conductor_eq_one.mpr he))
  refine finite_transfer Q ?_ (prime_cancel χ.primitiveCharacter χ.primitiveCharacter_isPrimitive w)
  intro p hp h
  have hc : IsCoprime (p:ℤ) (Q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast] using (show p.gcd Q = 1 from large_coprime hp h))
  have he : χ.primitiveCharacter p = χ p := by
    simpa using χ.primitiveCharacter_apply_of_isCoprime hc
  rw [realTw,realTw,he]
end
end HeckeShadow.Rankin
end SignedDelta

