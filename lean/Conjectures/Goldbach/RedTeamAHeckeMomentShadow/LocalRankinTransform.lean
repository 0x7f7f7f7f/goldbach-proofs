import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalLatticeBounds
-- SPDX-License-Identifier: Apache-2.0

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end
