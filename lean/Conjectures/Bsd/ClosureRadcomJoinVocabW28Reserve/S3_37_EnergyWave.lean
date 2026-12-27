import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_35_EnergyInterface
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_36_EnergyPacket

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.LowerWaveFV1
open Filter Set
open scoped RealInnerProductSpace
lemma inner_right_mul (x y z : ℍ) : ⟪x * z, y⟫ = ⟪x, y * star z⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star, mul_assoc]
lemma inner_star (x y : ℍ) : ⟪star x, y⟫ = ⟪x, star y⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, ← star_mul, Quaternion.re_star, star_star,
    Quaternion.re_mul, Quaternion.re_mul]
  ring

namespace Wave

variable (w : Wave)
lemma isOpen_I : IsOpen w.I := isOpen_Ioo
lemma measurableSet_I : MeasurableSet w.I := w.isOpen_I.measurableSet
lemma nonempty_I : w.I.Nonempty := nonempty_Ioo.mpr w.left_lt_right

variable {G : QGroup}
lemma continuous_harmonic : Continuous (w.harmonic (G := G)) := by
  unfold harmonic
  exact continuous_const.add (continuous_const.mul
    (continuous_inner.comp (continuous_subtype_val.prodMk continuous_const)))
lemma harmonic_bounds (x : G) :
    w.b/2 ≤ w.harmonic x ∧ w.harmonic x ≤ 3*w.b/2 := by
  have h := abs_le.mp (abs_real_inner_le_norm (x : ℍ) w.q)
  rw [QGroup.norm_coe, one_mul] at h
  unfold harmonic
  constructor <;> linarith [w.amp]
lemma harmonic_nonneg (x : G) : 0 ≤ w.harmonic x :=
  (div_nonneg w.b_nonneg (by norm_num)).trans (w.harmonic_bounds x).1
lemma continuous_density : Continuous (w.density (G := G)) := by
  unfold density
  exact ((Real.continuous_exp.comp (Z.continuous_t.neg.div_const 2)).mul
    (w.continuous_harmonic.comp Z.continuous_g)).div_const _
lemma density_nonneg (z : Z G) : 0 ≤ w.density z :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (w.harmonic_nonneg _)) w.L_pos.le
lemma profile_apply (z : Z G) :
    w.profile G z = (Z.t ⁻¹' w.I).indicator w.density z := rfl
lemma profile_of_mem {z : Z G} (h : z.t ∈ w.I) : w.profile G z = w.density z :=
  indicator_of_mem (show z ∈ Z.t ⁻¹' w.I from h) _
lemma profile_of_notMem {z : Z G} (h : z.t ∉ w.I) : w.profile G z = 0 :=
  indicator_of_notMem (show z ∉ Z.t ⁻¹' w.I from h) _
lemma lsc_profile (H : QGroup) : (w.profile H).Lsc := by
  intro z b h
  change b < w.profile H z at h
  by_cases hz : z.t ∈ w.I
  · rw [profile_of_mem w hz] at h
    filter_upwards [Z.continuous_t.continuousAt (w.isOpen_I.mem_nhds hz),
      w.continuous_density.continuousAt (lt_mem_nhds h)] with x hx hx'
    change b < w.profile H x
    rw [profile_of_mem w hx]
    exact hx'
  · rw [profile_of_notMem w hz] at h
    exact Eventually.of_forall fun x => h.trans_le ((w.profile H).nonneg x)
@[simp] lemma harmonic_star (x : G) :
    (star w).harmonic x = w.harmonic (x⁻¹) := by
  rw [harmonic, harmonic, b_star, q_star, QGroup.coe_inv, QGroup.inv_coe_eq_star, inner_star]
lemma density_star (z : Z G) :
    (star w).density z = z⁻¹.R * w.density z⁻¹ := by
  rw [density, density, L_star, harmonic_star, Z.R, Z.t_inv, Z.g_inv, ← mul_div_assoc,
    ← mul_assoc, ← Real.exp_add]
  ring_nf
@[simp] lemma profile_star (H : QGroup) :
    (star w).profile H = (w.profile H).rev := by
  refine Profile.ext fun z => ?_
  rw [Profile.rev_apply]
  have h : z.t ∈ (star w).I ↔ z⁻¹.t ∈ w.I := by
    rw [I, I, Z.t_inv, left_star, right_star, mem_Ioo, mem_Ioo, neg_lt, lt_neg, and_comm]
  by_cases hm : z.t ∈ (star w).I
  · rw [profile_of_mem _ hm, profile_of_mem _ (h.mp hm), density_star]
  · rw [profile_of_notMem _ hm, profile_of_notMem _ (h.not.mp hm), mul_zero]
lemma harmonic_scale (c : ℝ) (x : G) :
    (w.scale c).harmonic x = max 0 c * w.harmonic x := by
  rw [harmonic, harmonic, b_scale, q_scale, inner_smul_right]
  ring
lemma density_scale (c : ℝ) (z : Z G) :
    (w.scale c).density z = max 0 c * w.density z := by
  rw [density, density, harmonic_scale, L_scale]; ring
@[simp] lemma profile_scale (H : QGroup) (c : ℝ) :
    (w.scale c).profile H = (w.profile H).scale c := by
  refine Profile.ext fun z => ?_
  rw [Profile.scale_apply]
  by_cases h : z.t ∈ (w.scale c).I
  · rw [profile_of_mem _ h, profile_of_mem w h, density_scale]
  · rw [profile_of_notMem _ h, profile_of_notMem w h, mul_zero]
lemma harmonic_rt (y : Z G) (x : G) :
    (w.rt y).harmonic x = Real.exp (y.t/2) * w.harmonic (x * y.g⁻¹) := by
  rw [harmonic, harmonic, b_rt, q_rt, Z.s, mul_smul_comm, inner_smul_right,
    show ((x * y.g⁻¹ : G) : ℍ) = (x : ℍ) * ((y.g⁻¹ : G) : ℍ) by rfl,
    QGroup.coe_inv, QGroup.inv_coe_eq_star, inner_right_mul, star_star]
  ring
lemma density_rt (y z : Z G) :
    (w.rt y).density z = w.density (z * y⁻¹) := by
  rw [density, density, harmonic_rt, L_rt, Z.g_mul, Z.g_inv, Z.t_mul, Z.t_inv,
    ← mul_assoc, ← Real.exp_add]
  ring_nf
@[simp] lemma profile_rt (y : Z G) :
    (w.rt y).profile G = (w.profile G).rt y := by
  refine Profile.ext fun z => ?_
  rw [Profile.rt_apply]
  have h : z.t ∈ (w.rt y).I ↔ (z * y⁻¹).t ∈ w.I := by
    rw [I, I, Z.t_mul, Z.t_inv, left_rt, right_rt, mem_Ioo, mem_Ioo,
      ← sub_eq_add_neg, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  by_cases hm : z.t ∈ (w.rt y).I
  · rw [profile_of_mem _ hm, profile_of_mem _ (h.mp hm), density_rt]
  · rw [profile_of_notMem _ hm, profile_of_notMem _ (h.not.mp hm)]

end Wave

namespace Packet

variable (G : QGroup)
@[simp] lemma profile_zero : profile G 0 = 0 := fold_zero _
@[simp] lemma profile_packet (w : Wave) : w.packet.profile G = w.profile G :=
  fold_packet _ _
@[simp] lemma profile_add (p t : Packet) :
    (p+t).profile G = p.profile G + t.profile G := fold_add _ _ _
lemma lsc_profile (p : Packet) : (p.profile G).Lsc := by
  induction p using Packet.induction with
  | zero =>
    rw [profile_zero]
    exact lowerSemicontinuous_const
  | wave w =>
    rw [profile_packet]
    exact w.lsc_profile G
  | add p q ih jh =>
    rw [profile_add]
    exact LowerSemicontinuous.add ih jh
@[simp] lemma profile_sum {ι : Type*} (s : Finset ι) (f : ι → Packet) :
    (∑ i ∈ s, f i).profile G = ∑ i ∈ s, (f i).profile G :=
  map_sum (show Packet →+ Profile G from ⟨⟨profile G, profile_zero G⟩, profile_add G⟩) f s
@[simp] lemma profile_star (p : Packet) : (star p).profile G = (p.profile G).rev := by
  induction p using Packet.induction <;> simp [*]
@[simp] lemma profile_scale (p : Packet) (c : ℝ) :
    (p.scale c).profile G = (p.profile G).scale c := by
  induction p using Packet.induction with
  | zero => refine Profile.ext fun _ => ?_; simp [Profile.scale_apply]
  | wave w => simp
  | add p q ih jh => refine Profile.ext fun _ => ?_; simp [ih, jh, Profile.scale_apply, mul_add]
@[simp] lemma profile_rt (p : Packet) (y : Z G) :
    (p.rt y).profile G = (p.profile G).rt y := by
  induction p using Packet.induction with
  | zero => refine Profile.ext fun _ => ?_; simp
  | wave w => simp
  | add p q ih jh => refine Profile.ext fun _ => ?_; simp [ih, jh]

end Packet
end Conjectures.Bsd.LowerWaveFV1

namespace Conjectures.Bsd.LowerWaveFV1
namespace Wave
lemma support_profile_subset (w : Wave) (G : QGroup) :
    (w.profile G).support ⊆ Z.t ⁻¹' w.I :=
  fun _ hz => by_contra fun h => hz (w.profile_of_notMem h)
lemma exists_small_right (q : ℍ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ w : Wave, w.q = q ∧ w.b = 8 * ‖q‖ ∧ w.δ < ε ∧ w.mass < ε ∧ w.left = a := by
  let b := 8 * ‖q‖
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨L,hL⟩ := exists_gt
    (max 1 (max ((b/ε)^2) (2 * Real.exp (-a/2) * b / ε)))
  rw [max_lt_iff, max_lt_iff] at hL
  let w : Wave := ⟨q,b,a,a+L,le_rfl,by linarith⟩
  have hLpos : 0 < L := by linarith
  have hLw : w.L = L := by simp [Wave.L, w]
  refine ⟨w,rfl,rfl,?_,?_,rfl⟩
  · rw [δ, hLw, div_lt_iff₀ (Real.sqrt_pos.mpr hLpos)]
    exact (div_lt_iff₀' hε).mp (Real.lt_sqrt_of_sq_lt hL.2.1)
  · rw [mass, hLw, div_lt_iff₀ hLpos]
    refine lt_of_le_of_lt ?_ ((div_lt_iff₀' hε).mp hL.2.2)
    exact mul_le_mul_of_nonneg_right (by
      change 2 * (Real.exp (-a/2) - _) ≤ _
      linarith [Real.exp_pos (-w.right/2)]) hb
lemma exists_small_left (q : ℍ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ w : Wave, w.q = q ∧ w.b = 8 * ‖q‖ ∧ w.δ < ε ∧ w.comass < ε ∧ w.right = a := by
  obtain ⟨w,hq,hb,hd,hm,ha⟩ := exists_small_right (star q) hε (-a)
  exact ⟨star w, by simp [hq,hb,hd,hm,ha]⟩

end Wave

namespace Packet
lemma exists_small_left (G : QGroup) (q : ℍ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ p : Packet, p.q = q ∧ p.b = 8 * ‖q‖ ∧ p.δ < ε ∧ p.comass < ε ∧
      (p.profile G).support ⊆ Z.t ⁻¹' Iio a := by
  obtain ⟨w,hq,hb,hd,hm,rfl⟩ := Wave.exists_small_left q hε a
  refine ⟨w.packet, ?_⟩
  simpa [hq,hb,hd,hm] using
    (w.support_profile_subset G).trans (preimage_mono Ioo_subset_Iio_self)
lemma exists_small_right (G : QGroup) (q : ℍ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ p : Packet, p.q = q ∧ p.b = 8 * ‖q‖ ∧ p.δ < ε ∧ p.mass < ε ∧
      (p.profile G).support ⊆ Z.t ⁻¹' Ioi a := by
  obtain ⟨w,hq,hb,hd,hm,rfl⟩ := Wave.exists_small_right q hε a
  refine ⟨w.packet, ?_⟩
  simpa [hq,hb,hd,hm] using
    (w.support_profile_subset G).trans (preimage_mono Ioo_subset_Ioi_self)
lemma exists_small (q : ℍ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Packet, p.q = q ∧ p.b = 8 * ‖q‖ ∧ p.δ < ε ∧ p.comass < ε := by
  obtain ⟨w,hq,hb,hd,hm,_⟩ := Wave.exists_small_left q hε 0
  exact ⟨w.packet, by simp [hq,hb,hd,hm]⟩
lemma exists_small_disjoint (G : QGroup) (q : ℍ) {ε : ℝ} (hε : 0 < ε)
    (P : Profile G) :
    ∃ p : Packet, p.q = q ∧ p.b = 8 * ‖q‖ ∧ p.δ < ε ∧ p.comass < ε ∧
      Disjoint (p.profile G).support P.support := by
  obtain ⟨a,ha⟩ := (P.isCompact_closure_support.image Z.continuous_t).bddBelow
  obtain ⟨p,hq,hb,hd,hm,hs⟩ := exists_small_left G q hε a
  exact ⟨p,hq,hb,hd,hm, disjoint_left.mpr fun z hz hz' =>
    not_lt_of_ge (ha ⟨z,subset_closure hz',rfl⟩) (hs hz)⟩

end Packet
end Conjectures.Bsd.LowerWaveFV1

namespace Conjectures.Bsd.SeedC08.Profile
variable {G : QGroup} (P Q : Profile G)
def q : ℍ := ∫ z, P z • z.s ∂kappa G
def amp : ℝ := ∫ z, P z * ‖z.s‖ ∂kappa G
lemma integrable_amp : Integrable (fun z => P z * ‖z.s‖) (kappa G) := by
  simp_rw [mul_comm (P _) _]
  exact (P.weight (fun z => ‖z.s‖) Z.continuous_s.norm (fun _ => norm_nonneg _)).integrable
lemma integrable_q : Integrable (fun z => P z • z.s) (kappa G) :=
  P.integrable_amp.mono' (P.measurable.aestronglyMeasurable.smul
    Z.continuous_s.aestronglyMeasurable) (Eventually.of_forall fun z => by
      rw [norm_smul, Real.norm_of_nonneg (P.nonneg z)])
lemma norm_q_le_amp : ‖P.q‖ ≤ P.amp :=
  norm_integral_le_of_norm_le P.integrable_amp <|
    Eventually.of_forall fun z => by rw [norm_smul, Real.norm_of_nonneg (P.nonneg z)]
lemma amp_nonneg : 0 ≤ P.amp := (norm_nonneg _).trans P.norm_q_le_amp
lemma amp_mono {P Q : Profile G} (h : P ≤ Q) : P.amp ≤ Q.amp :=
  integral_mono P.integrable_amp Q.integrable_amp fun z =>
    mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)
@[simp] lemma q_zero : (0 : Profile G).q = 0 := by simp [q]
@[simp] lemma q_add : (P+Q).q = P.q + Q.q := by
  simp only [q, add_apply, add_smul]
  exact integral_add P.integrable_q Q.integrable_q
lemma q_sub {P Q : Profile G} (h : Q ≤ P) :
    (P-Q).q = P.q - Q.q := by
  rw [eq_sub_iff_add_eq, ← q_add, tsub_add_cancel_of_le h]
lemma q_sum {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i).q = ∑ i ∈ s, (f i).q :=
  map_sum (⟨⟨q, q_zero⟩, q_add⟩ : Profile G →+ ℍ) f s
lemma q_scale (a : ℝ) :
    (P.scale a).q = max 0 a • P.q := by
  simp [q, scale_apply, mul_smul, integral_smul]
@[simp] lemma amp_zero : (0 : Profile G).amp = 0 := by simp [amp]
@[simp] lemma amp_add : (P+Q).amp = P.amp + Q.amp := by
  simp only [amp, add_apply, add_mul]
  exact integral_add P.integrable_amp Q.integrable_amp
lemma amp_sub {P Q : Profile G} (h : Q ≤ P) :
    (P-Q).amp = P.amp - Q.amp := by
  rw [eq_sub_iff_add_eq, ← amp_add, tsub_add_cancel_of_le h]
lemma amp_sum {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i).amp = ∑ i ∈ s, (f i).amp :=
  map_sum (⟨⟨amp, amp_zero⟩, amp_add⟩ : Profile G →+ ℝ) f s
lemma amp_scale (a : ℝ) :
    (P.scale a).amp = max 0 a * P.amp := by
  simp [amp, scale_apply, mul_assoc, integral_const_mul]
@[simp] lemma q_rt (y : Z G) : (P.rt y).q = P.q * y.s := by
  rw [q, q, ← integral_mul_right_eq_self _ y,
    ← integral_mul_const_of_integrable P.integrable_q]
  simp
@[simp] lemma q_ltv (y : Z G) : (P.ltv y).q = y.s * P.q := by
  rw [q, q, ← integral_mul_left_eq_self _ y,
    ← integral_const_mul_of_integrable P.integrable_q]
  simp
@[simp] lemma amp_rt (y : Z G) : (P.rt y).amp = ‖y.s‖ * P.amp := by
  rw [mul_comm _ P.amp, amp, amp, ← integral_mul_right_eq_self _ y,
    ← integral_mul_const]
  simp [mul_assoc]
@[simp] lemma amp_ltv (y : Z G) : (P.ltv y).amp = ‖y.s‖ * P.amp := by
  rw [amp, amp, ← integral_mul_left_eq_self _ y, ← integral_const_mul]
  simp [mul_left_comm]
lemma rev_smul_s_inv (z : Z G) :
    P.rev z⁻¹ • z⁻¹.s = star (P z • z.s) := by
  rw [rev_inv, Quaternion.star_smul, Z.s_inv, Quaternion.inv_def, Z.normSq_s,
    smul_smul, mul_comm _ z.R⁻¹, inv_mul_cancel_left₀ z.R_ne_zero]
@[simp] lemma q_rev : P.rev.q = star P.q := by
  rw [q, q, ← integral_inv_eq_self]
  simp_rw [rev_smul_s_inv]
  have : StarModule ℝ ℍ := ⟨fun r q => Quaternion.star_smul r q⟩
  exact ContinuousLinearEquiv.integral_comp_comm
    (starL ℝ : ℍ ≃L[ℝ] ℍ) _
@[simp] lemma amp_rev : P.rev.amp = P.amp := by
  rw [amp, amp, ← integral_inv_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simpa only [norm_star, norm_smul, Real.norm_of_nonneg (P.nonneg z),
    Real.norm_of_nonneg (P.rev.nonneg z⁻¹)] using congrArg norm (P.rev_smul_s_inv z)
lemma norm_q_sub_smul_le (c : ℍ) {ε : ℝ}
    (h : ∀ z ∈ P.support, dist z.s c ≤ ε) :
    ‖P.q - P.mass • c‖ ≤ P.mass * ε := by
  rw [q, mass, ← integral_smul_const, ← integral_mul_const,
    ← integral_sub P.integrable_q (P.integrable.smul_const c)]
  refine norm_integral_le_of_norm_le (P.integrable.mul_const ε)
    (Eventually.of_forall fun z => ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (P.nonneg z)]
  by_cases hz : z ∈ P.support
  · rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (h z hz) (P.nonneg z)
  · rw [P.eq_zero_of_notMem_support hz, zero_mul, zero_mul]

end Conjectures.Bsd.SeedC08.Profile

namespace Conjectures.Bsd.RankLowerIndependentRational.Energy

open Conjectures.Bsd.LowerWaveFV1

universe u

variable {G : QGroup}

structure ScalingLaw (h : Price G) : Prop where
  lower {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) :
    ↑((w - P.mass) * P.comass : ℝ) ≤ h w P
  rt {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) (y : Z G) :
    h w (P.rt y) = ↑y.R * h w P
  scale {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) {r : ℝ} (hr : 0 < r) :
    h (r*w) (P.scale r) = ↑(r^2 : ℝ) * h w P
def Statement : Prop :=
  ∀ ⦃tr : Nat.Primes → ℤ⦄ ⦃a : ℕ⦄ ⦃G : QGroup⦄ ⦃B : EvalBase.{u}⦄
    ⦃R : Rotation B G⦄ ⦃h : Price G⦄ ⦃c : Charge G⦄,
    RampLaw tr a → G.Full → R.Trace tr →
    CollisionLaw R h c → ScalingLaw h → PacketBound a h

end Conjectures.Bsd.RankLowerIndependentRational.Energy
