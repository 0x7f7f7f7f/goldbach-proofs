import Conjectures.Bsd.W28P709RoomTask.RoomLift.EnergySavings

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.RankLowerIndependentRational.Energy

open Conjectures.Bsd.LowerWaveFV1
variable {G : QGroup} {B : EvalBase}
set_option maxHeartbeats 1000000 in
lemma twirl (hG : G.Full) (g : ℍ) :
    ∫ x, (x : ℍ) * g * star (x : ℍ) ∂G.haar = g.re := by

  have hx (u : G) :
      let x := (u : ℍ)
      x * g * star x = (2 : ℝ) • (⟪x, 1⟫ • x * g) -
        (2 : ℝ) • (⟪x, star g⟫ • x) + star g := by
    dsimp
    rw [smul_mul_assoc, smul_smul, smul_smul, Quaternion.inner_def, star_one, mul_one,
      Quaternion.inner_def, star_star, ← Quaternion.mul_coe_eq_smul,
      ← Quaternion.coe_mul_eq_smul, ← Quaternion.self_add_star', ← Quaternion.self_add_star',
      mul_add, add_mul, star_mul, mul_assoc (star g), ← QGroup.inv_coe_eq_star,
      inv_mul_cancel₀ (QGroup.coe_ne_zero _), mul_one]
    abel
  simp only [hx]
  have hv : Continuous (fun u : G => (u : ℍ)) := continuous_subtype_val
  have hD : Continuous (fun u : G => ⟪(u : ℍ), 1⟫ • (u : ℍ)) :=
    (Continuous.inner (𝕜 := ℝ) hv continuous_const).smul hv
  have hB : Continuous (fun u : G => (2 : ℝ) • (⟪(u : ℍ), 1⟫ • (u : ℍ) * g)) :=
    (hD.mul (continuous_const (y := g))).const_smul (2 : ℝ)
  have hC : Continuous (fun u : G => (2 : ℝ) • (⟪(u : ℍ), star g⟫ • (u : ℍ))) :=
    ((Continuous.inner (𝕜 := ℝ) hv (continuous_const (y := star g))).smul hv).const_smul (2 : ℝ)
  have hA : Continuous (fun u : G => (2 : ℝ) • (⟪(u : ℍ), 1⟫ • (u : ℍ) * g) -
      (2 : ℝ) • (⟪(u : ℍ), star g⟫ • (u : ℍ))) := hB.sub hC
  rw [integral_add (haar_integrable hA) (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_sub (haar_integrable hB)
      (haar_integrable hC), integral_smul, integral_smul,
    integral_mul_const_of_integrable (haar_integrable hD), hG.cov, hG.cov,
    smul_mul_assoc, one_mul]
  ext <;> simp <;> ring
set_option maxHeartbeats 1000000 in
lemma twirl_inner (hG : G.Full) (g : G) (q r : ℍ) :
    ∫ x, ⟪q * ((x * g * x⁻¹ : G) : ℍ), r⟫ ∂G.haar = (g : ℍ).re * ⟪q,r⟫ := by
  have hc : Continuous (fun x : G => ((x * g * x⁻¹ : G) : ℍ)) :=
    continuous_subtype_val.comp ((continuous_id.mul continuous_const).mul continuous_inv)
  rw [integral_haar_inner (show Continuous (fun x : G => q * ((x * g * x⁻¹ : G) : ℍ)) from
      continuous_const.mul hc),
    integral_const_mul_of_integrable (haar_integrable hc)]
  simp only [MulMemClass.coe_mul, QGroup.coe_inv, QGroup.inv_coe_eq_star, twirl hG,
    Quaternion.mul_coe_eq_smul, real_inner_smul_left]
lemma re_crossing {tr : Nat.Primes → ℤ} {R : Rotation B G} (hR : R.Trace tr)
    (p : B.good) (ω : B.Ω p) {j : ℕ} (hj : j ∈ Finset.Icc 1 2) :
    ((R.h p ω ^ j : G) : ℍ).re = pairTrace tr p j / 2 := by
  rw [Finset.mem_Icc] at hj
  have hp : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
  simp only [pairTrace, ← hR p ω, mul_right_comm (2 : ℝ) (Real.sqrt _),
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hp).ne']
  obtain h|h : j = 1 ∨ j = 2 := by omega
  · simp [h]
  · simp [h, sq]
    have hh := QGroup.normSq_coe (R.h p ω)
    rw [Quaternion.normSq_def'] at hh
    linarith

variable (w v : Wave)
def inter (y : ℝ) : Set ℝ :=
  w.I ∩ Ioo (v.left - y) (v.right - y)
lemma mem_inter {y t : ℝ} :
    t ∈ inter w v y ↔ t ∈ w.I ∧ t+y ∈ v.I := by
  simp [inter, Wave.I, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
lemma measurableSet_inter (y : ℝ) :
    MeasurableSet (inter w v y) :=
  w.measurableSet_I.inter measurableSet_Ioo
def len (y : ℝ) : ℝ := volume.real (inter w v y)
lemma len_eq (y : ℝ) :
    len w v y =
      max (min w.right (v.right - y) - max w.left (v.left - y)) 0 := by
  rw [len, inter, Wave.I, Ioo_inter_Ioo, Real.volume_real_Ioo]
lemma harmonic_overlap (hG : G.Full) (g : G) :
    ∫ x, w.harmonic x * v.harmonic (x*g) ∂G.haar =
      w.b * v.b + 4 * ⟪w.q * (g : ℍ), v.q⟫ := by
  let y : Z G := ⟨0,g⁻¹⟩
  have h (x : G) : v.harmonic (x*g) = (v.rt y).harmonic x := by
    simp [Wave.harmonic_rt, y]
  simp_rw [h]
  rw [w.integral_harmonic_mul hG, inner_right_mul w.q v.q (g : ℍ)]
  simp [y, Z.s, QGroup.inv_coe_eq_star]
lemma overlap_wave (hG : G.Full) (x : Z G) :
    overlap (w.profile G) (v.profile G) x =
      len w v x.t * (Real.exp (-x.t/2) / (w.L * v.L)) *
      (w.b * v.b + 4 * ⟪w.q * (x.g : ℍ), v.q⟫) := by
  have h (z : Z G) :
      z.R * w.profile G z * v.profile G (z*x) =
        (inter w v x.t).indicator (fun _ => Real.exp (-x.t/2) / (w.L * v.L)) z.t *
        (w.harmonic z.g * v.harmonic (z.g*x.g)) := by
    by_cases hz : z.t ∈ inter w v x.t
    · obtain ⟨h1,h2⟩ := (mem_inter w v).mp hz
      rw [← Z.t_mul] at h2
      rw [indicator_of_mem hz, w.profile_of_mem h1, v.profile_of_mem h2, Wave.density,
        Wave.density, Z.R, Z.t_mul, Z.g_mul,
        show -x.t / 2 = z.t + -z.t / 2 + -(z.t + x.t) / 2 by ring,
        Real.exp_add, Real.exp_add]
      ring
    · rw [indicator_of_notMem hz, zero_mul]
      by_cases h1 : z.t ∈ w.I
      · rw [mem_inter, and_iff_right h1, ← Z.t_mul] at hz
        rw [v.profile_of_notMem hz, mul_zero]
      · rw [w.profile_of_notMem h1, mul_zero, zero_mul]
  simp_rw [overlap, h]
  rw [integral_kappa_mul _ (fun g => w.harmonic g * v.harmonic (g*x.g)),
    integral_indicator (measurableSet_inter ..), setIntegral_const, smul_eq_mul, len,
    harmonic_overlap w v hG]
set_option maxHeartbeats 1000000 in
lemma integral_overlap_twist (hG : G.Full) (z : Z G) :
    ∫ x, overlap (w.profile G) (v.profile G) (twist x z) ∂G.haar =
      len w v z.t * (Real.exp (-z.t/2) / (w.L * v.L)) *
      (w.b * v.b + 4 * ((z.g : ℍ).re * ⟪w.q, v.q⟫)) := by
  have hc : Continuous (fun x : G => ((x * z.g * x⁻¹ : G) : ℍ)) :=
    continuous_subtype_val.comp ((continuous_id.mul continuous_const).mul continuous_inv)
  have hi : Continuous (fun x : G => 4 * ⟪w.q * ((x * z.g * x⁻¹ : G) : ℍ), v.q⟫) :=
    continuous_const.mul (Continuous.inner (𝕜 := ℝ) (continuous_const.mul hc) continuous_const)
  simp only [overlap_wave _ _ hG, t_twist, g_twist]
  rw [integral_const_mul,
    integral_add (integrable_const _) (haar_integrable hi),
    integral_const, probReal_univ, one_smul, integral_const_mul, twirl_inner hG]
lemma avgSave_wave {tr : Nat.Primes → ℤ} {R : Rotation B G} (hG : G.Full) (hR : R.Trace tr)
    (p : B.good) :
    avgSave R (w.profile G) (v.profile G) p = logPrime p *
      ∑ j ∈ Finset.Icc 1 2,
        len w v ((j : ℕ)*logPrime p) * (Real.exp (-(j*logPrime p)/2) / (w.L * v.L)) *
        (w.b * v.b + 4 * (pairTrace tr p j / 2 * ⟪w.q, v.q⟫)) := by
  unfold avgSave
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_prod_symm _ (integrable_twist ..)]
  simp only [integral_overlap_twist _ _ hG, t_pow, g_pow, Rotation.α,
    re_crossing hR _ _ hj, integral_const, probReal_univ, one_smul]
def rect (f : ℝ → ℝ) : ℝ :=
  f (w.right-v.left) - f (w.right-v.right) - f (w.left-v.left) + f (w.left-v.right)
lemma rect_add (f g : ℝ → ℝ) :
    rect w v (fun x => f x + g x) = rect w v f + rect w v g := by
  unfold rect; ring
lemma rect_sub (f g : ℝ → ℝ) :
    rect w v (fun x => f x - g x) = rect w v f - rect w v g := by
  unfold rect; ring
lemma len_rect (y : ℝ) :
    len w v y = rect w v (fun x => max (-x - y) 0) := by
  rw [len_eq, rect]
  grind [w.left_lt_right, v.left_lt_right]
lemma rect_neg (f : ℝ → ℝ) :
    rect v w (fun x => f (-x)) = rect w v f := by
  simp only [rect, neg_sub]; ring
lemma lens_rect {y : ℝ} (hy : 0 ≤ y) :
    len w v y + len v w y = rect w v (fun x => max (|x| - y) 0) := by
  rw [len_rect, len_rect, rect_neg w v (fun x => max (x - y) 0), ← rect_add]
  congr 1
  funext x
  grind
def rampTerm (b : Nat.Primes → ℕ → ℝ) (p : Nat.Primes) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 2,
    let y := (j : ℕ) * logPrime p
    logPrime p * Real.exp (-y/2) * b p j * max (|x| - y) 0
lemma ramps_eq (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) (x : ℝ) :
    ∀ᶠ T : Finset S in atTop,
      ramps S b x = ∑ p ∈ T, rampTerm b p x := by
  have hf : {p : S | logPrime p ≤ |x|}.Finite :=
    (finite_logPrime_le _).preimage Subtype.val_injective.injOn
  filter_upwards [eventually_ge_atTop hf.toFinset] with T hT
  change ∑' p : S, rampTerm b p x = _
  refine tsum_eq_sum fun p hp => Finset.sum_eq_zero fun j hj => ?_
  have hl : |x| < logPrime p :=
    lt_of_not_ge fun h => hp (hT (hf.mem_toFinset.mpr h))
  apply mul_eq_zero_of_right
  exact max_eq_right (sub_nonpos.mpr (hl.le.trans
    (le_mul_of_one_le_left (SeedC07.logPrime_pos _).le
      (by exact_mod_cast (Finset.mem_Icc.mp hj).1))))
lemma ramps_rect (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) :
    ∀ᶠ T : Finset S in atTop,
      rect w v (ramps S b) = ∑ p ∈ T, rect w v (rampTerm b p) := by
  unfold rect
  filter_upwards [ramps_eq S b (w.right-v.left), ramps_eq S b (w.right-v.right),
    ramps_eq S b (w.left-v.left), ramps_eq S b (w.left-v.right)] with T ha hb hc hd
  rw [ha, hb, hc, hd, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
lemma rect_rampTerm (b : Nat.Primes → ℕ → ℝ) (p : Nat.Primes) :
    rect w v (rampTerm b p) = ∑ j ∈ Finset.Icc 1 2,
      logPrime p * Real.exp (-((j : ℕ) * logPrime p)/2) * b p j *
        (len w v (j * logPrime p) + len v w (j * logPrime p)) := by
  unfold rect rampTerm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [lens_rect w v (mul_nonneg (Nat.cast_nonneg _) (SeedC07.logPrime_pos _).le), rect]
  ring
lemma saved_wave {tr : Nat.Primes → ℤ} {R : Rotation B G} (hG : G.Full) (hR : R.Trace tr) :
    ∀ᶠ T : Finset B.good in atTop,
      (saved R T (w.profile G) (v.profile G) + saved R T (v.profile G) (w.profile G)) *
          (w.L * v.L) =
        w.b * v.b * rect w v (ramps B.good (fun _ _ => 1)) +
          2 * ⟪w.q, v.q⟫ * rect w v (ramps B.good (pairTrace tr)) := by
  filter_upwards [ramps_rect w v B.good (fun _ _ => 1), ramps_rect w v B.good (pairTrace tr)]
    with T hs he
  rw [hs,he]
  unfold saved
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [avgSave_wave _ _ hG hR, rect_rampTerm, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm w.q v.q]
  field_simp [w.L_pos.ne', v.L_pos.ne']
  ring

end Conjectures.Bsd.RankLowerIndependentRational.Energy

namespace Conjectures.Bsd.RankLowerIndependentRational.Energy

open Conjectures.Bsd.LowerWaveFV1
variable {G : QGroup} {B : EvalBase}
end Conjectures.Bsd.RankLowerIndependentRational.Energy

namespace Conjectures.Bsd.RankLowerIndependentRational

open Conjectures.Bsd.LowerWaveFV1 Energy

lemma Coarse.rect_bound {f : ℝ → ℝ} (hf : Coarse f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w v : Wave,
      |rect w v f| ≤ C * (Real.sqrt w.L * Real.sqrt v.L) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨4*C, by positivity, fun w v => ?_⟩
  have h1 (d : ℝ) (u : Wave) (x y : ℝ) (he : x-y = u.L) (hd : u.L ≤ d) :
      |f x - f y| ≤ C * (2 * d) := by
    apply (h x y).trans
    rw [he, abs_of_pos u.L_pos]
    gcongr
    linarith [u.one_lt_L]
  rcases le_total v.L w.L with hv|hw
  · have hd : v.L ≤ Real.sqrt w.L * Real.sqrt v.L :=
      (Real.mul_self_sqrt v.L_pos.le).symm.le.trans (by gcongr)
    have h2 (x : ℝ) := abs_le.mp
      (h1 _ v (x-v.left) (x-v.right) (by unfold Wave.L; ring) hd)
    rw [rect, abs_le]
    constructor <;> linarith only [h2 w.left, h2 w.right]
  · have hd : w.L ≤ Real.sqrt w.L * Real.sqrt v.L :=
      (Real.mul_self_sqrt w.L_pos.le).symm.le.trans (by gcongr)
    have h2 (x : ℝ) := abs_le.mp
      (h1 _ w (w.right-x) (w.left-x) (by unfold Wave.L; ring) hd)
    rw [rect, abs_le]
    constructor <;> linarith only [h2 v.left, h2 v.right]
end Conjectures.Bsd.RankLowerIndependentRational

namespace Conjectures.Bsd.RankLowerIndependentRational.Energy

open Conjectures.Bsd.LowerWaveFV1
variable {G : QGroup} {B : EvalBase}
lemma rect_poly (w v : Wave) (a : ℝ) :
    rect w v (fun x => a * x^2 / 2) = a * (w.L * v.L) := by
  rw [rect, Wave.L, Wave.L]
  ring
lemma rect_exp (w v : Wave) :
    (w.mass * v.comass + v.mass * w.comass) * (w.L * v.L) =
      w.b * v.b * rect w v (fun x => 4 * (Real.exp (x/2) + Real.exp (-x/2))) := by
  rw [w.comass_eq, v.comass_eq, Wave.mass, Wave.mass, rect]
  simp only [neg_sub]
  simp only [sub_eq_add_neg, add_div, Real.exp_add]
  field_simp [w.L_pos.ne', v.L_pos.ne']
  ring
lemma inner_waves (w v : Wave) :
    |2 * ⟪w.q, v.q⟫| ≤ w.b * v.b := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (by linarith [w.amp, w.b_nonneg]) (by linarith [v.amp, v.b_nonneg])
    (norm_nonneg _) w.b_nonneg
lemma δ_mul (w : Wave) : w.δ * w.L = w.b * Real.sqrt w.L := by
  rw [Wave.δ, div_mul_eq_mul_div,
    div_eq_iff (Real.sqrt_pos.mpr w.L_pos).ne',
    mul_assoc, Real.mul_self_sqrt w.L_pos.le]
def defect (R : Rotation B G) (T : Finset B.good) (a : ℕ) (p q : Packet) : ℝ :=
  (p.mass * q.comass + q.mass * p.comass) - 2 * ⟪p.q, q.q⟫ * a -
    (saved R T (p.profile G) (q.profile G) + saved R T (q.profile G) (p.profile G))

section
variable (R : Rotation B G) (T : Finset B.good) (a : ℕ) (p p' q : Packet)
@[simp] lemma defect_zero : defect R T a 0 q = 0 := by simp [defect]
lemma defect_symm : defect R T a p q = defect R T a q p := by
  unfold defect; rw [real_inner_comm]; ring
lemma defect_add : defect R T a (p+p') q = defect R T a p q + defect R T a p' q := by
  simp [defect, inner_add_left, saved_add_left, saved_add_right]; ring

end

variable {tr : Nat.Primes → ℤ} {R : Rotation B G} {a : ℕ}
lemma defect_wave (hG : G.Full) (hR : R.Trace tr) (w v : Wave) :
    ∀ᶠ T : Finset B.good in atTop,
      defect R T a w.packet v.packet * (w.L * v.L) =
        -(w.b * v.b * rect w v (fun x =>
          ramps B.good (fun _ _ => 1) x - 4 * (Real.exp (x/2) + Real.exp (-x/2))) +
          2 * ⟪w.q, v.q⟫ * rect w v (fun x =>
            ramps B.good (pairTrace tr) x + a * x^2 / 2)) := by
  filter_upwards [saved_wave w v hG hR] with T h
  simp only [defect, Packet.mass_packet, Packet.comass_packet, Packet.q_packet,
    Packet.profile_packet]
  rw [sub_mul, sub_mul, h, rect_exp, rect_sub, rect_add, rect_poly]
  ring
lemma defect_bound_wave (hr : RampLaw tr a) (hG : G.Full) (hR : R.Trace tr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w v : Wave, ∀ᶠ T : Finset B.good in atTop,
      |defect R T a w.packet v.packet| ≤ C * (w.δ * v.δ) := by
  obtain ⟨C,hC,h1⟩ := (hr.scalar _ B.cofinite).rect_bound
  obtain ⟨D,hD,h2⟩ := (hr.elliptic _ B.cofinite).rect_bound
  refine ⟨C+D, add_nonneg hC hD, fun w v => ?_⟩
  filter_upwards [defect_wave (a := a) hG hR w v] with T h
  have hL := mul_pos w.L_pos v.L_pos
  apply le_of_mul_le_mul_right _ hL
  nth_rw 1 [← abs_of_pos hL]
  rw [← abs_mul, h, abs_neg, mul_assoc (C+D), mul_mul_mul_comm w.δ,
    δ_mul, δ_mul]
  have hb := mul_nonneg w.b_nonneg v.b_nonneg
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hb, abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h1 w v) hb)
    (mul_le_mul (inner_waves w v) (h2 w v) (abs_nonneg _) hb)).trans_eq (by ring)
theorem defect_bound (hr : RampLaw tr a) (hG : G.Full) (hR : R.Trace tr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : Packet, ∀ᶠ T : Finset B.good in atTop,
      |defect R T a p q| ≤ C * (p.δ * q.δ) := by
  obtain ⟨C,hC,h⟩ := defect_bound_wave hr hG hR
  let P (p q : Packet) := ∀ᶠ T : Finset B.good in atTop,
    |defect R T a p q| ≤ C * (p.δ * q.δ)
  have extend (p q : Packet) (hp : ∀ w : Wave, P w.packet q) : P p q := by
    induction p using Packet.induction with
    | zero => simp [P]
    | wave w => exact hp w
    | add x y hx hy =>
      filter_upwards [hx, hy] with T h1 h2
      rw [defect_add, Packet.δ_add, add_mul, mul_add]
      exact (abs_add_le ..).trans (add_le_add h1 h2)
  refine ⟨C,hC, fun p q => extend p q fun w => ?_⟩
  have h' := extend q w.packet fun v => by simpa [P] using h v w
  simpa only [P, defect_symm _ _ _ q w.packet, mul_comm q.δ] using h'

end Conjectures.Bsd.RankLowerIndependentRational.Energy
