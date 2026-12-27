import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_37_EnergyWave

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd.SeedC04.Band

lemma mem_strip_translate {G : QGroup} (I : Band) {z : Z G} (w : Z G) :
    z ∈ (I.translate w.t).strip ↔ z * w⁻¹ ∈ I.strip := by
  simp [carrier, ← sub_eq_add_neg, sub_lt_iff_lt_add, lt_sub_iff_add_lt]

end Conjectures.Bsd.SeedC04.Band

namespace Conjectures.Bsd.RankLowerIndependentRational.Energy

open Conjectures.Bsd.LowerWaveFV1
variable {G : QGroup} {B : EvalBase}

structure Local (I : Band) (P : Profile G) : Prop where
  lsc : P.Lsc
  supp : P.support ⊆ I.strip

variable {I : Band} {P Q : Profile G}

namespace Local
lemma zero : Local I (0 : Profile G) := ⟨Profile.lsc_zero, by simp⟩
lemma add (hP : Local I P) (hQ : Local I Q) : Local I (P + Q) :=
  ⟨hP.lsc.add hQ.lsc, by rw [Profile.support_add]; exact union_subset hP.supp hQ.supp⟩
lemma sup (hP : Local I P) (hQ : Local I Q) : Local I (P ⊔ Q) :=
  ⟨hP.lsc.sup hQ.lsc, by rw [Profile.support_sup]; exact union_subset hP.supp hQ.supp⟩
lemma inf (hP : Local I P) (hQ : Local I Q) : Local I (P ⊓ Q) :=
  ⟨hP.lsc.inf hQ.lsc, (Profile.support_mono inf_le_left).trans hP.supp⟩
lemma scale (hP : Local I P) (r : ℝ) : Local I (P.scale r) := by
  refine ⟨hP.lsc.scale _, fun z hz => hP.supp ?_⟩
  intro h
  apply hz
  rw [Profile.scale_apply, h, mul_zero]
lemma mono (hP : Local I P) {J : Band} (h : I ≤ J) : Local J P :=
  ⟨hP.lsc, hP.supp.trans (Band.strip_mono h)⟩
lemma rt (hP : Local I P) (y : Z G) : Local (I.translate y.t) (P.rt y) :=
  ⟨hP.lsc.rt _, fun _ hz => (I.mem_strip_translate y).mpr (hP.supp hz)⟩
lemma box (hP : Local I P) : ∃ A : Box, P ≤ A.profile :=
  ⟨⟨I,P.height,P.height_nonneg⟩, (Box.le_profile_iff _).mpr ⟨hP.supp,P.le_height⟩⟩

end Local

section Square
def post (f : ℝ → ℝ) (hf : Continuous f) (hm : Monotone f) (hz : f 0 = 0)
    (P : Profile G) : Profile G where
  toFun z := f (P z)
  nonneg z := hz.ge.trans (hm (P.nonneg z))
  measurable := hf.measurable.comp P.measurable
  bddAbove := Profile.bddAbove_of_le _ (fun z => hm (P.le_height z))
  hasCompactSupport := P.hasCompactSupport.comp_left hz
lemma Local.post (hP : Local I P) {f : ℝ → ℝ} (hf : Continuous f)
    (hm : Monotone f) (hz : f 0 = 0) : Local I (Energy.post f hf hm hz P) :=
  ⟨hf.comp_lowerSemicontinuous hP.lsc hm, fun _ h => hP.supp (fun h' => h ((congrArg f h').trans hz))⟩
def root : Profile G → Profile G :=
  post Real.sqrt Real.continuous_sqrt Real.sqrt_monotone Real.sqrt_zero
def square : Profile G → Profile G :=
  post (fun t => max t 0 ^ 2) (by fun_prop)
    (fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ h) _) (by simp)
lemma Local.root (hP : Local I P) : Local I (Energy.root P) :=
  hP.post _ _ _
lemma Local.square (hP : Local I P) : Local I (Energy.square P) :=
  hP.post _ _ _
@[simp] lemma root_apply (P : Profile G) (z : Z G) :
    root P z = Real.sqrt (P z) := rfl
@[simp] lemma square_apply (P : Profile G) (z : Z G) :
    square P z = P z ^ 2 := by
  change max (P z) 0 ^ 2 = _
  rw [max_eq_left (P.nonneg z)]
@[simp] lemma root_zero : root (0 : Profile G) = 0 := by refine Profile.ext fun _ => ?_; simp
@[simp] lemma root_square (P : Profile G) : root (square P) = P := by
  refine Profile.ext fun _ => ?_; simp [Real.sqrt_sq, P.nonneg]
@[simp] lemma root_rt (P : Profile G) (y : Z G) :
    root (P.rt y) = (root P).rt y := rfl
@[simp] lemma root_sup (P Q : Profile G) : root (P ⊔ Q) = root P ⊔ root Q :=
  Profile.ext fun _ => Real.sqrt_monotone.map_max
@[simp] lemma root_inf (P Q : Profile G) : root (P ⊓ Q) = root P ⊓ root Q :=
  Profile.ext fun _ => Real.sqrt_monotone.map_min
lemma root_scale (P : Profile G) {r : ℝ} (hr : 0 ≤ r) :
    root (P.scale r) = (root P).scale (Real.sqrt r) := by
  refine Profile.ext fun _ => ?_
  simp [Profile.scale_apply_of_nonneg, hr, Real.sqrt_mul]

end Square
private lemma root_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℝ) :
    2 * d * |Real.sqrt a - Real.sqrt b| ≤ |a - b| + d^2 := by
  have h : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a - b| := by
    rw [pow_two]
    calc
      _ ≤ |Real.sqrt a - Real.sqrt b| * |Real.sqrt a + Real.sqrt b| := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_le]
        exact ⟨by linarith [Real.sqrt_nonneg a, le_abs_self (Real.sqrt a + Real.sqrt b)],
          by linarith [Real.sqrt_nonneg b, le_abs_self (Real.sqrt a + Real.sqrt b)]⟩
      _ = _ := by
        rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [sq_nonneg (|Real.sqrt a - Real.sqrt b| - d)]
lemma Local.dist_root_sq (hP : Local I P) (hQ : Local I Q) :
    dist (Energy.root P) (Energy.root Q) ^ 2 ≤ dist P Q := by
  let U := Energy.root P
  let V := Energy.root Q
  let d := dist U V
  let s := I.strip (G := G)
  have hi : Integrable (s.indicator (fun _ => d^2)) (kappa G) :=
    (integrable_indicator_iff I.measurableSet_strip).mpr
      (integrableOn_const I.isBounded_strip.measure_lt_top.ne)
  have h :
      2*d * dist U V ≤ dist P Q + I.ell * d^2 := by
    rw [U.dist_eq, P.dist_eq, ← integral_const_mul]
    rw [show I.ell * d^2 = ∫ z, s.indicator (fun _ => d^2) z ∂(kappa G) by
      rw [integral_indicator I.measurableSet_strip, setIntegral_const, Band.kappa_real_strip,
        smul_eq_mul]]
    have hj : Integrable (fun z => |P z - Q z|) (kappa G) :=
      (P.integrable.sub Q.integrable).abs
    rw [← integral_add hj hi]
    apply integral_mono ((U.integrable.sub V.integrable).abs.const_mul _) (hj.add hi)
    intro z
    change 2*d * |Real.sqrt (P z) - Real.sqrt (Q z)| ≤ |P z - Q z| + _
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz]
      exact root_bound (P.nonneg z) (Q.nonneg z) d
    · have hp : P z = 0 := by_contra fun h => hz (hP.supp h)
      have hq : Q z = 0 := by_contra fun h => hz (hQ.supp h)
      simp [hp, hq, hz]
  change d^2 ≤ _
  have hh := mul_le_mul_of_nonneg_right (show I.ell ≤ 1 by linarith [I.ell_le]) (sq_nonneg d)
  change 2*d*d ≤ _ at h
  linarith
lemma Local.dist_root (hP : Local I P) (hQ : Local I Q) :
    dist (Energy.root P) (Energy.root Q) ≤ Real.sqrt (dist P Q) :=
  Real.le_sqrt_of_sq_le (hP.dist_root_sq hQ)
lemma Local.mass_mul_comass_root (hP : Local I P) :
    (Energy.root P).mass * (Energy.root P).comass ≤ Real.exp 1 * P.comass := by
  have he : I.nuHi ≤ Real.exp 1 * I.nuLo := by
    rw [Band.nuHi, Band.nuLo, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [I.small])
  set U := Energy.root P
  calc
    _ ≤ U.mass * (I.nuHi * U.mass) := mul_le_mul_of_nonneg_left
      (U.comass_le fun z hz => (I.R_lt_nuHi (hP.root.supp hz)).le) U.mass_nonneg
    _ = I.nuHi * U.mass^2 := by ring
    _ ≤ Real.exp 1 * I.nuLo * P.mass := by
      have hm : U.mass^2 ≤ P.mass := by
        simpa only [root_zero, Profile.dist_zero] using hP.dist_root_sq Local.zero
      exact mul_le_mul he hm (sq_nonneg _) (I.nuHi_pos.le.trans he)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (P.le_comass fun z hz => (I.nuLo_lt_R (hP.supp hz)).le) (Real.exp_pos _).le

end Conjectures.Bsd.RankLowerIndependentRational.Energy

namespace Conjectures.Bsd.RankLowerIndependentRational.Energy

open Conjectures.Bsd.LowerWaveFV1
variable {G : QGroup} {B : EvalBase}

structure Model (B : EvalBase) (G : QGroup) where
  R : Rotation B G
  h : Price G
  c : Charge G
  collision : CollisionLaw R h c
  scaling : ScalingLaw h

namespace Model

variable (m : Model B G) {I : Band} {P Q : Profile G}
def F (P : Profile G) (w : ℝ) : EReal :=
  m.h w P - ↑(w * P.comass : ℝ)
def ξ (P : Profile G) : EReal := atTop.limUnder (m.F P)
lemma ξ_box {a : Box} (hp : P.Lsc) (ha : P ≤ a.profile) :
    m.ξ P = m.c a P :=
  (m.collision.limit hp ha).limUnder_eq
lemma tendsto_F (hp : Local I P) : Tendsto (m.F P) atTop (𝓝 (m.ξ P)) := by
  obtain ⟨a,h⟩ := hp.box
  rw [m.ξ_box hp.lsc h]
  exact m.collision.limit hp.lsc h
@[simp] lemma ξ_zero : m.ξ 0 = 0 := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with w hw
  simp [F, m.collision.zero hw]
lemma ξ_lower (hp : Local I P) :
    ↑(-(P.mass * P.comass) : ℝ) ≤ m.ξ P := by
  apply ge_of_tendsto (m.tendsto_F hp)
  filter_upwards [eventually_gt_atTop P.mass] with w hw
  rw [F, show -(P.mass * P.comass) = (w - P.mass)*P.comass - w*P.comass by ring,
    EReal.coe_sub, sub_eq_add_neg _ (↑(w * P.comass : ℝ) : EReal), sub_eq_add_neg _ (↑(w * P.comass : ℝ) : EReal)]
  exact add_le_add_left (m.scaling.lower hp.lsc hw) _
lemma ξ_rt (hp : Local I P) (y : Z G) :
    m.ξ (P.rt y) = ↑y.R * m.ξ P := by
  apply Tendsto.limUnder_eq
  apply (EReal.Tendsto.const_mul (m.tendsto_F hp) (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).congr'
  filter_upwards [eventually_gt_atTop P.mass] with w hw
  rw [F, F, m.scaling.rt hp.lsc hw,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr y.R_pos.le) (EReal.coe_ne_top _),
    Profile.comass_rt, ← EReal.coe_mul, mul_left_comm y.R w]
lemma ξ_scale (hp : Local I P) {r : ℝ} (hr : 0 < r) :
    m.ξ (P.scale r) = ↑(r^2 : ℝ) * m.ξ P := by
  have ht : Tendsto (fun w => r*w) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id
  apply tendsto_nhds_unique ((m.tendsto_F (hp.scale r)).comp ht)
  apply (EReal.Tendsto.const_mul (m.tendsto_F hp) (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).congr'
  filter_upwards [eventually_gt_atTop P.mass] with w hw
  rw [Function.comp_apply, F, F, m.scaling.scale hp.lsc hw hr,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (sq_nonneg r)) (EReal.coe_ne_top _),
    P.comass_scale_of_nonneg hr.le, ← EReal.coe_mul,
    show r^2 * (w * P.comass) = r*w * (r * P.comass) by ring]
lemma ξ_lattice (hp : Local I P) (hq : Local I Q) :
    m.ξ (P ⊔ Q) + m.ξ (P ⊓ Q) ≤ m.ξ P + m.ξ Q := by
  obtain ⟨a,h⟩ := (hp.sup hq).box
  have hp' := le_sup_left.trans h
  have hq' := le_sup_right.trans h
  rw [m.ξ_box (hp.sup hq).lsc h, m.ξ_box (hp.inf hq).lsc (inf_le_left.trans hp'),
    m.ξ_box hp.lsc hp', m.ξ_box hq.lsc hq']
  exact m.collision.lattice ..
def A (P : Profile G) : EReal := m.ξ (root P) + ↑(Real.exp 1 * P.comass : ℝ)
@[simp] lemma A_zero : m.A 0 = 0 := by simp [A]
lemma A_nonneg (hp : Local I P) : 0 ≤ m.A P := by
  unfold A
  refine le_trans ?_ (add_le_add_left (m.ξ_lower hp.root) _)
  rw [← EReal.coe_add, EReal.coe_nonneg]
  linarith [hp.mass_mul_comass_root]
lemma A_rt (hp : Local I P) (y : Z G) :
    m.A (P.rt y) = ↑y.R * m.A P := by
  rw [A, root_rt, m.ξ_rt hp.root, Profile.comass_rt, A,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr y.R_pos.le)
      (EReal.coe_ne_top _), ← EReal.coe_mul, mul_left_comm y.R (Real.exp 1)]
lemma A_scale (hp : Local I P) {r : ℝ} (hr : 0 ≤ r) :
    m.A (P.scale r) = ↑r * m.A P := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  rw [A, root_scale P hr, m.ξ_scale hp.root (Real.sqrt_pos.mpr h),
    Real.sq_sqrt hr, P.comass_scale_of_nonneg hr, A,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hr)
      (EReal.coe_ne_top _), ← EReal.coe_mul, mul_left_comm r (Real.exp 1)]
lemma A_lattice (hp : Local I P) (hq : Local I Q) :
    m.A (P ⊔ Q) + m.A (P ⊓ Q) ≤ m.A P + m.A Q := by
  have he : (P ⊔ Q) + (P ⊓ Q) = P + Q := by
    refine Profile.ext fun _ => ?_
    simp [max_add_min]
  unfold A
  rw [root_sup, root_inf, add_add_add_comm, add_add_add_comm (m.ξ (root P))]
  apply add_le_add (m.ξ_lattice hp.root hq.root)
  rw [← EReal.coe_add, ← mul_add, ← Profile.comass_add, he, Profile.comass_add, mul_add,
    EReal.coe_add]
lemma ξ_le_A_square (P : Profile G) : m.ξ P ≤ m.A (square P) := by
  rw [A, root_square]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr
    (mul_nonneg (Real.exp_pos _).le (square P).comass_nonneg))
lemma shift_le (x : EReal) (r s : ℝ) : x + ↑r ≤ ↑s ↔ x ≤ ↑(s-r : ℝ) := by
  simpa only [← EReal.coe_add, sub_add_cancel] using
    ((EReal.addLECancellable_coe r).add_le_add_iff_right (b := x) (c := ↑(s-r : ℝ)))
lemma A_lsc (hp : Local I P) {s : ℕ → Profile G} (hs : ∀ n, Local I (s n))
    (ht : Tendsto s atTop (𝓝 P)) {D : ℝ} (hb : ∀ n z, s n z ≤ D)
    {b : ℝ} (h : ↑b < m.A P) :
    ∀ᶠ n in atTop, ↑b < m.A (s n) := by
  have hr : Tendsto (fun n => root (s n)) atTop (𝓝 (root P)) := by
    rw [tendsto_iff_dist_tendsto_zero] at *
    refine squeeze_zero (fun n => dist_nonneg) (fun n => (hs n).dist_root hp) ?_
    simpa using ht.sqrt
  have hc := (Profile.continuousOn_comass I.isBounded_strip P hp.supp).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall fun n => (hs n).supp⟩)
  let a := I.box (max (Real.sqrt D) (root P).height)
  have hP : root P ≤ a.profile :=
    a.le_profile_iff.mpr ⟨hp.root.supp, fun z =>
      ((root P).le_height z).trans ((le_max_right ..).trans (le_max_left ..))⟩
  have hn (n) : root (s n) ≤ a.profile :=
    a.le_profile_iff.mpr ⟨(hs n).root.supp, fun z =>
      (Real.sqrt_le_sqrt (hb n z)).trans ((le_max_left ..).trans (le_max_left ..))⟩
  rw [A, m.ξ_box hp.root.lsc hP, ← not_le, shift_le, not_le] at h
  obtain ⟨d,h1,h2⟩ := EReal.exists_between_coe_real h
  have hd := (tendsto_const_nhds.sub (hc.const_mul _)).eventually
    (gt_mem_nhds (EReal.coe_lt_coe_iff.mp h1))
  filter_upwards [hd, hr.eventually (m.collision.lsc a (root P) _ h2)] with n hn1 hn2
  rw [A, m.ξ_box (hs n).root.lsc (hn n), ← not_le, shift_le, not_le]
  exact (EReal.coe_lt_coe_iff.mpr hn1).trans hn2

structure Can (I : Band) (P : Profile G) (r : ℝ) : Prop extends Local I P where
  bound : m.A P ≤ ↑r

namespace Can

variable {m} {b d : ℝ}
lemma mono (hp : m.Can I P b) (h : b ≤ d) : m.Can I P d :=
  ⟨hp.toLocal, hp.bound.trans (EReal.coe_le_coe h)⟩
lemma band (hp : m.Can I P b) {J : Band} (h : P.support ⊆ J.strip) :
    m.Can J P b :=
  ⟨⟨hp.lsc,h⟩, hp.bound⟩
lemma zero : m.Can I 0 0 := ⟨Local.zero, by simp⟩
lemma scale (hp : m.Can I P b) {r : ℝ} (hr : 0 ≤ r) :
    m.Can I (P.scale r) (r*b) := by
  refine ⟨hp.toLocal.scale _, ?_⟩
  rw [m.A_scale hp.toLocal hr, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hp.bound (EReal.coe_nonneg.mpr hr)
lemma rt (hp : m.Can I P b) (y : Z G) :
    m.Can (I.translate y.t) (P.rt y) (y.R*b) := by
  refine ⟨hp.toLocal.rt _, ?_⟩
  rw [m.A_rt hp.toLocal, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hp.bound (EReal.coe_nonneg.mpr y.R_pos.le)
lemma inf (hp : m.Can I P b) (hq : m.Can I Q d) : m.Can I (P ⊓ Q) (b+d) := by
  refine ⟨hp.toLocal.inf hq.toLocal, ?_⟩
  rw [EReal.coe_add]
  exact (le_add_of_nonneg_left (m.A_nonneg (hp.toLocal.sup hq.toLocal))).trans
    ((m.A_lattice hp.toLocal hq.toLocal).trans (add_le_add hp.bound hq.bound))
lemma nonneg (hp : m.Can I P b) : 0 ≤ b :=
  EReal.coe_nonneg.mp ((m.A_nonneg hp.toLocal).trans hp.bound)
lemma limit (hp : Local I P) {s : ℕ → Profile G} (hs : ∀ n, m.Can I (s n) b)
    (ht : Tendsto s atTop (𝓝 P)) {D : ℝ} (hb : ∀ n z, s n z ≤ D) :
    m.Can I P b := by
  refine ⟨hp, ?_⟩
  by_contra! h
  obtain ⟨n,hn⟩ := (m.A_lsc hp (fun n => (hs n).toLocal) ht hb h).exists
  exact hn.not_ge (hs n).bound

end Can
lemma can_square (hp : Local I P) (h : m.ξ P ≠ ⊤) :
    ∃ b, m.Can I (square P) b := by
  obtain ⟨b,hb,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
  refine ⟨b + Real.exp 1 * (square P).comass, hp.square, ?_⟩
  rw [A, root_square, EReal.coe_add]
  exact add_le_add_left hb.le _

end Model
end Conjectures.Bsd.RankLowerIndependentRational.Energy
