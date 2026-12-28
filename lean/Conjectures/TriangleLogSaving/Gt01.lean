import Mathlib
import Conjectures.TriangleLogSaving.Tg02
import Conjectures.MolsTen.AnalyticIteratedDerivFactorialLeading
noncomputable section
open Filter Topology
open scoped ComplexConjugate
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace GTS
open TG02
private lemma log_dist (v a : ℝ) {ρ : ℂ} (hr : ρ.re = 1/2) :
    Real.log ‖ρ - pt v a‖ = radial a (v - ρ.im) := by
  have h : ‖ρ - pt v a‖^2 = a^2 + (v - ρ.im)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, pt, Complex.add_re, Complex.add_im,
      z_re, z_im, Complex.ofReal_re, Complex.ofReal_im, hr]
    ring
  rw [radial, ← h, Real.log_pow]
  norm_num

private lemma log_factor (v a : ℝ) (ha : a ≠ 0) {ρ : ℂ} (hr : ρ.re = 1/2) (hn : ρ ≠ 0) :
    Real.log ‖weierstrassPrimaryFactor 1 (pt v a / ρ)‖ =
      radial a (v - ρ.im) - Real.log ‖ρ‖ + (pt v a / ρ).re := by
  have hne : ρ - pt v a ≠ 0 := by
    intro e
    have h := congrArg Complex.re (sub_eq_zero.mp e)
    simp [pt, hr, ha] at h
  have h : 1 - pt v a / ρ = (ρ - pt v a) / ρ := by rw [sub_div, div_self hn]
  simp only [weierstrassPrimaryFactor, Finset.Icc_self, Finset.sum_singleton,
    pow_one, Nat.cast_one, div_one, h, norm_mul, norm_div, Complex.norm_exp]
  rw [Real.log_mul (div_ne_zero (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hn))
        (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hn), log_dist _ _ hr]

private lemma logs_of_prod {f : ℕ → ℂ} {P : ℂ} (h : HasProd f P) (hP : P ≠ 0)
    (hf : ∀ n, f n ≠ 0) : HasSum (fun n => Real.log ‖f n‖) (Real.log ‖P‖) := by
  have ht : Tendsto (fun s : Finset ℕ => ∏ n ∈ s, f n) atTop (𝓝 P) := h
  have hl := ht.norm.log (norm_ne_zero_iff.mpr hP)
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, Real.log ‖f n‖) atTop _
  refine hl.congr' (Eventually.of_forall fun s => ?_)
  rw [Complex.norm_prod, Real.log_prod (fun n _ => norm_ne_zero_iff.mpr (hf n))]

private def term (v a : ℝ) (ρ : ℂ) :=
  radial a (v - ρ.im) - Real.log ‖ρ‖ + (pt v a / ρ).re

private def total (v a : ℝ) (B : ℂ) :=
  Real.log ‖xi (pt v a)‖ - Real.log ‖(1/2 : ℂ)‖ - (B * pt v a).re

private lemma displaced (rh : RiemannHypothesis) {r : ℕ → ℂ} {B : ℂ}
    (hr : ∀ n, r n ∈ CriticalStripZeros)
    (hs : Summable (fun n => ‖r n‖ ^ (-2 : ℝ)))
    (hf : ∀ s, xi s = (1/2 : ℂ) * Complex.exp (B*s) * canonicalProduct r 1 s)
    (v a : ℝ) (ha : a ≠ 0) :
    HasSum (fun n => term v a (r n)) (total v a B) := by
  have hn (n : ℕ) : r n ≠ 0 := by
    intro e
    have h := (hr n).2.1
    simp [e] at h
  have hs' : Summable (fun n => ‖r n‖ ^ (-((1 + 1 : ℕ) : ℝ))) := by
    simpa only [show (((1+1 : ℕ) : ℝ)) = 2 by norm_num] using hs
  have hP : canonicalProduct r 1 (pt v a) ≠ 0 := by
    intro e
    apply xi_ne rh v ha
    rw [hf, e, mul_zero]
  have hne (n : ℕ) : weierstrassPrimaryFactor 1 (pt v a / r n) ≠ 0 := by
    rw [ne_eq, weierstrassPrimaryFactor_eq_zero_iff, div_eq_one_iff_eq (hn n)]
    exact fun e => hP ((canonicalProduct_eq_zero_iff hn hs' _).mpr ⟨n, e⟩)
  have hlog := logs_of_prod (multipliable_canonicalProduct hn hs' (pt v a)).hasProd hP hne
  have he : total v a B = Real.log ‖canonicalProduct r 1 (pt v a)‖ := by
    have hh : ‖(1/2:ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by norm_num)
    rw [total, hf, norm_mul, norm_mul, Complex.norm_exp,
      Real.log_mul (mul_ne_zero hh (Real.exp_pos _).ne') (norm_ne_zero_iff.mpr hP),
      Real.log_mul hh (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [he]
  exact hlog.congr_fun fun n => (log_factor v a ha (AM110Seed.root_re rh (hr n)) (hn n)).symm

private lemma linear_cancel (f : ℂ → ℂ) (hf : ∀ x y, f (x+y) = f x + f y)
    (v a b : ℝ) :
    (f (pt v a)).re + (f (pt v (-a))).re = (f (pt v b)).re + (f (pt v (-b))).re := by
  rw [← Complex.add_re, ← Complex.add_re, ← hf, ← hf,
    show pt v a + pt v (-a) = pt v b + pt v (-b) by simp only [pt, Complex.ofReal_neg]; ring]

private lemma symmetric_sum (rh : RiemannHypothesis) {r : ℕ → ℂ} {B : ℂ}
    (hr : ∀ n, r n ∈ CriticalStripZeros)
    (hs : Summable (fun n => ‖r n‖ ^ (-2 : ℝ)))
    (hf : ∀ s, xi s = (1/2 : ℂ) * Complex.exp (B*s) * canonicalProduct r 1 s)
    (v a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    HasSum (fun n => radial a (v - (r n).im) - radial b (v - (r n).im))
      (Real.log ‖xi (pt v a)‖ - Real.log ‖xi (pt v b)‖) := by
  have hd := displaced rh hr hs hf v
  have H := (((hd a ha).add (hd (-a) (neg_ne_zero.mpr ha))).sub
    ((hd b hb).add (hd (-b) (neg_ne_zero.mpr hb)))).div_const 2
  have he : Real.log ‖xi (pt v a)‖ - Real.log ‖xi (pt v b)‖ =
      (total v a B + total v (-a) B - (total v b B + total v (-b) B))/2 := by
    simp only [total, reflected]
    linarith only [linear_cancel (fun x => B*x) (mul_add B) v a b]
  rw [he]
  apply H.congr_fun
  intro n
  simp only [term, radial, neg_sq]
  linarith only [linear_cancel (fun x => x / r n) (fun x y => add_div x y (r n)) v a b]
private lemma group_zeros (rh : RiemannHypothesis) {r : ℕ → ℂ}
    (hr : ∀ n, r n ∈ CriticalStripZeros)
    (hfin : ∀ R : ℝ, {n | ‖r n‖ ≤ R}.Finite)
    (hc : ∀ ρ ∈ CriticalStripZeros, {n | r n = ρ}.ncard = analyticOrderNatAt riemannZeta ρ)
    {f : ℝ → ℝ} {s : ℝ} (h : HasSum (fun n => f (r n).im) s) :
    HasSum (fun u => w u * f u) s := by
  classical
  apply lift_heights rh
  let g (n : ℕ) : CriticalStripZeros := ⟨r n, hr n⟩
  apply (h.tsum_fiberwise g).congr_fun
  intro ρ
  have he : g ⁻¹' {ρ} = {n | r n = (ρ : ℂ)} := Set.ext fun _ => Subtype.ext_iff
  have hF : (g ⁻¹' {ρ}).Finite := by
    rw [he]
    refine (hfin ‖(ρ : ℂ)‖).subset fun n hn => ?_
    change ‖r n‖ ≤ ‖(ρ : ℂ)‖
    rw [show r n = (ρ : ℂ) from hn]
  let := hF.fintype
  have eq (n : g ⁻¹' {ρ}) : r n = (ρ : ℂ) :=
    congrArg Subtype.val (show g n = ρ from n.property)
  simp_rw [eq]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Set.fintypeCard_eq_ncard, he, hc ρ ρ.property]


private theorem gt_near {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    0 ≤ Real.log (1 + (1/x)^2)/2 - Real.log (1/x) ∧
    Real.log (1 + (1/x)^2)/2 - Real.log (1/x) ≤ 1 := by
  have e : 1 + (1/x)^2 = (1 + x^2)*(1/x)^2 := by
    field_simp
    <;> ring
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  constructor
  · linarith [Real.log_nonneg (show 1 ≤ 1 + x^2 by nlinarith)]
  · nlinarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x^2 by positivity)]

open Real Finset

def lead (v : ℝ) := iteratedDeriv (m v) Xi (z v) / ((m v).factorial:ℂ)
def val (L v : ℝ) := log (L^m v * ‖Xi (pt v (1/L)) / lead v‖)
def kern (r b v u : ℝ) := if u = v then 0 else w u * (radial r (v-u) - radial b (v-u))
def totalRow (L b v : ℝ) := log (L^m v * ‖Xi (pt v (1/L)) / (Xi (pt v b) / (b:ℂ)^m v)‖)

lemma formula (rh : RiemannHypothesis) {v L b : ℝ} (hv : 0 < v) (hl : 0 < L) (hb : 0 < b) :
    HasSum (kern (1/L) b v) (totalRow L b v) := by
  have ha := one_div_pos.mpr hl
  have h₁ := xi_ne rh v ha.ne'
  have h₂ := xi_ne rh v hb.ne'
  obtain ⟨r, B, hr, hfin, hc, hs, hf, _⟩ := exists_hadamard_factorization_xi
  have H := group_zeros rh hr hfin hc (f := fun u => radial (1/L) (v-u) - radial b (v-u))
    (symmetric_sum rh hr hs hf v _ _ ha.ne' hb.ne')
  have H' := H.sub (hasSum_ite_eq v (w v * (radial (1/L) 0 - radial b 0)))
  have hn : (b:ℂ)^m v ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb.ne')
  have he : totalRow L b v = (log ‖xi (pt v (1/L))‖ - log ‖xi (pt v b)‖) -
      w v * (radial (1/L) 0 - radial b 0) := by
    rw [totalRow, Xi_eq hv ha, Xi_eq hv hb, log_mul (pow_ne_zero _ hl.ne')
      (norm_ne_zero_iff.mpr (div_ne_zero h₁ (div_ne_zero h₂ hn))), norm_div,
      log_div (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr (div_ne_zero h₂ hn)),
      norm_div, log_div (norm_ne_zero_iff.mpr h₂) (norm_ne_zero_iff.mpr hn), norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    simp only [radial, zero_pow (by decide : 2 ≠ 0), add_zero, one_div, log_pow,
      log_inv, Nat.cast_ofNat, w]
    ring
  rw [he]
  apply H'.congr_fun
  intro u
  by_cases e : u = v <;> simp [kern, e]

lemma localXi {v : ℝ} (hv : 0 < v) : Xi =ᶠ[𝓝 (z v)] xi := by
  have hp : 0 < (z v).re := by rw [z_re]; norm_num
  have hne : z v ≠ 1 := fun h => hv.ne' (by simpa using congrArg Complex.im h)
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hp),
    eventually_ne_nhds hne] with s hs hs1
  change 0 < s.re at hs
  rw [xi_eq_formula_of_re_pos hs hs1, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), ← Complex.ofReal_log Real.pi_pos.le,
    show (Real.log Real.pi : ℂ) * (-s / 2) = -s * Real.log Real.pi / 2 by ring, Xi]
  ring

lemma limitRow (rh : RiemannHypothesis) {v L : ℝ} (hv : 0 < v) (hl : 0 < L) (hm : 0 < m v) :
    lead v ≠ 0 ∧ Tendsto (fun b => totalRow L b v) (𝓝[>] 0) (𝓝 (val L v)) := by
  have ho : analyticOrderNatAt xi (z v) = m v := by
    rw [m, analyticOrderNatAt_riemannZeta_eq_xi (by rw [z_re]; norm_num : 0 < (z v).re)
      (by rw [z_re]; norm_num)]
  have ht : analyticOrderAt xi (z v) ≠ ⊤ := by
    intro e
    rw [← ho, analyticOrderNatAt, e] at hm
    simp at hm
  obtain ⟨g,hg,hg0,he⟩ := ((analyticOnNhd_xi _ (Set.mem_univ (z v))).analyticOrderNatAt_eq_iff ht).mp ho
  have eq : Xi =ᶠ[𝓝 (z v)] (fun s => (s-z v)^m v • g s) := (localXi hv).trans he
  have hlead : lead v = g (z v) := by
    rw [lead, Conjectures.MolsTen.AnalyticIteratedDerivFactorialLeading ℂ ℂ Xi g (z v) (m v) hg eq,
      smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m v)))]
  have hn : lead v ≠ 0 := by rw [hlead]; exact hg0
  refine ⟨hn, ?_⟩
  have hp : Tendsto (pt v) (𝓝[>] 0) (𝓝 (z v)) := by
    have hc : Continuous (pt v) := by unfold pt; fun_prop
    simpa [pt] using ((hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hq : Tendsto (fun b : ℝ => Xi (pt v b) / (b:ℂ)^m v) (𝓝[>] 0) (𝓝 (lead v)) := by
    rw [hlead]
    refine (hg.continuousAt.tendsto.comp hp).congr' ?_
    filter_upwards [hp.eventually eq, self_mem_nhdsWithin] with b e hb
    have hb' : 0 < b := hb
    change g (pt v b) = _
    rw [e, smul_eq_mul, show pt v b - z v = (b:ℂ) by simp [pt], mul_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero (m v) (Complex.ofReal_ne_zero.mpr hb'.ne'))]
  have hf : Xi (pt v (1/L)) ≠ 0 := by
    rw [Xi_eq hv (one_div_pos.mpr hl)]
    exact xi_ne rh v (one_div_pos.mpr hl).ne'
  exact (tendsto_const_nhds.mul ((tendsto_const_nhds.div hq hn).norm)).log
    (mul_ne_zero (pow_ne_zero _ hl.ne') (norm_ne_zero_iff.mpr (div_ne_zero hf hn)))

def loss (L v u : ℝ) := w u * log (1/(L*|u-v|))
def closeSet (U : Finset ℝ) (L v : ℝ) := (U.erase v).filter (fun u => |u-v| < 1/L)
def debt (U : Finset ℝ) (L v : ℝ) := ∑ u ∈ closeSet U L v, loss L v u

def pot (r d : ℝ) := min 1 ((r/d)^2)
lemma pot_nn (r d : ℝ) : 0 ≤ pot r d := le_min zero_le_one (sq_nonneg _)
lemma full {L v u : ℝ} (hl : 0 < L) (he : u ≠ v) :
    radial (1/L) (v-u) - radial 0 (v-u) = log (1 + (1/(L*|u-v|))^2)/2 := by
  have hd := abs_pos.mpr (sub_ne_zero.mpr he)
  have h : (1/L)^2 + (v-u)^2 = (1 + (1/(L*|u-v|))^2) * |u-v|^2 := by
    rw [show (v-u)^2 = |u-v|^2 by rw [sq_abs, sub_sq_comm]]
    field_simp
    <;> ring
  rw [radial, radial, h, log_mul (by positivity) (by positivity), zero_pow (by decide : 2 ≠ 0),
    zero_add, sq_abs, sub_sq_comm u v]
  ring

lemma radial_mono {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : d ≠ 0) :
    radial a d ≤ radial b d := by
  unfold radial
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by nlinarith)) (by norm_num)

lemma lowerRow {L v : ℝ} (rh : RiemannHypothesis) (hv : 0 < v) (hl : 0 < L)
    (hm : 0 < m v) (U : Finset ℝ) : debt U L v ≤ val L v := by
  have ht : Tendsto (fun b => ∑ u ∈ closeSet U L v, kern (1/L) b v u) (𝓝[>] 0)
      (𝓝 (∑ u ∈ closeSet U L v, kern (1/L) 0 v u)) := by
    apply tendsto_finsetSum
    intro u hu
    have he := (mem_erase.mp (mem_filter.mp hu).1).1
    simp only [kern, if_neg he]
    have hd : v-u ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hc : ContinuousAt (fun b => radial b (v-u)) 0 := by
      unfold radial
      fun_prop (disch := positivity)
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (hc.tendsto.mono_left nhdsWithin_le_nhds))
  refine le_trans ?_ (le_of_tendsto_of_tendsto ht (limitRow rh hv hl hm).2 ?_)
  · refine sum_le_sum fun u hu => ?_
    obtain ⟨hu',hd⟩ := mem_filter.mp hu
    have he := (mem_erase.mp hu').1
    have hx := abs_pos.mpr (sub_ne_zero.mpr he)
    rw [loss, kern, if_neg he, full hl he]
    apply mul_le_mul_of_nonneg_left _ (w_nonneg u)
    exact sub_nonneg.mp (gt_near (mul_pos hl hx) (by rw [mul_comm]; exact ((lt_div_iff₀ hl).mp hd).le)).1
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hl))] with b hb hb'
    have h : 0 < b := hb
    refine sum_le_hasSum (closeSet U L v) (fun u _ => ?_) (formula rh hv hl h)
    unfold kern
    split
    · exact le_rfl
    next he => exact mul_nonneg (w_nonneg u) (sub_nonneg.mpr
      (radial_mono h.le (le_of_lt (show b < 1/L from hb')) (sub_ne_zero.mpr (Ne.symm he))))

def charge (U : Finset ℝ) (r v : ℝ) := ∑ u ∈ neighbors U v 1, w u * pot r |u-v|
def bill (V U : Finset ℝ) (r : ℝ) := ∑ v ∈ V, w v * charge U r v

variable {T C : ℝ} {V U : Finset ℝ}
lemma bill_step {r : ℝ} (hr : 0 < r) (V U : Finset ℝ) :
    bill V U r ≤ pairs V U (2*r) + bill V U (2*r)/4 := by
  unfold bill pairs
  rw [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  have aux : charge U r v ≤ mass (neighbors U v (2*r)) + charge U (2*r) v / 4 := by
    unfold charge
    let S := neighbors U v 1
    have inc : S.filter (fun u => |u-v| ≤ 2*r) ⊆ neighbors U v (2*r) := by
      intro u hu
      obtain ⟨h,k⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,k⟩
    refine le_trans ?_ (add_le_add (mass_mono inc) le_rfl)
    rw [mass, sum_filter, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    have hw := w_nonneg u
    split
    · exact le_add_of_le_of_nonneg (mul_le_of_le_one_right hw (min_le_left _ _))
        (div_nonneg (mul_nonneg hw (pot_nn _ _)) (by norm_num))
    next h =>
      have hd := lt_of_not_ge h
      have hp : 0 < |u-v| := by linarith
      have hq : 2*r/|u-v| ≤ 1 := (div_le_one hp).mpr hd.le
      have hq0 : 0 ≤ 2*r/|u-v| := by positivity
      rw [zero_add, show pot (2*r) |u-v| = (2*r/|u-v|)^2 from min_eq_right (by nlinarith)]
      exact (mul_le_mul_of_nonneg_left (min_le_right 1 ((r/|u-v|)^2)) hw).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left aux (w_nonneg v)).trans_eq (by ring)

lemma bill_bound (H : Large T) (B : Bounds C T V U) (hc : 0 < C) (n : ℕ)
    (r : ℝ) (hr : 0 < r) (hn : 1 ≤ (2:ℝ)^n*r) :
    bill V U r ≤ 4*C*(1+r*log T)*(T*log T) := by
  have hl := H.lp
  have ht := H.pos
  have base {r : ℝ} (h : 1 ≤ 2*r) : bill V U r ≤ 4*C*(1+r*log T)*(T*log T) := by
    have e : bill V U r ≤ pairs V U 1 := by
      refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (w_nonneg v)
      exact sum_le_sum fun u hu => mul_le_of_le_one_right (w_nonneg u) (min_le_left _ _)
    refine e.trans ((B.count 1 zero_le_one le_rfl).trans ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc 4 C, mul_left_comm 4 C]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hc.le
  induction n generalizing r with
  | zero => simp only [pow_zero, one_mul] at hn; exact base (by linarith)
  | succ n ih =>
    by_cases h : 1 ≤ 2*r
    · exact base h
    have hn' : 1 ≤ 2^n*(2*r) := by rw [pow_succ, mul_assoc] at hn; exact hn
    have e := ih (2*r) (by positivity) hn'
    refine (bill_step hr V U).trans ?_
    have p := B.count (2*r) (by positivity) (le_of_not_ge h)
    refine (add_le_add p (div_le_div_of_nonneg_right e (by norm_num : (0:ℝ) ≤ 4))).trans ?_
    linarith only [show 0 < C*(T*log T) by positivity]

lemma finSum (S : Finset ℝ) (f : ℝ → ℝ) : HasSum (fun u => if u ∈ S then f u else 0) (∑ u ∈ S, f u) := by
  let g := fun u => if u ∈ S then f u else 0
  have h : HasSum g (∑ u ∈ S, g u) := hasSum_sum_of_ne_finset_zero fun u hu => ite_eq_right hu
  rwa [show (∑ u ∈ S, g u) = ∑ u ∈ S, f u from sum_congr rfl (fun u hu => ite_eq_left hu)] at h

lemma major (H : Large T) (hV : Win T V) (hU : Near T U) {v : ℝ} (hv : v ∈ V)
    (b u : ℝ) : kern (1/log T) b v u ≤
    (if u ∈ closeSet U (log T) v then loss (log T) v u else 0) +
    (if u ∈ neighbors U v 1 then w u * pot (1/log T) |u-v| else 0) + (1/log T)*tail v u := by
  have hl := H.lp
  have hr := one_div_pos.mpr hl
  have hr1 : 1/log T ≤ 1 := (div_le_one hl).mpr (by linarith [H.logs])
  have hw := w_nonneg u
  have htail : 0 ≤ 1/log T * tail v u := by unfold tail; positivity
  by_cases he : u = v
  · subst u
    simpa [kern,closeSet,neighbors] using htail
  by_cases hu : w u = 0
  · simp [hu,kern,loss,tail]
  have hd := abs_pos.mpr (sub_ne_zero.mpr he)
  have hrad : radial 0 (v-u) ≤ radial b (v-u) := by
    have hne := sub_ne_zero.mpr (Ne.symm he)
    unfold radial
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by nlinarith [sq_nonneg b])) (by norm_num)
  rw [kern, if_neg he]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hrad (radial (1/log T) (v-u))) hw).trans ?_
  rw [full hl he]
  have eq : 1/(log T*|u-v|) = (1/log T)/|u-v| := by field_simp
  by_cases h : |u-v| < 1/log T
  · have hn := mem_of_close hV hU hv hu he (show |v-u| ≤ 1 by rw [abs_sub_comm]; exact h.le.trans hr1) le_rfl
    have hi : u ∈ closeSet U (log T) v := mem_filter.mpr ⟨(mem_filter.mp hn).1,h⟩
    rw [if_pos hi,if_pos hn, loss]
    have he' : pot (1/log T) |u-v| = 1 := by
      have hq : 1 ≤ (1/log T)/|u-v| := (one_le_div hd).mpr h.le
      exact min_eq_left (by nlinarith)
    rw [he', ← mul_add]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ hw) htail
    have h' := (gt_near (mul_pos hl hd) (by rw [mul_comm]; exact ((lt_div_iff₀ hl).mp h).le)).2
    linarith only [h']
  have hi : u ∉ closeSet U (log T) v := fun e => h (mem_filter.mp e).2
  rw [if_neg hi, zero_add, eq]
  have hq : (1/log T)/|u-v| ≤ 1 := (div_le_one hd).mpr (le_of_not_gt h)
  have hq0 : 0 ≤ (1/log T)/|u-v| := by positivity
  have ee : log (1 + ((1/log T)/|u-v|)^2)/2 ≤ ((1/log T)/|u-v|)^2 := by
    linarith [log_le_sub_one_of_pos (show 0 < 1 + ((1/log T)/|u-v|)^2 by positivity),
      sq_nonneg ((1/log T)/|u-v|)]
  refine (mul_le_mul_of_nonneg_left ee hw).trans ?_
  split
  · rw [pot, min_eq_right (by nlinarith)]
    exact le_add_of_nonneg_right htail
  next hn =>
    have hh : 1 < |v-u| := lt_of_not_ge fun e => hn (mem_of_close hV hU hv hu he e le_rfl)
    rw [zero_add,tail,mul_left_comm (1/log T),div_pow,sq_abs,sub_sq_comm u v]
    apply mul_le_mul_of_nonneg_left _ hw
    have hd2 : 1 < (v-u)^2 := by nlinarith [sq_abs (v-u)]
    have hhalf : 1/log T ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) H.logs
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by positivity)]
    rw [sq (1/log T),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr.le
    nlinarith

lemma upperRow (rh : RiemannHypothesis) (H : Large T) (hV : Win T V) (hU : Near T U)
    (B : Bounds C T V U) {v : ℝ} (hv : v ∈ V) (hm : 0 < m v) :
    val (log T) v ≤ debt U (log T) v + charge U (1/log T) v + C := by
  obtain ⟨s,hs,hb⟩ := B.far v hv
  have hp := win_pos H hV hv
  have hl := H.lp
  have hh := ((finSum (closeSet U (log T) v) (loss (log T) v)).add
    (finSum (neighbors U v 1) (fun u => w u * pot (1/log T) |u-v|))).add (hs.mul_left (1/log T))
  apply le_of_tendsto (limitRow rh hp hl hm).2
  filter_upwards [self_mem_nhdsWithin] with b h
  have e := hasSum_le (major H hV hU hv b) (formula rh hp hl (show 0 < b from h)) hh
  refine e.trans (add_le_add le_rfl ?_)
  rw [one_div, inv_mul_le_iff₀ hl, mul_comm]
  exact hb

lemma window_mass (rh : RiemannHypothesis) (H : Large T) (hV : Win T V) :
    mass V = (zeroCountUpTo (2*T) : ℝ) - zeroCountUpTo T := by
  let S := AM110Seed.positiveOrdinates rh
  have spec (x y : ℝ) : y ∈ S x ↔ y ∈ Set.Ioc 0 x ∧ 0 < m y := by
    rw [show S x = AM110Seed.positiveOrdinates rh x from rfl, AM110Seed.positiveOrdinates_spec, m, z_eq]
    rfl
  have count (x : ℝ) : mass (S x) = zeroCountUpTo x := by
    unfold mass w m
    simp_rw [z_eq]
    exact AM110Proof.ordinates_mass rh x
  have e : S (2*T) = V ∪ S T := by
    ext y
    rw [mem_union, spec, spec, hV, ← pos_iff, Set.mem_Ioc, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hy,hy'⟩,hm⟩
      exact (lt_or_ge T y).imp (fun h => ⟨hm,h,hy'⟩) (fun h => ⟨⟨hy,h⟩,hm⟩)
    · rintro (⟨hm,h,h'⟩|⟨⟨h,h'⟩,hm⟩)
      · exact ⟨⟨H.pos.trans h,h'⟩,hm⟩
      · exact ⟨⟨h,by linarith [H.pos]⟩,hm⟩
  have hd : Disjoint V (S T) := disjoint_left.mpr fun y hy hy' =>
    (not_le_of_gt ((hV y).mp hy).2.1) (((spec T y).mp hy').1.2)
  rw [← count, ← count, e, mass, mass, mass, sum_union hd, add_sub_cancel_right]

lemma plentiful : ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
    A*T*log T ≤ (zeroCountUpTo (2*T):ℝ) - zeroCountUpTo T := by
  obtain ⟨c,hc,h⟩ := riemannVonMangoldt_asymptotic
  let R : ℝ := 2*Real.pi*Real.exp 1
  have hr : 0 < R := by unfold R; positivity
  have hp := Real.pi_pos
  refine ⟨1/(8*Real.pi),by positivity,?_⟩
  filter_upwards [eventually_large,eventually_ge_atTop (R^2),eventually_ge_atTop (24*Real.pi*c)] with T H hR hT
  have ht := H.pos
  have hl := H.lp
  have a := (abs_le.mp (h T (by linarith [H.big]))).2
  have b := (abs_le.mp (h (2*T) (by linarith [H.big]))).1
  change (zeroCountUpTo T:ℝ)-(T/(2*Real.pi)*log (T/R)+7/8) ≤ c*log T at a
  change -(c*log (2*T)) ≤ (zeroCountUpTo (2*T):ℝ)-(2*T/(2*Real.pi)*log (2*T/R)+7/8) at b
  have hlog : log T/2 ≤ log (T/R) := by
    have e := log_le_log (by positivity : 0 < R^2) hR
    rw [log_pow] at e
    rw [log_div ht.ne' hr.ne']
    push_cast at e
    linarith
  have h2 : log (2*T) ≤ 2*log T := by
    rw [log_mul (by norm_num) ht.ne']
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ T by linarith [H.big])]
  have h3 := log_le_log (by positivity : 0 < T/R) (div_le_div_of_nonneg_right (show T ≤ 2*T by linarith) hr.le)
  have h4 : 3*c ≤ T/(8*Real.pi) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have p := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*T/(2*Real.pi) by positivity)
  have q := mul_le_mul_of_nonneg_left hlog (show 0 ≤ T/(2*Real.pi) by positivity)
  have r := mul_le_mul_of_nonneg_left h2 hc.le
  have s := mul_le_mul_of_nonneg_right h4 hl.le
  simp only [div_eq_mul_inv, mul_inv_rev] at a b p q r s ⊢
  norm_num at a b p q r s ⊢
  linarith only [a,b,p,q,r,s]

lemma finish (rh : RiemannHypothesis) (H : Large T) (hV : Win T V) (hU : Near T U)
    (B : Bounds C T V U) (hc : 0 < C) {A : ℝ} (ha : 0 < A) (hA : A*T*log T ≤ mass V) :
    0 < mass V ∧ (∀ v ∈ V, lead v ≠ 0 ∧ Xi (pt v (1/log T)) ≠ 0) ∧
    0 ≤ (∑ v ∈ V, w v * val (log T) v) - ∑ v ∈ V, w v * debt U (log T) v ∧
    (∑ v ∈ V, w v * val (log T) v) - (∑ v ∈ V, w v * debt U (log T) v) ≤ (8*C/A+C)*mass V := by
  have hl := H.lp
  have ht := H.pos
  have hm (v) (hv : v ∈ V) := (pos_iff v).mpr ((hV v).mp hv).1
  refine ⟨lt_of_lt_of_le (by positivity) hA, ?_, sub_nonneg.mpr ?_, ?_⟩
  · intro v hv
    exact ⟨(limitRow rh (win_pos H hV hv) hl (hm v hv)).1,(row_formula rh ht hl (win_pos H hV hv)).1.1⟩
  · exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
      (lowerRow rh (win_pos H hV hv) hl (hm v hv) U) (w_nonneg v)
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (log T) (by norm_num : (1:ℝ) < 2)
    have hpow : 1 ≤ (2:ℝ)^n*(1/log T) := by rw [← mul_div_assoc, mul_one]; exact (one_le_div hl).mpr hn.le
    have e := bill_bound H B hc n _ (one_div_pos.mpr hl) hpow
    rw [div_mul_cancel₀ _ hl.ne'] at e
    have e' : bill V U (1/log T) ≤ 8*C/A*mass V := by
      refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hA (show 0 ≤ 8*C/A by positivity)))
      exact le_of_eq (by field_simp <;> ring)
    have f : (∑ v ∈ V, w v * val (log T) v) ≤ (∑ v ∈ V, w v * debt U (log T) v) + bill V U (1/log T) + C*mass V := by
      unfold bill mass
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun v hv => ?_
      exact (mul_le_mul_of_nonneg_left (upperRow rh H hV hU B hv (hm v hv)) (w_nonneg v)).trans_eq (by ring)
    linarith only [e',f]

end GTS

open GTS TG02

theorem Conjectures.TriangleLogSaving.Gt01 : (open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let m := fun y : ℝ => analyticOrderNatAt riemannZeta (ρ y)
let win := fun (T : ℝ) (V : Finset ℝ) =>
 ∀ v : ℝ, v ∈ V ↔ T < v ∧ v ≤ 2*T ∧ 0 < m v
let wide := fun (T : ℝ) (U : Finset ℝ) =>
 ∀ u : ℝ, u ∈ U ↔ T-1 ≤ u ∧ u ≤ 2*T+1 ∧ 0 < m u
let ξ := fun s : ℂ =>
 s*(s-1)*Complex.exp (-s*Real.log Real.pi/2)*Complex.Gamma (s/2)*riemannZeta s/2
let F := fun v h : ℝ => ξ (ρ v + (h:ℂ))
let a := fun v : ℝ => iteratedDeriv (m v) ξ (ρ v) / ((m v).factorial:ℂ)
∃ C X : ℝ, 0 < C ∧ 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
let L := Real.log T
∃ V U, win T V ∧ wide T U ∧
let N := ∑ v ∈ V, (m v:ℝ)
let D := ∑ v ∈ V, (m v:ℝ) * ∑ u ∈ (U.erase v).filter (fun u => |u-v| < 1/L),
 (m u:ℝ)*Real.log (1/(L*|u-v|))
let E := ∑ v ∈ V, (m v:ℝ)*Real.log (L^m v*‖F v (1/L)/a v‖)
0 < N ∧ (∀ v ∈ V, a v ≠ 0 ∧ F v (1/L) ≠ 0) ∧ 0 ≤ E-D ∧ E-D ≤ C*N) := by
  intro rh
  have ez : (fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I) = z := by
    funext y
    rw [z, mul_comm Complex.I]
  intro ρ mult win wide ξ F a
  change (fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I) = z at ez
  have em : mult = TG02.m := congrArg (fun f : ℝ → ℂ => fun y => analyticOrderNatAt riemannZeta (f y)) ez
  have ef : F = (fun v h => Xi (pt v h)) := congrArg (fun f : ℝ → ℂ => fun v (h : ℝ) => Xi (f v + h)) ez
  have ea : a = lead := by
    change (fun v => iteratedDeriv (mult v) Xi (ρ v) / ((mult v).factorial:ℂ)) = lead
    have er : ρ = z := ez
    rw [er, em]
    rfl
  obtain ⟨C,hc,hB⟩ := uniform_bounds rh
  obtain ⟨A,ha,hA⟩ := plentiful
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp (eventually_large.and hA)
  refine ⟨8*C/A+C,max 3 X,by positivity,le_max_left _ _,?_⟩
  intro T hT L
  obtain ⟨H,hl⟩ := hX T ((le_max_right _ _).trans hT)
  obtain ⟨V,hV⟩ := make_win rh H
  obtain ⟨U,hU⟩ := make_near rh H
  refine ⟨V,U,?_,?_,?_⟩
  · intro v
    change v ∈ V ↔ T < v ∧ v ≤ 2*T ∧ 0 < mult v
    rw [em,hV, pos_iff]
    tauto
  · intro u
    change u ∈ U ↔ T-1 ≤ u ∧ u ≤ 2*T+1 ∧ 0 < mult u
    rw [em,hU, pos_iff]
    tauto
  · rw [em,ef,ea]
    exact finish rh H hV hU (hB T H V U hV hU) hc ha (by rw [window_mass rh H hV]; exact hl)
