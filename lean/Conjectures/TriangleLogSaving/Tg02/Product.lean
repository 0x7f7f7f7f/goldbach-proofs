import Conjectures.TriangleLogSaving.Am110a

/-! Symmetric horizontal displacements in the genus-one product for xi. -/


noncomputable section
open Filter Topology
open scoped ComplexConjugate
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace TG02

def z (u : ℝ) : ℂ := (1/2:ℂ) + Complex.I*u
def m (u : ℝ) : ℕ := analyticOrderNatAt riemannZeta (z u)
def w (u : ℝ) : ℝ := m u
def pt (v a : ℝ) := z v + (a : ℂ)
def Xi (s : ℂ) :=
  s*(s-1)*Complex.exp (-s*Real.log Real.pi/2)*Complex.Gamma (s/2)*riemannZeta s/2

def radial (a d : ℝ) : ℝ := Real.log (a^2 + d^2) / 2
def K (T d : ℝ) := radial (1/Real.log T) d - radial (1/T) d

def row (T v : ℝ) : ℝ :=
  Real.log ((Real.log T/T)^m v * ‖Xi (pt v (1/Real.log T)) / Xi (pt v (1/T))‖)

lemma w_nonneg (v : ℝ) : 0 ≤ w v := Nat.cast_nonneg _

lemma z_eq (u : ℝ) : z u = AM110Seed.critPt u := by
  rw [z, AM110Seed.critPt, mul_comm Complex.I]

@[simp] lemma z_re (u : ℝ) : (z u).re = 1/2 := by rw [z_eq, AM110Seed.critPt_re]
@[simp] lemma z_im (u : ℝ) : (z u).im = u := by rw [z_eq, AM110Seed.critPt_im]

lemma z_eta (rh : RiemannHypothesis) {ρ : ℂ} (hρ : ρ ∈ CriticalStripZeros) :
    z ρ.im = ρ := by
  rw [z_eq, AM110Seed.critPt_eta (AM110Seed.root_re rh hρ)]

lemma pos_iff (u : ℝ) : 0 < m u ↔ riemannZeta (z u) = 0 := by
  rw [m, z_eq]
  change 0 < AM110Seed.ord u ↔ _
  rw [AM110Seed.ord_pos_iff, mem_criticalStripZeros, AM110Seed.critPt_re]
  norm_num

lemma xi_ne (rh : RiemannHypothesis) (v : ℝ) {a : ℝ} (ha : a ≠ 0) :
    xi (pt v a) ≠ 0 := by
  intro he
  have hρ : pt v a ∈ CriticalStripZeros := by
    rw [criticalStripZeros_eq_xi_zeros]
    exact he
  have h := AM110Seed.root_re rh hρ
  simp [pt, ha] at h

lemma Xi_eq {v a : ℝ} (hv : 0 < v) (ha : 0 < a) : Xi (pt v a) = xi (pt v a) := by
  have h1 : pt v a ≠ 1 := fun h => hv.ne' (by simpa [pt] using congrArg Complex.im h)
  have hp : 0 < (pt v a).re := by simp only [pt, Complex.add_re, z_re, Complex.ofReal_re]; positivity
  rw [xi_eq_formula_of_re_pos hp h1, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), ← Complex.ofReal_log Real.pi_pos.le,
    show (Real.log Real.pi : ℂ) * (-pt v a / 2) = -pt v a * Real.log Real.pi / 2 by ring, Xi]
  ring

lemma reflected (v a : ℝ) : ‖xi (pt v (-a))‖ = ‖xi (pt v a)‖ := by
  have he : pt v (-a) = 1 - conj (pt v a) := by
    apply Complex.ext <;> simp [pt]
    ring
  rw [he, xi_one_sub, xi_conj, Complex.norm_conj]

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


/-- Pass from the critical strip to all real heights by extending by zero. -/
lemma lift_heights (rh : RiemannHypothesis) {f : ℝ → ℝ} {s : ℝ}
    (h : HasSum (fun ρ : CriticalStripZeros =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f (ρ : ℂ).im) s) :
    HasSum (fun u => w u * f u) s := by
  refine ((AM110Seed.imEmbedding rh).injective.hasSum_iff ?_).mp ?_
  · intro u hu
    have hm : m u = 0 := by
      by_contra e
      have hρ : z u ∈ CriticalStripZeros :=
        ⟨(pos_iff _).mp (Nat.pos_of_ne_zero e), by rw [z_re]; norm_num, by rw [z_re]; norm_num⟩
      exact hu ⟨⟨z u, hρ⟩, z_im u⟩
    simp [w, hm]
  · apply h.congr_fun
    intro ρ
    change (analyticOrderNatAt riemannZeta (z (ρ : ℂ).im) : ℝ) * _ = _
    rw [z_eta rh ρ.property]
    rfl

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

lemma K_diag {T : ℝ} (ht : 0 < T) (hl : 0 < Real.log T) :
    K T 0 = -Real.log (Real.log T/T) := by
  simp only [K, radial, zero_pow (by decide : 2 ≠ 0), add_zero, one_div, Real.log_pow,
    Real.log_inv, Real.log_div hl.ne' ht.ne', Nat.cast_ofNat]
  ring

def entry (T v u : ℝ) := if u = v then 0 else w u * K T (v-u)

/-- Both xi-values are nonzero. The normalizing power removes just the diagonal. -/
theorem row_formula (rh : RiemannHypothesis) {T v : ℝ}
    (ht : 0 < T) (hl : 0 < Real.log T) (hv : 0 < v) :
    (Xi (pt v (1/Real.log T)) ≠ 0 ∧ Xi (pt v (1/T)) ≠ 0) ∧
    HasSum (entry T v) (row T v) := by
  have ha := one_div_pos.mpr hl
  have hb := one_div_pos.mpr ht
  have h₁ := xi_ne rh v ha.ne'
  have h₂ := xi_ne rh v hb.ne'
  constructor
  · rw [Xi_eq hv ha, Xi_eq hv hb]
    exact ⟨h₁, h₂⟩
  obtain ⟨r, B, hr, hfin, hc, hs, hf, _⟩ := exists_hadamard_factorization_xi
  have H := group_zeros rh hr hfin hc (f := fun u => K T (v-u))
    (symmetric_sum rh hr hs hf v _ _ ha.ne' hb.ne')
  have H' := H.sub (hasSum_ite_eq v (w v * K T 0))
  have he : row T v = (Real.log ‖xi (pt v (1/Real.log T))‖ -
      Real.log ‖xi (pt v (1/T))‖) - w v * K T 0 := by
    rw [row, Xi_eq hv ha, Xi_eq hv hb, Real.log_mul
      (pow_ne_zero _ (div_pos hl ht).ne') (norm_ne_zero_iff.mpr (div_ne_zero h₁ h₂)),
      norm_div, Real.log_div (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂),
      Real.log_pow, K_diag ht hl, w]
    ring
  rw [he]
  apply H'.congr_fun
  intro u
  by_cases e : u = v <;> simp [entry, e]

end TG02
