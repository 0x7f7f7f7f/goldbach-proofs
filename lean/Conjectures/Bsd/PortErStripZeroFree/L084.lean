import Conjectures.Bsd.PortErStripZeroFree.L076
import Conjectures.Bsd.PortErStripZeroFree.L080
import Conjectures.Bsd.PortErStripZeroFree.L083

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/Binomial/LipschitzProfileEnergy.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Binom
open MeasureTheory Filter Topology Set Real
open Complex (I)
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {A f Φ : ℝ → ℝ} {s : ℂ}

def plain (Z : Flow) (A : ℝ → ℝ) (z : Z) : ℝ := A (Z.pos z)

theorem mass_plain (A) : mass (plain Z A) = ∫ ξ, A ξ := integral_comp_pos A
theorem comass_plain (A) : comass (plain Z A) = ∫ ξ, exp ξ * A ξ := integral_comp_pos fun ξ => exp ξ * A ξ

def lap (f : ℝ → ℝ) (s : ℂ) : ℂ := ∫ ξ : ℝ, f ξ * Complex.exp (s * ξ)

theorem lap_add_right (f : ℝ → ℝ) (s : ℂ) (h : ℝ) : lap (fun ξ => f (ξ + h)) s = Complex.exp (-s * h) * lap f s := by
  rw [lap, lap, ← integral_add_right_eq_self (fun ξ : ℝ => f ξ * Complex.exp (s * ξ)) h, ← integral_const_mul]
  congr 1; ext ξ; rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf

theorem lap_eq_mellin (f : ℝ → ℝ) : lap f = mellin fun x => (f (log x) : ℂ) := by
  ext s; rw [mellin, ← integral_comp_exp, lap]; congr 1; ext ξ
  rw [Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (exp_pos _).le]
  simp only [log_exp, Complex.real_smul, smul_eq_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]; ring_nf

structure Left (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  bdd : ∃ c, ∀ ξ, |f ξ| ≤ c
  zero : ∀ ξ ≥ 1, f ξ = 0

theorem integrable_left {a : ℝ} (p : 0 < a) (c : ℝ) : Integrable fun ξ => c * (Iic 1).indicator (fun ξ => exp (a * ξ)) ξ :=
  ((integrableOn_exp_mul_Iic p 1).integrable_indicator measurableSet_Iic).const_mul c

theorem norm_left_le {x c ξ : ℝ} (h : |x| ≤ c) (z : 1 ≤ ξ → x = 0) (s : ℂ) :
    ‖x * Complex.exp (s * ξ)‖ ≤ c * (Iic 1).indicator (fun ξ => exp (s.re * ξ)) ξ := by
  by_cases l : ξ ≤ 1
  · simpa [l, Complex.norm_exp, exp_pos] using h
  · simp [l, z (le_of_not_ge l)]

namespace Left

theorem integrable (l : Left f) (p : 0 < s.re) : Integrable fun ξ : ℝ => f ξ * Complex.exp (s * ξ) :=
  have := l.continuous
  (integrable_left p _).mono' (by fun_prop) (.of_forall fun ξ => norm_left_le (l.bdd.choose_spec ξ) (l.zero ξ) s)

theorem add_right (l : Left f) {h : ℝ} (p : 0 ≤ h) : Left fun ξ => f (ξ + h) :=
  ⟨l.1.comp (by fun_prop), l.2.imp fun _ b _ => b _, fun _ _ => l.3 _ (by linarith)⟩

theorem analytic (l : Left f) : AnalyticOnNhd ℂ (lap f) {s | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s (p : 0 < s.re) => DifferentiableAt.differentiableWithinAt ?_) (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨c, b⟩ := l.bdd
  rw [lap_eq_mellin]
  refine mellin_differentiableAt_of_isBigO_rpow (ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi) (.of_bound 0 ?_) (lt_add_one _)
    (.of_bound c (.of_forall fun x => by simpa using b _)) p
  · exact (Complex.continuous_ofReal.comp l.1).comp_continuousOn (continuousOn_log.mono fun _ p => ne_of_gt p)
  · filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1] with x h using by simp [l.zero _ h]

theorem decay (K : NNReal) : ∃ C, ∀ f, Left f → LipschitzWith K f → ∀ t, ‖tilde f t‖ ^ 2 ≤ C / (1 + t ^ 2) := by
  refine ⟨4 * (K * ∫ ξ, (Iic 1).indicator (fun ξ => exp (1 / 2 * ξ)) ξ) ^ 2, fun f l k t => ?_⟩
  obtain ⟨s, e⟩ : ∃ s : ℂ, 1 / 2 + t * I = s := ⟨_, rfl⟩
  have re : s.re = 1 / 2 := by simp [← e]
  have p : 0 < s.re := by simp [re]
  have : ‖s‖ * ‖lap f s‖ ≤ K * ∫ ξ, (Iic 1).indicator (fun ξ => exp (s.re * ξ)) ξ := by
    have d := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-s)).cexp.mul_const (lap f s)).tendsto_slope_zero_right).norm
    refine le_trans (by simp) (le_of_tendsto d (eventually_nhdsWithin_of_forall fun h (q : 0 < h) => ?_))
    simp only [id, zero_add, ← lap_add_right, add_zero]
    rw [norm_smul, norm_inv, norm_of_nonneg q.le, inv_mul_le_iff₀ q, lap, lap, ← integral_sub ((l.add_right q.le).integrable p) (l.integrable p),
      ← mul_assoc, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_left p _) (.of_forall fun ξ => ?_)
    rw [← sub_mul, ← Complex.ofReal_sub]
    exact norm_left_le (by simpa [dist_eq, abs_of_pos q, mul_comm] using k.dist_le_mul (ξ + h) ξ)
      (fun a => by rw [l.zero _ a, l.zero _ (by linarith), sub_zero]) s
  have := pow_le_pow_left₀ (by positivity) this 2
  have n : ‖s‖ ^ 2 = 1 / 4 + t ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, ← e]; simp; ring
  rw [mul_pow, n, re] at this
  rw [le_div_iff₀ (by positivity), tilde, e, ← lap]
  nlinarith [sq_nonneg (‖lap f s‖ * t)]

theorem tilde_hasLogShiftSum (l : Left f) (k : Left Φ) (h : ∀ ξ, HasLogShiftSum f ξ (Φ ξ)) {t} (z : zetaOrder t ≠ 0) : tilde Φ t = 0 := by
  have e {s : ℂ} (p : 1 < s.re) : lap Φ s = riemannZeta s * lap f s := by
    have w (n : ℕ) : Complex.exp (-s * log (n + 1)) = 1 / (n + 1 : ℂ) ^ s := by
      rw [Complex.cpow_def_of_ne_zero n.cast_add_one_ne_zero, Complex.ofReal_log (by positivity)]; simp [Complex.exp_neg, mul_comm]
    have a := hasSum_integral_of_summable_integral_norm fun n : ℕ =>
      (l.add_right (log_nonneg (x := n + 1) (by simp))).integrable (zero_lt_one.trans p)
    simp only [fun ξ : ℝ => ((Complex.hasSum_ofReal.2 (h ξ)).mul_right (Complex.exp (s * ξ))).tsum_eq] at a
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow p, ← tsum_mul_right]
    simp only [← w, ← lap_add_right]
    refine (a ?_).tsum_eq.symm
    refine ((((summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 p)).norm).mul_right
      (∫ ξ : ℝ, ‖f ξ * Complex.exp (s * ξ)‖)).congr fun n => ?_
    rw [Nat.cast_succ, ← w, ← integral_add_right_eq_self _ (log (n + 1)), ← integral_const_mul]
    congr 1; ext ξ; rw [← norm_mul, mul_left_comm, ← Complex.exp_add, Complex.ofReal_add]; ring_nf
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun s => (s - 1) * lap Φ s) (g := fun s => riemannZeta₁ s * lap f s) (z₀ := 2)
    ((analyticOnNhd_id.sub analyticOnNhd_const).mul k.analytic) (.mul (fun s _ => differentiable_riemannZeta₁.analyticAt s) l.analytic)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) ?_ (x := 1 / 2 + t * I) (by simp)
  · have n : 1 / 2 + t * I ≠ 1 := fun h => by simpa using congrArg Complex.re h
    have z := apply_eq_zero_of_analyticOrderNatAt_ne_zero z
    rw [riemannZeta_eq_inv_sub_mul n, mul_eq_zero_iff_left (inv_ne_zero (sub_ne_zero.2 n))] at z
    simp only [z, zero_mul] at this
    exact (mul_eq_zero_iff_left (sub_ne_zero.2 n)).1 this
  · filter_upwards [(Complex.continuous_re.tendsto 2).eventually_const_lt (u := 1) (by simp)] with s p
    have n : s ≠ 1 := by rintro rfl; simp at p
    rw [e p, riemannZeta_eq_inv_sub_mul n, mul_assoc, mul_inv_cancel_left₀ (sub_ne_zero.2 n)]

end Left

theorem hasSum_plain (S : Spectrum Z) (b : IsBdd (plain Z A)) {x} :
    HasSum (fun p : (Z → ℂ) × ℝ => S.m p.1 p.2 * normSq p.1 p.2 (plain Z A)) x ↔ HasSum (fun t => zetaOrder t * ‖tilde A t‖ ^ 2) x := by
  have e (σ : URep Z) (t : ℝ) : σ.hat (1 / 2 + t * I) (plain Z A) = tilde A t • σ.mean fun _ => 1 := by
    simpa only [mul_one, Complex.ofReal_one] using! σ.hat_pos_mul (1 / 2 + t * I) A (c := fun _ => 1) (by simp)
  rw [← (Prod.mk_right_injective (1 : Z → ℂ)).hasSum_iff]
  · congr! 1; ext t
    have := (URep.one Z).normSq_eq_sum t b
    simp only [e, URep.one_char] at this
    simp [this, S.zeta, URep.mean_apply]
  · rintro ⟨χ, t⟩ n
    by_cases z : S.m χ t = 0
    · simp [z]
    obtain ⟨σ, i, rfl⟩ := S.irr z
    simp only [σ.normSq_eq_sum t b, e, i.mean_one (by simpa [eq_comm] using n)]; simp

theorem tame_plain [Riemann] (g : S.Gives 𝓔) (l : Lip A) (n : 0 ≤ A) (k : HasCompactSupport A) (z : ∀ ξ ≥ 1, A ξ = 0) :
    𝓔.Tame (plain Z A) ∧ 2 * 𝓔.E (plain Z A) = ∑' t, zetaOrder t * ‖tilde A t‖ ^ 2 := by
  have c : Continuous (plain Z A) := l.continuous.comp Z.continuous_pos
  have o : IsOpenProfile (plain Z A) := .of_continuous c (hasCompactSupport_comp_pos k) fun _ => n _
  have left : Left A := ⟨l.continuous, k.exists_bound_of_continuous l.continuous, z⟩
  obtain ⟨K, l⟩ := l
  obtain ⟨C, d⟩ := Left.decay K
  have s : Summable fun t => zetaOrder t * ‖tilde A t‖ ^ 2 := (Riemann.summable.mul_right C).of_nonneg_of_le (fun _ => by positivity) fun t => by
    grw [d A left l t]; exact le_of_eq (by ring)
  have f := g.fin o ((hasSum_plain S o.isBdd).2 s.hasSum).summable
  exact ⟨⟨f, c⟩, ((hasSum_plain S o.isBdd).1 (g.hasSum f)).tsum_eq.symm⟩

theorem Left.truncate [Riemann] (g : S.Gives 𝓔) (l : Left Φ) (k : Lip Φ) (n : 0 ≤ Φ) (z : ∀ t, zetaOrder t ≠ 0 → tilde Φ t = 0) (a : ℝ)
    {ε : ℝ} (p : 0 < ε) : ∃ Ψ, 𝓔.Tame (plain Z Ψ) ∧ 𝓔.E (plain Z Ψ) ≤ ε ∧ 0 ≤ Ψ ∧ Ψ ≤ Φ ∧ ∀ ξ ≥ a, Ψ ξ = Φ ξ := by
  obtain ⟨K, k⟩ := k
  obtain ⟨c, b⟩ := l.bdd
  let Ψ (m ξ : ℝ) := min (Φ ξ) (max (ξ + m) 0)
  have lip (m) : LipschitzWith (max K 1) (Ψ m) := k.min ((isometry_add_right m).lipschitzWith.max_const 0)
  have pos (m ξ) : 0 ≤ Ψ m ξ := le_min (n ξ) (le_max_right ..)
  have le (m ξ) : |Ψ m ξ| ≤ c := by rw [abs_of_nonneg (pos m ξ)]; exact min_le_of_left_le (le_of_abs_le (b ξ))
  have left (m) : Left (Ψ m) := ⟨(lip m).continuous, ⟨c, le m⟩, fun ξ h => by simp [Ψ, l.zero ξ h]⟩
  have eq {m ξ} (h : c - ξ ≤ m) : Ψ m ξ = Φ ξ := min_eq_left (le_max_of_le_left (by linarith [le_of_abs_le (b ξ)]))
  obtain ⟨C, d⟩ := Left.decay (max K 1)
  have t (t) : Tendsto (fun m => tilde (Ψ m) t) atTop (𝓝 (tilde Φ t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun m => ((left m).integrable (by simp)).1)
      (.of_forall fun m => .of_forall fun ξ => norm_left_le (le m ξ) ((left m).zero ξ) _) (integrable_left (by simp) c)
      (.of_forall fun ξ => tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [eventually_ge_atTop (c - ξ)] with m h using by rw [eq h]
  have := tendsto_tsum_of_dominated_convergence (Riemann.summable.mul_right C) (fun u => ((t u).norm.pow 2).const_mul (zetaOrder u : ℝ))
    (.of_forall fun m t => by rw [norm_of_nonneg (by positivity)]; grw [d _ (left m) (lip m) t]; exact le_of_eq (by ring))
  rw [tsum_congr (g := fun _ => 0) (f := fun t => zetaOrder t * ‖tilde Φ t‖ ^ 2) fun t => by simpa [or_iff_not_imp_left] using z t, tsum_zero] at this
  obtain ⟨m, small, large⟩ := ((this.eventually_lt_const p).and (eventually_ge_atTop (c - a))).exists
  obtain ⟨tame, e⟩ := tame_plain g ⟨_, lip m⟩ (pos m) (.intro (isCompact_Icc (a := -m) (b := 1)) fun ξ h => by
    rcases not_and_or.1 h with h | h
    · exact (min_le_of_right_le (max_le (by linarith) le_rfl)).antisymm (pos m ξ)
    · exact (left m).zero ξ (by linarith)) (left m).zero
  exact ⟨Ψ m, tame, by linarith, pos m, fun _ => min_le_left .., fun ξ h => eq (by linarith)⟩

end GaussianFoundations.Zeros.Binom
end
end

-- Zeros/Binomial/Combs.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Binom
open MeasureTheory Filter Topology Set Real
open scoped ContDiff
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {A χ : ℝ → ℝ} {r M : ℝ}

structure IsComb (𝓔 : Energy Z) (A Ψ : ℝ → ℝ) (r M : ℝ) : Prop where
  tame : 𝓔.Tame (plain Z Ψ)
  mass : mass (plain Z Ψ) ≤ M
  comass : comass (plain Z Ψ) ≤ M
  le : A ≤ Ψ
  near : ∀ ξ ≥ -1 / 2, Ψ ξ = A ξ
  tooth (n : ℕ) {ξ} : r ≤ exp ξ → A (ξ + log (n + 1)) ≤ Ψ ξ

theorem integral_window {f : ℝ → ℝ} (z : ∀ v, r ≤ |v| → f v = 0) : ∫ v in -r..r, f v = ∫ v, f v :=
  intervalIntegral.integral_eq_integral_of_support_subset fun v h => Ioo_subset_Ioc_self (abs_lt.1 (lt_of_not_ge (mt (z v) h)))

theorem compact_window {f : ℝ → ℝ} (z : ∀ v, r ≤ |v| → f v = 0) : HasCompactSupport f :=
  .intro (isCompact_closedBall 0 r) fun v h => z v (le_of_lt (by simpa using h))

theorem exists_comb [Riemann] (gives : S.Gives 𝓔) {g k : ℝ → ℝ} {V δ ε : ℝ} (d : ∀ v, HasDerivAt A (exp v * g v) v)
    (d' : ∀ v, HasDerivAt g (k v) v) (c : Continuous k) (n : 0 ≤ A) (z : ∀ v, r ≤ |v| → A v = 0) (hV : ∫ v in -r..r, |k v| ≤ V)
    (hν : ∫ v in -r..r, exp v * A v = 8 * V * δ ^ 2) (p : 0 < δ) (l : δ ≤ r) (small : r ≤ 1 / 10) (hε : 0 < ε) :
    ∃ Ψ, IsComb 𝓔 A Ψ r (162 * (V * δ)) ∧ 𝓔.E (plain Z Ψ) ≤ ε := by
  have hr := p.le.trans l
  have V₀ : 0 ≤ V := (intervalIntegral.integral_nonneg (neg_le_self hr) fun _ _ => abs_nonneg _).trans hV
  have cA : Continuous A := continuous_iff_continuousAt.2 fun v => (d v).continuousAt
  have z₁ {v} (h : r ≤ v) := z v (h.trans (le_abs_self v))
  have two := log_two_gt_d9
  obtain ⟨R, lR, hR⟩ := hasLogShiftSum_smooth d d' c n hr z
  obtain ⟨P, lP, hP⟩ := hasLogShiftSum_parabola p
  let φ (ξ : ℝ) := exp ξ * max (δ - exp ξ) 0
  let Φ (ξ : ℝ) := R ξ + 48 * V / δ * P ξ
  have lip : Lip Φ := lR.add (lP.mul _)
  have teeth (ξ) : HasLogShiftSum (fun ξ => A ξ - 48 * V / δ * φ ξ) ξ (Φ ξ) := by
    convert (hR ξ).2.sub ((hP ξ).1.mul_left (48 * V / δ)) using 1
    simp only [Φ, hν]; field_simp; ring
  have far {ξ} (h : δ ≤ exp ξ) : HasLogShiftSum A ξ (Φ ξ) := (teeth ξ).congr_fun fun n => by
    simp [φ, h.trans (exp_le_exp.2 (le_add_of_nonneg_right (log_nonneg (x := n + 1) (by simp))))]
  have near (ξ) (h : ξ ≥ -1 / 2) : Φ ξ = A ξ := by
    refine ((far (by linarith [add_one_le_exp ξ])).unique (hasSum_single 0 fun n h => z₁ ?_)).trans (by simp)
    linarith [log_le_log two_pos (show (2 : ℝ) ≤ n + 1 by norm_cast; omega)]
  have pos (ξ) : 0 ≤ Φ ξ := by
    rcases le_total δ (exp ξ) with h | h
    · exact (far h).nonneg fun _ => n _
    · simp only [Φ]; grw [← neg_le_of_abs_le (hR ξ).1, hV, ← (hP ξ).2.2 h]; field_simp; simp
  have upper (ξ) : Φ ξ ≤ 9 * V * exp ξ := by
    simp only [Φ]; grw [le_of_abs_le (hR ξ).1, hV, (hP ξ).2.1]; field_simp; linarith
  have left : Left Φ := ⟨lip.continuous, ⟨9 * V * exp r, fun ξ => by
    rcases le_total ξ r with h | h
    · grw [abs_of_nonneg (pos ξ), upper, h]
    · rw [near ξ (by linarith), z₁ h, abs_zero]; positivity⟩, fun ξ h => by rw [near ξ (by linarith), z₁ (by linarith)]⟩
  have left' : Left fun ξ => A ξ - 48 * V / δ * φ ξ := by
    obtain ⟨a, b⟩ := (compact_window z).exists_bound_of_continuous cA
    refine ⟨by fun_prop, ⟨a + 48 * V / δ * δ ^ 2, fun ξ => norm_sub_le_of_le (b ξ) ?_⟩, fun ξ h => ?_⟩
    · rw [norm_of_nonneg (by positivity)]; gcongr
      simp only [φ, mul_max_of_nonneg _ _ (exp_pos ξ).le]
      exact max_le (by nlinarith [sq_nonneg (δ - exp ξ), exp_pos ξ]) (by rw [mul_zero]; positivity)
    · simp [φ, z₁ (show r ≤ ξ by linarith), show δ ≤ exp ξ by linarith [add_one_le_exp ξ]]
  obtain ⟨Ψ, tame, energy, nonneg, le, eq⟩ := left.truncate gives lip pos (fun _ => left'.tilde_hasLogShiftSum left teeth) (log δ) hε
  simp only [ge_iff_le, log_le_iff_le_exp p] at eq
  replace near (ξ) (h : ξ ≥ -1 / 2) : Ψ ξ = A ξ := by rw [eq ξ (by linarith [add_one_le_exp ξ]), near ξ h]
  have iA : Integrable A := cA.integrable_of_hasCompactSupport (compact_window z)
  have mA : ∫ v, A v ≤ 2 * (8 * V * δ ^ 2) := by
    rw [← hν, ← integral_window z, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (neg_le_self hr) iA.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) ..) fun v m => ?_
    rw [← mul_assoc]; exact le_mul_of_one_le_left (n v) (by linarith [add_one_le_exp v, m.1])
  have m : mass (plain Z Ψ) ≤ 81 * (V * δ) := by
    have i := ((integrableOn_exp_Iic (log δ)).integrable_indicator measurableSet_Iic).const_mul (9 * V)
    have j (n : ℕ) (_ : n ∈ Finset.range ⌊2 / δ⌋₊) := iA.comp_add_right (log (n + 1))
    rw [mass_plain]
    refine (integral_mono_of_nonneg (.of_forall nonneg) (i.add (integrable_finsetSum _ j)) (.of_forall fun ξ => (le ξ).trans ?_)).trans ?_
    · change Φ ξ ≤ 9 * V * (Iic (log δ)).indicator exp ξ + ∑ i ∈ Finset.range ⌊2 / δ⌋₊, A (ξ + log (i + 1))
      by_cases h : ξ ≤ log δ
      · exact le_add_of_le_of_nonneg (by simpa [h] using upper ξ) (Finset.sum_nonneg fun _ _ => n _)
      refine le_add_of_nonneg_of_le (by simp [h]) ?_
      replace h := (log_le_iff_le_exp p).1 (le_of_not_ge h)
      refine ((far h).unique (hasSum_sum_of_ne_finset_zero fun n m => z₁ (le_trans (b := log 2) (by linarith) ?_))).le
      have : 2 / δ < (n + 1 : ℕ) := Nat.lt_of_floor_lt (by simpa [Nat.lt_succ_iff] using m)
      rw [log_le_iff_le_exp two_pos, exp_add, exp_log (by positivity)]
      grw [← h]; exact_mod_cast ((div_lt_iff₀' p).1 this).le
    · rw [integral_add' i (integrable_finsetSum _ j), integral_finsetSum _ j, integral_const_mul, integral_indicator measurableSet_Iic,
        integral_exp_Iic, exp_log p]
      simp only [integral_add_right_eq_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      grw [mA, Nat.floor_le (by positivity)]; field_simp; linarith
  refine ⟨Ψ, ⟨tame, by linarith [mul_nonneg V₀ p.le], le_trans (b := 2 * mass (plain Z Ψ)) ?_ (by linarith), fun ξ => ?_, near, fun j ξ h => ?_⟩, energy⟩
  · rw [mass, ← integral_const_mul]
    refine integral_mono (𝓔.profile tame.1).isBdd.integrable_exp ((𝓔.profile tame.1).isBdd.integrable.const_mul _) fun σ => ?_
    rcases le_total (Z.pos σ) r with h | h
    · exact mul_le_mul_of_nonneg_right ((le_log_iff_exp_le two_pos).1 (by linarith)) (nonneg _)
    · simp [plain, near (Z.pos σ) (by linarith), z₁ h]
  · rcases le_total (-1 / 2) ξ with h | h
    · exact (near ξ h).ge
    · exact (z ξ (le_abs.2 (.inr (by linarith)))).trans_le (nonneg ξ)
  · rw [eq ξ (l.trans h)]; exact le_hasSum (far (l.trans h)) j fun _ _ => n _

structure Shape (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  nonneg : 0 ≤ χ
  pos : 0 < χ 0
  zero (y) : 1 ≤ |y| → χ y = 0

theorem Shape.zero_div (h : Shape χ) (p : 0 < r) (v) (l : r ≤ |v|) : χ (v / r) = 0 := h.zero _ (by rwa [abs_div, abs_of_pos p, one_le_div p])

theorem Shape.combs [Riemann] (h : Shape χ) (gives : S.Gives 𝓔) (j : ℝ) :
    ∃ M > 0, ∀ᶠ r in 𝓝[>] 0, ∀ ε > 0, ∃ Ψ, IsComb 𝓔 (fun ξ => exp (j * ξ) * χ (ξ / r)) Ψ r M ∧ 𝓔.E (plain Z Ψ) ≤ ε := by
  obtain ⟨d₁, s₁⟩ := contDiff_infty_iff_deriv.1 h.smooth
  obtain ⟨d₂, s₂⟩ := contDiff_infty_iff_deriv.1 s₁
  have := d₁.continuous; have := d₂.continuous; have := s₂.continuous
  let k (r y : ℝ) := exp ((j - 1) * (r * y)) * (r ^ 2 * j * (j - 1) * χ y + r * (2 * j - 1) * deriv χ y + deriv (deriv χ) y)
  obtain ⟨M, hM, b⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image
    (f := fun p => (k p.1 p.2, exp (p.1 * p.2) * (exp (j * (p.1 * p.2)) * χ p.2))) (by fun_prop)).isBounded.exists_pos_norm_le
  refine ⟨324 * M, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (b := (0 : ℝ)) (a := 1 / 10) (by norm_num)] with r ⟨p, small⟩ ε hε
  replace b (v) (m : v ∈ Icc (-r) r) := norm_prod_le_iff.1 (b _ (mem_image_of_mem _ (x := (r, v / r))
    ⟨⟨p.le, by linarith⟩, by simpa [le_div_iff₀ p, div_le_iff₀ p] using m⟩))
  have bound {f : ℝ → ℝ} {c} (h : ∀ v ∈ Icc (-r) r, ‖f v‖ ≤ c) : ∫ v in -r..r, f v ≤ c * (2 * r) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const fun v m => h v (Ioc_subset_Icc_self (uIoc_of_le (neg_le_self p.le) ▸ m))
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at this
    exact le_of_abs_le this
  obtain ⟨ν, e⟩ : ∃ ν, ∫ v in -r..r, exp v * (exp (j * v) * χ (v / r)) = ν := ⟨_, rfl⟩
  have n (y) : 0 ≤ χ y := h.nonneg y
  have ν₀ : 0 < ν := e ▸ intervalIntegral.integral_pos (neg_lt_self p) (by fun_prop) (fun v _ => by have := n (v / r); positivity)
    ⟨0, by simp [p.le, h.pos]⟩
  have ν₁ : ν ≤ M * (2 * r) := e ▸ bound fun v m => by simpa only [mul_div_cancel₀ _ p.ne'] using (b v m).2
  have l : √(ν * r / (16 * M)) ≤ r := by grw [sqrt_le_left p.le, ν₁]; field_simp; norm_num
  have D {f : ℝ → ℝ} (d : Differentiable ℝ f) (v) : HasDerivAt (fun v => f (v / r)) (deriv f (v / r) * (1 / r)) v :=
    (d _).hasDerivAt.comp v ((hasDerivAt_id v).div_const r)
  have E (j v : ℝ) := ((hasDerivAt_id' v).const_mul j).exp
  obtain ⟨Ψ, c, e⟩ := exists_comb gives (A := fun ξ => exp (j * ξ) * χ (ξ / r)) (V := 2 * M / r) (k := fun v => k r (v / r) / r ^ 2)
    (g := fun v => exp ((j - 1) * v) * (j * χ (v / r) + deriv χ (v / r) / r))
    (fun v => ((E j v).mul (D d₁ v)).congr_deriv (by rw [sub_one_mul, exp_sub]; field_simp))
    (fun v => ((E (j - 1) v).mul (((D d₁ v).const_mul j).fun_add ((D d₂ v).div_const r))).congr_deriv (by
      simp only [k, mul_div_cancel₀ _ p.ne']; field_simp; ring)) (by fun_prop) (fun v => mul_nonneg (exp_pos _).le (n _))
    (fun v l => by simp [h.zero_div p v l])
    ((bound (c := M / r ^ 2) fun v m => by rw [norm_abs_eq_norm, norm_div, norm_of_nonneg (sq_nonneg r)]; gcongr; exact (b v m).1).trans_eq (by field_simp))
    (by rw [e, sq_sqrt (by positivity)]; field_simp; norm_num) (by positivity) l small hε
  have : 162 * (2 * M / r * √(ν * r / (16 * M))) ≤ 324 * M := by grw [l]; field_simp; norm_num
  exact ⟨Ψ, { c with mass := c.mass.trans this, comass := c.comass.trans this }, e⟩

end GaussianFoundations.Zeros.Binom
end
end

-- Zeros/Binomial/NarrowProfiles.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Binom
open MeasureTheory Filter Topology Set Real
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {κ : Measure Z} {A B : Z → ℝ} {a b c d r s t : ℝ} {σ : Z}

structure Band (A : Z → ℝ) (t a b : ℝ) : Prop where
  nonneg (σ : Z) : 0 ≤ A σ
  le (σ : Z) : A σ ≤ t
  mem {σ : Z} : A σ ≠ 0 → a ≤ Z.pos σ ∧ Z.pos σ ≤ b

namespace Band
variable (h : Band A t a b)
include h

theorem mono (l : c ≤ a) (l' : b ≤ d) : Band A t c d := ⟨h.1, h.2, fun n => ⟨l.trans (h.mem n).1, (h.mem n).2.trans l'⟩⟩

theorem of_le (n : 0 ≤ B) (l : B ≤ A) (l' : ∀ σ, B σ ≤ s) : Band B s a b :=
  ⟨n, l', fun z => h.mem fun e => z (((l _).trans e.le).antisymm (n _))⟩

theorem disjoint (k : Band B s c d) (l : d < a) : Disjoint (tsupport A) (tsupport B) :=
  have m {A t a b} (h : Band A t a b) : tsupport A ⊆ Z.pos ⁻¹' Icc a b := closure_minimal (fun _ => h.mem) (Z.isCompact_setOf_pos_mem_Icc a b).isClosed
  disjoint_left.2 fun _ x y => by linarith [(m h x).1, (m k y).2]

theorem inf_eq (k : Band B s c d) (l : d < a) : A ⊓ B = 0 := by
  ext σ; rcases eq_zero_or_of_disjoint (h.disjoint k l) σ with e | e <;> simp [e, h.1, k.1]

theorem comass_le (k : 𝓔.Tame A) : comass A ≤ exp b * mass A := by
  rw [mass, ← integral_const_mul]
  exact integral_mono k.integrable_exp (k.integrable.const_mul _) fun σ => (eq_or_ne (A σ) 0).elim (by simp +contextual)
    fun n => mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.mem n).2) (h.1 σ)

theorem le_comass (k : 𝓔.Tame A) : exp a * mass A ≤ comass A := by
  rw [mass, ← integral_const_mul]
  exact integral_mono (k.integrable.const_mul _) k.integrable_exp fun σ => (eq_or_ne (A σ) 0).elim (by simp +contextual)
    fun n => mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.mem n).1) (h.1 σ)

end Band

theorem tendsto_log_inv : Tendsto (fun r => log r⁻¹) (𝓝[>] 0) atTop := tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem eventually_small {f g : ℝ → ℝ} (h : f 0 < g 0) (cf : Continuous f := by fun_prop) (cg : Continuous g := by fun_prop) :
    ∀ᶠ r in 𝓝[>] 0, f r < g r := nhdsWithin_le_nhds (cf.continuousAt.eventually_lt cg.continuousAt h)

theorem tendsto_ratio (t s K : ℝ) : Tendsto (fun r => t * exp (s * r) * (log r⁻¹ + K) / log r⁻¹) (𝓝[>] 0) (𝓝 t) := by
  have := (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (f := fun r => t * exp (s * r)) (by fun_prop) 0)).mul
    ((tendsto_log_inv.const_div_atTop K).const_add 1)
  simp only [mul_zero, exp_zero, add_zero, mul_one] at this
  exact this.congr' ((tendsto_log_inv.eventually_ne_atTop 0).mono fun r n => by simp only [mul_div_assoc, add_div, div_self n])

theorem measure_left (cr : 𝓔.Crosses κ) (full : Full κ) {U : Set ℝ} (m : MeasurableSet U) (s : U ⊆ Ioi 0) :
    κ.real {z | -Z.pos z ∈ U} = ∫ ξ in U, exp (-ξ) ∂primeMeasure := by
  have := (let hCongr1 := cr.inv; congr(($hCongr1) (Z.pos ⁻¹' U)))
  rw [Measure.map_apply measurable_inv (Z.measurable_pos m), withDensity_apply _ (Z.measurable_pos m)] at this
  rw [← full, Measure.restrict_restrict_of_subset s, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le) (by fun_prop),
    setLIntegral_map m (by fun_prop) Z.measurable_pos]
  exact congrArg ENNReal.toReal (by simpa [preimage, exp_neg, Flow.exp] using this)

theorem len_le (cr : 𝓔.Crosses κ) (full : Full κ) (l : t < c) : ∀ᶠ r in 𝓝[>] 0, ∀ {B P s}, 𝓔.Tame B → 𝓔.Tame P → Band B s (-r) r →
    Band P t (-log r⁻¹ - 2) (-3 / 10) → 𝓔.len 0 B P ≤ mass B * (c * log r⁻¹) := by
  obtain ⟨K, mertens⟩ := mertens_measure
  filter_upwards [(tendsto_ratio t 1 (3 + |K|)).eventually_le_const l, tendsto_log_inv.eventually_gt_atTop 0,
    eventually_small (f := fun r => r) (g := fun _ => 1 / 20) (by simp)] with r k pos small B P s tb tp b p
  have t₀ := (p.1 1).trans (p.2 1); have := mass_nonneg tb.nonneg; have := comass_nonneg tb.nonneg
  have c : IsCompact {z | -Z.pos z ∈ Icc (1 / 4) (log r⁻¹ + 3)} := Z.isCompact_preimage_pos isCompact_Icc.neg
  rw [cr.len .zero tb tp (b.disjoint p (by linarith))]
  refine (integral_mono_of_nonneg (.of_forall (tb.self.corr tp.self).nonneg) ((integrableOn_const (C := comass B * t)
    (cr.finite c (by norm_num)).ne).integrable_indicator c.measurableSet) (.of_forall fun z => ?_)).trans ?_
  · refine le_indicator_apply (fun _ => ?_) fun n => integral_nonpos fun σ => le_of_eq ?_
    · rw [comass, ← integral_mul_const]
      have n (σ) := mul_nonneg (Z.exp_pos σ).le (b.1 σ)
      exact integral_mono_of_nonneg (.of_forall fun σ => mul_nonneg (n σ) (p.1 _)) (tb.integrable_exp.mul_const _)
        (.of_forall fun σ => mul_le_mul_of_nonneg_left (p.2 _) (n σ))
    · by_contra e
      have x := b.mem (right_ne_zero_of_mul (left_ne_zero_of_mul e)); have y := p.mem (right_ne_zero_of_mul e)
      rw [Z.pos_mul] at y; exact n ⟨by linarith, by linarith⟩
  · grw [integral_indicator_const _ c.measurableSet, measure_left cr full measurableSet_Icc (Icc_subset_Ici_self.trans (by simp)), smul_eq_mul,
      sub_le_iff_le_add'.1 (le_of_abs_le (mertens _ (by linarith))), le_abs_self K, b.comass_le tb, ← (div_le_iff₀ pos).1 k, one_mul]
    exact le_of_eq (by ring)

theorem le_len (cr : 𝓔.Crosses κ) (full : Full κ) (t₀ : 0 ≤ t) (l : c < t) : ∀ᶠ r in 𝓝[>] 0, ∀ {A B D s}, 𝓔.Tame A → 𝓔.Tame B → 𝓔.Tame D →
    Disjoint (tsupport B) (tsupport D) → Band B s (-1 / 2 * r) (1 / 2 * r) →
    (∀ n : ℕ, 2 ≤ n → log n ≤ log r⁻¹ - 2 → ∀ σ, |Z.pos σ + log n| ≤ 1 / 2 * r → t ≤ D σ) → mass B * (c * log r⁻¹) ≤ 𝓔.len A B D := by
  obtain ⟨K, mertens⟩ := mertens
  filter_upwards [(tendsto_ratio t (-1 / 2) (-2 - K)).eventually_const_le l, tendsto_log_inv.eventually_gt_atTop 2] with r k pos A B D s ta tb td d b h
  let N := Finset.Ioc 1 ⌊exp (log r⁻¹ - 2)⌋₊
  let U := N.image fun n : ℕ => log n
  have m : MeasurableSet {z | -Z.pos z ∈ (U : Set ℝ)} := Z.measurable_pos.neg U.measurableSet
  have := mass_nonneg tb.nonneg; have := comass_nonneg tb.nonneg
  have mem {n} (m : n ∈ N) : 2 ≤ n ∧ log 2 ≤ log n ∧ log n ≤ log r⁻¹ - 2 := by
    obtain ⟨x, y⟩ := Finset.mem_Ioc.1 m
    exact ⟨x, log_le_log two_pos (mod_cast x), (log_le_iff_le_exp (by positivity)).2 ((Nat.le_floor_iff (exp_pos _).le).1 y)⟩
  have sub : (U : Set ℝ) ⊆ Icc (log 2) (log r⁻¹ - 2) := Finset.forall_mem_image.2 fun _ m => (mem m).2
  have two := log_pos one_lt_two
  have large : log r⁻¹ + (-2 - K) ≤ κ.real {z | -Z.pos z ∈ (U : Set ℝ)} := by
    have := neg_le_of_abs_le (mertens (exp (log r⁻¹ - 2)) (one_le_exp (by linarith)))
    rw [log_exp, ← Finset.sum_subset (Finset.Ioc_subset_Ioc_left zero_le_one) fun n x y => by simp [show n = 1 by grind]] at this
    rw [measure_left cr full U.measurableSet fun _ m => two.trans_le (sub m).1,
      setIntegral_finset _ ((integrableOn_primeMeasure two (by fun_prop)).mono_set sub), Finset.sum_image,
      Finset.sum_congr rfl (g := fun n => ArithmeticFunction.vonMangoldt n / n) fun n m => ?_]
    · linarith
    · have := (mem m).1
      rw [Measure.real, primeMeasure_log (by omega), exp_neg, exp_log (by positivity)]; simp [div_eq_mul_inv]
    · intro i x j y e; have := (mem x).1; have := (mem y).1
      exact Nat.cast_injective (log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) e)
  rw [cr.len ta tb td d]
  have w := tb.self.within_compl_one_corr_of_disjoint td.self d
  refine le_trans ?_ (integral_mono_of_nonneg (f := indicator {z | -Z.pos z ∈ (U : Set ℝ)} fun _ => comass B * t)
    (.of_forall (indicator_nonneg fun _ _ => by positivity)) (integrable_of_finite w.1 w.2 (cr.finite w.2 fun m => w.sub m rfl))
    (.of_forall (indicator_le' (fun z m => ?_) fun z _ => w.nonneg z)))
  · grw [integral_indicator_const _ m, smul_eq_mul, ← b.le_comass tb, ← large, (le_div_iff₀ (by linarith)).1 k]
    exact le_of_eq (by ring)
  · obtain ⟨n, m, e⟩ := Finset.mem_image.1 (show -Z.pos z ∈ U from m)
    have := tb.2; have := td.2
    rw [comass, ← integral_mul_const]
    refine integral_mono (tb.integrable_exp.mul_const _) (Continuous.integrable_of_hasCompactSupport (by (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)) tb.compact.mul_left.mul_right)
      fun σ => (eq_or_ne (B σ) 0).elim (by simp +contextual) fun x => mul_le_mul_of_nonneg_left (h n (mem m).1 (mem m).2.2 _ ?_)
      (mul_nonneg (Z.exp_pos σ).le (b.1 σ))
    rw [Z.pos_mul, abs_le]; constructor <;> linarith [b.mem x]

def scaledBumpProfile (Z : Flow) (χ : ContDiffBump c) (t r : ℝ) : Z → ℝ := plain Z fun ξ => t * χ (ξ / r)

section
variable (χ : ContDiffBump c)

theorem band_narrowProfile (p : 0 ≤ t) (q : 0 < r) : Band (scaledBumpProfile Z χ t r) t ((c - χ.rOut) * r) ((c + χ.rOut) * r) := by
  refine ⟨fun _ => mul_nonneg p χ.nonneg, fun _ => mul_le_of_le_one_right p χ.le_one, fun n => ?_⟩
  have := Ioo_subset_Icc_self ((χ.support_eq.trans (ball_eq_Ioo ..)).le (right_ne_zero_of_mul n))
  rwa [mem_Icc, le_div_iff₀ q, div_le_iff₀ q] at this

theorem narrowProfile_eq_of_mem_inner (q : 0 < r) (l : (c - χ.rIn) * r ≤ Z.pos σ) (l' : Z.pos σ ≤ (c + χ.rIn) * r) : scaledBumpProfile Z χ t r σ = t := by
  rw [scaledBumpProfile, plain, χ.one_of_mem_closedBall, mul_one]
  rw [closedBall_eq_Icc, mem_Icc, le_div_iff₀ q, div_le_iff₀ q]; exact ⟨l, l'⟩

variable [Riemann] (g : S.Gives 𝓔) (h : c + χ.rOut ≤ 1) (p : 0 ≤ t) (q : 0 < r) (l : r ≤ 1)
include g h p q l

theorem tame_narrowProfile_inf_const (n : 0 ≤ s) : 𝓔.Tame (scaledBumpProfile Z χ t r ⊓ fun _ => s) := by
  have k : HasCompactSupport fun ξ => t * χ (ξ / r) := (χ.hasCompactSupport.comp_homeomorph (.mulRight₀ r⁻¹ (by positivity))).mul_left
  obtain ⟨K, lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport k (contDiff_const.mul ((χ.contDiff (n := 1)).comp (contDiff_id.div_const r))) one_ne_zero
  refine (tame_plain g ⟨K, lip.min_const s⟩ (fun _ => le_min (mul_nonneg p χ.nonneg) n) (k.comp_left (g := (min · s)) (min_eq_left n)) fun ξ m => ?_).1
  rw [χ.zero_of_le_dist (x := ξ / r) (le_trans (show χ.rOut ≤ ξ / r - c by linarith [(one_le_div q).2 (l.trans m)]) (le_abs_self (ξ / r - c))), mul_zero, min_eq_left n]

theorem tame_narrowProfile : 𝓔.Tame (scaledBumpProfile Z χ t r) := inf_of_le_left (b := fun _ : Z => t) (band_narrowProfile χ p q).2 ▸ tame_narrowProfile_inf_const χ g h p q l p

end

theorem exists_plateau [Riemann] (g : S.Gives 𝓔) (p : 0 ≤ t) (l : a < b) (l' : b ≤ 1 / 2) :
    ∃ P, 𝓔.Tame P ∧ Band P t (a - 1 / 20) (b + 1 / 20) ∧ ∀ σ, a ≤ Z.pos σ → Z.pos σ ≤ b → t ≤ P σ := by
  let χ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, (b - a) / 2 + 1 / 20, by linarith, by simp⟩
  refine ⟨_, tame_narrowProfile χ g ?_ p one_pos le_rfl, (band_narrowProfile χ p one_pos).mono ?_ ?_, fun σ _ _ => (narrowProfile_eq_of_mem_inner χ one_pos ?_ ?_).ge⟩ <;>
    simp only [χ] <;> linarith

variable (χ : ContDiffBump (0 : ℝ))

theorem mass_narrowProfile_mem_Icc (p : 0 ≤ t) (q : 0 < r) : mass (scaledBumpProfile Z χ t r) ∈ Icc (t * (r * (2 * χ.rIn))) (t * (r * (2 * χ.rOut))) := by
  rw [scaledBumpProfile, mass_plain, integral_const_mul, Measure.integral_comp_div, abs_of_pos q, smul_eq_mul]
  constructor <;> gcongr
  · simpa [χ.rIn_pos.le] using χ.measure_closedBall_le_integral volume
  · simpa [χ.rOut_pos.le] using χ.integral_le_measure_closedBall volume

theorem shape_bump (h : χ.rOut ≤ 1) (p : 0 < t) : Shape fun y => t * χ y :=
  ⟨contDiff_const.mul χ.contDiff, fun _ => mul_nonneg p.le χ.nonneg, by rwa [χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le]), mul_one],
    fun y l => by rw [χ.zero_of_le_dist (by simpa using h.trans l), mul_zero]⟩

variable [Riemann] (g : S.Gives 𝓔) (h : χ.rOut ≤ 1)
include g h

theorem eventually_comass_narrowProfile_le (p : 0 ≤ t) (l : t * (2 * χ.rOut) < c) : ∀ᶠ r in 𝓝[>] 0, comass (scaledBumpProfile Z χ t r) ≤ r * c := by
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_small (f := fun r => exp ((0 + χ.rOut) * r) * (t * (2 * χ.rOut))) (g := fun _ => c) (by simpa)]
    with r ⟨q, q'⟩ k
  grw [(band_narrowProfile χ p q).comass_le (tame_narrowProfile χ g (by simpa) p q q'), (mass_narrowProfile_mem_Icc χ p q).2, ← k]; exact le_of_eq (by ring)

theorem eventually_height_narrowProfile_le (p : 0 < t) (l : t ^ 2 * χ.rOut < c) {w : ℝ} (n : 0 ≤ w) :
    ∀ᶠ r in 𝓝[>] 0, w * comass (scaledBumpProfile Z χ t r) + 𝓔.E (scaledBumpProfile Z χ t r) ≤ log r⁻¹ * r * c := by
  have s := shape_bump χ h p
  have i : ∫ y, (t * χ y) ^ 2 ≤ t ^ 2 * (2 * χ.rOut) := by
    simp only [mul_pow, integral_const_mul]; gcongr
    exact (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) χ.integrable (.of_forall fun _ => sq_le χ.nonneg χ.le_one)).trans
      (by simpa [χ.rOut_pos.le] using χ.integral_le_measure_closedBall volume)
  filter_upwards [Ioc_mem_nhdsGT one_pos, eventually_comass_narrowProfile_le χ g h p.le (lt_add_one _), Riemann.narrow s.smooth (compact_window s.zero) _ (sub_pos.2 l),
    tendsto_log_inv.eventually_ge_atTop 0, (tendsto_log_inv.atTop_mul_const (sub_pos.2 l)).eventually_ge_atTop (2 * w * (t * (2 * χ.rOut) + 1))]
    with r ⟨q, q'⟩ m e pos large
  have f := (tame_narrowProfile χ g (by simpa) p.le q q').1
  grw [((hasSum_plain S (𝓔.profile f).isBdd).1 (g.hasSum f)).tsum_eq, i] at e
  rw [← scaledBumpProfile] at e; linear_combination w * m + e / 2 + r / 2 * large

end GaussianFoundations.Zeros.Binom
end
end

-- Zeros/Margin/Existence.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology
open Complex (I)
open scoped ContDiff Matrix.Norms.Frobenius
variable {Z : Flow} {A B : Z → ℝ} {φ : ℝ → ℝ} {p : Z → ℂ} {τ : (Z → ℝ) → ℝ} {α α' β β' δ C : ℝ}

theorem traceSq_add_le (S : Spectrum Z) (a : A ∈ flowTestFunctions Z) (b : B ∈ flowTestFunctions Z) : traceSq S.τ (A + B) ≤ 2 * (traceSq S.τ A + traceSq S.τ B) := by
  have x := flowTestFunctions.isBdd a
  have y := flowTestFunctions.isBdd b
  have := S.terms_mono (f := (normSq · · (A + B))) (g := fun χ t => 2 * (normSq χ t A + normSq χ t B)) fun χ m t => by
    have := Irr.normSq_nonneg m t (x.add y.neg)
    simp only [Irr.normSq_add m t x y.neg, normSq_neg, conv_neg, trace_neg, Complex.neg_re] at this
    linarith [Irr.normSq_add m t x y]
  linarith [hasSum_le (fun π => (this π).trans_eq (by unfold Spectrum.terms; ring)) (S.hasSum_traceSq (add_mem a b))
    (((S.hasSum_traceSq a).add (S.hasSum_traceSq b)).mul_left 2)]

theorem degrees_add (a : DegreesLe A α α') (b : DegreesLe B β β') : DegreesLe (A + B) (α + β) (α' + β') :=
  ⟨a.1.add b.1, by simpa only [Pi.add_def, mul_add] using a.2.add b.2, (integral_add a.1 b.1).trans_le (add_le_add a.3 b.3),
    by simpa only [comass, Pi.add_apply, mul_add, integral_add a.2 b.2] using add_le_add a.4 b.4⟩

theorem margin_add {S : Spectrum Z} (a : A ∈ flowTestFunctions Z) (b : B ∈ flowTestFunctions Z) (h : Margin S.τ A α α') (k : Margin S.τ B β β') :
    Margin S.τ (A + B) (α + β) (α' + β') := fun η pos => by
  obtain ⟨ι, _, h⟩ := h _ (half_pos pos)
  obtain ⟨κ, _, k⟩ := k _ (half_pos pos)
  refine ⟨ι × κ, inferInstance, fun ε pos => ?_⟩
  obtain ⟨u, M, m, dM, dm, h, x⟩ := h (ε / 4) (by positivity)
  obtain ⟨v, N, n, dN, dn, k, y⟩ := k (ε / 4) (by positivity)
  refine ⟨fun j => u j.1 + v j.2, M + N, m + n, degrees_add dM dN, by simpa using degrees_add dm dn, fun j => ?_,
    fun z => ⟨(_, _), add_le_add (x z).choose_spec (y z).choose_spec⟩⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h j.1
  obtain ⟨k₁, k₂, k₃, k₄⟩ := k j.2
  refine ⟨add_mem h₁ k₁, add_nonneg h₂ k₂, add_le_add h₃ k₃, ?_⟩
  rw [add_add_add_comm]; linarith [traceSq_add_le S (add_mem a h₁) (add_mem b k₁)]

def line (φ : ℝ → ℝ) (p : Z → ℂ) (z : Z) : ℝ := Real.exp (-(1 / 2) * Z.pos z) * φ (Z.pos z) * (p z).re

theorem line_mem (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (m : p ∈ polys Z) : line φ p ∈ flowTestFunctions Z :=
  flowTestFunctions.mem (φ := fun x => Real.exp (-(1 / 2) * x) * φ x) (by fun_prop) k.mul_left m

theorem hat_line (m : p ∈ polys Z) (σ : URep Z) (t : ℝ) : σ.hat (1 / 2 + t * I) (line φ p) = ft φ t • σ.mean fun z => (p z).re := by
  refine (σ.hat_pos_mul _ (fun x => Real.exp (-(1 / 2) * x) * φ x) (c := fun z => (p z).re) (by simp [polys.real_mul m])).trans ?_
  refine congrArg (fun w : ℂ => w • σ.mean (fun z => (p z).re)) ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  push_cast; rw [mul_right_comm, ← Complex.exp_add]; ring_nf

def ordinates (S : Spectrum Z) (F : Finset (Z → ℂ)) : Set ℝ := {t | ∃ χ ∈ F, S.m χ t ≠ 0}

theorem sparse (S : Spectrum Z) (F) : Sparse (ordinates S F) :=
  ⟨fun t => ∑ χ ∈ F, S.m χ t, fun t => Finset.sum_nonneg fun χ _ => S.zero_le_m χ t,
    by simpa only [Finset.sum_div] using summable_sum fun χ _ => S.summable χ,
    fun t ⟨_, m, n⟩ => (S.one_le n).trans (Finset.single_le_sum (fun χ _ => S.zero_le_m χ t) m)⟩

theorem ordinates_one (S : Spectrum Z) : ordinates S {1} ⊆ zetaZeros := fun t h =>
  apply_eq_zero_of_analyticOrderNatAt_ne_zero (show zetaOrder t ≠ 0 by simpa [ordinates, S.zeta] using h)

theorem eventually_small (S : Spectrum Z) (m : p ∈ polys Z) {F : Finset (Z → ℂ)}
    (zero : ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → σ.mean (fun z => (p z).re) = 0) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
    {b : ℝ → ℝ} (i : Integrable b) (h : Principal (ordinates S F) fun x => φ x + b x) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ T in atTop, traceSq S.τ (line (fun x => φ x + smooth n T b x) p) ≤ ε := by
  classical
  have : Nonempty (URep Z) := ⟨.one Z⟩
  choose! σ irr char using fun χ (m : χ ∈ Irr Z) => m
  let c (χ) := if χ ∈ F then ‖(σ χ).mean fun z => (p z).re‖ ^ 2 else 0
  have q : DependsContinuouslyOn (ordinates S F) fun h => ∑' π, S.terms (fun χ t => ‖h t‖ ^ 2 * c χ) π := by
    refine ⟨by simp [Spectrum.terms], fun {h g} C le lim => S.tendsto_terms
      ⟨⟨F, by simp +contextual [c]⟩, fun ρ => ⟨C ^ 2 * |c ρ.char|, fun n t => ?_⟩⟩ fun χ t n => ?_⟩
    · rw [abs_mul, abs_sq, ← mul_assoc]
      gcongr
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le n t) 2)
      rw [mul_pow]; gcongr; nlinarith [sq_nonneg t]
    by_cases e : χ ∈ F
    · exact ((lim t ⟨χ, e, n⟩).norm.pow 2).mul_const _
    · simp [c, e]
  refine (q.smooth d k i h (add_pos pos pos)).mono fun n h => h.mono fun T h => ?_
  rw [S.traceSq_eq, div_le_iff₀ two_pos, mul_two]
  refine le_of_eq_of_le (tsum_congr (congrFun (S.terms_congr fun χ e t => ?_))) h.le
  have := (σ χ).normSq_eq t (flowTestFunctions.isBdd (line_mem (d.add (contDiff_smooth n T i)) (k.add (compact_smooth n T b)) m))
  rw [char χ e, hat_line m, norm_smul, mul_pow] at this
  rw [this]
  by_cases f : χ ∈ F <;> simp [c, f, zero _ (irr χ e), char χ e]

def degree (δ C : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, Real.exp (s * x) * wt δ C x * g x

theorem degreesLe (d : 0 ≤ δ) (c : 0 ≤ C) {g : ℝ → ℝ} (m : Measurable g) (le : ∀ x, ‖g x‖ ≤ 6)
    (a : degree δ C g (-(1 / 2)) ≤ α) (b : degree δ C g (1 / 2) ≤ α') : DegreesLe (line (Z := Z) (fun x => wt δ C x * g x) 1) α α' := by
  have i (s h) := integrable_comp_pos (Z := Z) ((integrable_wt d c (s := s) h).mul_bdd m.aestronglyMeasurable (.of_forall le))
  have e : line (Z := Z) (fun x => wt δ C x * g x) 1 = fun z => Real.exp (-(1 / 2) * Z.pos z) * wt δ C (Z.pos z) * g (Z.pos z) := by
    ext; simp [line, mul_assoc]
  have f (z) : Z.exp z * Real.exp (-(1 / 2) * Z.pos z) = Real.exp (1 / 2 * Z.pos z) := by rw [Flow.exp, ← Real.exp_add]; ring_nf
  rw [degree, ← integral_comp_pos (Z := Z)] at a b
  rw [e]
  exact ⟨i _ (by norm_num), by simpa only [← mul_assoc, f] using i (1 / 2) (by norm_num), a, by simpa only [comass, ← mul_assoc, f] using b⟩

def notch (N j : ℕ) (x : ℝ) : ℝ := 6 * min 1 (|x - TopologicalSpace.denseSeq ℝ j| + 1 / (N + 1))

theorem notch_mem (N j x) : notch N j x ∈ Set.Icc 0 6 := ⟨by unfold notch; positivity, by simp [notch]⟩

theorem norm_iInf_notch (N x) : ‖⨅ j : Fin (N + 1), notch N j x‖ ≤ 6 := by
  obtain ⟨j, e⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin (N + 1) => notch N j x)
  rw [← e, Real.norm_of_nonneg (notch_mem ..).1]; exact (notch_mem ..).2

theorem measurable_iInf_notch (N) : Measurable fun x => ⨅ j : Fin (N + 1), notch N j x := .iInf fun _ => by unfold notch; fun_prop

theorem tendsto_degree (d : 0 ≤ δ) (c : 0 ≤ C) (s : ℝ) (h : |s| ≤ 1 / 2) :
    Tendsto (fun N => degree δ C (fun x => ⨅ j : Fin (N + 1), notch N j x) s) atTop (𝓝 0) := by
  have lim (x) : Tendsto (fun N => ⨅ j : Fin (N + 1), notch N j x) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a l => .of_forall fun N => l.trans_le (le_ciInf fun _ => (notch_mem ..).1), fun ε pos => ?_⟩
    have pos : 0 < ε / 12 := by positivity
    obtain ⟨j, near⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_dist_lt x pos
    filter_upwards [eventually_ge_atTop j, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const pos] with N l small
    grw [ciInf_le (Finite.bddBelow_range _) ⟨j, by omega⟩, notch, min_le_right, ← Real.dist_eq]; linarith
  have i := integrable_wt d c h
  simpa [degree] using tendsto_integral_of_dominated_convergence _ (fun N => i.1.mul (measurable_iInf_notch N).aestronglyMeasurable)
    (i.norm.mul_const 6) (fun N => .of_forall fun x => norm_mul_le_of_le le_rfl (norm_iInf_notch N x)) (.of_forall fun x => (lim x).const_mul _)

theorem margin_line (S : Spectrum Z) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (m : p ∈ polys Z) (one : ∀ z, |(p z).re| ≤ 1)
    (pos : 0 < α) : ∃ α', Margin S.τ (line φ p) α α' := by
  obtain ⟨F, zero⟩ := polys.finite (polys.re m)
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt pos (6 * ∫ x : ℝ, Real.exp (-(1 / 4) * |x|))
  obtain ⟨C, C₀, h⟩ := (sparse S F).complement d k δ₀
  choose a b pa pb h using fun j => h (TopologicalSpace.denseSeq ℝ j)
  have ib (j) : Integrable (b j) := (integrable_add_iff_integrable_right (d.continuous.integrable_of_hasCompactSupport k)).1 (pb j).1
  refine ⟨degree δ C (fun _ => 6) (1 / 2), fun η η₀ => ?_⟩
  obtain ⟨N, μ, ν⟩ := (((tendsto_degree δ₀.le C₀ (-(1 / 2)) (by norm_num)).eventually_le_const η₀).and
    ((tendsto_degree δ₀.le C₀ (1 / 2) (by norm_num)).eventually_le_const η₀)).exists
  refine ⟨Fin (N + 1), inferInstance, fun ε ε₀ => ?_⟩
  replace ε₀ : 0 < ε / 4 := by positivity
  have ea (j) := eventually_small S (one_mem _) (F := {1}) (φ := 0) (fun σ i n => i.mean_one (by simpa using n) 1) contDiff_const .zero
    (pa j).1 (by simpa using ⟨(pa j).1, fun h => (pa j).2 (ordinates_one S h)⟩) ε₀
  obtain ⟨n, large, e⟩ := ((eventually_ge_atTop N).and (eventually_all.2 fun j : Fin (N + 1) =>
    (ea j).and (eventually_small S m zero d k (ib j) (pb j) ε₀))).exists
  obtain ⟨T, e⟩ := (eventually_all.2 fun j => (e j).1.and (e j).2).exists
  have ta (j) := line_mem (contDiff_smooth n T (pa j).1) (compact_smooth ..) (one_mem (polys Z))
  have tb (j) := line_mem (contDiff_smooth n T (ib j)) (compact_smooth ..) m
  have w := wt_nonneg δ₀.le C₀
  let u (j) := line (smooth n T (b j)) p + line (smooth n T (a j)) 1
  have key (j z) : 0 ≤ u j z ∧ u j z ≤ Real.exp (-(1 / 2) * Z.pos z) * (wt δ C (Z.pos z) * notch N j (Z.pos z)) * 1 := by
    simp only [u, line, Pi.add_apply, Pi.one_apply, Complex.one_re, mul_one, mul_assoc, ← mul_add]
    generalize Z.pos z = x
    have x₁ := abs_le.1 (abs_smooth_le (b := b j) n T (pa j).1 (k := (p z).re) (fun x => by grw [abs_mul, one, mul_one, (h j x).1]) x)
    have x₂ := smooth_le n T (pa j).1 (M := notch N j x / 6 * (3 * wt δ C x)) (x := x) (by have := w x; unfold notch; positivity) fun y near => by
      refine (h j y).2.trans (mul_le_mul ?_ ((weight_wt δ₀.le C₀).near (near.trans (by bound))) (w y) (by unfold notch; positivity))
      grw [notch, mul_div_cancel_left₀ _ (by norm_num), abs_sub_le y x, near, ← large, add_comm]
    exact ⟨mul_nonneg (Real.exp_nonneg _) (by linarith), by gcongr; linarith⟩
  refine ⟨(u ·), _, _, degreesLe (g := fun _ => 6) δ₀.le C₀ measurable_const (by simp) ?_ le_rfl,
    degreesLe δ₀.le C₀ (measurable_iInf_notch N) (norm_iInf_notch N) μ ν, fun j => ⟨add_mem (tb j) (ta j), fun z => (key j z).1, fun z => ?_, ?_⟩,
    fun z => (exists_eq_ciInf_of_finite (f := fun j : Fin (N + 1) => notch N j (Z.pos z))).imp fun j e => (key j z).2.trans (by rw [e]; rfl)⟩
  · rw [degree, integral_mul_const]; linarith [integral_wt_le δ₀.le C₀]
  · have := w (Z.pos z)
    refine (key j z).2.trans ?_
    grw [(notch_mem ..).2]; rfl
  have := traceSq_add_le S (add_mem (line_mem d k m) (tb j)) (ta j)
  have sum : line (fun x => φ x + smooth n T (b j) x) p = line φ p + line (smooth n T (b j)) p := by ext; simp only [line, Pi.add_apply]; ring
  specialize e j
  simp only [Pi.zero_apply, zero_add, sum] at e
  simp only [u, ← add_assoc]; linarith

end Margins

open Margins in
theorem Spectrum.hasMargins {Z : Flow} (S : Spectrum Z) : HasMargins S.τ := fun A a => by
  induction a using flowTestFunctions.induction with
  | add A B a b h k =>
    intro α pos
    obtain ⟨_, h⟩ := h _ (half_pos pos)
    obtain ⟨_, k⟩ := k _ (half_pos pos)
    exact ⟨_, add_halves α ▸ margin_add a b h k⟩
  | gen φ p d k m =>
    intro α pos
    obtain ⟨c, h⟩ := polys.bdd m
    obtain ⟨r, r₀, l⟩ := exists_pos_mul_lt one_pos c
    convert margin_line S (φ := fun x => (r * Real.exp (-(1 / 2) * x))⁻¹ * φ x) (by fun_prop (disch := intro; positivity))
      k.mul_left (SMulMemClass.smul_mem (r : ℂ) m)
      (fun z => (Complex.abs_re_le_norm _).trans (by simp [abs_of_pos r₀]; nlinarith [h z])) pos using 4
    simp [line]; field_simp

end GaussianFoundations.Zeros
end
end

-- Zeros/Margin/Long.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology
open Complex (I)
open scoped ContDiff Matrix Matrix.Norms.Frobenius ComplexOrder
variable {Z : Flow}

structure Approaches (f : ℕ → Z → ℝ) (c : ∀ σ : URep Z, ℝ → Matrix σ.ι σ.ι ℂ) : Prop where
  mem (n) : f n ∈ flowTestFunctions Z ∧ 0 ≤ f n
  finite : ∃ F : Finset (Z → ℂ), ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → ∀ n (t : ℝ), σ.hat (1 / 2 + t * I) (f n) = 0
  decay (σ : URep Z) : ∃ C, ∀ n (t : ℝ), (1 + t ^ 2) * ‖σ.hat (1 / 2 + t * I) (f n)‖ ≤ C
  tendsto (σ : URep Z) (t : ℝ) : Tendsto (fun n => σ.hat (1 / 2 + t * I) (f n)) atTop (𝓝 (c σ t))

theorem exists_window : ∃ b : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (b n) ∧ HasCompactSupport (b n) ∧ ∀ x, 0 ≤ b n x) ∧
    (∃ C, ∀ n (t : ℝ), (1 + t ^ 2) * ‖ft (b n) t‖ ≤ C) ∧ ∀ t : ℝ, Tendsto (fun n => ft (b n) t) atTop (𝓝 (if t = 0 then 1 else 0)) := by
  obtain ⟨b, d, k, p, one⟩ : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ x, 0 ≤ b x) ∧ ∫ x, b x = 1 :=
    ⟨_, (bump 0).contDiff_normed, (bump 0).hasCompactSupport_normed, (bump 0).nonneg_normed, (bump 0).integral_normed⟩
  obtain ⟨C, -, h⟩ := fourier_quadratic_decay_real d k
  have e (n : ℕ) (t : ℝ) : ft (fun x => b (x / (n + 1)) / (n + 1)) t = ft b ((n + 1) * t : ℝ) := by
    have pos : (0 : ℝ) < n + 1 := n.cast_add_one_pos
    have := Measure.integral_comp_div (fun x : ℝ => b x * Complex.exp (((n + 1) * t : ℝ) * x * I)) (n + 1)
    rw [abs_of_pos pos, ← inv_smul_eq_iff₀ pos.ne', ← integral_smul] at this
    refine .trans (integral_congr_ae (.of_forall fun x => ?_)) this
    have := n.cast_add_one_ne_zero (R := ℂ)
    simp; field_simp
  refine ⟨fun n x => b (x / (n + 1)) / (n + 1), fun n => ⟨by fun_prop,
    (k.comp_homeomorph (.mulRight₀ (n + 1 : ℝ)⁻¹ (by positivity))).mul_right, fun x => div_nonneg (p _) (by positivity)⟩, ⟨C, fun n t => ?_⟩, fun t => ?_⟩
  · grw [e, ← h ((n + 1) * t)]
    gcongr (1 + ?_) * _
    rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg t) (one_le_pow₀ (by simp))
  simp only [e]
  split_ifs with z
  · simp [z, fourierTransform_zero, one]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_const_nhds (x := C).div_atTop
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1))).atTop_mul_const (abs_pos.2 z)))
  grw [le_div_iff₀' (by positivity), ← h ((n + 1) * t)]
  gcongr ?_ * _
  rw [mul_pow, ← sq_abs t]; nlinarith [sq_nonneg ((n + 1) * |t| - 1), sq_nonneg ((n + 1) * |t|)]

set_option maxHeartbeats 850000 in
theorem exists_approaches {κ : Type} [Fintype κ] (T : κ → ℝ) (p : κ → Z → ℂ) (m : ∀ k, p k ∈ polys Z)
    (pos : ∀ z, 0 ≤ ∑ k, Complex.exp (-(T k * Z.pos z * I)) * p k z) :
    ∃ f, Approaches f fun σ t => ∑ k, if t = T k then σ.mean (p k) else 0 := by
  classical
  obtain ⟨b, hb, ⟨C, le⟩, lim⟩ := exists_window
  choose d s nonneg using hb
  let φ (n k) (x : ℝ) : ℂ := (Real.exp (-(1 / 2) * x) * b n x) • Complex.exp (-(T k * x * I))
  have dφ (n k) : ContDiff ℝ ∞ (φ n k) := by
    have := d n
    have : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    fun_prop
  have sφ (n k) : HasCompactSupport (φ n k) := (s n).mono fun x => by contrapose!; simp +contextual [φ]
  let f (n) (z : Z) := (∑ k, φ n k (Z.pos z) * p k z).re
  replace pos (n z) : 0 ≤ ∑ k, φ n k (Z.pos z) * p k z := by
    simp only [φ, smul_mul_assoc, ← Finset.smul_sum]; exact smul_nonneg (mul_nonneg (Real.exp_nonneg _) (nonneg ..)) (pos z)
  have e (σ : URep Z) (n) (t : ℝ) : σ.hat (1 / 2 + t * I) (f n) = ∑ k, ft (b n) (t - T k : ℝ) • σ.mean (p k) := by
    ext i j
    simp only [σ.hat_apply, f, ← Complex.eq_re_of_ofReal_le (r := 0) (pos ..), Finset.sum_mul, Matrix.sum_apply]
    rw [integral_finsetSum]
    · congr with k
      refine .trans ?_ (integral_pos_mul (c := fun z => p k z * σ.hom z i j) _ (by simp [polys.real_mul (m k)]))
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      rw [show (t - T k : ℝ) * Z.pos z * I = -(1 / 2) * Z.pos z + -(T k * Z.pos z * I) + (1 / 2 + t * I) * Z.pos z by push_cast; ring]
      simp [φ, Complex.exp_add]; ring
    intro k _
    have := (dφ n k).continuous
    have := polys.continuous (m k)
    exact Continuous.integrable_of_hasCompactSupport (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))) (hasCompactSupport_comp_pos (sφ n k)).mul_right.mul_right.mul_right
  choose F zero using fun k => polys.finite (m k)
  refine ⟨f, fun n => ⟨?_, fun z => (pos n z).1⟩, ⟨.biUnion .univ F, fun σ i h n t => ?_⟩,
    fun σ => ⟨∑ k, 2 * (1 + T k ^ 2) * C * ‖σ.mean (p k)‖, fun n t => ?_⟩, fun σ t => ?_⟩
  · convert sum_mem (t := .univ) fun k _ => flowTestFunctions.re_mem (dφ n k) (sφ n k) (m k) using 1
    ext; simp only [f, Complex.re_sum, Finset.sum_apply]
  · rw [e]; simp [fun k => zero k σ i fun m => h (by simpa using ⟨k, m⟩)]
  · grw [e, norm_sum_le, Finset.mul_sum]
    gcongr ∑ _, ?_ with k
    grw [norm_smul, ← le n (t - T k)]
    simp only [← mul_assoc]
    gcongr ?_ * _ * _
    nlinarith [sq_nonneg (t - 2 * T k), sq_nonneg (T k * (t - T k))]
  · simp only [e]
    exact tendsto_finsetSum _ fun k _ => by simpa [sub_eq_zero] using (lim (t - T k)).smul_const (σ.mean (p k))

def power (A : Z → ℝ) (l : ℕ) : Z → ℝ := (conv (conv (transpose A) A))^[l] (conv (transpose A) A)

theorem trace_power {A : Z → ℝ} (a : IsBdd A) (σ : URep Z) (t : ℝ) (l : ℕ) :
    trace σ.char t (power A l) = (((σ.hat (1 / 2 + t * I) A)ᴴ * σ.hat (1 / 2 + t * I) A) ^ (l + 1)).trace := by
  have b := a.transpose.conv a
  have : IsBdd (power A l) ∧ ∀ s, σ.hat s (power A l) = σ.hat s (conv (transpose A) A) ^ (l + 1) := by
    induction l with
    | zero => simpa [power]
    | succ l h =>
      rw [power, Function.iterate_succ_apply']
      exact ⟨b.conv h.1, fun s => by rw [pow_succ', ← h.2]; exact σ.hat_conv s b h.1⟩
  rw [σ.trace_eq t this.1, this.2, σ.hat_conv _ a.transpose a, σ.hat_transpose']

namespace Approaches
variable {f : ℕ → Z → ℝ} {c} (h : Approaches f c)
include h

theorem dominated (l) : Spectrum.Dominated fun n χ t => (trace χ t (power (f n) l)).re := by
  have e (n) := trace_power (flowTestFunctions.isBdd (h.mem n).1)
  refine ⟨h.finite.imp fun F k σ i m n t => by rw [e, k σ i m]; simp, fun σ => ?_⟩
  obtain ⟨C, k⟩ := h.decay σ
  refine ⟨C ^ (2 * l + 1) * ‖(1 : Matrix σ.ι σ.ι ℂ)‖ * C, fun n t => ?_⟩
  specialize k n t
  rw [e]
  generalize σ.hat _ (f n) = M at k
  have le : ‖M‖ ≤ C := (le_mul_of_one_le_left (norm_nonneg M) (by simp [sq_nonneg])).trans k
  have := (norm_nonneg M).trans le
  grw [Complex.abs_re_le_norm, ← mul_one ((Mᴴ * M) ^ _), norm_trace_mul_le, norm_pow_le' _ l.succ_pos, norm_mul_le, Matrix.frobenius_norm_conjTranspose]
  calc _ = ‖M‖ ^ (2 * l + 1) * ‖(1 : Matrix σ.ι σ.ι ℂ)‖ * ((1 + t ^ 2) * ‖M‖) := by simp only [pow_succ, mul_pow, pow_mul]; ring
    _ ≤ _ := by gcongr

theorem tendsto_trace {σ : URep Z} {t} (p : IsStarProjection (c σ t)) (l) :
    Tendsto (fun n => (trace σ.char t (power (f n) l)).re) atTop (𝓝 (c σ t).trace.re) := by
  have := ((by fun_prop : Continuous fun M : Matrix σ.ι σ.ι ℂ => ((star M * M) ^ (l + 1)).trace.re).tendsto _).comp (h.tendsto σ t)
  rw [p.2.star_eq, p.1.eq, p.1.pow_succ_eq] at this
  exact this.congr fun n => by rw [trace_power (flowTestFunctions.isBdd (h.mem n).1)]; rfl

open scoped Classical in
theorem exists_nat {S : Spectrum Z} (H : ThetaNonneg S.τ) {σ : URep Z} {t} (p : IsStarProjection (c σ t))
    (zero : ∀ ρ : URep Z, ρ.Irreducible → ∀ s, S.m ρ.char s ≠ 0 → (ρ.char, s) ≠ (σ.char, t) → (ρ.char, s) ≠ (star σ.char, -t) → c ρ s = 0) :
    ∃ n : ℕ, Finset.card {(σ.char, t), (star σ.char, -t)} * (S.m σ.char t * (c σ t).trace.re) / 2 = n := by
  set P : Finset _ := {(σ.char, t), (star σ.char, -t)}
  refine H.exists_nat (F := atTop) (.of_forall h.mem) fun l => .div_const ?_ 2
  have key := S.tendsto_terms (h.dominated l) (F := atTop) (g := fun χ s => if (χ, s) ∈ P then (c σ t).trace.re else 0) fun χ s n => by
    split_ifs with m
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : χ = σ.char ∧ s = t ∨ χ = star σ.char ∧ s = -t := by simpa [P] using m
      all_goals simpa only [trace_star, Complex.conj_re] using h.tendsto_trace p l
    obtain ⟨ρ, i, rfl⟩ := S.irr n
    have e := zero ρ i s n (fun e => m (by simp [e, P])) fun e => m (by simp [e, P])
    simpa [e] using h.tendsto_trace (σ := ρ) (t := s) (by simp [e]) l
  rwa [tsum_eq_sum (s := P) (by simp +contextual [Spectrum.terms]), Finset.sum_eq_card_nsmul (b := S.m σ.char t * (c σ t).trace.re)
    (by simp [Spectrum.terms, P, S.conj]), nsmul_eq_mul] at key

end Approaches
end GaussianFoundations.Zeros.Margins
end
end

-- Zeros/Margin/Main.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Matrix ComplexConjugate
open Complex (I)
open scoped ComplexOrder
variable {Z : Flow} {σ ρ : URep Z} {S : Spectrum Z}

namespace Margins

def poly (σ : URep Z) (P : Matrix σ.ι σ.ι ℂ) : Z → ℂ := ∑ q : σ.ι × σ.ι, (σ.dim * P q.1 q.2) • star (σ.hom · q.1 q.2)

theorem poly_mem (P) : poly σ P ∈ polys Z := sum_mem fun _ _ => SMulMemClass.smul_mem _ (star_mem (σ.entry_mem ..))

private theorem mean_poly_apply (P i j) :
    ρ.mean (poly σ P) i j = ∑ q : σ.ι × σ.ι, σ.dim * P q.1 q.2 * ∫ g, ρ.hom g i j * conj (σ.hom g q.1 q.2) ∂haar Z := by
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun _ _ => integrable_haar (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))]
  simp [URep.mean_apply, poly, Finset.sum_mul, mul_assoc, mul_comm (ρ.hom _ i j)]

theorem mean_poly (h : σ.Irreducible) (P) : σ.mean (poly σ P) = P := by
  ext; simp [mean_poly_apply, h.schur, Fintype.sum_prod_type, ite_and, ← div_eq_mul_inv, h.dim_pos.ne']

theorem mean_poly_ne (h : σ.Irreducible) (k : ρ.Irreducible) (n : ρ.char ≠ σ.char) (P) : ρ.mean (poly σ P) = 0 := by
  ext; simp [mean_poly_apply, k.schur_ne h n]

theorem mean_star (p) : ρ.mean (star p) = (ρ.bar.mean p).map conj := by ext; simp [URep.mean, ← integral_conj]

theorem mean_star_poly_ne (h : σ.Irreducible) (k : ρ.Irreducible) (n : ρ.char ≠ star σ.char) (P) : ρ.mean (star (poly σ P)) = 0 := by
  rw [mean_star, mean_poly_ne h k.bar fun e => n (by simp [← e])]; simp

open scoped Classical in
theorem exists_nat (H : ThetaNonneg S.τ) (h : σ.Irreducible) (t : ℝ) (P Q) (p : IsStarProjection Q)
    (e : P + (if t = -t then σ.mean (star (poly σ P)) else 0) = Q) :
    ∃ n : ℕ, Finset.card {(σ.char, t), (star σ.char, -t)} * (S.m σ.char t * Q.trace.re) / 2 = n := by
  obtain ⟨C, le⟩ := polys.bdd (poly_mem P)
  obtain ⟨f, a⟩ := exists_approaches ![t, -t, 0] ![poly σ P, star (poly σ P), fun _ => (2 * C : ℝ)]
    (fun k => by fin_cases k; exacts [poly_mem P, star_mem (poly_mem P), (polys Z).algebraMap_mem _]) fun z => by
      have l : ‖Complex.exp (-(t * Z.pos z * I)) * poly σ P z‖ ≤ C := by simpa [Complex.norm_exp] using le z
      have := Complex.zero_le_real.2 (show 0 ≤ 2 * (Complex.exp (-(t * Z.pos z * I)) * poly σ P z).re + 2 * C by
        linarith [abs_le.1 ((Complex.abs_re_le_norm _).trans l)])
      rw [Complex.ofReal_add, ← Complex.add_conj] at this
      simpa [Fin.sum_univ_three, ← Complex.exp_conj] using this
  by_cases one : σ.char = 1 ∧ t = 0
  · exact ⟨0, by simp [one, show S.m 1 0 = 0 from not_not.1 fun n => zero_notMem_zetaZeros (ordinates_one S ⟨1, by simp, n⟩)]⟩
  have const {ρ : URep Z} (i : ρ.Irreducible) {s : ℝ} (n : ¬ (ρ.char = 1 ∧ s = 0)) (c) : (if s = 0 then ρ.mean (fun _ => c) else 0) = 0 :=
    ite_eq_right_iff.2 fun e => i.mean_one (fun k => n ⟨k, e⟩) c
  simp only [Fin.sum_univ_three] at a
  have := Approaches.exists_nat (c := fun ρ s => (if s = t then ρ.mean (poly σ P) else 0) + (if s = -t then ρ.mean (star (poly σ P)) else 0) +
    if s = 0 then ρ.mean fun _ => (2 * C : ℝ) else 0) a H (σ := σ) (t := t)
  simp only [↓reduceIte, mean_poly h, e, const h one, add_zero] at this
  refine this p fun ρ i s n x y => ?_
  rw [const i fun e => zero_notMem_zetaZeros (ordinates_one S ⟨_, by simpa using e.1, e.2 ▸ n⟩),
    ite_eq_right_iff.2 fun e => mean_poly_ne h i (by simpa [e] using x) P,
    ite_eq_right_iff.2 fun e => mean_star_poly_ne h i (by simpa [e] using y) P]
  simp

section
variable {ι : Type} [Fintype ι]

def proj (v : ι → ℂ) : Matrix ι ι ℂ := (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v)

theorem isStarProjection_proj (v : ι → ℂ) : IsStarProjection (proj v) :=
  ⟨by simp [IsIdempotentElem, proj, vecMulVec_mul_vecMulVec, smul_smul]; congr 1; field_simp,
    by rw [IsSelfAdjoint, proj, star_smul, star_inv₀, ← star_dotProduct, star_eq_conjTranspose]; simp⟩

theorem trace_proj {v : ι → ℂ} (n : v ≠ 0) : (proj v).trace = 1 := by simp [proj, dotProduct_comm v, n]

end

section
variable (h : σ.Irreducible) {U : Matrix σ.ι σ.ι ℂ} (u : Uᴴ * U = 1) (e : ∀ z, (σ.hom z).map conj = U * σ.hom z * Uᴴ)
include h u e

theorem mean_star_proj (r : ℝ) (v) : σ.mean (star (poly σ (r • proj v))) = r • proj (star (U *ᵥ v)) := by
  have key (P) : σ.bar.mean (poly σ P) = U * P * Uᴴ := by
    have := polys.continuous (poly_mem P)
    conv_rhs => rw [← mean_poly h P]
    change matrixIntegral₂ _ (fun g : Z.ker => poly σ P g • (σ.hom g).map conj) = U * matrixIntegral₂ _ (fun g : Z.ker => poly σ P g • σ.hom g) * _
    rw [mul_matrixIntegral (integrable_entries (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))), matrixIntegral_mul (integrable_entries (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop)))]; simp [e]
  have : U * (r • proj v) * Uᴴ = r • proj (U *ᵥ v) := by simp [proj, mul_vecMulVec, vecMulVec_mul, star_mulVec, dotProduct_mulVec, u]
  rw [mean_star, key, this]
  ext; simp [proj, vecMulVec_apply, dotProduct]

theorem exists_vector : ∃ v ≠ 0, star (U *ᵥ v) = v ∨ U *ᵥ v ⬝ᵥ v = 0 := by
  have c (z) : (σ.hom z).map conj * U = U * σ.hom z := by simp [e, mul_assoc, u]
  have d (z) : σ.hom z * U.map conj = U.map conj * (σ.hom z).map conj := by simpa [Function.comp_def] using (let hCongr1 := c z; congr(($hCongr1).map conj))
  obtain ⟨a, k⟩ := h.2 (U.map conj * U) fun z => by rw [commute_iff_eq, mul_assoc, ← c, ← mul_assoc, ← d, mul_assoc]
  obtain ⟨v, n⟩ : ∃ v : σ.ι → ℂ, v ≠ 0 := have := h.1; exists_ne 0
  have s (w) : star (U *ᵥ star w) = U.map conj *ᵥ w := by ext; simp [mulVec, dotProduct]
  have J : star (U *ᵥ star (U *ᵥ v)) = a • v := by simp [s, k, smul_mulVec]
  by_cases z : U *ᵥ v ⬝ᵥ v = 0
  · exact ⟨v, n, .inr z⟩
  obtain rfl : a = 1 := (mul_eq_right₀ z).1 <| by
    have := congr($J ⬝ᵥ U *ᵥ v)
    rw [star_mulVec, star_star, ← dotProduct_mulVec, mulVec_mulVec, u] at this
    simpa [dotProduct_comm v] using this.symm
  by_cases w : star (U *ᵥ v) = -v
  · exact ⟨I • v, by simpa, .inl (by simp [mulVec_smul, w])⟩
  · exact ⟨star (U *ᵥ v) + v, by simpa [add_eq_zero_iff_eq_neg], .inl (by simp [mulVec_add, J, add_comm])⟩

theorem even_of_fixed (H : ThetaNonneg S.τ) (c : star σ.char = σ.char) {v} (n : v ≠ 0) (f : star (U *ᵥ v) = v) : ∃ n : ℕ, S.m σ.char 0 = 2 * n := by
  refine (exists_nat H h 0 ((2⁻¹ : ℝ) • proj v) _ (isStarProjection_proj v) ?_).imp fun k l => ?_
  · rw [mean_star_proj h u e, f]; simp; module
  · simp [c, trace_proj n] at l; linarith

end
end Margins

open Margins

theorem Spectrum.integral_of_thetaNonneg (H : ThetaNonneg S.τ) : S.Integral := fun χ t => by
  classical
  by_cases z : S.m χ t = 0
  · exact ⟨0, by simpa⟩
  obtain ⟨σ, h : σ.Irreducible, rfl⟩ := S.irr z
  by_cases c : (σ.char, t) = (star σ.char, -t)
  swap
  · obtain ⟨v, n⟩ : ∃ v : σ.ι → ℂ, v ≠ 0 := have := h.1; exists_ne 0
    simpa [Finset.card_pair c, trace_proj n] using exists_nat H h t (proj v) _ (isStarProjection_proj v)
      (add_eq_left.2 (ite_eq_right_iff.2 fun e => mean_star_poly_ne h h (fun k => c (Prod.ext k e)) _))
  obtain rfl : t = 0 := by linarith [(Prod.mk.inj c).2]
  replace c := (Prod.mk.inj c).1.symm
  obtain ⟨U, u, e⟩ := h.bar.exists_unitary h (σ.bar_char.trans c)
  obtain ⟨v, n, f | o⟩ := exists_vector h u e
  · obtain ⟨k, l⟩ := even_of_fixed h u e H c n f
    exact ⟨2 * k, by simpa⟩
  have n' : star (U *ᵥ v) ≠ 0 := star_ne_zero.2 fun k => n (by simpa [u] using congr(Uᴴ *ᵥ $k))
  have := exists_nat H h 0 ((1 : ℝ) • proj v) _ ((isStarProjection_proj (star (U *ᵥ v))).add (isStarProjection_proj v)
    (by simp [proj, vecMulVec_mul_vecMulVec, o])) (by rw [mean_star_proj h u e]; simp [add_comm])
  simpa [c, trace_proj n, trace_proj n', one_add_one_eq_two] using this

theorem Spectrum.even_of_thetaNonneg (H : ThetaNonneg S.τ) (h : σ.Irreducible) (real : ∀ z i j, (σ.hom z i j).im = 0) :
    ∃ n : ℕ, S.m σ.char 0 = 2 * n := by
  have := h.1
  simp only [← Complex.conj_eq_iff_im] at real
  exact even_of_fixed h (U := 1) (by simp) (fun z => by ext; simp [real]) H (by ext; simp [URep.char, Matrix.trace, real]) one_ne_zero (by simp)

end GaussianFoundations.Zeros
end
end

-- Zeros/Binomial/LayerSlope.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Binom
open Filter Topology Set Real
open Rules (Square Factor Fits)
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {S : Spectrum Z} {κ : MeasureTheory.Measure Z} {A B D P P' Ψ : Z → ℝ}
  {a b c d p s t t' ε k M : ℝ}

theorem box_mul (z : C.box c a b = 0) (p : 0 < t) : C.box (t * c) (t * a) (t * b) = 0 := by
  have e (x) : max (t * x) 0 = t * max x 0 := by rw [mul_max_of_nonneg _ _ p.le, mul_zero]
  rw [C.isEven.clamp, e, e, e, C.isEven.smul p (by simp) (by simp) (by simp), ← C.isEven.clamp, z, mul_zero]

variable (C) in
theorem box_thin (l : a < c) (p : 0 < c) : ∀ᶠ η in 𝓝[>] 0, C.box c a (2 * η) = 0 := by
  obtain ⟨b, q, z⟩ := C.box_eq_zero ((div_lt_one p).2 l)
  filter_upwards [eventually_small (f := (2 * ·)) (g := fun _ => c * b) (by simp [p, q])] with η h
  exact C.box_le (by simp) (by rw [mul_div_cancel₀ _ p.ne']) h.le (box_mul z p)

variable (C) in
theorem box_thick (a b : ℝ) : ∃ p : ℕ, 0 < p ∧ C.box p a b = 0 := by
  obtain ⟨β, q, z⟩ := C.box_eq_zero one_half_lt_one
  have t {x : ℝ} (p : 0 < x) := (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop
  obtain ⟨p, n, x, y⟩ := ((eventually_gt_atTop 0).and ((t one_half_pos a).and (t q b))).exists
  exact ⟨p, n, C.box_le (by simp) x y (box_mul z (by positivity))⟩

theorem Band.fits (h : Band B s a b) (k : Band D t c d) (z : C.box p s t' = 0) (e : exp (d - a) * t ≤ t')
    (l : ∀ σ, a - d ≤ Z.pos σ → Z.pos σ ≤ b - c → p ≤ P σ) : Fits C.box P B D := fun σ ϑ => by
  by_cases x : B (σ * ϑ) = 0; · simp [x]
  by_cases y : D ϑ = 0; · simp [y]
  replace x := h.mem x; replace y := k.mem y; rw [Z.pos_mul] at x
  refine C.box_le (l σ (by linarith) (by linarith)) (h.2 _) (le_trans ?_ e) z
  rw [Flow.exp, ← exp_neg]; exact mul_le_mul (exp_le_exp.2 (by linarith)) (k.2 _) (k.1 _) (exp_pos _).le

theorem Band.fits_adj (h : Band B s a b) (k : Band D t c d) (z : C.box p s t' = 0) (e : exp (-a) * t ≤ t')
    (l : ∀ σ, a + c ≤ Z.pos σ → Z.pos σ ≤ b + d → p ≤ P σ) : Fits C.box P B (Z.adj D) := fun σ ϑ => by
  by_cases x : B (σ * ϑ) = 0; · simp [x]
  by_cases y : D ϑ⁻¹ = 0; · simp [Flow.adj, y]
  replace x := h.mem x; replace y := k.mem y; rw [Z.pos_mul] at x; rw [Z.pos_inv] at y
  refine C.box_le (l σ (by linarith) (by linarith)) (h.2 _) (le_trans ?_ e) z
  simp only [Flow.adj, Flow.exp, ← exp_neg, ← mul_assoc, ← exp_add]
  exact mul_le_mul (exp_le_exp.2 (by linarith)) (k.2 _) (k.1 _) (exp_pos _).le

variable [C.Wide] [C.Subadditive]

theorem h1_layer [C.Flat] [C.Spreads] (F : GaussianFoundations.Rules.Factor C) (a : C.Fin A) (b : C.Fin B) (d : C.Fin D) (p' : C.Fin P') (p : C.Fin P) (ψ : C.Fin Ψ)
    (z : B ⊓ P = 0) (f₁ : Fits C.box P' B B) (f₂ : Fits C.box P P' (Z.adj D)) (le : A + D ≤ Ψ) (eq : ∀ σ, B σ ≠ 0 → Ψ σ = A σ)
    (wide : (Rules.mass) Ψ + (Rules.mass) B < F.width) (pos : 0 < (Rules.mass) B) (even : C.cross 0 B P ≤ (Rules.mass) B * k) (l : s ≤ k) (m : (Rules.comass) Ψ ≤ M) :
    F.width * h1 (F.K (A + B)) (F.K A) (-s) ≤ (k + M) * (Rules.mass) B - C.cross A B D + C.E Ψ := by
  have ab := (Square.Subadditive.out a b).1; have ad := (Square.Subadditive.out a d).1; have abd := (Square.Subadditive.out ab d).1
  have w := F.width_pos
  obtain ⟨dis, sup, inf, top⟩ : B ⊓ D = 0 ∧ (A + B) ⊔ (A + D) = A + B + D ∧ Ψ ⊓ (A + B) = A ∧ Ψ ⊔ (A + B) = Ψ + B := by
    simp only [funext_iff, ← forall_and]; intro σ
    have : A σ + D σ ≤ Ψ σ := le σ; have := eq σ; have := b.profile.1 σ; have := d.profile.1 σ
    simp only [Pi.inf_apply, Pi.sup_apply, Pi.add_apply, Pi.zero_apply]; grind
  have m₁ := Rules.mass_add a.profile b.profile; have m₂ := Rules.mass_add a.profile d.profile; have m₃ := Rules.mass_add ab.profile d.profile
  have := Rules.mass_mono ad.profile ψ.profile le; have := Rules.mass_nonneg d.profile
  have span : F.K Ψ ⊔ F.K (A + B) = F.K A := by
    rw [← F.K_inf ψ.profile ab.profile (by rw [top, Rules.mass_add ψ.profile b.profile]; exact wide.le), inf]
  have sub := F.K_anti ad.profile ψ.profile le
  have H {A} (f : C.Fin A) (m : (Rules.mass) A < F.width) := F.ht_K_T f m le_rfl
  simp only [F.T_width, inf_top_eq] at H
  have cross : C.cross A B D = F.width * ht (F.K (A + B)) + F.width * ht (F.K (A + D)) - F.width * ht (F.K (A + B + D)) - F.width * ht (F.K A) := by
    rw [H a (by linarith), H ab (by linarith), H ad (by linarith), H abd (by linarith), m₃, m₁, m₂, Square.cross,
      Rules.comass_add ab.profile d.profile, Rules.comass_add a.profile b.profile, Rules.comass_add a.profile d.profile]; ring
  have rank : (Rules.mass) B = F.width * rk (F.K A) - F.width * rk (F.K (A + B)) := by
    rw [F.rk_K a.profile, F.rk_K ab.profile, max_eq_left, max_eq_left] <;> linarith
  rw [← le_div_iff₀' w]
  refine h1_le ⟨F.bundle_kernel_of_finite ab, F.bundle_kernel_of_finite a, span ▸ le_sup_right⟩ fun Y y l₁ l₂ => (le_div_iff₀' w).2 ?_
  have r₁ := sub_nonneg.2 (rk_mono l₁); have r₂ := sub_nonneg.2 (rk_mono l₂)
  have spread := Square.Spreads.out F a b d b p' p dis z f₁ f₂ (by linarith) y l₁ l₂
  grw [even, mul_left_comm, mul_le_mul_iff_right₀ pos] at spread
  have da := F.K_anti a.profile ad.profile (le_add_of_nonneg_right d.1.1)
  have q : IsSubbundlePair (Y ⊓ F.K (A + D)) (F.K (A + D)) := ⟨Bdl.inf y (F.bundle_kernel_of_finite ad), F.bundle_kernel_of_finite ad, inf_le_right⟩
  have comb := (le_h1 q q.1 le_rfl q.3 M).trans (h1_le_of_sup (isSubbundlePair_bot (F.bundle_kernel_of_finite ψ)) q bot_le
    (by rw [← sup_inf_assoc_of_le _ sub, inf_eq_right]; grw [← l₁, span, da]) M)
  have r : rk (F.K (A + D)) - rk (Y ⊓ F.K (A + D)) ≤ rk (F.K A) - rk (F.K (A + B)) := by
    linarith [rk_sup_add_inf Y (F.K (A + D)), rk_mono (sup_le l₂ da)]
  have := (Rules.comass_nonneg ψ.profile).trans m
  rw [cross, rank]
  linear_combination F.width * (spread + comb + M * r + mul_le_mul_of_nonneg_right l r₂) + h1_K_le F ψ m

variable [C.Cancels] [C.Composes] [Riemann] (g : S.Gives C.energy)
include g

theorem gentle_scaledBumpProfile (χ : ContDiffBump (0 : ℝ)) (h : χ.rOut ≤ 1) (p : 0 < t) :
    ∀ᶠ M in atTop, ∀ᶠ r in 𝓝[>] 0, Gentle C (scaledBumpProfile Z χ t r) M ∧ Gentle C (Z.adj (scaledBumpProfile Z χ t r)) M := by
  obtain ⟨M₁, -, c₁⟩ := (shape_bump χ h p).combs g 0
  obtain ⟨M₂, -, c₂⟩ := (shape_bump χ h p).combs g (-1)
  filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop M₂] with M l₁ l₂
  filter_upwards [c₁, c₂] with r c₁ c₂
  have k {A A' M₁ M₂} (l₁ : M₁ ≤ M) (l₂ : M₂ ≤ M) (e : Z.adj (plain Z A) = plain Z A')
      (c₁ : ∀ ε > 0, ∃ Ψ, IsComb C.energy A Ψ r M₁ ∧ C.E (plain Z Ψ) ≤ ε) (c₂ : ∀ ε > 0, ∃ Ψ, IsComb C.energy A' Ψ r M₂ ∧ C.E (plain Z Ψ) ≤ ε) :
      Gentle C (plain Z A) M := .gentle_of_opposite_combs fun ε p => by
    obtain ⟨Ψ, a, e₁⟩ := c₁ ε p; obtain ⟨Ψ', b, e₂⟩ := c₂ ε p
    have f : C.Fin _ := b.tame.1
    refine ⟨plain Z Ψ, Z.adj (plain Z Ψ'), ?_, ?_⟩
    · replace e : plain Z A = Z.adj (plain Z A') := by rw [← e, Rules.adj_adj]
      refine le_antisymm (fun σ => ?_) (le_inf (fun _ => a.le _) (e ▸ Rules.adj_mono fun _ => b.le _))
      rcases le_total 0 (Z.pos σ) with l | l
      · exact min_le_of_left_le (a.near _ (by linarith)).le
      · exact min_le_of_right_le (by rw [e]; simp [Flow.adj, plain, b.near (-Z.pos σ) (by linarith)])
    · simp only [List.forall_mem_cons, Rules.mass_adj, Rules.comass_adj, Square.E_adj f.1]
      exact ⟨⟨a.tame.1, a.mass.trans l₁, a.comass.trans l₁, e₁⟩, ⟨f.adj, b.comass.trans l₂, b.mass.trans l₂, e₂⟩, by simp⟩
  simp only [zero_mul, exp_zero, one_mul] at c₁
  have e : Z.adj (scaledBumpProfile Z χ t r) = plain Z fun ξ => exp (-1 * ξ) * (t * χ (ξ / r)) := by
    ext σ; simp [Flow.adj, scaledBumpProfile, plain, Flow.exp, exp_neg, neg_div, χ.neg]
  exact ⟨k l₁ l₂ e c₁ c₂, e ▸ k l₂ l₁ (by rw [← e, Rules.adj_adj]; rfl) c₂ c₁⟩

theorem layer_slope [C.Flat] [C.Spreads] (cr : C.energy.Crosses κ) (full : Full κ) {t₀ : ℝ} (n : 0 ≤ t₀) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ t ∈ Ioc 0 t₀, ∀ᶠ w in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ F : GaussianFoundations.Rules.Factor C, w ≤ F.width → ∀ ρ ∈ Ioc 0 (1 / 4), ∀ Θ s,
      Band Θ s (-ρ * r) (ρ * r) → (∀ t ≥ 0, C.Fin (Θ ⊓ fun _ => t)) →
      F.width * h1 (F.K (Θ ⊓ fun _ => t + η)) (F.K (Θ ⊓ fun _ => t)) (-(t * log r⁻¹)) ≤ 10 * ε * log r⁻¹ * (2 * ρ * r * η) := by
  obtain ⟨β, hβ, z⟩ := C.box_eq_zero (a := t₀ / (t₀ + ε / 2)) (by rw [div_lt_one] <;> linarith)
  filter_upwards [box_thin C (half_lt_self (mul_pos hε hβ)) (by positivity), Ioc_mem_nhdsGT (half_pos (mul_pos hε hβ)), Ioo_mem_nhdsGT one_pos]
    with η thin ⟨hη, l⟩ ⟨_, one⟩ t ⟨p, lt⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by simp, by norm_num⟩
  let χ' : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 5, by simp, by norm_num⟩
  obtain ⟨M, -, combs⟩ := (shape_bump χ le_rfl p).combs g 0
  filter_upwards [eventually_ge_atTop (M + 1)] with w wide
  filter_upwards [combs, Ioc_mem_nhdsGT (a := 1 / 100) (b := 0) (by simp), len_le cr full (lt_add_of_pos_right (t + ε) hε),
    le_len cr full p.le (sub_lt_self t hε), tendsto_log_inv.eventually_ge_atTop 2, (tendsto_log_inv.const_mul_atTop hε).eventually_ge_atTop M,
    eventually_small (f := fun r => exp (2 * r) * t) (g := fun _ => (t + ε) * (t₀ / (t₀ + ε / 2))) (by simp; field_simp; nlinarith)]
    with r combs ⟨q, small⟩ upper lower two large near F wF ρ ⟨ρ₀, ρ₁⟩ Θ s band fin
  let ω : ContDiffBump (0 : ℝ) := ⟨ρ, 2 * ρ, ρ₀, by linarith⟩
  have := log_two_gt_d9; have ρr := mul_le_mul_of_nonneg_right ρ₁ q.le
  have tA := tame_narrowProfile χ g (by simp [χ]) p.le q (by linarith); have bA := band_narrowProfile (Z := Z) χ p.le q
  have tB := tame_narrowProfile ω g (by simp only [ω]; linarith) hη.le q (by linarith)
  have bB : Band (scaledBumpProfile Z ω η r) η (-1 / 2 * r) (1 / 2 * r) := (band_narrowProfile ω hη.le q).mono (by simp only [ω]; linarith) (by simp only [ω]; linarith)
  have tP' := tame_narrowProfile χ' g (by norm_num [χ']) (mul_pos hε hβ).le (mul_pos two_pos q) (by linarith)
  have bP' := band_narrowProfile (Z := Z) χ' (mul_pos hε hβ).le (mul_pos two_pos q)
  obtain ⟨m₀, m₁⟩ : (Rules.mass) (scaledBumpProfile Z ω η r) ∈ Icc (η * (r * (2 * ρ))) (η * (r * (2 * (2 * ρ)))) := mass_narrowProfile_mem_Icc ω hη.le q
  replace m₀ := lt_of_lt_of_le (a := 0) (by positivity) m₀
  obtain ⟨Ψ, comb, energy : C.E _ ≤ _⟩ := combs (ε * log r⁻¹ * (Rules.mass) (scaledBumpProfile Z ω η r)) (by positivity)
  simp only [zero_mul, exp_zero, one_mul] at comb
  replace wide : (Rules.mass) (plain Z Ψ) + (Rules.mass) (scaledBumpProfile Z ω η r) < F.width := by
    have : (Rules.mass) _ ≤ M := comb.mass
    linarith [mul_le_mul_of_nonneg_left (show ρ * r ≤ 1 / 4 by linarith) hη.le]
  obtain ⟨D, tD, bD, eD⟩ := exists_plateau g (a := -log r⁻¹) (b := -3 / 5) p.le (by linarith) (by norm_num)
  obtain ⟨P, tP, bP, eP⟩ := exists_plateau g (t := t + ε) (a := -log r⁻¹ - 1) (b := -2 / 5) (by positivity) (by linarith) (by norm_num)
  replace tD := tD.inf comb.tame
  replace bD := bD.of_le tD.nonneg inf_le_left fun σ => min_le_of_left_le (bD.2 σ)
  have long : (Rules.mass) (scaledBumpProfile Z ω η r) * _ ≤ C.cross .. := lower tA tB tD (bB.disjoint bD (by linarith)) bB fun n n₂ nL σ h => by
    have := log_le_log two_pos (show (2 : ℝ) ≤ n from mod_cast n₂)
    rw [abs_le] at h
    refine le_min (eD σ (by linarith) (by linarith)) (le_trans (ge_of_eq ?_) (comb.tooth (n - 1) ((log_le_iff_le_exp q).1 (by linarith [log_inv r]))))
    simpa [scaledBumpProfile, plain, Nat.cast_sub (show 1 ≤ n by omega)] using narrowProfile_eq_of_mem_inner χ (t := t) (σ := σ * Z.real (log n)) q (by simp [χ]; linarith) (by simp [χ]; linarith)
  have k := h1_layer F (s := t * log r⁻¹) tA.1 tB.1 tD.1 tP'.1 tP.1 comb.tame.1 (bB.inf_eq bP (by linarith))
    (bB.fits bB (C.box_le le_rfl l le_rfl thin) (by gcongr; exact (le_log_iff_exp_le two_pos).1 (by linarith))
      fun σ _ _ => (narrowProfile_eq_of_mem_inner χ' (by positivity) (by simp only [χ']; linarith) (by simp only [χ']; linarith)).ge)
    (bP'.fits_adj bD (p := t + ε) (C.box_le (by simp) (by gcongr; linarith) near.le ((C.isEven.symm ..).trans (box_mul z (by positivity))))
      (by gcongr; simp only [χ']; linarith) fun σ x y => eP σ (by simp only [χ'] at x; linarith) (by simp only [χ'] at y; linarith))
    (fun σ => by
      rcases eq_zero_or_of_disjoint (bA.disjoint bD (by simp only [χ]; linarith)) σ with e | e <;> rw [Pi.add_apply, e]
      · exact (zero_add _).trans_le (min_le_right ..)
      · exact (add_zero _).trans_le (comb.le _))
    (fun σ n => comb.near _ (by linarith [bB.mem n])) wide m₀
    (upper tB tP (bB.mono (by linarith) (by linarith)) (bP.mono (by linarith) (by linarith))) (by gcongr; linarith) (comb.comass.trans large)
  have ab := (tA.add tB).1; have x := fin t p.le; have y := fin (t + η) (by positivity)
  obtain ⟨le, inf⟩ : (Θ ⊓ fun _ => t + η) ≤ scaledBumpProfile Z χ t r + scaledBumpProfile Z ω η r ∧ scaledBumpProfile Z χ t r ⊓ (Θ ⊓ fun _ => t + η) = Θ ⊓ fun _ => t := by
    simp only [funext_iff, Pi.le_def, ← forall_and, Pi.inf_apply, Pi.add_apply]; intro σ
    by_cases z : Θ σ = 0
    · have := bA.1 σ; have := bB.1 σ; rw [z, min_eq_left (by positivity), min_eq_left p.le]; exact ⟨by positivity, min_eq_right ‹_›⟩
    have := band.mem z
    rw [narrowProfile_eq_of_mem_inner χ q (by simp only [χ]; linarith) (by simp only [χ]; linarith), narrowProfile_eq_of_mem_inner ω q (by simp only [ω]; linarith) (by simp only [ω]; linarith),
      min_left_comm, min_eq_left (le_add_of_nonneg_right hη.le)]
    simp
  have a : C.Fin _ := tA.1; replace ab : C.Fin _ := ab
  have := F.width_pos
  grw [h1_le_of_sup ⟨F.bundle_kernel_of_finite ab, F.bundle_kernel_of_finite a, F.K_anti a.profile ab.profile (le_add_of_nonneg_right bB.1)⟩
    ⟨F.bundle_kernel_of_finite y, F.bundle_kernel_of_finite x, F.K_anti x.profile y.profile (inf ▸ inf_le_right)⟩ (F.K_anti y.profile ab.profile le), k]
  · linear_combination long + energy + 5 * ε * log r⁻¹ * m₁
  · rw [← F.K_inf a.profile y.profile, inf]
    grw [Rules.mass_mono (a.profile.sup y.profile) ab.profile (sup_le (le_add_of_nonneg_right bB.1) le),
      Rules.mass_add a.profile (Square.Fin.profile tB.1), Rules.mass_mono a.profile (Square.Fin.profile comb.tame.1) fun _ => comb.le _]
    exact wide.le

end GaussianFoundations.Zeros.Binom
end
end

-- Zeros/Binomial/Main.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Real
open Rules (Square Factor Fits)
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {S : Spectrum Z} {κ : Measure Z} {P : Z → ℝ} {a b c k s t x y ε : ℝ}

namespace Binom

def strip (Z : Flow) (t x : ℝ) : Z → ℝ := {z | -x ≤ Z.pos z ∧ Z.pos z ≤ x}.indicator fun _ => t

theorem profile_strip (p : 0 ≤ t) (x) : IsProfile (strip Z t x) := .const (Z.isCompact_setOf_pos_mem_Icc ..).measurableSet (Z.isCompact_setOf_pos_mem_Icc ..).isBounded p

theorem band_strip_symm (p : 0 ≤ t) (x) : Band (strip Z t x) t (-x) x :=
  ⟨(profile_strip p x).1, indicator_le_self' fun _ _ => p, mem_of_indicator_ne_zero⟩

theorem mass_strip (t) (p : 0 ≤ x) : (Rules.mass) (strip Z t x) = 2 * x * t := by
  rw [Rules.mass, strip, integral_indicator_const _ (Z.isCompact_setOf_pos_mem_Icc ..).measurableSet, Measure.real, Z.volume_pos_mem_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring

theorem le_integral_box (p : IsProfile P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ σ, |Z.pos σ| ≤ x + y → k ≤ Z.exp σ * C.box (P σ) a ((Z.exp σ)⁻¹ * b)) :
    4 * x * y * k ≤ ∫ σ, Z.exp σ * ∫ ϑ, C.box (P σ) (strip Z a x (σ * ϑ)) ((Z.exp σ)⁻¹ * strip Z b y ϑ) := by
  have i := C.isEven.integrable p (profile_strip hb y) (profile_strip ha x)
  have := integral_mono ((Boxes.integrable_sides (profile_strip zero_le_one y).2 (profile_strip zero_le_one x).2).mul_const k) i fun ⟨σ, ϑ⟩ => by
    by_cases z : strip Z 1 y ϑ * strip Z 1 x (σ * ϑ) = 0
    · simp only [z, zero_mul]
      exact mul_nonneg (Z.exp_pos _).le (C.isEven.nonneg (p.1 _) (mul_nonneg (inv_pos.2 (Z.exp_pos _)).le ((profile_strip hb y).1 _)) ((profile_strip ha x).1 _))
    have u := mem_of_indicator_ne_zero (left_ne_zero_of_mul z); have v := mem_of_indicator_ne_zero (right_ne_zero_of_mul z)
    simp only [Boxes.integrand, strip, indicator_of_mem u, indicator_of_mem v, one_mul]
    rw [C.isEven.symm]; exact h σ (abs_le.2 (by constructor <;> linarith [u.1, u.2, v.1, v.2, Z.pos_mul σ ϑ]))
  rw [integral_mul_const, Boxes.integral_sides, ← Rules.mass, ← Rules.mass, mass_strip _ hx, mass_strip _ hy, Measure.volume_eq_prod, integral_prod _ i] at this
  simp only [Boxes.integrand, integral_const_mul, C.isEven.symm _ (_ * _)] at this
  linarith

theorem Tower.no_room [C.Wide] {F₁ F₂ : GaussianFoundations.Rules.Factor C} {A B : Z → ℝ} {M l u v e w : ℝ} {a b p q T : ℕ} (t : Tower F₁ F₂ A B M)
    (l₁ : Layers F₁.sites (fun i => F₁.K (A ⊓ fun _ => i / q)) (q * T) (l / q) (u / q / w) e)
    (l₂ : Layers F₁.sitesᶜ (fun i => F₂.K (P ⊓ fun _ => i / q)) (q * T) (l / q) (v / q / w) e) (w₁ : F₁.width = w) (w₂ : F₂.width = w)
    (fin : ∀ s ≥ 0, C.Fin (A ⊓ fun _ => s)) (ha : ∀ σ, A σ ≤ a) (hp : ∀ σ, P σ ≤ p) (ends : F₂.K P ≤ tower F₁ F₂ A B) (m : (Rules.mass) B ≤ b * v)
    (eT : T = a + b + 1 + p) (hq : 0 < q) (hl : 0 ≤ l) :
    l * ((a + b - 1 / q) * (Rules.mass) A * (Rules.mass) B + w ^ 2 * exc (F₂.K (P ⊓ fun _ => a + b + 1)) (tower F₁ F₂ A B) - u * v * a * b * (a + b) / 2) ≤
      towerDeg C A B w w + T * (T + 1 / q) * e * u * v := by
  have top (n : ℕ) : (q * n : ℕ) / (q : ℝ) = n := by push_cast; field_simp
  have w₀ := w₁ ▸ F₁.width_pos
  have k := l₁.no_room l₂ (m := q * a) (n := q * b) (q := q) (p := q * p) (by positivity) t.isBundle_tower
    (by rw [top, inf_of_le_left ha]; exact le_sup_left) (by rwa [top, inf_of_le_left hp]) (fun i => ?_) (by rw [eT]; ring)
  · grw [show q * a + q * b + q = q * (a + b + 1) by ring, top, t.corank_tower_eq, t.ht_le, w₁, w₂] at k
    push_cast at k
    generalize exc (F₂.K _) (tower F₁ F₂ A B) = x at k ⊢
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left k (sq_nonneg w)).trans_eq ?_) <;> field_simp
  · have f (i : ℕ) := (fin (i / q) (by positivity)).profile
    have c (i) := t.right.corank_tower_eq_mul t.apart t.wide₁ t.wide₂ (f i) ((Rules.mass_mono (f i) t.fin.profile inf_le_left).trans (by simpa using t.left.comass))
    have d : 1 - rk (F₂.K B) ≤ (q * b : ℕ) * (v / q / w) := by
      grw [rk_K_eq_one_sub_mass_div_width F₂ t.right.fin.profile (by linarith [t.right.mass, t.wide₂]), sub_sub_cancel, w₂, m]; exact le_of_eq (by push_cast; field_simp)
    refine (excess_mono₃ le_rfl (sup_le_sup_left le_sup_right _)).trans ?_
    rw [exc, ← sup_assoc, sup_of_le_left (l₁.isSubbundlePair_succ i).3]
    unfold tower at c
    linear_combination c (i + 1) - c i + mul_le_mul (l₁.rk_le i) d (sub_nonneg.2 (rk_le_one _)) ((l₁.nonneg i).trans (l₁.rk_le i))

variable [C.Wide] [C.Subadditive] [C.Cancels] [C.Composes] [C.Flat] [C.Spreads] [Riemann] (g : S.Gives C.energy) (cr : C.energy.Crosses κ) (full : Full κ)
include g cr full

theorem layers_narrowProfile (χ : ContDiffBump (0 : ℝ)) (h : χ.rOut ≤ 1 / 4) (p : 0 ≤ s) (T : ℕ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ w in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ (F : GaussianFoundations.Rules.Factor C) {U}, F.width = w → F.sites ⊆ U →
      Layers U (fun i => F.K (scaledBumpProfile Z χ s r ⊓ fun _ => i / q)) (q * T) (log r⁻¹ / q) (2 * χ.rOut * r / q / w) (ε * log r⁻¹) := by
  filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    (layer_slope g cr full T.cast_nonneg (ε := ε / 10) (by positivity)), eventually_gt_atTop 0] with q k pos
  filter_upwards [(eventually_all_finset (.Ioc 0 (q * T))).2 fun i m => k (i / q) ⟨by have := (Finset.mem_Ioc.1 m).1; positivity,
    (div_le_iff₀' (by positivity)).2 (mod_cast (Finset.mem_Ioc.1 m).2)⟩] with w k
  filter_upwards [(eventually_all_finset _).2 k, Ioc_mem_nhdsGT one_pos, tendsto_log_inv.eventually_ge_atTop 0]
  rintro r k ⟨r₀, r₁⟩ _ F U rfl sub
  have fin (t) (n : t ≥ 0) : C.Fin (scaledBumpProfile Z χ s r ⊓ fun _ => t) := (tame_narrowProfile_inf_const χ g (by linarith) p r₀ r₁ n).1
  have f (i : ℕ) := fin (i / q) (by positivity)
  have band : Band (scaledBumpProfile Z χ s r) s (-χ.rOut * r) (χ.rOut * r) := by simpa only [zero_sub, zero_add] using band_narrowProfile χ p r₀
  have zero : F.K (scaledBumpProfile Z χ s r ⊓ fun _ => (0 : ℕ) / q) = ⊤ := by rw [Nat.cast_zero, zero_div, inf_of_le_right band.1]; exact F.K_zero
  have mono : Monotone fun i : ℕ => scaledBumpProfile Z χ s r ⊓ fun _ => (i / q : ℝ) := fun _ _ _ => inf_le_inf_left _ fun _ => by gcongr
  have w := F.width_pos; have := χ.rOut_pos
  refine ⟨zero, fun i => F.bundle_kernel_of_finite (f i), fun i j l => F.K_anti (f i).profile (f j).profile (mono l), fun _ => F.on_K' sub, fun i => ?_, fun i l => ?_⟩
  · grw [sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..), le_div_iff₀' w, F.width_mul_excess_kernel_le (f i).profile (f _).profile, sup_of_le_right (mono i.le_succ),
      ← Rules.mass_sub (f _).profile (f i).profile,
      Rules.mass_mono ((f _).profile.sub (f i).profile (mono i.le_succ)) (profile_strip (t := 1 / q) (by positivity) (χ.rOut * r)), mass_strip _ (by positivity)]
    · exact le_of_eq (by ring)
    refine fun σ => le_indicator_apply (fun _ => ?_) fun n => ?_
    · have : (0 : ℝ) ≤ 1 / q := by positivity
      simp only [Pi.sub_apply, Pi.inf_apply, Nat.cast_succ, add_div]; grind
    · simp only [Pi.sub_apply, Pi.inf_apply, not_not.1 (mt band.mem (by rwa [neg_mul]))]
      rw [min_eq_left (by positivity), min_eq_left (by positivity), sub_self]
  rcases i.eq_zero_or_pos with rfl | n
  · rw [zero, (slopesGe_top _).h1_eq (isSubbundlePair_top (F.bundle_kernel_of_finite (f _))) (by simp)]; positivity
  · convert (le_div_iff₀' w).2 (k i (Finset.mem_Ioc.2 ⟨n, l.le⟩) F le_rfl _ ⟨χ.rOut_pos, h⟩ _ _ band fin) using 1
    · simp only [Nat.cast_succ, Function.comp_apply]; ring_nf
    · simp only [Function.comp_apply]; ring

theorem thick_layers {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ w in atTop, ∀ᶠ r in 𝓝[>] 0, ∃ A B P,
    Gentle C (Z.adj A) (w / 2) ∧ Gentle C B (w / 2) ∧ C.energy.Tame P ∧ Band P (a + b + 1) (-r) r ∧
    (∀ σ, |Z.pos σ| ≤ δ * r / 8 → A σ = a) ∧ (∀ σ, |Z.pos σ| ≤ r / 8 → B σ = b) ∧ ∀ F₁ F₂ : GaussianFoundations.Rules.Factor C, F₁.width = w → F₂.width = w →
      Tower F₁ F₂ A B (w / 2) → exc (F₂.K P) (tower F₁ F₂ A B) ≤ ε * δ * r ^ 2 / w ^ 2 := by
  obtain ⟨p, hp, z⟩ := box_thick C b (2 * a)
  obtain ⟨T, eT⟩ : ∃ T, T = a + b + 1 + p := ⟨_, rfl⟩
  filter_upwards [Ioc_mem_nhdsGT (a := 1 / 10) (b := 0) (by simp), eventually_small (g := fun _ => ε)
    (f := fun δ => a * b * (a + b) / 8 * (1 + (1 + δ) ^ 2) + T * (T + δ) * δ / 4 - (a + b - δ) * a * b * (1 - δ) * (1 - 3 * δ) / 4) (by linarith)]
    with δ ⟨δ₀, δ₁⟩ small
  obtain ⟨α, α₀, α₁⟩ : ∃ χ : ContDiffBump (0 : ℝ), χ.rIn = (1 - δ) * δ / 4 ∧ χ.rOut = δ / 4 := ⟨⟨_, _, by nlinarith, by nlinarith⟩, rfl, rfl⟩
  obtain ⟨β, β₀, β₁⟩ : ∃ χ : ContDiffBump (0 : ℝ), χ.rIn = (1 - 3 * δ) / 4 ∧ χ.rOut = (1 - 2 * δ) / 4 := ⟨⟨_, _, by linarith, by linarith⟩, rfl, rfl⟩
  obtain ⟨γ, γ₀, γ₁⟩ : ∃ χ : ContDiffBump (0 : ℝ), χ.rIn = (1 - δ) / 4 ∧ χ.rOut = 1 / 4 := ⟨⟨_, _, by linarith, by linarith⟩, rfl, rfl⟩
  obtain ⟨q, hq, fine, l₁, l₂⟩ := ((eventually_gt_atTop 0).and (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const δ₀).and
    ((layers_narrowProfile g cr full α (by linarith) a.cast_nonneg T δ₀).and (layers_narrowProfile g cr full γ γ₁.le p.cast_nonneg T δ₀)))).exists
  have a₁ : (1 : ℝ) ≤ a := mod_cast ha
  have a₀ : (0 : ℝ) < a := mod_cast ha
  have b₀ : (0 : ℝ) < b := mod_cast hb
  filter_upwards [l₁, l₂, eventually_gt_atTop 0, (tendsto_id.atTop_div_const two_pos).eventually
    ((gentle_scaledBumpProfile g α (by linarith) a₀).and (gentle_scaledBumpProfile g β (by linarith) b₀))] with w l₁ l₂ w₀ ⟨gA, gB⟩
  filter_upwards [l₁, l₂, gA, gB, Ioc_mem_nhdsGT one_pos, tendsto_log_inv.eventually_gt_atTop 0,
    eventually_comass_narrowProfile_le α g (c := a * ((1 + δ) * δ / 2)) (by linarith) a₀.le (by gcongr; linarith [mul_pos δ₀ δ₀]),
    eventually_height_narrowProfile_le α g (c := a ^ 2 * ((1 + δ) ^ 2 * δ / 4)) (by linarith) a₀ (by gcongr; linarith [pow_pos δ₀ 2, pow_pos δ₀ 3]) w₀.le,
    eventually_height_narrowProfile_le β g (c := b ^ 2 * ((1 + δ) / 4)) (by linarith) b₀ (by gcongr; linarith) w₀.le]
    with r l₁ l₂ gA gB ⟨r₀, r₁⟩ L₀ (nA : (Rules.comass) _ ≤ _) (hA : w * (Rules.comass) _ + C.E _ ≤ _) (hB : w * (Rules.comass) _ + C.E _ ≤ _)
  have tP := tame_narrowProfile_inf_const γ g (s := a + b + 1) (by linarith) p.cast_nonneg r₀ r₁ (by positivity)
  have bA := band_narrowProfile (Z := Z) α a₀.le r₀; have bP := band_narrowProfile (Z := Z) γ p.cast_nonneg r₀
  have δr₀ := mul_pos δ₀ r₀; have δr₁ := mul_le_mul_of_nonneg_right δ₁ r₀.le; have := mul_le_mul_of_nonneg_left δr₁ δ₀.le
  refine ⟨_, _, _, gA.2, gB.1, tP, (bP.of_le tP.nonneg inf_le_left fun _ => min_le_right ..).mono (by rw [γ₁]; linarith) (by rw [γ₁]; linarith),
    fun σ h => by apply narrowProfile_eq_of_mem_inner α r₀ <;> rw [α₀] <;> linarith [abs_le.1 h], fun σ h => by apply narrowProfile_eq_of_mem_inner β r₀ <;> rw [β₀] <;> linarith [abs_le.1 h],
    fun F₁ F₂ w₁ w₂ t => ?_⟩
  replace l₁ := l₁ F₁ w₁ le_rfl; replace l₂ := l₂ F₂ w₂ t.apart.subset_compl_left
  have mA : _ ≤ (Rules.mass) _ := (mass_narrowProfile_mem_Icc (Z := Z) α a₀.le r₀).1; have mB : _ ≤ (Rules.mass) _ := (mass_narrowProfile_mem_Icc (Z := Z) β b₀.le r₀).1
  have mB' : (Rules.mass) (scaledBumpProfile Z β b r) ≤ b * (2 * γ.rOut * r) := (mass_narrowProfile_mem_Icc β b₀.le r₀).2.trans (by rw [mul_comm r]; gcongr; linarith)
  have ends := t.K_le (tame_narrowProfile γ g (by linarith) p.cast_nonneg r₀ r₁).1 ((band_narrowProfile β b₀.le r₀).fits_adj bA z
    (by gcongr; exact (le_log_iff_exp_le two_pos).1 (by rw [β₁]; linarith [log_two_gt_d9]))
    fun σ x y => by rw [α₁, β₁] at x y; refine (narrowProfile_eq_of_mem_inner γ r₀ ?_ ?_).ge <;> rw [γ₀] <;> linarith)
  have k := t.no_room l₁ l₂ w₁ w₂ (fun s n => (tame_narrowProfile_inf_const α g (by linarith) a₀.le r₀ r₁ n).1) bA.2 bP.2 ends mB' eT hq L₀.le
  have := Rules.comass_nonneg t.fin.profile; have := Rules.mass_nonneg t.right.fin.profile; have := Rules.mass_nonneg t.fin.profile
  have := α.rIn_pos; have := α.rOut_pos; have := γ.rOut_pos
  have : 0 ≤ a + b - δ := by linarith only [a₁, b₀, δ₁]
  grw [towerDeg, hA, hB, nA, fine, ← mA] at k
  nth_grw 1 [← mB] at k
  grw [mB', α₀, α₁, β₀, γ₁] at k
  rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_right₀ L₀]
  linear_combination k + log r⁻¹ * δ * r ^ 2 * small

theorem box_whole [C.Sharp] {m n : ℕ} (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (ha : a < m) (hb : b < n) : C.box (m + n + 1) a b = 0 := by
  refine le_antisymm (le_of_not_gt fun pos => ?_) (C.isEven.nonneg (by positivity) a₀ b₀)
  obtain ⟨k, k₀, k₁⟩ := exists_between pos
  obtain ⟨a', x, y⟩ := exists_between ha
  obtain ⟨η, ⟨η₀, η₁⟩, za, zb⟩ := ((Filter.eventually_mem_set.2 (Ioc_mem_nhdsGT one_pos)).and
    ((box_thin C x (a₀.trans_lt x)).and (box_thin C hb (b₀.trans_lt hb)))).exists
  obtain ⟨ε, ε₀, ε₁⟩ := exists_pos_mul_lt (show 0 < η * k / 64 by positivity) a
  obtain ⟨δ, h, δ₀, δ₁⟩ := ((thick_layers g cr full (Nat.cast_pos.1 (a₀.trans_lt ha)) (Nat.cast_pos.1 (b₀.trans_lt hb)) ε₀).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨w, h, w₀⟩ := (tendsto_natCast_atTop_atTop.eventually (h.and (eventually_gt_atTop 0))).exists
  obtain ⟨ρ, ρ₀, near⟩ := Metric.eventually_nhds_iff.1 (((continuous_exp.mul (C.isEven.comp (c := fun ξ => exp (-ξ) * (m + n + 1))
    (a := fun _ => a) (b := fun ξ => exp (-ξ) * b) (by fun_prop) (by fun_prop) (by fun_prop))).tendsto 0).eventually_const_le (u := k) (by simpa))
  obtain ⟨r, ⟨A, B, P, gA, gB, tP, bP, eA, eB, h⟩, s₁, s₂, s₃, r₀, r₁⟩ := (h.and ((eventually_small (f := fun _ => a') (g := fun r => exp (-r) * m) (by simpa)).and
    ((eventually_small (f := fun r => 2 * r * (m + n + 1)) (g := fun r => w - 2 * (r / 16) * b) (by simpa using w₀)).and
    ((eventually_small (f := fun r => 2 * (δ * r / 16) * η) (g := fun _ => w) (by simpa using w₀)).and (Ioo_mem_nhdsGT (lt_min ρ₀ one_pos)))))).exists
  rw [lt_min_iff] at r₁
  have δr := mul_le_of_le_one_left r₀.le δ₁
  have := integral_box_le gA gB tP.1 tP.2 (profile_strip a₀ (δ * r / 16)) (profile_strip b₀ (r / 16)) (profile_strip η₀.le (δ * r / 16)) ?_ ?_ (by linarith) ?_
    (by rw [mass_strip _ (by positivity)]; exact s₃.le) h
  · rw [mass_strip _ (by positivity), mass_strip _ (by positivity)] at this
    grw [← le_integral_box (k := k) (Square.Fin.profile tP.1).adj a₀ b₀ (by positivity) (by positivity)] at this
    · linarith [mul_lt_mul_of_pos_left ε₁ (show 0 < δ ^ 2 * r ^ 3 by positivity)]
    refine fun σ l => (near (y := Z.pos σ) (by simp; linarith)).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    simp only [Flow.adj, Flow.exp, exp_neg]
    exact C.isEven.anti (mul_nonneg (by positivity) (bP.1 _)) a₀ (by positivity) (by grw [bP.2])
  · refine (band_strip_symm a₀ _).fits (band_strip_symm η₀.le _) za (by gcongr; exact (le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9])) fun σ _ _ => ?_
    grw [Flow.adj, eA _ (by rw [Z.pos_inv, abs_le]; constructor <;> linarith), s₁, Flow.exp, ← exp_neg]; gcongr; linarith
  · exact (band_strip_symm b₀ _).fits (band_strip_symm η₀.le _) zb (by gcongr; exact (le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9]))
      fun σ _ _ => (eB _ (abs_le.2 ⟨by linarith, by linarith⟩)).ge
  · grw [Rules.mass_mono (Square.Fin.profile tP.1) (profile_strip (t := m + n + 1) (by positivity) r) fun σ =>
      le_indicator_apply (fun _ => bP.2 σ) fun n => (not_not.1 (mt bP.mem n)).le, mass_strip _ r₀.le, mass_strip _ (by positivity)]
    exact s₂

end Binom

theorem binomial [C.Wide] [C.Subadditive] [C.Cancels] [C.Composes] [C.Flat] [C.Spreads] [C.Sharp] [Riemann] (g : S.Gives C.energy)
    (cr : C.energy.Crosses κ) (full : Full κ) (ha : 0 ≤ a) (hb : 0 ≤ b) : C.box (a + b) a b = 0 := by
  refine tendsto_nhds_unique (l := 𝓝[>] 0) (f := fun h : ℝ => C.box (a + b + 3 * h) a b)
    (tendsto_nhdsWithin_of_tendsto_nhds ((C.isEven.comp (by fun_prop) (by fun_prop) (by fun_prop)).tendsto' _ _ (by simp)))
    (tendsto_nhds_of_eventually_eq (eventually_nhdsWithin_of_forall fun h (p : 0 < h) => ?_))
  refine C.box_le ?_ (mul_div_cancel₀ a p.ne').ge (mul_div_cancel₀ b p.ne').ge (Binom.box_mul
    (Binom.box_whole g cr full (by positivity) (by positivity) (Nat.lt_succ_floor (a / h)) (Nat.lt_succ_floor (b / h))) p)
  push_cast; grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity)]
  exact le_of_eq (by field_simp; ring)

end GaussianFoundations.Zeros
end
end

-- Zeros/RiemannZeta/FiniteLoss.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Real Asymptotics
open scoped ContDiff
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {A B : Z → ℝ} {C α : ℝ}

theorem conv_one_pos (a : Continuous A) (b : Continuous B) (c : HasCompactSupport B) (p : 0 ≤ A) (q : 0 ≤ B) (m : A 1 ≠ 0) (n : B 1 ≠ 0) :
    0 < conv A B 1 :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) c.mul_left (fun _ => mul_nonneg (p _) (q _)) (by simp [m, n])

theorem exists_plain (𝓔 : Energy Z) : ∃ (B : _) (b : ℝ → ℝ), 𝓔.Tame B ∧ ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ 0 ≤ b ∧ 0 < b 0 ∧
    conv (transpose B) B = fun z => b (Z.pos z) := by
  obtain ⟨A, fin, k, p, -⟩ := 𝓔.bump univ_mem
  let φ : ContDiffBump (0 : ℝ) := default
  have t := flowTestFunctions.comp_pos (Z := Z) φ.contDiff φ.hasCompactSupport
  have a := 𝓔.profile fin
  have tame := (Formula.smooth fin (flowTestFunctions.isBdd t) fun _ => φ.nonneg).1
  have one := conv_one_pos k (flowTestFunctions.continuous t) (flowTestFunctions.compact t) a.nonneg (fun _ => φ.nonneg) p.ne' (φ.pos_of_mem_ball (by simpa using φ.rOut_pos)).ne'
  have plain (y z : Z) (e : Z.pos y = Z.pos z) : conv A (fun z => φ (Z.pos z)) y = conv A (fun z => φ (Z.pos z)) z := by simp [conv_apply', e]
  replace t := flowTestFunctions.bdd_conv t a.isBdd
  generalize conv A (fun z => φ (Z.pos z)) = B at *
  have b := 𝓔.profile tame.fin
  replace t := flowTestFunctions.bdd_conv t b.isBdd.transpose
  refine ⟨B, fun ξ => conv (transpose B) B (Z.real ξ), tame, ?_, (flowTestFunctions.compact t).comp_isClosedEmbedding Z.isometry_real.isClosedEmbedding,
    fun _ => conv_nonneg (transpose_nonneg b.nonneg) b.nonneg _, ?_, funext fun z => ?_⟩
  · generalize conv (transpose B) B = F at t
    induction t using flowTestFunctions.induction with
    | gen φ p d k m => simpa [fun t => mul_one (Z.real t) ▸ polys.real_mul m t 1] using d.mul contDiff_const
    | add _ _ _ _ a b => exact a.add b
  · simpa using conv_one_pos (continuous_transpose tame.2) tame.2 b.compact (transpose_nonneg b.nonneg) b.nonneg (by simpa [transpose] using one.ne') one.ne'
  · simp only [conv_apply']; congr 1; ext y; congr 1; exact plain _ _ (by simp)

variable [Riemann] (h : 𝓔.Crosses κ)
include h

theorem weil : ∃ (b : ℝ → ℝ) (K : ℝ), Continuous b ∧ HasCompactSupport b ∧ 0 ≤ b ∧ 0 < b 0 ∧
    ∀ᶠ x in atTop, ∫ ξ, b (ξ - x) ∂κ.map Z.pos ≤ (∑' p : Nat.Primes, log p.1 * b (log p.1 - x)) + K * exp (x / 2) := by
  obtain ⟨B, b, tame, d, c, p, q, e⟩ := exists_plain 𝓔
  obtain ⟨K, le⟩ := (obeys_zeta.primes d c).bound
  have pr := 𝓔.profile tame.fin
  obtain ⟨L, l⟩ := pr.compact.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  have m : ∫ ξ, exp ξ * b ξ = mass B * comass B := by
    rw [← comass_transpose, ← comass_conv pr.isBdd.transpose pr.isBdd, e, ← integral_comp_pos (Z := Z)]; rfl
  refine ⟨b, K + 2 * 𝓔.E B + mass B * comass B, d.continuous, c, p, q, ?_⟩
  filter_upwards [le, eventually_gt_atTop (2 * L), eventually_ge_atTop 0] with x le far x₀
  simp only [Pi.one_apply, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_sub, Complex.norm_real, m, norm_eq_abs, abs_exp] at le
  have sh := 𝓔.shift (Z.real x) tame.fin
  have sm := 𝓔.smul tame.fin (exp_nonneg (x / 2))
  have := polar h ⟨sm.1, tame.2.const_smul _⟩ ⟨sh.1, continuous_shift tame.2 _⟩ (disjoint_left.2 fun z u v => by
    rw [tsupport_shift] at v
    have u := l _ (tsupport_smul_subset_right (fun _ => exp (x / 2)) B u)
    have v := l _ v
    simp only [Z.pos_mul, Z.pos_inv, Z.pos_real, norm_eq_abs, abs_le] at u v; linarith)
  rw [integral_map (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) (d.continuous.comp' (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))).aestronglyMeasurable]
  simp only [sh.2, sm.2, mass_smul, comass_smul, mass_shift, comass_shift, transpose_smul, smul_conv, conv_shift, e, Z.exp_real] at this
  simp only [Pi.smul_apply, shift, smul_eq_mul, integral_const_mul, Z.pos_mul, Z.pos_inv, Z.pos_real, ← sub_eq_add_neg] at this
  have nonneg := 𝓔.nonneg (𝓔.add sm.1 sh.1).1
  have sq : exp x = exp (x / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  have : ∫ z, b (Z.pos z - x) ∂κ ≤ (1 + exp x) * (mass B * comass B) + 2 * 𝓔.E B * exp (x / 2) :=
    le_of_mul_le_mul_left (by rw [sq] at this ⊢; linarith) (exp_pos (x / 2))
  linarith [(abs_le.1 le).1, le_mul_of_one_le_right (mul_nonneg (mass_nonneg pr.nonneg) (comass_nonneg pr.nonneg)) (one_le_exp (div_nonneg x₀ zero_le_two))]

theorem room (C₀ : 0 ≤ C) (half : 1 / 2 ≤ α) (big : (fun x => ∑ p ∈ upTo x, loss (κ.map Z.pos) C p) =O[atTop] fun x => exp (α * x)) :
    ∃ K ≥ 0, ∀ᶠ x in atTop, (κ.map Z.pos).restrict primeLogsᶜ (Icc (x / 4) x) ≤ .ofReal (K * exp (α * x)) := by
  obtain ⟨b, K, k, c, p, q, weil⟩ := weil h
  have fin {K} := map_lt_top (K := K) h
  generalize κ.map Z.pos = μ at *
  obtain ⟨D, D₀, big⟩ := big.exists_pos
  obtain ⟨L, l⟩ := exists_width c
  obtain ⟨M, le⟩ := k.bounded_above_of_compact_support c
  have M₀ := (norm_nonneg _).trans (le 0)
  obtain ⟨δ, δ₀, low⟩ := (nhds_basis_Icc_pos 0).eventually_iff.1 (k.continuousAt.eventually_const_le (half_lt_self q))
  refine add_windows (K := (M * (D * exp (α * L)) + |K|) / (b 0 / 2)) (by linarith) δ₀ (by positivity) ?_
  filter_upwards [weil, (tendsto_atTop_add_const_right _ L tendsto_id).eventually big.bound, eventually_right c, eventually_ge_atTop 0]
    with x weil big right x₀
  have i := integrable_right (f := fun ξ => b (ξ - x)) fin (by fun_prop) (c.comp_homeomorph (.subRight x)) right
  have a := ((i.restrict (s := primeLogsᶜ)).div_const (b 0 / 2)).measure_le_integral (s := Icc (x - δ) x)
    (.of_forall fun ξ => div_nonneg (p _) (by positivity)) fun ξ m => (one_le_div (by positivity)).2 (low ⟨by linarith [m.1], by linarith [m.2]⟩)
  refine a.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_div, div_mul_eq_mul_div]; gcongr
  rw [← integral_add_compl measurableSet_primeLogs i,
    (hasSum_upTo (fun p => log p * b (log p - x)) (x + L) fun p n => by linarith [(l _ (right_ne_zero_of_mul n)).2]).tsum_eq] at weil
  have atoms := setIntegral_mono_set (s := ((upTo (x + L)).image fun p : ℕ => log p : Finset ℝ)) (t := primeLogs) i.integrableOn (.of_forall fun ξ => p (ξ - x))
    (.of_forall fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨r, (mem_upTo.1 hr).2, rfl⟩)
  rw [setIntegral_finset _ i.integrableOn, Finset.sum_image fun p a q b e =>
    Nat.cast_injective (log_injOn_pos (by simpa using (mem_upTo.1 a).2.pos) (by simpa using (mem_upTo.1 b).2.pos) e)] at atoms
  have : ∑ p ∈ upTo (x + L), (log p - μ.real {log p}) * b (log p - x) ≤ (∑ p ∈ upTo (x + L), loss μ C p) * M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q m => mul_le_mul ?_ ((le_abs_self _).trans (le _)) (p _) (loss_nonneg C₀)
    simpa using le_loss C₀ (mem_upTo.1 m).2 one_pos (fin isCompact_singleton (by simpa using (mem_upTo.1 m).2.log_pos)).ne
  simp only [id, norm_eq_abs, abs_exp] at big
  grw [(le_abs_self _).trans big, mul_add, exp_add] at this
  simp only [sub_mul, Finset.sum_sub_distrib, smul_eq_mul] at this atoms
  have : K * exp (x / 2) ≤ |K| * exp (α * x) := by gcongr; exacts [le_abs_self K, by nlinarith]
  linarith

end Zeta

instance [Riemann] : LossIsFinite := ⟨fun {Z _ κ} h ⟨C, per⟩ => by
  have C₀ := abs_nonneg C
  have step {α} (l : 1 / 2 ≤ α) (big) := Zeta.halve (μ := κ.map Z.pos) C₀ (by linarith) (per.mono fun p k hp => by
    obtain ⟨ℓ, k, e, le⟩ := k hp
    have : 0 < ℓ := pos_of_mul_pos_right (e ▸ hp.log_pos) k.cast_nonneg
    refine ⟨ℓ, k, e, fun j j₀ => ?_⟩
    grw [MeasureTheory.Measure.map_apply Z.measurable_pos (.singleton _), ← le_abs_self C]
    exact le j j₀) (Zeta.room h C₀ l big) big
  have := Zeta.summable_loss C₀ (fun ξ p => (Zeta.map_lt_top h isCompact_singleton (by simpa)).ne) (step le_rfl (step (by norm_num) (Zeta.loss_isBigO C₀)))
  simp only [MeasureTheory.map_measureReal_apply Z.measurable_pos (.singleton _)] at this
  exact this⟩

end GaussianFoundations.Zeros
end
end

-- SlidingFunctions/Systems/CharacterOperations.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Matrix Polynomial
open scoped Classical Kronecker
variable {G K X n m : Type} [Group G] [Field K] [Fintype n] [Fintype m] {H H' : Subgroup G} {f f' x : G → K} {u : G → ℂ} {σ g : G}

@[simp] theorem char_coe (ρ : H → Matrix n n K) (g : H) : char ρ g = (ρ g).trace := by simp [char]
theorem char_of_mem (ρ : H → Matrix n n K) (h : σ ∈ H) : char ρ σ = (ρ ⟨σ, h⟩).trace := by simp [char, h]
theorem char_of_notMem (ρ : H → Matrix n n K) (h : σ ∉ H) : char ρ σ = 0 := by simp [char, h]

theorem char_eq {ρ : H → Matrix n n K} (o : ∀ σ ∉ H, f σ = 0) (i : ∀ g, (ρ g).trace = f g) : char ρ = f := by
  ext σ; by_cases h : σ ∈ H <;> simp [char, h, o, i]

theorem unit_apply : (unit H σ : K) = if σ ∈ H then 1 else 0 := rfl
@[simp] theorem unit_of_mem (h : σ ∈ H) : (unit H σ : K) = 1 := by simp [unit_apply, h]
@[simp] theorem unit_of_notMem (h : σ ∉ H) : (unit H σ : K) = 0 := by simp [unit_apply, h]
@[simp] theorem unit_top : (unit ⊤ : G → K) = 1 := by ext; simp
theorem unit_mul (o : ∀ σ ∉ H, f σ = 0) : unit H * f = f := by ext σ; by_cases h : σ ∈ H <;> simp [h, o]
theorem unit_mul_unit (l : H ≤ H') : (unit H * unit H' : G → K) = unit H := by rw [mul_comm]; exact unit_mul fun σ h => unit_of_notMem (mt (@l σ) h)
@[simp] theorem dual_dual (f : G → K) : dual (dual f) = f := by ext; simp [dual]
@[simp] theorem dual_unit : dual (unit H : G → K) = unit H := by ext; simp [dual, unit_apply]

theorem conjugate_of_mem (h : x ∈ classes K H) (m : g ∈ H) : conjugate g x = x := by ext σ; simp [conjugate, ← h.2 g m]

theorem mem_kernel {f : G → X} : g ∈ kernel f ↔ ∀ σ, f (σ * g) = f σ := .rfl
theorem eq_of_mem_kernel {f : G → X} (h : σ⁻¹ * g ∈ kernel f) : f g = f σ := by simpa using h σ

theorem eq_of_mk_eq {f : G → X} {N : Subgroup G} (l : N ≤ kernel f) (h : (σ : G ⧸ N) = g) : f σ = f g :=
  (eq_of_mem_kernel (l (QuotientGroup.eq.1 h))).symm

theorem mem_of_mem_reps (h : g ∈ reps H H') : g ∈ H' := by
  unfold reps at h; split_ifs at h with k
  · obtain ⟨x, rfl⟩ := k.mem_toFinset.1 h; exact x.out.2
  · simp at h

theorem mem_reps (i : H.relIndex H' ≠ 0) : g ∈ reps H H' ↔ ∃ x : H' ⧸ H.subgroupOf H', x.out.1 = g := by
  have : (H.subgroupOf H').FiniteIndex := ⟨i⟩
  simp [reps, finite_range]

theorem card_reps (i : H.relIndex H' ≠ 0) : (reps H H').card = H.relIndex H' := by
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_eq_of_bijective (fun x => ⟨x.out.1, (mem_reps i).2 ⟨x, rfl⟩⟩)
    ⟨fun x y h => by simpa using h, fun g => ((mem_reps i).1 g.2).imp fun _ h => Subtype.ext h⟩).symm

theorem existsUnique_reps (i : H.relIndex H' ≠ 0) (h : σ ∈ H') : ∃! g, g ∈ reps H H' ∧ g⁻¹ * σ ∈ H := by
  have k (x : H' ⧸ H.subgroupOf H') : x.out.1⁻¹ * σ ∈ H ↔ x = (⟨σ, h⟩ : H') := by
    conv_rhs => rw [← x.out_eq', QuotientGroup.eq]
    rfl
  refine ⟨_, ⟨(mem_reps i).2 ⟨_, rfl⟩, (k _).2 rfl⟩, fun g ⟨a, b⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := (mem_reps i).1 a
  rw [← (k x).1 b]

theorem relIndex_ne_zero (H H' : Subgroup G) [H.FiniteIndex] : H.relIndex H' ≠ 0 := (H.subgroupOf H').index_ne_zero_of_finite

theorem induce_apply : induce H H' f σ = ∑ g ∈ reps H H', f (g⁻¹ * σ * g) := Finset.sum_apply ..

theorem sum_reps {M : Type} [AddCommMonoid M] (i : H.relIndex H' ≠ 0) {φ : G → M} (l : H ≤ kernel φ) (h : σ ∈ H') :
    ∑ g ∈ reps H H', φ (σ * g) = ∑ g ∈ reps H H', φ g := by
  choose! r a b using fun σ => existsUnique_reps (σ := σ) i
  have k {σ} (h : σ ∈ H') {g} (m : g ∈ reps H H') : r (σ⁻¹ * r (σ * g)) = g := by
    have := a _ (mul_mem h (mem_of_mem_reps m))
    exact (b _ (mul_mem (inv_mem h) (mem_of_mem_reps this.1)) g ⟨m, by simpa [mul_assoc] using inv_mem this.2⟩).symm
  exact Finset.sum_nbij' (fun g => r (σ * g)) (fun g => r (σ⁻¹ * g)) (fun g m => (a _ (mul_mem h (mem_of_mem_reps m))).1)
    (fun g m => (a _ (mul_mem (inv_mem h) (mem_of_mem_reps m))).1) (fun g => k h) (fun g m => by simpa using k (inv_mem h) m)
    fun g m => eq_of_mem_kernel (l (a _ (mul_mem h (mem_of_mem_reps m))).2)

theorem induce_mul (h : x ∈ classes K H') : induce H H' (f * x) = induce H H' f * x := by
  rw [induce, induce, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g m => congrArg (conjugate g f * ·) (conjugate_of_mem h (mem_of_mem_reps m))

theorem induce_mem_classes [H.FiniteIndex] (h : x ∈ classes K H) (l : H ≤ H') : induce H H' x ∈ classes K H' := by
  refine ⟨fun σ o => induce_apply.trans (Finset.sum_eq_zero fun g m => h.1 _ fun k => o ?_), fun g m σ => ?_⟩
  · simpa [mul_assoc] using mul_mem (mul_mem (mem_of_mem_reps m) (l k)) (inv_mem (mem_of_mem_reps m))
  rw [induce_apply, induce_apply, ← sum_reps (relIndex_ne_zero H H') (fun k i a => ?_) m]
  · simp [mul_assoc]
  · simpa [conjugate, mul_assoc] using congrFun (conjugate_of_mem h i) (a⁻¹ * (g * σ) * a)

theorem induce_unit [H.FiniteIndex] [n : H.Normal] : induce H H' (unit H : G → K) = H.relIndex H' • unit H := by
  rw [← card_reps (relIndex_ne_zero H H')]
  exact Finset.sum_eq_card_nsmul fun g _ => by ext σ; simp [conjugate, unit_apply, n.mem_comm_iff (b := g)]

variable [DecidableEq n] [DecidableEq m]

theorem trace_reindex (e : n ≃ m) (A : Matrix n n K) : (A.submatrix e.symm e.symm).trace = A.trace := e.symm.sum_comp fun i => A i i

theorem isChar_char (ρ : H →* Matrix n n K) : IsChar H (char ρ) :=
  ⟨_, .comp (reindexAlgEquiv K K (Fintype.equivFin n)).toRingEquiv.toMonoidHom ρ, char_eq (fun _ => char_of_notMem _) fun _ => by simp [trace_reindex]⟩

theorem isChar_of (ρ : H → Matrix n n K) (one : ρ 1 = 1) (mul : ∀ a b, ρ (a * b) = ρ a * ρ b) (o : ∀ σ ∉ H, f σ = 0) (i : ∀ g, (ρ g).trace = f g) :
    IsChar H f := char_eq o i ▸ isChar_char ⟨⟨ρ, one⟩, mul⟩

theorem isChar_hom (χ : G →* K) : IsChar H (unit H * ⇑χ) :=
  isChar_of (n := Unit) (fun g => χ g • 1) (by simp) (fun _ _ => by rw [smul_mul_smul_comm]; simp) (by simp +contextual) (by simp)

theorem isChar_unit : IsChar H (unit H : G → K) := by convert isChar_hom (H := H) (1 : G →* K); ext; simp

namespace IsChar

theorem eq_zero (h : IsChar H f) (o : σ ∉ H) : f σ = 0 := by obtain ⟨_, ρ, rfl⟩ := h; exact char_of_notMem _ o
theorem unit_mul (h : IsChar H f) : unit H * f = f := Systems.unit_mul fun _ => h.eq_zero

theorem mem_classes (h : IsChar H f) : f ∈ classes K H := by
  refine ⟨fun _ => h.eq_zero, fun g m σ => ?_⟩
  obtain ⟨_, ρ, rfl⟩ := h
  by_cases k : σ ∈ H
  · lift σ to H using k; lift g to H using m
    simp only [← H.coe_mul, char_coe, map_mul, trace_mul_comm (ρ g)]
  · simp [char, H.mul_mem_cancel_left m, H.mul_mem_cancel_right m, k]

theorem zero : IsChar H (0 : G → K) := isChar_of (n := Empty) 1 rfl (by simp) (by simp) (by simp)

theorem add (h : IsChar H f) (k : IsChar H f') : IsChar H (f + f') := by
  obtain ⟨_, ρ, rfl⟩ := h; obtain ⟨_, π, rfl⟩ := k
  exact isChar_of (fun g => fromBlocks (ρ g) 0 0 (π g)) (by simp) (by simp [fromBlocks_multiply]) (by simp +contextual [char]) (by simp [trace])

theorem mul (h : IsChar H f) (k : IsChar H f') : IsChar H (f * f') := by
  obtain ⟨_, ρ, rfl⟩ := h; obtain ⟨_, π, rfl⟩ := k
  exact isChar_of (fun g => ρ g ⊗ₖ π g) (by simp) (by simp [mul_kronecker_mul]) (by simp +contextual [char]) (by simp [trace_kronecker])

theorem multiset_sum {s : Multiset (G → K)} (h : ∀ f ∈ s, IsChar H f) : IsChar H s.sum := s.sum_induction _ (fun _ _ => add) zero h

theorem sum {s : Finset X} {f : X → G → K} (h : ∀ i ∈ s, IsChar H (f i)) : IsChar H (∑ i ∈ s, f i) := s.sum_induction _ _ (fun _ _ => add) zero h

theorem nsmul (h : IsChar H f) (j : ℕ) : IsChar H (j • f) := by simpa only [Finset.sum_const, Finset.card_range] using sum (s := .range j) fun _ _ => h

theorem pow (h : IsChar H f) : ∀ {j : ℕ}, j ≠ 0 → IsChar H (f ^ j)
  | 1, _ => by simpa
  | j + 2, _ => by rw [pow_succ]; exact (h.pow j.succ_ne_zero).mul h

protected theorem dual (h : IsChar H f) : IsChar H (dual f) := by
  obtain ⟨_, ρ, rfl⟩ := h
  exact isChar_of (fun g => (ρ g⁻¹)ᵀ) (by simp) (by simp) (by simp +contextual [dual, char]) fun g => (char_coe ρ g⁻¹).symm

theorem restrict (h : IsChar H' f) (l : H ≤ H') : IsChar H (unit H * f) := by
  obtain ⟨_, ρ, rfl⟩ := h
  exact ⟨_, ρ.comp (Subgroup.inclusion l), char_eq (by simp +contextual) fun g => by simpa using (char_coe ρ (Subgroup.inclusion l g)).symm⟩

theorem twist (h : IsChar H f) (χ : G →* K) : IsChar H (⇑χ * f) := by
  have := (isChar_hom χ).mul h
  rwa [mul_right_comm, h.unit_mul, mul_comm] at this

theorem map {K' : Type} [Field K'] (h : IsChar H f) (ι : K →+* K') : IsChar H fun σ => ι (f σ) := by
  obtain ⟨_, ρ, rfl⟩ := h
  exact ⟨_, ι.mapMatrix.toMonoidHom.comp ρ, char_eq (by simp +contextual [char]) (by simp [trace])⟩

end IsChar

def conjHom (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : H' →* H := .mk' (fun σ => ⟨_, (e σ).1 σ.2⟩) (by simp [mul_assoc])

omit [DecidableEq n] in
theorem char_conjHom (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) (ρ : H → Matrix n n K) : char (ρ ∘ conjHom e) = conjugate g (char ρ) :=
  char_eq (fun σ h => char_of_notMem _ (mt (e σ).2 h)) fun σ => (char_coe ρ (conjHom e σ)).symm

protected theorem IsChar.conjugate (h : IsChar H f) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : IsChar H' (conjugate g f) := by
  obtain ⟨_, ρ, rfl⟩ := h; exact ⟨_, ρ.comp (conjHom e), char_conjHom e ρ⟩

protected theorem IsChar.induce [H.FiniteIndex] (h : IsChar H f) (l : H ≤ H') : IsChar H' (induce H H' f) := by
  have o := (induce_mem_classes h.mem_classes l).1
  obtain ⟨d, ρ, rfl⟩ := h
  let E σ := if h : σ ∈ H then ρ ⟨σ, h⟩ else 0
  have R {σ} := existsUnique_reps (σ := σ) (relIndex_ne_zero H H')
  refine isChar_of (fun σ => compRingEquiv (reps H H') (Fin d) K (of fun a b => E (a.1⁻¹ * σ * b))) ?_ (fun σ τ => ?_) o fun σ => ?_
  · rw [← map_one (compRingEquiv ..)]; congr 1; ext a b : 1
    obtain rfl | ne := eq_or_ne a b
    · simpa [E, -map_one] using! map_one ρ
    · have : a.1⁻¹ * b ∉ H := fun k => ne (Subtype.ext ((R (mem_of_mem_reps b.2)).unique ⟨a.2, k⟩ ⟨b.2, by simp⟩))
      simp [E, ne, this]
  · rw [← map_mul]; congr 1; ext a c : 1
    obtain ⟨b, ⟨m, k⟩, u⟩ := R (mul_mem (inv_mem σ.2) (mem_of_mem_reps a.2))
    replace k : a.1⁻¹ * σ * b ∈ H := by simpa using inv_mem k
    rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨b, m⟩ fun b' ne => ?_]
    · have e : a.1⁻¹ * (σ * τ).1 * c = a.1⁻¹ * σ * b * (b⁻¹ * τ * c) := by simp [mul_assoc]
      simp only [of_apply, e]
      by_cases i : b⁻¹ * τ * c ∈ H <;> simp [E, H.mul_mem_cancel_left k, k, i, ← map_mul]
    · have : a.1⁻¹ * σ * b' ∉ H := fun k => ne (Subtype.ext (u _ ⟨b'.2, by simpa using inv_mem k⟩))
      simp [E, this]
  · rw [induce_apply, ← Finset.sum_coe_sort, trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases i : a.1⁻¹ * σ * a ∈ H <;> simp [E, char, i, trace]

def twistRep (χ : G →* K) (ρ : H →* Matrix n n K) : H →* Matrix n n K where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' _ _ := by rw [smul_mul_smul_comm]; simp

theorem char_twistRep (χ : G →* K) (ρ : H →* Matrix n n K) : char (twistRep χ ρ) = ⇑χ * char ρ := char_eq (by simp +contextual [char]) (by simp [twistRep])

theorem irreducible_twistRep {d} {ρ : H →* Matrix (Fin d) (Fin d) K} (i : IsIrreducible ρ) (χ : G →* K) : IsIrreducible (twistRep χ ρ) :=
  ⟨i.1, fun V s => i.2 V fun σ x m => by simpa [twistRep, smul_mulVec, V.smul_mem_iff ((Group.isUnit σ.1).map χ).ne_zero] using s σ x m⟩

theorem isIrr_hom (χ : G →* ℂ) : IsIrr H (unit H * ⇑χ) :=
  ⟨1, twistRep χ 1, ⟨one_pos, fun V _ => (is_simple_module_of_finrank_eq_one (Module.finrank_fin_fun ℂ)).eq_bot_or_eq_top V⟩,
    char_eq (by simp +contextual) (by simp [twistRep])⟩

theorem isIrr_unit : IsIrr H (unit H) := by convert isIrr_hom (H := H) 1; ext; simp

namespace IsIrr

theorem isChar (h : IsIrr H u) : IsChar H u := let ⟨d, ρ, _, e⟩ := h; ⟨d, ρ, e⟩

protected theorem conjugate (h : IsIrr H u) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : IsIrr H' (conjugate g u) := by
  obtain ⟨_, ρ, i, rfl⟩ := h
  refine ⟨_, ρ.comp (conjHom e), ⟨i.1, fun V s => i.2 V fun σ => ?_⟩, char_conjHom e ρ⟩
  simpa [conjHom, mul_assoc] using s ⟨g * σ * g⁻¹, by simp [e, mul_assoc]⟩

theorem twist (h : IsIrr H u) (χ : G →* ℂ) : IsIrr H (⇑χ * u) := by
  obtain ⟨d, ρ, i, rfl⟩ := h
  exact ⟨d, _, irreducible_twistRep i χ, char_twistRep χ ρ⟩

protected theorem dual (h : IsIrr H u) : IsIrr H (dual u) := by
  obtain ⟨d, ρ, i, rfl⟩ := h
  refine ⟨d, ⟨⟨fun g => (ρ g⁻¹)ᵀ, by simp⟩, by simp⟩, ⟨i.1, fun V s => ?_⟩, char_eq (by simp +contextual [dual, char]) fun g => (char_coe ρ g⁻¹).symm⟩
  let e := dotProductEquiv ℂ (Fin d)
  have j := Submodule.comap_injective_of_surjective e.surjective
  obtain k | k := i.2 (V.dualAnnihilator.comap e.toLinearMap) fun g x m => by
    simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator] at m ⊢
    intro y k
    simpa [e, dotProduct_mulVec, vecMul_transpose] using m _ (s g⁻¹ y k)
  · exact .inr (Submodule.dualAnnihilator_eq_bot_iff.1 (j (by simpa using k)))
  · exact .inl (Submodule.dualAnnihilator_eq_top_iff.1 (j (by simpa using k)))

end IsIrr

theorem char_one (ρ : H →* Matrix n n K) : char ρ 1 = Fintype.card n := by simpa using char_coe ρ 1

@[simp] theorem dim_char (ρ : H →* Matrix n n ℂ) : dim (char ρ) = Fintype.card n := by simp [dim, char_one]
theorem IsChar.cast_dim (h : IsChar H u) : (dim u : ℂ) = u 1 := by obtain ⟨_, ρ, rfl⟩ := h; simp [char_one]
theorem IsIrr.dim_pos (h : IsIrr H u) : 0 < dim u := by obtain ⟨_, ρ, i, rfl⟩ := h; simpa using i.1
theorem IsIrr.one_ne_zero (h : IsIrr H u) : u 1 ≠ 0 := by simpa [← h.isChar.cast_dim] using h.dim_pos.ne'
theorem IsIrr.ne_zero (h : IsIrr H u) : u ≠ 0 := fun e => h.one_ne_zero (congrFun e 1)

theorem eigen_eq {s : Multiset ℂ} (h : ∀ j : ℕ, u (σ ^ j) = (s.map (· ^ j)).sum) : eigen u σ = s := by
  have k : ∃ s : Multiset ℂ, ∀ j : ℕ, u (σ ^ j) = (s.map (· ^ j)).sum := ⟨s, h⟩
  rw [eigen, dite_eq_left k]
  exact Motives.Arithmetic.eq_of_power_sums fun j => (k.choose_spec j).symm.trans (h j)

theorem char_pow (ρ : H →* Matrix n n ℂ) (g : H) (j : ℕ) : char ρ (g.1 ^ j) = ((ρ g).charpoly.roots.map (· ^ j)).sum := by
  rw [← H.coe_pow, char_coe, map_pow]; simpa [aroots] using Motives.Arithmetic.trace_pow ℂ (ρ g) j

theorem eigen_char (ρ : H →* Matrix n n ℂ) (g : H) : eigen (char ρ) g = (ρ g).charpoly.roots := eigen_eq (char_pow ρ g)

namespace IsChar
variable {v : G → ℂ} (h : IsChar H u) (i : σ ∈ H)
include h i

theorem apply_pow (j : ℕ) : u (σ ^ j) = ((eigen u σ).map (· ^ j)).sum := by
  obtain ⟨_, ρ, rfl⟩ := h; lift σ to H using i; rw [eigen_char, char_pow]

theorem sum_eigen : (eigen u σ).sum = u σ := by simpa using (h.apply_pow i 1).symm
theorem card_eigen : (eigen u σ).card = dim u := by simpa [← h.cast_dim] using (h.apply_pow i 0).symm
theorem eigen_pow (j : ℕ) : eigen u (σ ^ j) = (eigen u σ).map (· ^ j) := eigen_eq fun a => by simp [← pow_mul, h.apply_pow i]
theorem eigen_add (k : IsChar H v) : eigen (u + v) σ = eigen u σ + eigen v σ := eigen_eq fun j => by simp [h.apply_pow i, k.apply_pow i]

theorem eigen_mul (k : IsChar H v) : eigen (u * v) σ = (eigen u σ).bind fun a => (eigen v σ).map (a * ·) := eigen_eq fun j => by
  simp [h.apply_pow i, k.apply_pow i, Multiset.map_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem eigen_twist (χ : G →* ℂ) : eigen (⇑χ * u) σ = (eigen u σ).map (χ σ * ·) := eigen_eq fun j => by
  simp [h.apply_pow i, mul_pow, Multiset.sum_map_mul_left]

theorem mem_eigen_dual {z : ℂ} (m : z ∈ eigen u σ) : z ≠ 0 ∧ z⁻¹ ∈ eigen (dual u) σ := by
  rw [eigen_eq (u := dual u) (s := eigen u σ⁻¹) fun j => by rw [← h.apply_pow (inv_mem i), inv_pow, dual]]
  obtain ⟨_, ρ, rfl⟩ := h; lift σ to H using i
  simp only [← H.coe_inv, eigen_char, mem_roots (charpoly_monic _).ne_zero, ← mem_spectrum_iff_isRoot_charpoly] at m ⊢
  exact ⟨spectrum.ne_zero_of_mem_of_unit (a := ρ.toHomUnits σ) m, spectrum.inv₀_mem_inv (a := ρ.toHomUnits σ) m⟩

theorem norm_le {B : ℝ} (b : ∀ z ∈ eigen u σ, ‖z‖ ≤ B) : ‖u σ‖ ≤ dim u * B := by
  rw [← h.sum_eigen i, ← h.card_eigen i]
  exact (norm_multiset_sum_le _).trans (by simpa using Multiset.sum_le_card_nsmul ((eigen u σ).map norm) B (by simpa using b))

end GaussianFoundations.SlidingFunctions.Systems.IsChar
end
end

-- CurveSquare/Main.lean
section
namespace GaussianFoundations
open Lin.Sub Rules
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι}

theorem IsPacking.bundle_of_bundle_pack {Φ : L.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (n : Neutral Φ) (i : Indep X Φ) (b : Bdl (pack Φ X)) : Bdl X := by
  rw [← p.pack_left i, ← (p.along ι).pack_inf_base]
  refine Bdl.pack (Bdl.packAlong n.1) ?_
  convert Bdl.left (κ := ι) (Bdl.unpack n.1 b)
  apply GaussianFoundations.Lin.Sub.ext; intro; simp [p.packs.unpack_pack, forall_and]; exact fun _ => forall_comm

namespace Curve
variable [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) [MovingDivisors c] [PurePlaces c] [Graphs c] [GraphHeights c]
  [GraphBoxes c] {A : L.Sub Unit} {ψ : Z → ℝ} {k : ℕ} {w : ℝ}

theorem reg_le_alg : c.Reg ≤ c.Alg := c.square.reg_alg
theorem alg_smoothing (a : c.Alg A) (b w : ℝ) : c.Alg (smoothing b A w) := c.square.alg_smoothing a b w

theorem tr_smoothing (a : c.Alg A) (u : Z) (b w : ℝ) : c.tr u (smoothing b A w) = smoothing (Z.exp u * b) (c.tr u A) (Z.exp u * w) :=
  c.square.tr_smoothing a u b w

theorem bundle_translate_and_height (a : c.Alg X) (b : Bdl X) (u : Z) : Bdl (c.tr u X) ∧ ht (c.tr u X) = Z.exp u * ht X := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · obtain rfl : X = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro x; simp [Subsingleton.elim x 0]
    simp
  obtain ⟨S, cS, o⟩ := exists_on X
  obtain ⟨Φ, p, const, oΦ⟩ := c.C.ample.exists_packing ι cS
  have n := c.C.neutral const; have aΦ := c.alg_of_const const; have i := On.indep_compl (c.on_tr u o) oΦ
  have h : Bdl (c.tr u _) ∧ ht (c.tr u _) = _ := c.square.ht_tr (c.Alg.pack aΦ a) (Bdl.pack n.1 b) u
  rw [show c.tr u (pack Φ X) = pack Φ (c.tr u X) by
    simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [pack, PHom.map_map, PHom.map_inf, PHom.map_comap, c.tr_const const]] at h
  have b' := p.bundle_of_bundle_pack n i h.1
  rw [p.ht_pack n b, p.ht_pack n b' i, ← mul_div_assoc, div_left_inj' (Nat.cast_ne_zero.2 Nat.card_pos.ne')] at h
  exact ⟨b', h.2⟩

theorem square_fin_iff_subbundle (o : IsOpenProfile ψ) (m : mass ψ < w) (l : w ≤ k) : c.square.Fin ψ ↔ Bdl (c.K k ψ ⊓ c.σ.T k w) := by
  obtain ⟨f, rfl, -⟩ := exists_frame c (k := k) (Nat.cast_pos.1 ((mass_nonneg o.profile).trans_lt (m.trans_le l))) Set.countable_empty
  have n := c.C.neutral f.const
  have e : f.factor.K ψ ⊓ f.factor.T w = _ := (f.packing.packs.pack_inf ..).symm
  exact ⟨fun h => f.packing.bundle_of_bundle_pack n (f.indep (f.off (Class.inf _ (c.on_K ..) (c.σ.on_T ..)))) (e ▸ (f.factor.bundle_kernel_inf_truncation h l).1),
    fun b => f.factor.finite_of_bundle₂ o m l (e ▸ Bdl.pack n.1 b)⟩

theorem ht_K_eq_energy (h : c.square.Fin ψ) (m : mass ψ < w) (l : w ≤ k) : ht (c.K k ψ ⊓ c.σ.T k w) = (w - mass ψ) * comass ψ + c.square.E ψ := by
  obtain ⟨f, rfl, -⟩ := exists_frame c (k := k) (Nat.cast_pos.1 ((mass_nonneg h.profile).trans_lt (m.trans_le l))) Set.countable_empty
  have e : f.factor.K ψ ⊓ f.factor.T w = _ := (f.packing.packs.pack_inf ..).symm
  rw [← f.factor.ht_K_T h m l, e, f.packing.ht_pack (c.C.neutral f.const) ((c.square_fin_iff_subbundle h.1 m l).1 h)
    (f.indep (f.off (Class.inf _ (c.on_K ..) (c.σ.on_T ..)))), Nat.card_fin]
  exact (mul_div_cancel₀ _ f.pos.ne').symm

end Curve
end GaussianFoundations
end

