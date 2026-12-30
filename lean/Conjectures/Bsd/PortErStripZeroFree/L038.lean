import Conjectures.Bsd.PortErStripZeroFree.L002
import Conjectures.Bsd.PortErStripZeroFree.L003
import Conjectures.Bsd.PortErStripZeroFree.L025

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/EulerProduct/FactorLogarithms.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology MeasureTheory Set Statement

theorem isOpen_re (δ : ℝ) : IsOpen {s : ℂ | δ < s.re} := isOpen_lt continuous_const continuous_re

def k0 (s : ℂ) (ξ : ℝ) : ℂ := ((s - 1) * exp (-ξ) + (exp (-s * ξ) - exp (-ξ)) / ξ) / (1 - exp (-2 * ξ))
def k1 (s : ℂ) (ξ : ℝ) : ℂ := (exp (-ξ) - exp (-s * ξ)) / (1 - exp (-2 * ξ))
def k2 (s : ℂ) (ξ : ℝ) : ℂ := ξ * exp (-s * ξ) / (1 - exp (-2 * ξ))

def arch (k : ℂ → ℝ → ℂ) (a : ℝ → ℂ) (s : ℂ) : ℂ := ∫ ξ in Ioi (0 : ℝ), a ξ * k s ξ

theorem factorAtInfinity_eq (a : ℝ → ℂ) (s : ℂ) : factorAtInfinity a s = exp (arch k0 a s) := by
  simp only [factorAtInfinity, arch, k0, mul_div_assoc]

theorem hasDerivAt_k0 {ξ : ℝ} (hξ : 0 < ξ) (s : ℂ) : HasDerivAt (k0 · ξ) (k1 s ξ) s := by
  have h : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
  refine (((((hasDerivAt_id' s).sub_const 1).mul_const _).fun_add
    ((((hasDerivAt_neg' s).mul_const _).cexp.sub_const _).div_const _)).div_const _).congr_deriv ?_
  unfold k1; congr 1; field_simp; ring

theorem hasDerivAt_k1 (ξ : ℝ) (s : ℂ) : HasDerivAt (k1 · ξ) (k2 s ξ) s :=
  ((((hasDerivAt_neg' s).mul_const _).cexp.const_sub _).div_const _).congr_deriv (by unfold k2; ring)

theorem norm_k2_le {ξ δ : ℝ} {s : ℂ} (hξ : 0 < ξ) (hs : δ ≤ s.re) : ‖k2 s ξ‖ ≤ (1 + ξ) * Real.exp (-δ * ξ) := by
  have h1 : Real.exp (-2 * ξ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : (2 * ξ + 1) * Real.exp (-2 * ξ) ≤ 1 := by
    grw [Real.add_one_le_exp]; rw [← Real.exp_add]; simp
  have h3 : (1 - exp (-2 * ξ) : ℂ) = (1 - Real.exp (-2 * ξ) : ℝ) := by push_cast; rfl
  rw [k2, h3, norm_div, norm_mul, Complex.norm_of_nonneg hξ.le, Complex.norm_of_nonneg (by linarith), norm_exp,
    mul_div_right_comm]
  gcongr
  · rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos (-2 * ξ)]
  · simp; gcongr

structure Dom (k : ℂ → ℝ → ℂ) : Prop where
  measurable (s) : Measurable (k s)
  bound {δ : ℝ} (R : ℝ) : 0 < δ → ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
    ∀ s : ℂ, δ < s.re → dist s 1 < R → ∀ ξ > 0, ‖k s ξ‖ ≤ b ξ

theorem dom_k2 : Dom k2 where
  measurable s := by unfold k2; fun_prop
  bound {δ} R hδ := by
    refine ⟨fun ξ => (1 + 2 / δ) * Real.exp (-(δ / 2) * ξ),
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _, fun s hs _ ξ hξ => (norm_k2_le hξ hs.le).trans ?_⟩
    have : 1 + ξ ≤ (1 + 2 / δ) * Real.exp (δ / 2 * ξ) := by
      grw [← Real.add_one_le_exp]
      rw [show (1 + 2 / δ) * (δ / 2 * ξ + 1) = 1 + ξ + (δ / 2 * ξ + 2 / δ) by field_simp; ring]
      exact le_add_of_nonneg_right (by positivity)
    grw [this]; rw [mul_assoc, ← Real.exp_add]; exact le_of_eq (by ring_nf)

variable {k k' : ℂ → ℝ → ℂ} {a : ℝ → ℂ} {d : ℝ} {s : ℂ}

theorem Dom.prim (h : Dom k') (hm : ∀ s, Measurable (k s)) (h1 : ∀ ξ, k 1 ξ = 0)
    (hd : ∀ ξ > 0, ∀ s, HasDerivAt (k · ξ) (k' s ξ) s) : Dom k where
  measurable := hm
  bound {δ} R hδ := by
    obtain ⟨b, hb, h⟩ := h.bound R (lt_min hδ one_half_pos)
    refine ⟨fun ξ => b ξ * R, hb.mul_const _, fun s hs hR ξ hξ => ?_⟩
    have hs' : min δ (1 / 2) < s.re := (min_le_left _ _).trans_lt hs
    have := ((convex_halfSpace_re_gt (min δ (1 / 2))).inter (convex_ball 1 R)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hd ξ hξ s).hasDerivWithinAt) (fun s (hs : min δ (1 / 2) < s.re ∧ dist s 1 < R) => h s hs.1 hs.2 ξ hξ) (x := 1) (y := s)
      ⟨by norm_num, by simpa using dist_nonneg.trans_lt hR⟩ ⟨hs', hR⟩
    rw [h1, sub_zero, ← dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hR.le ((norm_nonneg _).trans (h s hs' hR ξ hξ)))

theorem dom_k1 : Dom k1 := dom_k2.prim (by unfold k1; fun_prop) (by simp [k1]) fun ξ _ => hasDerivAt_k1 ξ

theorem dom_k0 : Dom k0 := dom_k1.prim (by unfold k0; fun_prop) (by simp [k0]) fun _ => hasDerivAt_k0

theorem Dom.integrable (h : Dom k) (hs : 0 < s.re) : IntegrableOn (k s) (Ioi 0) := by
  obtain ⟨b, hb, h'⟩ := h.bound (dist s 1 + 1) (half_pos hs)
  exact hb.mono' (h.measurable s).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi (h' s (half_lt_self hs) (lt_add_one _)))

theorem Dom.integrable_mul (h : Dom k) (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 0 < s.re) :
    IntegrableOn (fun ξ => a ξ * k s ξ) (Ioi 0) :=
  (h.integrable hs).bdd_mul hm.aestronglyMeasurable (.of_forall ha)

theorem Dom.hasDerivAt (h : Dom k) (h' : Dom k') (hd : ∀ ξ > 0, ∀ s, HasDerivAt (k · ξ) (k' s ξ) s)
    (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 0 < s.re) : HasDerivAt (arch k a) (arch k' a s) s := by
  obtain ⟨b, hb, hk⟩ := h'.bound (dist s 1 + 1) (half_pos hs)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s ξ => a ξ * k' s ξ)
    (((isOpen_re (s.re / 2)).inter (Metric.isOpen_ball (x := 1) (ε := dist s 1 + 1))).mem_nhds
      ⟨half_lt_self hs, by simp⟩)
    (.of_forall fun s => (hm.mul (h.measurable s)).aestronglyMeasurable) (h.integrable_mul hm ha hs)
    (hm.mul (h'.measurable s)).aestronglyMeasurable ?_ (hb.const_mul d) ?_).2
  all_goals refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ z hz => ?_
  · exact norm_mul_le_of_le (ha ξ) (hk z hz.1 hz.2 ξ hξ)
  · exact (hd ξ hξ z).const_mul _

theorem hasDerivAt_archimedean_k0 (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 0 < s.re) :
    HasDerivAt (arch k0 a) (arch k1 a s) s := dom_k0.hasDerivAt dom_k1 (fun _ => hasDerivAt_k0) hm ha hs

theorem hasDerivAt_archimedean_k1 (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 0 < s.re) :
    HasDerivAt (arch k1 a) (arch k2 a s) s := dom_k1.hasDerivAt dom_k2 (fun ξ _ => hasDerivAt_k1 ξ) hm ha hs

theorem norm_archimedean_k2_le (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 1 < s.re) : ‖arch k2 a s‖ ≤ d / (s.re - 1) := by
  have h : -(s.re - 1) < 0 := by linarith
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi h 0).const_mul d)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => norm_mul_le_of_le (ha ξ) ?_)).trans ?_
  · grw [norm_k2_le hξ le_rfl, add_comm 1, Real.add_one_le_exp, ← Real.exp_add]; exact le_of_eq (by ring_nf)
  · rw [integral_const_mul, integral_exp_mul_Ioi h, neg_div_neg_eq]; simp [div_eq_mul_inv]

def loc (b : ℕ → ℂ) (p : ℕ) (s : ℂ) : ℂ := ∑' j : ℕ+, b j / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s)

theorem factorAt_eq (a : ℝ → ℂ) (p : ℕ) (s : ℂ) : factorAt a p s = exp (loc (fun j => a (j * Real.log p)) p s) := rfl

theorem differentiableOn_loc {b : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hb : ∀ j, 0 < j → ‖b j‖ ≤ d) :
    DifferentiableOn ℂ (loc b p) {s | 0 < s.re} := by
  intro s (hs : 0 < s.re)
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu := ((summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg h1 (neg_neg_of_pos (half_pos hs)))).mul_left d).comp_injective PNat.coe_injective
  refine ((differentiableOn_tsum_of_summable_norm hu (fun j => ?_) (isOpen_re (s.re / 2)) fun j z hz => ?_).differentiableAt
    ((isOpen_re _).mem_nhds (half_lt_self hs))).differentiableWithinAt
  · exact (DifferentiableOn.const_cpow (by fun_prop) (.inl h0)).const_mul _
  · have hj : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast j.2
    refine norm_mul_le_of_le ?_ ?_
    · rw [norm_div, Complex.norm_natCast]; exact (div_le_self (norm_nonneg _) hj).trans (hb j j.2)
    · rw [norm_natCast_cpow_of_pos hp.pos, ← Real.rpow_mul_natCast (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le h1.le ?_
      have : s.re / 2 < z.re := hz
      simp; nlinarith

def logCoeff (a : ℝ → ℂ) (k : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt k / Real.log k : ℝ) * a (Real.log k)

theorem abscissa_lt (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 1 < s.re) : LSeries.abscissaOfAbsConv (logCoeff a) < s.re := by
  refine (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1 * d, fun k _ => norm_mul_le_of_le ?_ (ha _)⟩).trans_lt
    (by exact_mod_cast hs)
  rw [Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
  exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (by positivity)

theorem logMul_logMul (a : ℝ → ℂ) : LSeries.logMul (LSeries.logMul (logCoeff a)) =
    fun k => ArithmeticFunction.vonMangoldt k * Real.log k * a (Real.log k) := by
  ext k
  simp only [LSeries.logMul, logCoeff, ofReal_div, natCast_log]
  by_cases h : log (k : ℂ) = 0
  · simp [h]
  · field_simp

theorem hasSum_loc (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => loc (fun j => a (j * Real.log p)) p s) (LSeries (logCoeff a) s) := by
  have inj : Function.Injective fun x : Nat.Primes × ℕ+ => (x.1 : ℕ) ^ (x.2 : ℕ) := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    obtain ⟨h, h'⟩ := p.2.pow_inj' q.2 i.ne_zero j.ne_zero h
    exact Prod.ext (Subtype.ext h) (PNat.eq h')
  have h := (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt ha hs)).hasSum
  rw [← inj.hasSum_iff] at h
  · refine h.prod_fiberwise fun p => ?_
    convert (h.summable.prod_factor p).hasSum using 1
    refine tsum_congr fun j => ?_
    have hl : (Real.log p : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
    simp only [Function.comp, LSeries.term_of_ne_zero (pow_ne_zero _ p.2.ne_zero), logCoeff,
      ArithmeticFunction.vonMangoldt_apply_pow j.ne_zero, ArithmeticFunction.vonMangoldt_apply_prime p.2,
      Nat.cast_pow, Real.log_pow, ofReal_div, ofReal_mul, ofReal_natCast, neg_mul, cpow_neg, natCast_cpow_natCast_mul]
    field_simp
  · intro k hk
    have : ArithmeticFunction.vonMangoldt k = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.2 fun h => by
      obtain ⟨p, j, hp, hj, h⟩ := (isPrimePow_nat_iff k).1 h
      exact hk ⟨(⟨p, hp⟩, ⟨j, hj⟩), h⟩
    simp [LSeries.term, logCoeff, this]

theorem hasProd_factorAt (ha : ∀ ξ, ‖a ξ‖ ≤ d) (hs : 1 < s.re) (N : ℕ) :
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => factorAt a p s)
      (exp (LSeries (logCoeff a) s) / ∏ p ∈ N.primesBelow, factorAt a p s) := by
  simp only [factorAt_eq, ← exp_sum, ← exp_sub]
  let f (p : ℕ) := loc (fun j => a (j * Real.log p)) p s
  refine HasSum.cexp ((hasSum_subtype_iff_indicator (s := {p : ℕ | p.Prime ∧ N ≤ p}) (f := f)).2 ?_)
  have h1 := (hasSum_subtype_iff_indicator (s := {p : ℕ | p.Prime}) (f := f)).1 (hasSum_loc ha hs)
  refine (h1.sub (hasSum_subtype_iff_indicator.1 (Finset.hasSum N.primesBelow f))).congr_fun fun p => ?_
  by_cases hp : p.Prime <;> by_cases hN : N ≤ p <;> simp [Nat.mem_primesBelow, hp, hN, ← not_le]

end GaussianFoundations.Zeros.LFun
end
end

-- Zeros/EulerProduct/ClassicalFactors.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open Complex Filter Topology Set MeasureTheory Statement LFun

theorem factorAt_roots {a : ℝ → ℂ} {p : ℕ} {A : Multiset ℂ} {s : ℂ} (hp : p.Prime) (hα : ∀ z ∈ A, ‖z‖ ≤ 1)
    (ha : ∀ j : ℕ+, a ((j : ℕ) * Real.log p) = (A.map (· ^ (j : ℕ))).sum) (hs : 0 < s.re) :
    factorAt a p s = (A.map fun z => 1 - z * (p : ℂ) ^ (-s)).prod⁻¹ := by
  have hx : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simpa)
  simp only [factorAt, ha, neg_mul_comm, cpow_nat_mul]
  clear ha
  generalize (p : ℂ) ^ (-s) = x at hx
  suffices ∃ l, HasSum (fun j : ℕ+ => (A.map (· ^ (j : ℕ))).sum / (j : ℕ) * x ^ (j : ℕ)) l ∧
      (A.map fun z => 1 - z * x).prod⁻¹ = exp l by
    obtain ⟨l, h1, h2⟩ := this; rw [h1.tsum_eq, h2]
  induction A using Multiset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons z A ih =>
    rw [Multiset.forall_mem_cons] at hα
    obtain ⟨l, h1, h2⟩ := ih hα.2
    have hz : ‖z * x‖ < 1 := by grw [norm_mul, hα.1, one_mul]; exact hx
    have h3 := (PNat.coe_injective.hasSum_iff fun j hj => by
      simp [show j = 0 from Nat.eq_zero_of_not_pos fun h => hj ⟨⟨j, h⟩, rfl⟩]).2 (hasSum_taylorSeries_neg_log hz)
    refine ⟨_, (h3.add h1).congr_fun fun j => by simp; ring, ?_⟩
    rw [exp_add, exp_neg, exp_log (sub_ne_zero.2 fun h => by simp [← h] at hz), ← h2, Multiset.map_cons,
      Multiset.prod_cons, mul_inv]

theorem factorAt_one {p : ℕ} {s : ℂ} (hp : p.Prime) (hs : 0 < s.re) : factorAt 1 p s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  simpa using factorAt_roots (a := 1) (A := {1}) hp (by simp) (by simp) hs

namespace LFun
variable {κ s : ℂ}

def decay (κ : ℂ) (ξ : ℝ) : ℂ := exp (-κ * (|ξ| : ℝ))

theorem measurable_decay : Measurable (decay κ) := by unfold decay; fun_prop

theorem norm_decay (hκ : 0 ≤ κ.re) (ξ : ℝ) : ‖decay κ ξ‖ ≤ 1 := by simp [decay, norm_exp]; positivity

theorem archimedean_k1_decay_sub_add_two (hκ : 0 ≤ κ.re) (hs : 0 < s.re) :
    arch k1 (decay κ) s - arch k1 (decay (κ + 2)) s = 1 / (1 + κ) - 1 / (s + κ) := by
  have h1 : (-(1 + κ)).re < 0 := by simp only [neg_re, add_re, one_re]; linarith
  have h2 : (-(s + κ)).re < 0 := by simp only [neg_re, add_re]; linarith
  have := integral_sub (integrableOn_exp_mul_complex_Ioi h1 0) (integrableOn_exp_mul_complex_Ioi h2 0)
  simp only [integral_exp_mul_complex_Ioi h1, integral_exp_mul_complex_Ioi h2, ofReal_zero, mul_zero, exp_zero,
    neg_div_neg_eq] at this
  rw [← this, arch, arch, ← integral_sub (dom_k1.integrable_mul measurable_decay (norm_decay hκ) hs)
    (dom_k1.integrable_mul measurable_decay (norm_decay (by simp; linarith)) hs)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) => ?_
  have h0 : 1 - exp (-2 * ξ) ≠ 0 := sub_ne_zero.2 fun h => by simpa [norm_exp, hξ.ne'] using congrArg norm h.symm
  simp only [decay, k1, abs_of_pos hξ, neg_add, add_mul, exp_add, neg_one_mul]
  generalize exp (-2 * ξ) = e at h0
  field_simp

theorem archimedean_k0_decay_sub_add_two (hκ : 0 ≤ κ.re) (hs : 0 < s.re) :
    arch k0 (decay κ) s - arch k0 (decay (κ + 2)) s = (s - 1) / (1 + κ) - log (s + κ) + log (1 + κ) := by
  have hf (s : ℂ) (hs : 0 < s.re) := (hasDerivAt_archimedean_k0 measurable_decay (norm_decay hκ) hs).fun_sub
    (hasDerivAt_archimedean_k0 measurable_decay (norm_decay (κ := κ + 2) (by simp; linarith)) hs)
  have hg (s : ℂ) (hs : 0 < s.re) := ((((hasDerivAt_id' s).sub_const 1).div_const (1 + κ)).fun_sub
    (((hasDerivAt_id' s).add_const κ).clog (.inl (by simp; linarith)))).add_const (log (1 + κ))
  exact (isOpen_re 0).eqOn_of_deriv_eq (convex_halfSpace_re_gt 0).isPreconnected
    (fun s h => (hf s h).differentiableAt.differentiableWithinAt) (fun s h => (hg s h).differentiableAt.differentiableWithinAt)
    (fun s h => by rw [(hf s h).deriv, (hg s h).deriv, archimedean_k1_decay_sub_add_two hκ h]) (x := 1) (by simp) (by simp [arch, k0]) hs

theorem archimedean_k0_decay_sub_eq_sum (hκ : 0 ≤ κ.re) (hs : 0 < s.re) (n : ℕ) :
    arch k0 (decay κ) s - arch k0 (decay (κ + 2 * n)) s = (s - 1) * ∑ j ∈ Finset.range n, (1 + (κ + 2 * j))⁻¹ +
      ∑ j ∈ Finset.range n, (log (1 + (κ + 2 * j)) - log (s + (κ + 2 * j))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, mul_add_one, ← add_assoc]
    linear_combination ih + archimedean_k0_decay_sub_add_two (κ := κ + 2 * n) (by simp; positivity) hs

theorem tendsto_archimedean_k0_decay (hκ : 0 ≤ κ.re) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => arch k0 (decay (κ + 2 * n)) s) atTop (𝓝 0) := by
  have hn (n : ℕ) := norm_decay (κ := κ + 2 * n) (by simp; positivity)
  rw [← integral_zero ℝ ℂ (μ := volume.restrict (Ioi 0))]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (dom_k0.integrable_mul measurable_decay (hn n) hs).1)
    ((dom_k0.integrable hs).norm.const_mul 1) (fun n => .of_forall fun ξ => norm_mul_le_of_le (hn n ξ) le_rfl)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ (hξ : 0 < ξ) => ?_)
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := decay 2 ξ) (by simp [decay, norm_exp, hξ.ne'])).mul_const
    (decay κ ξ * k0 s ξ)
  rw [zero_mul] at this
  refine this.congr fun n => ?_
  simp only [decay, ← exp_nat_mul, ← mul_assoc, ← exp_add]; congr 2; ring

end LFun

theorem factorAtInfinity_exp {κ : ℂ} (hκ : 0 ≤ κ.re) : ∃ B : ℂ, ∀ s : ℂ, 0 < s.re →
    factorAtInfinity (fun ξ => exp (-κ * ξ)) s = exp ((s - 1) * B) * Gamma ((s + κ) / 2) / Gamma ((1 + κ) / 2) := by
  set b := fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (1 + (κ + 2 * j))⁻¹ - log n / 2
  have lim {s : ℂ} (hs : 0 < s.re) := ((tendsto_archimedean_k0_decay hκ hs).comp (tendsto_add_atTop_nat 1)).const_sub (arch k0 (decay κ) s)
  have ne {s : ℂ} (hs : 0 < s.re) (j : ℕ) : s + (κ + 2 * j) ≠ 0 := ne_zero_of_re_pos (by simp; positivity)
  obtain ⟨B, hB⟩ : ∃ B, Tendsto b atTop (𝓝 B) := by
    refine ⟨_, ((((lim (s := 3) (by simp)).add (((tendsto_const_div_atTop_nhds_zero_nat (3 + κ)).add_const 2).clog
      (by simp))).sub_const (log (1 + κ))).div_const 2).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : 1 + (κ + 2 * (n + 1 : ℕ)) = (n : ℝ) * ((3 + κ) / n + 2) := by push_cast; field_simp; ring
    have h1 := Finset.sum_range_sub' (fun j : ℕ => log (1 + (κ + 2 * j))) (n + 1)
    rw [e, log_ofReal_mul (by positivity) (right_ne_zero_of_mul (e ▸ ne (s := 1) (by simp) (n + 1)))] at h1
    simp only [show ∀ j : ℕ, 1 + (κ + 2 * (j + 1 : ℕ)) = 3 + (κ + 2 * j) by intro j; push_cast; ring,
      Nat.cast_zero, mul_zero, add_zero, natCast_log] at h1
    simp only [Function.comp, archimedean_k0_decay_sub_eq_sum (s := 3) hκ (by simp), h1, b]; ring
  refine ⟨B, fun s hs => ?_⟩
  have e : arch k0 (fun ξ => exp (-κ * ξ)) s = arch k0 (decay κ) s - 0 := by
    rw [sub_zero]; exact setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) => by simp [decay, abs_of_pos hξ]
  rw [factorAtInfinity_eq, e, eq_div_iff (Gamma_ne_zero_of_re_pos (by simp; positivity))]
  refine tendsto_nhds_unique_of_eventuallyEq ((lim hs).cexp.mul (GammaSeq_tendsto_Gamma _))
    ((hB.const_mul _).cexp.mul (GammaSeq_tendsto_Gamma _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 (j : ℕ) : exp (log (1 + (κ + 2 * j)) - log (s + (κ + 2 * j))) = ((1 + κ) / 2 + j) / ((s + κ) / 2 + j) := by
    rw [exp_sub, exp_log (ne hs j), exp_log (ne (by simp) j), ← div_div_div_cancel_right₀ two_ne_zero]; congr 1 <;> ring
  simp only [Function.comp, archimedean_k0_decay_sub_eq_sum hκ hs, exp_add, exp_sum, h1, Finset.prod_div_distrib, GammaSeq, cpow_def_of_ne_zero h0, b]
  have h2 : ∏ j ∈ Finset.range (n + 1), ((1 + κ) / 2 + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => ne_zero_of_re_pos (by simp; positivity)
  rw [mul_assoc, div_mul_div_cancel₀' h2]
  simp only [← mul_div_assoc, ← mul_assoc, ← exp_add]; congr 3; ring

theorem classical_factors {n : ℕ} (k : Fin n → ℂ) (α : ℕ → Fin n → ℂ) (hk : ∀ i, 0 ≤ (k i).re) (hα : ∀ p i, ‖α p i‖ ≤ 1) :
    ∃ (a : ℝ → ℂ) (B : ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ n) ∧ ∀ s : ℂ, 0 < s.re →
      factorAtInfinity a s = exp ((s - 1) * B) * ∏ i, Gamma ((s + k i) / 2) / Gamma ((1 + k i) / 2) ∧
      ∀ p : ℕ, p.Prime → factorAt a p s = ∏ i, (1 - α p i * (p : ℂ) ^ (-s))⁻¹ := by
  choose B e using fun i => factorAtInfinity_exp (hk i)
  let f (x : Nat.Primes × ℕ+) := (x.2 : ℕ) * Real.log x.1.1
  have inj : f.Injective := fun ⟨p, i⟩ ⟨q, j⟩ h => by
    simp only [f, ← Real.log_pow] at h
    obtain ⟨h, h'⟩ := p.2.pow_inj' q.2 i.ne_zero j.ne_zero
      (mod_cast Real.log_injOn_pos (mem_Ioi.2 (pow_pos (Nat.cast_pos.2 p.2.pos) _)) (mem_Ioi.2 (pow_pos (Nat.cast_pos.2 q.2.pos) _)) h)
    exact Prod.ext (Subtype.ext h) (PNat.eq h')
  let a := f.extend (fun x => ∑ i, α x.1 i ^ (x.2 : ℕ)) fun ξ => ∑ i, decay (k i) ξ
  have few : {ξ | ∑ i, decay (k i) ξ ≠ a ξ}.Countable := (countable_range f).mono fun ξ => not_imp_comm.1 fun h => (f.extend_apply' _ (fun ξ => ∑ i, decay (k i) ξ) _ h).symm
  refine ⟨a, ∑ i, B i, (Finset.measurable_fun_sum _ fun _ _ => measurable_decay).measurable_of_countable_ne few, fun ξ => ?_, fun s hs => ⟨?_, fun p hp => ?_⟩⟩
  · simp only [a, Function.extend]
    split_ifs <;> refine (norm_sum_le_of_le _ (n := 1) fun i _ => ?_).trans (by simp)
    exacts [(norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (hα _ _)), norm_decay (hk i) ξ]
  · simp only [Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib, ← mul_div_assoc, ← e _ s hs, factorAtInfinity_eq]
    rw [← exp_sum]; congr 1
    refine (integral_congr_ae ((few.ae_notMem _).mono fun ξ h => ?_)).trans ((integral_finsetSum .univ fun i _ =>
      dom_k0.integrable_mul measurable_decay (norm_decay (hk i)) hs).trans (Finset.sum_congr rfl fun i _ =>
      setIntegral_congr_fun measurableSet_Ioi fun ξ h => by simp [decay, abs_of_pos h.out]))
    simp only [← not_not.1 h, Finset.sum_mul]
  · rw [factorAt_roots (A := Finset.univ.val.map (α p)) hp (Multiset.forall_mem_map_iff.2 fun i _ => hα p i)
      (fun j => (inj.extend_apply _ _ (⟨p, hp⟩, j)).trans (by rw [Multiset.map_map]; rfl)) hs, Multiset.map_map, Finset.prod_inv_distrib]
    rfl

end GaussianFoundations.Zeros
end
end

-- Zeros/EulerProduct/UnitaryEulerFactor.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open Polynomial Module

theorem LFun.trace_pow {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : End ℂ V) (j : ℕ) :
    (f ^ j).trace ℂ V = (f.charpoly.roots.map (· ^ j)).sum := by
  have ind := f.independent_maxGenEigenspace
  have maps (z) := f.mapsTo_maxGenEigenspace_of_comm (.refl f) z
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind f.iSup_maxGenEigenspace_eq_top)
    (WellFoundedGT.finite_ne_bot_of_iSupIndep ind) (f.mapsTo_maxGenEigenspace_of_comm (.self_pow f j)), Finset.sum_multiset_map_count]
  refine Finset.sum_congr (Finset.ext fun z => ?_) fun z _ => ?_
  · rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]; simp
  rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  refine (congrArg _ (End.pow_restrict j (maps z)).symm).trans ?_
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ', ← mul_smul_comm, ← ih]
    exact LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z (.pow_self _ j) (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z)

open scoped Matrix.Norms.L2Operator in
theorem factorAt_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (u : U ∈ Matrix.unitaryGroup ι ℂ) {a : ℝ → ℂ} {p : ℕ} {s : ℂ}
    (hp : p.Prime) (e : ∀ j : ℕ, 0 < j → a (j * Real.log p) = (U ^ j).trace) (l : 0 < s.re) :
    Statement.factorAt a p s = (1 - (p : ℂ) ^ (-s) • U).det⁻¹ := by
  rw [factorAt_roots (A := U.charpoly.roots) hp
    (fun z m => (spectrum.norm_eq_one_of_unitary u (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots m))).le)
    (fun j => (e j j.2).trans (by simpa [← Matrix.toLin'_pow] using LFun.trace_pow U.toLin' j)) l]
  have : (p : ℂ) ^ (-s) ≠ 0 := by simp [hp.ne_zero]
  generalize (p : ℂ) ^ (-s) = x at this
  rw [show 1 - x • U = x • (Matrix.scalar ι x⁻¹ - U) by simp [smul_sub, ← Matrix.smul_one_eq_diagonal, this], Matrix.det_smul, ← Matrix.eval_charpoly,
    (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic U.charpoly_monic, ← U.charpoly_natDegree_eq_dim, (IsAlgClosed.splits _).natDegree_eq_card_roots,
    ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  simp [mul_sub, this, mul_comm]

end GaussianFoundations.Zeros
end
end

-- Zeros/EulerProduct/IntegratedFormula.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology Set ComplexConjugate

def up (s : ℂ) : ℂ := -I * (s - 1 / 2)

variable {a n : ℝ → ℂ} {d : ℝ} {m s : ℂ}

theorem up_im (h : s.re ≠ 1 / 2) : (up s).im ≠ 0 := by
  contrapose! h; simp [up] at h; linarith

theorem up_im' (h : 1 < s.re) : (up s).im ≠ 0 := up_im (by linarith)

theorem hasDerivAt_up (s : ℂ) : HasDerivAt up (-I) s :=
  (((hasDerivAt_id' s).sub_const _).const_mul _).congr_deriv (mul_one _)

theorem analyticAt_up : AnalyticAt ℂ up s := by unfold up; fun_prop

structure Formula (a : ℝ → ℂ) (d : ℝ) (m : ℂ) (n : ℝ → ℂ) : Prop where
  sparse : Sparse n
  measurable : Measurable a
  bound (ξ) : ‖a ξ‖ ≤ d
  eq (s : ℂ) : 1 < s.re → ∑' γ : ℝ, n γ / (s - 1 / 2 - γ * I) ^ 2 = m * (1 / s ^ 2 + 1 / (s - 1) ^ 2) -
    LSeries (fun k => ArithmeticFunction.vonMangoldt k * Real.log k * a (Real.log k)) s - arch k2 a s

theorem exists_const {f g f' : ℂ → ℂ} (hf : ∀ s, 1 < s.re → HasDerivAt f (f' s) s)
    (hg : ∀ s, 1 < s.re → HasDerivAt g (f' s) s) : ∃ c, ∀ s, 1 < s.re → f s = g s + c :=
  (isOpen_re 1).exists_eq_add_of_deriv_eq (convex_halfSpace_re_gt 1).isPreconnected
    (fun s h => (hf s h).differentiableAt.differentiableWithinAt)
    (fun s h => (hg s h).differentiableAt.differentiableWithinAt) fun s h => (hf s h).deriv.trans (hg s h).deriv.symm

theorem slit (hs : 1 < s.re) : s ∈ slitPlane ∧ s - 1 ∈ slitPlane := ⟨.inl (by linarith), .inl (by simpa)⟩

theorem Formula.first (h : Formula a d m n) : ∃ B, ∀ s, 1 < s.re → poles n (up s) * -I =
    m * (s⁻¹ + (s - 1)⁻¹) - LSeries (LSeries.logMul (logCoeff a)) s + arch k1 a s + B := by
  refine exists_const (f' := fun s => -∑' γ : ℝ, n γ / (s - 1 / 2 - γ * I) ^ 2) (fun s hs => ?_) fun s hs => ?_
  · refine (((h.sparse.hasDerivAt_poles (up_im' hs)).comp s (hasDerivAt_up s)).mul_const _).congr_deriv ?_
    rw [mul_assoc, neg_mul_neg, I_mul_I, mul_neg_one]
    congr 2; ext γ
    rw [show (up s - γ) ^ 2 = -(s - 1 / 2 - γ * I) ^ 2 by unfold up; linear_combination ((s - 1 / 2) ^ 2 + γ ^ 2) * I_sq,
      neg_div_neg_eq, mul_one_div]
  · have h1 := ((hasDerivAt_id' s).fun_inv (slitPlane_ne_zero (slit hs).1)).fun_add
      (((hasDerivAt_id' s).sub_const 1).fun_inv (slitPlane_ne_zero (slit hs).2))
    have h2 := LSeries_hasDerivAt (f := LSeries.logMul (logCoeff a)) (s := s) (by simpa using abscissa_lt h.bound hs)
    refine (((h1.const_mul m).fun_sub h2).fun_add (hasDerivAt_archimedean_k1 h.measurable h.bound (by linarith))).congr_deriv ?_
    rw [h.eq s hs, logMul_logMul]; ring

theorem Formula.second (h : Formula a d m n) : ∃ B A, ∀ s, 1 < s.re → logProd n (up s) =
    m * (log s + log (s - 1)) + LSeries (logCoeff a) s + arch k0 a s + B * s + A := by
  obtain ⟨B, hB⟩ := h.first
  refine ⟨B, exists_const (fun s hs => (h.sparse.hasDerivAt_logProd (up_im' hs)).comp s (hasDerivAt_up s)) fun s hs => ?_⟩
  have h1 := ((hasDerivAt_id' s).clog (slit hs).1).fun_add (((hasDerivAt_id' s).sub_const 1).clog (slit hs).2)
  refine ((((h1.const_mul m).fun_add (LSeries_hasDerivAt (abscissa_lt h.bound hs))).fun_add
    (hasDerivAt_archimedean_k0 h.measurable h.bound (by linarith))).fun_add ((hasDerivAt_id' s).const_mul B)).congr_deriv ?_
  rw [hB s hs]; ring

theorem Formula.differentiableOn_arch (h : Formula a d m n) : DifferentiableOn ℂ (arch k0 a) {s | 0 < s.re} :=
  fun _ hs => (hasDerivAt_archimedean_k0 h.measurable h.bound hs).differentiableAt.differentiableWithinAt

end GaussianFoundations.Zeros.LFun
end
end

-- Zeros/EulerProduct/OrderOne.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology Set Statement

variable {a : ℝ → ℂ} {d p : ℝ} {m : ℂ}

theorem norm_archimedean_k1_le (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (k : ℕ) :
    ‖arch k1 a (1 / 2 + 2 ^ k : ℝ)‖ ≤ ‖arch k1 a (3 / 2 : ℝ)‖ + 2 * d * k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hx : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have hd := (norm_nonneg _).trans (ha 0)
    rw [pow_succ]
    generalize (2 : ℝ) ^ k = x at *
    have := (convex_halfSpace_re_ge (1 / 2 + x)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := d / (x / 2))
      (s := {s : ℂ | 1 / 2 + x ≤ s.re}) (f := arch k1 a) (f' := arch k2 a)
      (fun (s : ℂ) (hs : 1 / 2 + x ≤ s.re) => (hasDerivAt_archimedean_k1 hm ha (by linarith)).hasDerivWithinAt)
      (fun (s : ℂ) (hs : 1 / 2 + x ≤ s.re) => (norm_archimedean_k2_le ha (by linarith)).trans (by gcongr; linarith))
      (x := (1 / 2 + x : ℝ)) (y := (1 / 2 + x * 2 : ℝ)) (by simp) (by simp; linarith)
    rw [← ofReal_sub, Complex.norm_of_nonneg (by linarith),
      show d / (x / 2) * (1 / 2 + x * 2 - (1 / 2 + x)) = 2 * d by field_simp; ring] at this
    rw [Nat.cast_succ]
    linarith [(norm_sub_norm_le _ _).trans this]

theorem Formula.norm_poles_le {n} (h : Formula a d m n) :
    ∃ C, ∀ k : ℕ, ‖poles n (up (1 / 2 + 2 ^ k : ℝ)) * -I‖ ≤ C + 2 * d * k := by
  obtain ⟨B, hB⟩ := h.first
  have hs := (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (logCoeff a)) (s := (3 / 2 : ℝ))
    (by rw [LSeries.abscissaOfAbsConv_logMul]; exact abscissa_lt h.bound (by norm_num))).norm.hasSum
  generalize (∑' _, _ : ℝ) = L at hs
  refine ⟨‖m‖ * (2 + 2) + L + ‖arch k1 a (3 / 2 : ℝ)‖ + ‖B‖, fun k => ?_⟩
  have hx : (3 / 2 : ℝ) ≤ 1 / 2 + 2 ^ k := by linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := k)]
  have h1 := norm_archimedean_k1_le h.measurable h.bound k
  generalize (1 / 2 + 2 ^ k : ℝ) = x at *
  have inv {y : ℝ} (hy : 2⁻¹ ≤ y) : ‖(y : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_of_nonneg (by linarith)]; exact inv_le_of_inv_le₀ two_pos hy
  rw [hB x (by simp; linarith)]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le le_rfl
    (norm_add_le_of_le (inv (by linarith)) (by exact_mod_cast inv (y := x - 1) (by linarith) : _ ≤ (2 : ℝ))))
    (tsum_of_norm_bounded hs (LSeries.norm_term_le_of_re_le_re _ hx))) h1) le_rfl).trans (by linarith)

variable {n : ℝ → ℕ}

theorem Formula.summable (h : Formula a d m fun γ => n γ) (hp : 1 < p) : Summable fun γ => n γ / |γ| ^ p := by
  obtain ⟨C, hC⟩ := h.norm_poles_le
  have hs (x : ℝ) : HasSum (fun γ => n γ * (x / (x ^ 2 + γ ^ 2))) (poles (fun γ => n γ) (up (1 / 2 + x : ℝ)) * -I).re :=
    (hasSum_re ((h.sparse.summable_mul small_pole _).hasSum.mul_right (-I))).congr_fun fun γ => by
      simp [pole, up, normSq_apply]; left; ring
  set r : ℝ := (2 ^ (p - 1))⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by linarith))
  have h2 : Summable fun q : ℕ × ℝ => r ^ q.1 * (n q.2 * (2 ^ q.1 / ((2 ^ q.1) ^ 2 + q.2 ^ 2))) := by
    refine (summable_prod_of_nonneg fun q => by dsimp; positivity).2 ⟨fun k => (hs (2 ^ k)).summable.mul_left (r ^ k), ?_⟩
    refine (((summable_geometric_of_norm_lt_one hr).mul_left C).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (2 * d))).of_nonneg_of_le
      (fun k => by positivity) fun k => ?_
    dsimp only
    grw [tsum_mul_left, (hs _).tsum_eq, re_le_norm, hC]; exact le_of_eq (by ring)
  choose! k hk using fun (γ : ℝ) (h : 1 ≤ |γ|) => exists_nat_pow_near h one_lt_two
  refine ((h2.comp_injective (i := fun γ => (k γ, γ)) fun _ _ h => congrArg Prod.snd h).mul_left 5).of_norm_bounded_eventually ?_
  filter_upwards [(h.sparse.finite 1).eventually_cofinite_notMem] with γ hγ
  by_cases h0 : n γ = 0
  · simp [h0]
  have h1 : 1 ≤ |γ| := by contrapose! hγ; simp [hγ.le, h0]
  obtain ⟨h3, h4⟩ := hk γ h1
  have e : r ^ k γ = ((2 ^ k γ) ^ (p - 1))⁻¹ := by rw [inv_pow, Real.rpow_pow_comm zero_le_two]
  have hx : (0 : ℝ) < 2 ^ k γ := by positivity
  rw [pow_succ] at h4
  rw [Real.norm_of_nonneg (by positivity), Function.comp, e, ← sq_abs γ]
  dsimp only
  generalize (2 : ℝ) ^ k γ = x at *
  calc _ ≤ n γ / x ^ p := by gcongr
    _ = 5 * ((x ^ (p - 1))⁻¹ * (n γ * (x / (x ^ 2 + (x * 2) ^ 2)))) := by rw [Real.rpow_sub_one hx.ne']; field_simp; ring
    _ ≤ _ := by gcongr

theorem norm_elem_le (h1 : 1 ≤ p) (h2 : p ≤ 2) (γ : ℝ) (u : ℂ) :
    ‖elem γ u‖ ≤ Real.exp ((if γ = 0 then 1 else 4 / |γ| ^ p) * ‖u‖ ^ p) := by
  split_ifs with h0
  · have : ‖u‖ ≤ ‖u‖ ^ p + 1 := by
      rcases le_total ‖u‖ 1 with h | h
      · linarith [Real.rpow_nonneg (norm_nonneg u) p]
      · linarith [Real.self_le_rpow_of_one_le h h1]
    simpa [elem, lin, h0] using this.trans (Real.add_one_le_exp _)
  have e : ‖u / γ‖ = ‖u‖ / |γ| := by simp
  rw [show 4 / |γ| ^ p * ‖u‖ ^ p = 4 * ‖u / γ‖ ^ p by rw [e, Real.div_rpow (norm_nonneg _) (abs_nonneg _)]; ring]
  rcases le_total ‖u / γ‖ (1 / 2) with h | h
  · rw [← exp_logElem (lin_mem' ((div_lt_one (abs_pos.2 h0)).1 (by linarith)))]
    grw [norm_exp_le_exp_norm, norm_logElem_le h0 h]
    have := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (u / γ)) (by linarith) (by linarith) h2
    rw [Real.rpow_two] at this
    exact Real.exp_le_exp.2 (by linarith [sq_nonneg ‖u / γ‖])
  · rw [elem, lin, ite_eq_right h0, norm_mul]
    grw [norm_exp_le_exp_norm, norm_sub_le, norm_one, add_comm, Real.add_one_le_exp, ← Real.exp_add, ← two_mul,
      Real.self_le_rpow_of_one_le (x := 2 * ‖u / γ‖) (by linarith) h1, Real.mul_rpow zero_le_two (norm_nonneg _)]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two h2).trans (by norm_num)

theorem Formula.norm_product_le (h : Formula a d m fun γ => n γ) (h1 : 1 < p) (h2 : p ≤ 2) :
    ∃ K ≥ 0, ∀ u, ‖product (fun γ => n γ) u‖ ≤ Real.exp (K * ‖u‖ ^ p) := by
  have hs : Summable fun γ => n γ * if γ = 0 then 1 else 4 / |γ| ^ p :=
    ((h.summable h1).mul_left 4).congr_cofinite ((eventually_cofinite_ne 0).mono fun γ h => by simp [h]; ring)
  refine ⟨∑' γ, n γ * if γ = 0 then 1 else 4 / |γ| ^ p, by positivity, fun u => ?_⟩
  refine le_of_tendsto' (Sparse.multipliable (n := fun γ => n γ) h.sparse u).hasProd.norm fun s => ?_
  grw [← hs.sum_le_tsum s fun _ _ => by positivity]
  rw [Finset.sum_mul, Real.exp_sum]
  gcongr with γ
  simp only [zpow_natCast, norm_pow, mul_assoc, Real.exp_nat_mul]
  gcongr
  exact norm_elem_le h1.le h2 γ u

theorem rpow_le_add {K q : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) (h : p < q) : ∃ C, ∀ x ≥ (0 : ℝ), K * (x + 1) ^ p ≤ C + x ^ q := by
  obtain ⟨X, hX⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and ((tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop (K * 2 ^ p)))
  have h1 := (hX X le_rfl).1
  refine ⟨K * (X + 1) ^ p, fun x hx => ?_⟩
  rcases le_total x X with h | h
  · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · obtain ⟨h2, h3⟩ := hX x h
    refine le_add_of_nonneg_of_le (by positivity) ?_
    grw [show x + 1 ≤ 2 * x by linarith, Real.mul_rpow zero_le_two hx, ← mul_assoc, h3]
    rw [← Real.rpow_add (by linarith), sub_add_cancel]

def IsEntireOfOrderOne (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))

theorem Formula.orderOne (h : Formula a d m fun γ => n γ) (A B : ℂ) :
    IsEntireOfOrderOne fun s => product (fun γ => n γ) (up s) * exp (B * s + A) := by
  refine ⟨fun s => ((Sparse.analyticAt_product (n := fun γ => n γ) h.sparse (.inr fun _ => by positivity)).comp
    analyticAt_up).differentiableAt.fun_mul (by fun_prop), fun ε hε => ?_⟩
  obtain ⟨p, h1, h2⟩ := exists_between (lt_min (lt_add_of_pos_right 1 hε) one_lt_two)
  rw [lt_min_iff] at h2
  obtain ⟨K, hK, h⟩ := h.norm_product_le h1 h2.2.le
  obtain ⟨C, hC⟩ := rpow_le_add (K := K + ‖B‖) (by positivity) (by linarith) h2.1
  refine ⟨Real.exp (C + ‖A‖), fun s => ?_⟩
  have h3 : ‖up s‖ ≤ ‖s‖ + 1 := by
    rw [up, norm_mul, norm_neg, norm_I, one_mul]; exact norm_sub_le_of_le le_rfl (by norm_num)
  have h4 : ‖B * s‖ ≤ ‖B‖ * (‖s‖ + 1) ^ p :=
    norm_mul_le_of_le le_rfl (by linarith [Real.self_le_rpow_of_one_le (x := ‖s‖ + 1) (by simp) h1.le])
  grw [norm_mul, h, norm_exp_le_exp_norm, norm_add_le, h3, h4]
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [hC ‖s‖ (norm_nonneg s)]

end GaussianFoundations.Zeros.LFun
end
end

-- Zeros/EulerProduct/LFunction.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology Set Statement ComplexConjugate

theorem Formula.isLFunction {a : ℝ → ℂ} {d r N : ℕ} {n : ℝ → ℕ} {U : ℕ → Matrix (Fin d) (Fin d) ℂ} (h : Formula a d r fun t => n t)
    (euler : ∀ p : ℕ, p.Prime → N ≤ p → ∀ s : ℂ, 0 < s.re → factorAt a p s = (1 - (p : ℂ) ^ (-s) • U p).det⁻¹) :
    ∃ F, IsLFunction U N r F ∧ ∀ t : ℝ, analyticOrderAt F (1 / 2 + t * I) = n t := by
  obtain ⟨B, A, e⟩ := h.second
  have prod {u} := Sparse.product_eq_exp (n := fun t => n t) (u := u) h.sparse
  obtain ⟨entire, order⟩ := h.orderOne (-A) (-(B.im * I))
  let D (s : ℂ) := s ^ r * Real.exp B.re ^ s * factorAtInfinity a s * ∏ p ∈ N.primesBelow, factorAt a p s
  have eq : D = fun s => s ^ r * exp (B.re * s) * exp (arch k0 a s) * exp (∑ p ∈ N.primesBelow, loc (fun j => a (j * Real.log p)) p s) := by
    ext s; simp only [D, factorAtInfinity_eq, factorAt_eq, exp_sum]
    rw [cpow_def_of_ne_zero (by simp), ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have ne {s : ℂ} (p : 0 < s.re) : D s ≠ 0 := by simp [eq, ne_zero_of_re_pos p]
  have diff : DifferentiableOn ℂ D {s | 0 < s.re} := eq ▸ (DifferentiableOn.fun_mul (by fun_prop) h.differentiableOn_arch.cexp).fun_mul
    (DifferentiableOn.fun_sum fun p m => differentiableOn_loc (Nat.prime_of_mem_primesBelow m) fun _ _ => h.bound _).cexp
  refine ⟨fun s => product (fun t => n t) (up s) * exp (-(B.im * I) * s + -A) / D s, ⟨fun s l => ?_, entire.differentiableOn.div diff fun _ => ne,
    fun s p z => by_contra fun off => by simp [prod (up_im off), ne p] at z, a, _, exp (-A + conj A - B.im * I), _, h.measurable, h.bound,
    Real.exp_pos B.re, by simp [norm_exp], fun s p => (mul_div_cancel₀ _ (ne p)).symm, entire, order, fun s => ?_⟩, fun t => ?_⟩
  · have p := one_pos.trans l
    refine (congrArg (HasProd _ ·) ?_).mp ((hasProd_factorAt h.bound l N).congr_fun fun q => (euler q q.2.1 q.2.2 s p).symm)
    have := slitPlane_ne_zero (slit l).1
    have := slitPlane_ne_zero (slit l).2
    rw [show -(B.im * I) * s = B.re * s - B * s by linear_combination -s * re_add_im B]
    simp only [eq, prod (up_im' l), Int.cast_natCast, e s l, exp_add, exp_sub, exp_neg, exp_nat_mul, exp_log ‹s ≠ 0›, exp_log this, factorAt_eq,
      ← exp_sum, mul_pow]
    field_simp
  · rw [map_mul, conj_product, ← exp_conj, show conj (up (1 - conj s)) = up s by simp [up, map_ofNat]; ring, mul_left_comm, ← exp_add]
    congr 2; simp; ring
  · have p : 0 < (1 / 2 + t * I : ℂ).re := by simp
    have u : AnalyticAt ℂ (fun s => exp (-(B.im * I) * s + -A) / D s) (1 / 2 + t * I) :=
      .fun_div (by fun_prop) (diff.analyticAt ((isOpen_re 0).mem_nhds p)) (ne p)
    simp only [mul_div_assoc]
    refine (analyticOrderAt_mul ((Sparse.analyticAt_product (n := fun t => n t) h.sparse (.inr fun _ => by positivity)).comp analyticAt_up) u).trans ?_
    rw [u.analyticOrderAt_eq_zero.2 (div_ne_zero (exp_ne_zero _) (ne p)), add_zero,
      analyticOrderAt_comp_of_deriv_ne_zero analyticAt_up (by simp [(hasDerivAt_up _).deriv]), ← h.sparse.order_product]
    congr 1; unfold up; linear_combination -t * I_sq

end GaussianFoundations.Zeros.LFun
end
end

-- Motives/ArtinInduction/GeometricProgressions.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Induction
open Polynomial Set

def geom : ℂ →* ℕ → ℂ := MonoidHom.pi fun k => powMonoidHom (k + 1)

@[simp] theorem geom_apply (z k) : geom z k = z ^ (k + 1) := rfl

def sums : Subring (ℕ → ℂ) := .closure (MonoidHom.mrange geom)

theorem geom_mem (z) : geom z ∈ sums := Subring.subset_closure ⟨z, rfl⟩

theorem sums_induction {P : ∀ u, u ∈ sums → Prop} (gen : ∀ z, P (geom z) (geom_mem z))
    (sub : ∀ u v a b, P u a → P v b → P (u - v) (sub_mem a b)) {u} (m : u ∈ sums) : P u m := by
  let S : AddSubgroup (ℕ → ℂ) := .ofSub {u | ∃ m, P u m} ⟨_, _, gen 0⟩ fun u ⟨a, p⟩ v ⟨b, q⟩ => ⟨_, sub u v a b p q⟩
  have := Subring.mem_closure_iff.1 m
  rw [Submonoid.closure_eq] at this
  exact ((AddSubgroup.closure_le S).2 (range_subset_iff.2 fun z => ⟨_, gen z⟩) this).2

theorem powerSum_mem (s : Multiset ℂ) : (fun k => (s.map (· ^ (k + 1))).sum) ∈ sums := by
  induction s using Multiset.induction with
  | empty => exact sums.zero_mem
  | cons z s h => simp only [Multiset.map_cons, Multiset.sum_cons]; exact sums.add_mem (geom_mem z) h

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)

theorem trace_pow (k : ℕ) : (B ^ k).trace = (B.charpoly.roots.map (· ^ k)).sum := by
  simpa [← Matrix.toLin'_pow] using Zeros.LFun.trace_pow B.toLin' k

theorem det_aeval (p : ℂ[X]) : (aeval B p).det = (B.charpoly.roots.map p.eval).prod := by
  have card : B.charpoly.roots.card = Fintype.card ι := by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, B.charpoly_natDegree_eq_dim]
  induction IsAlgClosed.splits p using Submonoid.closure_induction with
  | one => simp
  | mul _ _ _ _ a b => simp [a, b]
  | mem _ h =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h
    · simp [Algebra.algebraMap_eq_smul_one, card]
    rw [show aeval B (X + C a) = -(Matrix.scalar ι (-a) - B) by rw [map_neg, map_add, aeval_X, aeval_C, neg_sub, sub_neg_eq_add]; rfl,
      Matrix.det_neg, ← Matrix.eval_charpoly, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic B.charpoly_monic, ← card,
      ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    simp

theorem trace_mem : (fun k => (B ^ (k + 1)).trace) ∈ sums := by simpa only [trace_pow] using powerSum_mem _

theorem det_mem : (fun k => (1 - B ^ (k + 1)).det) ∈ sums := by
  have (k : ℕ) : (1 - B ^ k).det = (B.charpoly.roots.map (1 - · ^ k)).prod := by
    convert det_aeval B (1 - X ^ k) <;> simp
  simp only [this]
  induction B.charpoly.roots using Multiset.induction with
  | empty => exact sums.one_mem
  | cons z s h => simp only [Multiset.map_cons, Multiset.prod_cons]; exact sums.mul_mem (sub_mem sums.one_mem (geom_mem z)) h
end

theorem exists_mean {u} (h : u ∈ sums) : ∃ (m : ℤ) (p : ℂ[X]), p.eval 1 ≠ 0 ∧ ∀ k, p.sum (fun j c => c * (u (j + k) - m)) = 0 := by
  let T : Module.End ℂ (ℕ → ℂ) := .funLeft ℂ ℂ (· + 1)
  have t (u k) : T u k = u (k + 1) := rfl
  have pow (j u k) : (T ^ j) u k = u (j + k) := by
    induction j generalizing u with
    | zero => simp
    | succ j h => simp [pow_succ, h, t, add_right_comm]
  suffices ∃ (m : ℤ) (p : ℂ[X]), p.eval 1 ≠ 0 ∧ aeval T p (u - m) = 0 from
    have ⟨m, p, n, e⟩ := this
    ⟨m, p, n, fun k => by simpa [aeval_endomorphism, Polynomial.sum, pow] using congrFun e k⟩
  induction h using sums_induction with
  | gen z =>
    obtain rfl | n := eq_or_ne 1 z
    · exact ⟨1, 1, by simp⟩
    · exact ⟨0, X - C z, by simpa [sub_eq_zero], by ext; simp [t, pow_succ']⟩
  | sub u v _ _ a b =>
    obtain ⟨⟨m, p, a, e⟩, n, q, b, f⟩ := And.intro a b
    refine ⟨m - n, p * q, by simp [a, b], ?_⟩
    rw [Int.cast_sub, sub_sub_sub_comm, map_sub]
    nth_rw 1 [mul_comm]
    simp only [map_mul, Module.End.mul_apply, e, f, map_zero, sub_zero]

theorem exists_retract : ∃ (r : ℂ → ℚ) (R : (ℕ → ℂ) →+ ℂ), r 1 = 1 ∧ ∀ c, ∀ u ∈ sums, R (c • u) = r c * u 0 := by
  obtain ⟨r, one⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℂ))
  have ind : LinearIndependent ℂ fun z : ℂˣ => geom z := by
    have := (((linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ ((powersHom ℂ).injective.comp Units.val_injective)).units_smul id).map'
      (LinearEquiv.funCongrLeft ℂ ℂ Multiplicative.ofAdd).toLinearMap (LinearEquiv.ker _)
    convert this
    ext; simp [pow_succ', Units.smul_def]
  obtain ⟨L, e⟩ := (Finsupp.linearCombination ℂ _).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ind)
  refine ⟨r, (Finsupp.lsum ℚ fun z : ℂˣ => r.smulRight (z : ℂ)).toAddMonoidHom.comp L.toAddMonoidHom, one, fun c u m => ?_⟩
  induction m using sums_induction with
  | sub u v _ _ a b => rw [smul_sub, map_sub, a, b, ← mul_sub]; rfl
  | gen z =>
    obtain rfl | n := eq_or_ne z 0
    · simp [show geom 0 = 0 by ext; simp]
    have := congr($e (.single (.mk0 z n) 1))
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, Units.val_mk0, one_smul] at this
    simp [this, Rat.smul_def]

variable {G : Type*} [Monoid G]

def Cyclic (φ : G → ℂ) : Prop := ∀ g, (fun k => φ (g ^ (k + 1))) ∈ sums

theorem Cyclic.mem_span {φ : G → ℂ} {s : Set (G → ℂ)} (c : Cyclic φ) (h : ∀ χ ∈ s, Cyclic χ) (m : φ ∈ Submodule.span ℂ s) :
    φ ∈ Submodule.span ℚ s := by
  obtain ⟨r, R, one, e⟩ := exists_retract
  obtain ⟨n, a, χ, f⟩ := Submodule.mem_span_set'.1 m
  refine Submodule.mem_span_set'.2 ⟨n, r ∘ a, χ, funext fun g => ?_⟩
  have : ∑ i, a i • (fun k => (χ i).1 (g ^ (k + 1))) = (1 : ℂ) • fun k => φ (g ^ (k + 1)) := by ext; simp [← f]
  have := congrArg R this
  rw [e _ _ (c g)] at this
  simpa [e _ _ (h _ (χ _).2 g), one, Rat.smul_def] using this

end GaussianFoundations.Motives.Induction
end
end

-- SlidingFunctions/Consequences/CompletedLFunction.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Complex Filter Topology Set Statement ComplexConjugate Zeros.LFun

theorem exists_completed {a : ℝ → ℂ} {d : ℝ} {r : ℕ} {n : ℝ → ℕ} (h : Formula a d r fun t => n t) (N : ℕ) : ∃ F : ℂ → ℂ,
    (∀ s : ℂ, 1 < s.re → HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => factorAt a p s) (F s / (s - 1) ^ r)) ∧
    DifferentiableOn ℂ F {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → F s = 0 → s.re = 1 / 2) ∧ (∀ t : ℝ, analyticOrderAt F (1 / 2 + t * I) = n t) ∧
    ∃ (Q : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), 0 < Q ∧ ‖ε‖ = 1 ∧
      (∀ s : ℂ, 0 < s.re → Λ s = s ^ r * Q ^ s * factorAtInfinity a s * (∏ p ∈ N.primesBelow, factorAt a p s) * F s) ∧
      IsEntireOfOrderOne Λ ∧ ∀ s, Λ s = ε * conj (Λ (1 - conj s)) := by
  obtain ⟨B, A, e⟩ := h.second
  have prod {u} := Sparse.product_eq_exp (n := fun t => n t) (u := u) h.sparse
  obtain ⟨entire, order⟩ := h.orderOne (-A) (-(B.im * I))
  let D (s : ℂ) := s ^ r * Real.exp B.re ^ s * factorAtInfinity a s * ∏ p ∈ N.primesBelow, factorAt a p s
  have eq : D = fun s => s ^ r * exp (B.re * s) * exp (arch k0 a s) * exp (∑ p ∈ N.primesBelow, loc (fun j => a (j * Real.log p)) p s) := by
    ext s; simp only [D, factorAtInfinity_eq, factorAt_eq, exp_sum]
    rw [cpow_def_of_ne_zero (by simp), ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  have ne {s : ℂ} (p : 0 < s.re) : D s ≠ 0 := by simp [eq, ne_zero_of_re_pos p]
  have diff : DifferentiableOn ℂ D {s | 0 < s.re} := eq ▸ (DifferentiableOn.fun_mul (by fun_prop) h.differentiableOn_arch.cexp).fun_mul
    (DifferentiableOn.fun_sum fun p m => differentiableOn_loc (Nat.prime_of_mem_primesBelow m) fun _ _ => h.bound _).cexp
  refine ⟨fun s => product (fun t => n t) (Zeros.LFun.up s) * exp (-(B.im * I) * s + -A) / D s, ?prod, entire.differentiableOn.div diff fun _ => ne,
    fun s p z => by_contra fun off => by simp [prod (up_im off), ne p] at z, fun t => ?order, _, exp (-A + conj A - B.im * I), _,
    Real.exp_pos B.re, by simp [norm_exp], fun s p => (mul_div_cancel₀ _ (ne p)).symm, ⟨entire, order⟩, fun s => ?reflect⟩
  case prod =>
    intro s l
    have p := one_pos.trans l
    refine (congrArg (HasProd _ ·) ?_).mp (hasProd_factorAt h.bound l N)
    have := slitPlane_ne_zero (slit l).1
    have := slitPlane_ne_zero (slit l).2
    dsimp only
    rw [show -(B.im * I) * s = B.re * s - B * s by linear_combination -s * re_add_im B]
    simp only [eq, prod (up_im' l), Int.cast_natCast, e s l, exp_add, exp_sub, exp_neg, exp_nat_mul, exp_log ‹s ≠ 0›, exp_log this, factorAt_eq,
      ← exp_sum, mul_pow]
    field_simp
  case reflect =>
    rw [map_mul, conj_product, ← exp_conj, show conj (Zeros.LFun.up (1 - conj s)) = Zeros.LFun.up s by simp [Zeros.LFun.up, map_ofNat]; ring, mul_left_comm, ← exp_add]
    congr 2; simp; ring
  case order =>
    have p : 0 < (1 / 2 + t * I : ℂ).re := by simp
    have u : AnalyticAt ℂ (fun s => exp (-(B.im * I) * s + -A) / D s) (1 / 2 + t * I) :=
      .fun_div (by fun_prop) (diff.analyticAt ((isOpen_re 0).mem_nhds p)) (ne p)
    simp only [mul_div_assoc]
    refine (analyticOrderAt_mul ((Sparse.analyticAt_product (n := fun t => n t) h.sparse (.inr fun _ => by positivity)).comp analyticAt_up) u).trans ?_
    rw [u.analyticOrderAt_eq_zero.2 (div_ne_zero (exp_ne_zero _) (ne p)), add_zero,
      analyticOrderAt_comp_of_deriv_ne_zero analyticAt_up (by simp [(hasDerivAt_up _).deriv]), ← h.sparse.order_product]
    congr 1; unfold Zeros.LFun.up; linear_combination -t * I_sq

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- Zeros/ExplicitFormula/FlatEnvelopes.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set

structure IsFlat (L : ℕ) (r : ℝ) (w : ℝ → ℝ) : Prop where
  continuous : Continuous w
  compact : HasCompactSupport w
  nonneg (x) : 0 ≤ w x
  integral : ∫ x, w x = r
  far {x : ℝ} : x < L → w x = 0
  slow {y : ℝ} : |y| ≤ L → L * ∫ x, |w (x - y) - w x| ≤ r

variable {L M : ℕ} {r s : ℝ} {w v : ℝ → ℝ}

theorem osc_ofReal_eq_integral_abs_sub (w : ℝ → ℝ) (y : ℝ) : osc (fun x => w x) y = ∫ x, |w (x - y) - w x| := by
  simp only [osc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

namespace IsFlat

theorem zero : IsFlat L 0 0 := ⟨continuous_const, .zero, by simp, by simp, by simp, by simp⟩

variable (h : IsFlat L r w)
include h

theorem integrable : Integrable w := h.continuous.integrable_of_hasCompactSupport h.compact
theorem integrable_abs_translate_sub (y : ℝ) : Integrable fun x => |w (x - y) - w x| := ((h.integrable.comp_sub_right y).sub h.integrable).abs
theorem mass_nonneg : 0 ≤ r := h.integral ▸ integral_nonneg h.nonneg

theorem integral_abs_translate_sub_le (y : ℝ) : ∫ x, |w (x - y) - w x| ≤ r + r := by
  refine (integral_mono (h.integrable_abs_translate_sub y) ((h.integrable.comp_sub_right y).add h.integrable) fun x => ?_).trans_eq ?_
  · exact (abs_sub _ _).trans_eq (by simp [abs_of_nonneg (h.nonneg _)])
  · rw [integral_add' (h.integrable.comp_sub_right y) h.integrable, integral_sub_right_eq_self, h.integral]

theorem mono (l : M ≤ L) : IsFlat M r w :=
  have l : (M : ℝ) ≤ L := mod_cast l
  ⟨h.1, h.2, h.3, h.4, fun k => h.far (k.trans_le l), fun k => le_trans (by gcongr) (h.slow (k.trans l))⟩

theorem smul (p : 0 ≤ s) : IsFlat L (s * r) (s • w) := by
  refine ⟨h.1.const_smul s, h.2.mul_left (f := fun _ => s), fun x => mul_nonneg p (h.3 x), by simp [integral_const_mul, h.4],
    fun k => by simp [h.far k], fun k => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg p, integral_const_mul]
  nlinarith [h.slow k]

theorem add (k : IsFlat L s v) : IsFlat L (r + s) (w + v) := by
  refine ⟨h.1.add k.1, h.2.add k.2, fun x => add_nonneg (h.3 x) (k.3 x), by rw [integral_add' h.integrable k.integrable, h.4, k.4],
    fun l => by simp [h.far l, k.far l], fun {y} l => le_trans ?_ (add_le_add (h.slow l) (k.slow l))⟩
  rw [← mul_add, ← integral_add (h.integrable_abs_translate_sub y) (k.integrable_abs_translate_sub y)]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((h.integrable_abs_translate_sub y).add (k.integrable_abs_translate_sub y)) (.of_forall fun x => ?_)) L.cast_nonneg
  simpa only [Pi.add_apply, add_sub_add_comm] using abs_add_le _ _

theorem eq_zero (e : r = 0) : w = 0 := funext fun _ => by_contra fun n =>
  (h.1.integral_pos_of_hasCompactSupport_nonneg_nonzero h.2 h.3 n).ne' (h.4.trans e)

end IsFlat

theorem exists_isFlat (L : ℕ) : ∃ w, IsFlat L 1 w := by
  let b : ContDiffBump (3 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have t := (((continuous_osc_of_integrable (b.integrable_normed (μ := volume)).ofReal).tendsto 0).const_mul (L : ℝ)).eventually_lt_const
    (u := 1) (by simp [osc])
  obtain ⟨δ, p, t⟩ := Metric.eventually_nhds_iff.1 t
  obtain ⟨c, q, l⟩ := exists_pos_mul_lt (lt_min p one_pos) (L : ℝ)
  rw [lt_min_iff] at l
  have := b.continuous_normed (μ := volume)
  refine ⟨fun x => c * b.normed volume (c * x), by fun_prop, (b.hasCompactSupport_normed.comp_homeomorph (.mulLeft₀ c q.ne')).mul_left,
    fun x => mul_nonneg q.le (b.nonneg_normed _), (integral_scale _ q).trans b.integral_normed, fun {x} h => ?_, fun {y} h => ?_⟩
  · rw [b.normed_def, b.zero_of_le_dist (x := c * x) (show 2 ≤ |c * x - 3| from le_abs.2 (.inr (by nlinarith)))]; simp
  refine le_of_eq_of_le ?_ (@t (c * y) (by simp [abs_of_pos q]; nlinarith)).le
  erw [osc_ofReal_eq_integral_abs_sub, ← integral_scale (fun x => |b.normed volume (x - c * y) - b.normed volume x|) q]
  simp [← mul_sub, abs_of_pos q]

def flat : Filter (ℝ → ℝ) := ⨅ L, 𝓟 {w | IsFlat L 1 w}

theorem flat_basis : flat.HasBasis (fun _ => True) fun L => {w | IsFlat L 1 w} :=
  hasBasis_iInf_principal (Antitone.directed_ge fun _ _ l _ h => IsFlat.mono h l)

instance : flat.NeBot := flat_basis.neBot_iff.2 fun _ => exists_isFlat _
instance : flat.IsCountablyGenerated := flat_basis.isCountablyGenerated

theorem eventually_flat (L : ℕ) : ∀ᶠ w in flat, IsFlat L 1 w := flat_basis.mem_of_mem trivial

theorem tendsto_flat (y : ℝ) : Tendsto (fun w : ℝ → ℝ => ∫ x, |w (x - y) - w x|) flat (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a h => .of_forall fun w => h.trans_le (by positivity), fun ε p => ?_⟩
  obtain ⟨L, l⟩ := exists_nat_gt (max |y| (1 / ε))
  rw [max_lt_iff, div_lt_iff₀ p] at l
  exact (eventually_flat L).mono fun w h => lt_of_mul_lt_mul_left ((h.slow l.1.le).trans_lt l.2) L.cast_nonneg

def far : Ultrafilter (ℝ → ℝ) := .of flat

theorem far_le : far ≤ flat := Ultrafilter.of_le _

def steps (s : ℝ) : ℕ → Filter (ℝ → ℝ)
  | 0 => pure 0
  | k + 1 => (steps s k).bind fun w => map (w + s • ·) far

def long : Filter (ℝ → ℝ) := atTop.bind fun k : ℕ => steps (k : ℝ)⁻¹ k

theorem eventually_steps {P : (ℝ → ℝ) → Prop} {k} : (∀ᶠ w in steps s (k + 1), P w) ↔ ∀ᶠ w in steps s k, ∀ᶠ v in far, P (w + s • v) := .rfl

instance (k) : (steps s k).NeBot := by
  induction k with
  | zero => exact pure_neBot
  | succ k _ => exact ⟨fun h => by simpa using eventually_steps.1 (eventually_false_iff_eq_bot.2 h) |>.exists.choose_spec.exists⟩

instance : long.NeBot := ⟨fun h => by simpa using eventually_bind.1 (eventually_false_iff_eq_bot.2 h) |>.exists.choose_spec.exists⟩

theorem steps_flat (p : 0 ≤ s) (L k : ℕ) : ∀ᶠ w in steps s k, IsFlat L (k * s) w := by
  induction k with
  | zero => simpa [steps] using IsFlat.zero
  | succ k h =>
    refine eventually_steps.2 (h.mono fun w h => ((eventually_flat L).filter_mono far_le).mono fun v k => ?_)
    simpa [add_mul] using h.add (k.smul p)

theorem long_le : long ≤ flat := flat_basis.ge_iff.2 fun L _ => eventually_bind.2 <| (eventually_ne_atTop 0).mono fun k n => by
  simpa [n] using steps_flat (inv_nonneg.2 k.cast_nonneg) L k

theorem eventually_long {G : (ℝ → ℝ) → ℝ} {a b C ε : ℝ} (p : 0 < ε)
    (h : ∀ δ > 0, ∃ L, ∀ r w, IsFlat L r w → r ≤ 1 → ∀ s > 0, ∀ᶠ v in far, G (w + s • v) ≤ G w + s * (a + r * b + δ) + s ^ 2 * C) :
    ∀ᶠ w in long, G w ≤ G 0 + a + b / 2 + ε := by
  obtain ⟨L, h⟩ := h _ (half_pos p)
  have main {s : ℝ} (q : 0 < s) (k : ℕ) (l : k * s ≤ 1) :
      ∀ᶠ w in steps s k, G w ≤ G 0 + k * s * (a + ε / 2 + k * s * b / 2 + s * (C - b / 2)) := by
    induction k with
    | zero => simp [steps]
    | succ k ih =>
      push_cast at l ⊢
      refine eventually_steps.2 ?_
      filter_upwards [ih (by linarith), steps_flat q.le L k] with w g f
      exact (h _ w f (by linarith) s q).mono fun v _ => by linarith
  refine eventually_bind.2 ?_
  filter_upwards [eventually_gt_atTop 0, ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (C - b / 2)).eventually_lt_const
    (u := ε / 2) (by simpa)] with k q l
  have e : (k : ℝ) * (k : ℝ)⁻¹ = 1 := by field_simp
  exact (main (by positivity) k e.le).mono fun w g => by rw [e] at g; linarith

end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/ExplicitFormula/DiscreteSpectrum.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Function Set
open scoped FourierTransform

structure IsContinuousCompactSupport {X : Type*} [TopologicalSpace X] (a : X → ℂ) : Prop where
  continuous : Continuous a
  compact : HasCompactSupport a

section
variable {X : Type*} [TopologicalSpace X] {a b : X → ℂ}

theorem IsContinuousCompactSupport.zero : IsContinuousCompactSupport (0 : X → ℂ) := ⟨continuous_const, .zero⟩
theorem IsContinuousCompactSupport.add (ha : IsContinuousCompactSupport a) (hb : IsContinuousCompactSupport b) : IsContinuousCompactSupport (a + b) := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
theorem IsContinuousCompactSupport.sub (ha : IsContinuousCompactSupport a) (hb : IsContinuousCompactSupport b) : IsContinuousCompactSupport (a - b) := ⟨ha.1.sub hb.1, ha.2.sub hb.2⟩
theorem IsContinuousCompactSupport.smul (ha : IsContinuousCompactSupport a) (z : ℂ) : IsContinuousCompactSupport (z • a) := ⟨ha.1.const_smul z, ha.2.mul_left (f := fun _ => z)⟩

end

variable {a b g : ℝ → ℂ} {p : (ℝ → ℂ) → ℝ} {C M : ℝ} {Z : Set ℝ} {ι : Type*} {l : Filter ι} {φ : ι → ℝ → ℂ}

theorem IsContinuousCompactSupport.nice (ha : IsContinuousCompactSupport a) : Nice a :=
  ⟨ha.1, ha.1.integrable_of_hasCompactSupport ha.2, ha.1.bounded_above_of_compact_support ha.2⟩

protected theorem IsContinuousCompactSupport.lineConvolution (ha : IsContinuousCompactSupport a) (hb : IsContinuousCompactSupport b) : IsContinuousCompactSupport (lineConvolution a b) :=
  ⟨(ha.nice.lineConvolution hb.nice).1, ha.2.convolution (.mul ℂ ℂ) hb.2⟩

structure Semi (D : (ℝ → ℂ) → Prop) (p : (ℝ → ℂ) → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  nonneg {a : ℝ → ℂ} : D a → 0 ≤ p a
  le_l1 {a : ℝ → ℂ} : D a → p a ≤ C * l1 a
  add {a b : ℝ → ℂ} : D a → D b → p (a + b) ≤ p a + p b
  mul {a b : ℝ → ℂ} : D a → D b → p (lineConvolution a b) ≤ C * l1 a * p b

def sines : Submodule ℂ (ℝ → ℂ) := .span ℂ (range fun t x => ch (t * x))

theorem IsFlat.cc {L r w} (h : IsFlat L r w) (m : a ∈ sines) : IsContinuousCompactSupport fun x => w x * a x := by
  refine ⟨(Complex.continuous_ofReal.comp h.1).mul ?_, (h.2.comp_left (g := Complex.ofReal) rfl).mul_right⟩
  exact Submodule.span_induction (p := fun a _ => Continuous a) (by rintro _ ⟨t, rfl⟩; (have fRule := @continuous_character₃; fun_prop)) continuous_const
    (fun _ _ _ _ => .add) (fun c _ _ h => h.const_smul c) m

def Near (p : (ℝ → ℂ) → ℝ) (a : ℝ → ℂ) : Prop := ∀ δ > 0, ∃ F ∈ sines, ∀ᶠ w in flat, p (a - fun x => w x * F x) ≤ δ

theorem fourier_smul' (z : ℂ) (a : ℝ → ℂ) (t : ℝ) : 𝓕 (z • a) t = z * 𝓕 a t := by
  simp only [fourier_eq_integral_mul_ch, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem Nice.fourier_sub (ha : Nice a) (hb : Nice b) (t : ℝ) : 𝓕 (a - b) t = 𝓕 a t - 𝓕 b t := by
  have i {a} (h : Nice a) : Integrable fun y => a y * ch (-(t * y)) := h.2.mul_bdd (c := 1) (by (have fRule := @continuous_character₃; fun_prop)) (by simp)
  simp only [fourier_eq_integral_mul_ch, Pi.sub_apply, sub_mul, integral_sub (i ha) (i hb)]

theorem Nice.fourier_lineConvolution (ha : Nice a) (hb : Nice b) (t : ℝ) : 𝓕 (lineConvolution a b) t = 𝓕 a t * 𝓕 b t :=
  Real.fourier_mul_convolution_eq ha.2 hb.2 t

theorem IsFlat.fourier {L w} (h : IsFlat L 1 w) (t : ℝ) : 𝓕 (fun x => w x * ch (t * x)) t = 1 := by
  simp [fourier_eq_integral_mul_ch, mul_assoc, ← character_add₅, integral_complex_ofReal, h.integral]

theorem Nice.tendsto_flat (ha : Nice a) (t : ℝ) :
    Tendsto (fun w : ℝ → ℝ => l1 (lineConvolution a (fun x => w x * ch (t * x)) - 𝓕 a t • fun x => w x * ch (t * x))) flat (𝓝 0) := by
  have f := eventually_flat 0
  have lim := tendsto_integral_filter_of_dominated_convergence (F := fun (w : ℝ → ℝ) y => ‖a y‖ * osc (fun x => w x) y)
    (f := fun _ => 0) (fun y => ‖a y‖ * (1 + 1))
    (f.mono fun w h => (ha.1.norm.mul (continuous_osc_of_integrable h.integrable.ofReal)).aestronglyMeasurable)
    (f.mono fun w h => .of_forall fun y => by rw [osc_ofReal_eq_integral_abs_sub, Real.norm_of_nonneg (by positivity)]; grw [h.integral_abs_translate_sub_le])
    (ha.2.norm.mul_const _) (.of_forall fun y => by simpa [osc_ofReal_eq_integral_abs_sub] using (Formula.tendsto_flat y).const_mul ‖a y‖)
  rw [integral_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => l1_nonneg _) (f.mono fun w h => ?_) lim
  rw [fourier_eq_integral_mul_ch]
  refine (l1_lineConvolution_sub ha (h.cc (Submodule.subset_span ⟨t, rfl⟩)).nice (by (have fRule := @continuous_character₃; fun_prop)) (by simp)).trans_eq ?_
  congr 1; ext y; congr 2; ext x
  trans ‖ch (t * x) * ch (-(t * y)) * (w (x - y) - w x)‖
  · simp only [mul_sub, sub_eq_add_neg (t * x), character_add₅]; congr 1; ring
  · simp

section
variable (h : Semi Nice p C)
include h

theorem Semi.zero : p 0 = 0 := le_antisymm (by simpa using h.le_l1 IsContinuousCompactSupport.zero.nice) (h.nonneg IsContinuousCompactSupport.zero.nice)

theorem Semi.le_add (ha : Nice a) (hb : Nice b) : p a ≤ p b + p (a - b) := by simpa using h.add hb (ha.sub hb)

variable (out : ∀ t ∉ Z, ∃ a, Nice a ∧ 𝓕 a t = 1 ∧ ∀ b, Nice b → p (lineConvolution a b) ≤ 1 / 2 * p b)
include out

theorem Semi.null (hg : IsSmoothCompactSupport g) (hZ : ∀ t ∈ tsupport g, t ∉ Z) : p (𝓕⁻ g) = 0 := by
  refine le_antisymm (hg.partition (Q := fun g => p (𝓕⁻ g) ≤ 0) (by simp [h.zero]) (fun g g' w w' q q' => ?_)
    fun t ht => ?_) (h.nonneg hg.nice)
  · rw [w.inv_add w']; linarith [h.add w.nice w'.nice]
  have hC := h.pos
  obtain ⟨a, ha, a1, small⟩ := out t (hZ t ht)
  obtain ⟨B, hB⟩ := exists_narrow t
  obtain ⟨e, he, e1, -, close⟩ := hB a ha (1 / 4 / C) (by positivity)
  refine ⟨_, e1, fun g w sub => ?_⟩
  rw [a1, one_smul, l1_sub_comm, le_div_iff₀' hC] at close
  have eg : e * g = g := funext fun s => by
    by_cases h0 : g s = 0
    · simp [h0]
    · simp [show e s = 1 from sub (subset_tsupport _ h0)]
  have := h.mul (he.nice.sub (ha.lineConvolution he.nice)) w.nice
  rw [sub_lineConvolution he.nice (ha.lineConvolution he.nice) w.nice, lineConvolution_assoc ha he.nice w.nice, ← he.inv_mul w, eg] at this
  nlinarith [h.le_add w.nice (ha.lineConvolution w.nice), small _ w.nice, h.nonneg w.nice]

theorem Semi.single (hg : IsSmoothCompactSupport g) {t : ℝ} (hZ : ∀ s ∈ tsupport g, s ∈ Z → s = t) :
    ∃ K, ∀ a, Nice a → p (lineConvolution (𝓕⁻ g) a) ≤ K * ‖𝓕 a t‖ := by
  obtain ⟨B, hB⟩ := exists_narrow t
  have hC := h.pos
  have g0 := l1_nonneg (𝓕⁻ g)
  refine ⟨C * l1 (𝓕⁻ g) * B, fun a ha => ?_⟩
  have lim : Tendsto (fun ε => C * (l1 (𝓕⁻ g) * (‖𝓕 a t‖ * B + ε))) (𝓝 0) (𝓝 (C * l1 (𝓕⁻ g) * B * ‖𝓕 a t‖)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by ring)
  refine ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨e, he, e1, rfl, close⟩ := hB a ha ε hε
  have w := hg.sub (hg.mul he)
  have n : p (𝓕⁻ (g - g * e)) = 0 := h.null out w fun s hs hz => by
    obtain rfl := hZ s (tsupport_mul_subset_left (mul_one_sub g e ▸ hs)) hz
    exact notMem_tsupport_iff_eventuallyEq.2 (e1.mono fun x hx => by simp [hx]) hs
  have h1 := h.mul ha w.nice
  rw [n, mul_zero, lineConvolution_comm] at h1
  have h2 := h.add (w.nice.lineConvolution ha) ((hg.mul he).nice.lineConvolution ha)
  rw [← add_lineConvolution w.nice (hg.mul he).nice ha, ← w.inv_add (hg.mul he), sub_add_cancel, hg.inv_mul he,
    lineConvolution_assoc hg.nice he.nice ha, lineConvolution_comm (𝓕⁻ e)] at h2
  have ae := ha.lineConvolution he.nice
  have h3 := l1_add (he.nice.smul (𝓕 a t)) (ae.sub (he.nice.smul (𝓕 a t)))
  rw [add_sub_cancel, l1_smul] at h3
  grw [h2, h1, zero_add, h.le_l1 (hg.nice.lineConvolution ae), l1_lineConvolution hg.nice ae, h3, close]

theorem Semi.near_nice (hZ : ∀ t, ∀ᶠ s in 𝓝 t, s ∈ Z → s = t) (ha : Nice a) : Near p a := by
  have hC := h.pos
  have win {g} (hg : IsSmoothCompactSupport g) : Near p (lineConvolution (𝓕⁻ g) a) := by
    refine hg.partition (Q := fun g => Near p (lineConvolution (𝓕⁻ g) a)) (fun δ q => ⟨0, zero_mem _, .of_forall fun w => ?_⟩)
      (fun g g' k k' n n' δ q => ?_) fun t _ => ⟨_, hZ t, fun g k sub δ q => ?_⟩
    · refine le_of_eq_of_le (congrArg p ?_) (h.zero.trans_le q.le)
      ext; simp [lineConvolution]
    · obtain ⟨F, m, n⟩ := n _ (half_pos q)
      obtain ⟨F', m', n'⟩ := n' _ (half_pos q)
      refine ⟨_, add_mem m m', ?_⟩
      filter_upwards [n, n', eventually_flat 0] with w n n' f
      refine le_of_eq_of_le (congrArg p ?_) ((h.add ((k.nice.lineConvolution ha).sub (f.cc m).nice) ((k'.nice.lineConvolution ha).sub (f.cc m').nice)).trans (by linarith))
      rw [k.inv_add k', add_lineConvolution k.nice k'.nice ha]; ext; simp only [Pi.add_apply, Pi.sub_apply]; ring
    obtain ⟨K, hK⟩ := h.single out k sub
    have m : (fun x => ch (t * x)) ∈ sines := Submodule.subset_span ⟨t, rfl⟩
    have x := k.nice.lineConvolution ha
    refine ⟨_, sines.smul_mem (𝓕 (lineConvolution (𝓕⁻ g) a) t) m, ?_⟩
    filter_upwards [((x.tendsto_flat t).const_mul C).eventually_le_const (u := δ) (by simpa), eventually_flat 0] with w l f
    have e := (f.cc m).nice
    have u := ha.sub (ha.lineConvolution e)
    have v := (x.lineConvolution e).sub (e.smul (𝓕 (lineConvolution (𝓕⁻ g) a) t))
    have z := hK _ u
    rw [ha.fourier_sub (ha.lineConvolution e), ha.fourier_lineConvolution e, f.fourier, mul_one, sub_self, norm_zero] at z
    refine le_of_eq_of_le (congrArg p ?_) ((h.add (k.nice.lineConvolution u) v).trans (by linarith [h.le_l1 v]))
    rw [lineConvolution_sub ha (ha.lineConvolution e) k.nice, lineConvolution_assoc k.nice ha e]; ext; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  intro δ q
  obtain ⟨g, k, close⟩ := exists_wide ha (div_pos (half_pos q) hC)
  obtain ⟨F, m, n⟩ := win k _ (half_pos q)
  refine ⟨F, m, ?_⟩
  filter_upwards [n, eventually_flat 0] with w n f
  have x := k.nice.lineConvolution ha
  have := h.add (ha.sub x) (x.sub (f.cc m).nice)
  rw [sub_add_sub_cancel] at this
  linarith [h.le_l1 (ha.sub x), (le_div_iff₀' hC).1 close]

end

structure Approx (u : ℕ → ℝ → ℂ) (a : ℝ → ℂ) : Prop where
  nice : Nice a
  cc (n) : IsContinuousCompactSupport (u n)
  lim : Tendsto (fun n => l1 (a - u n)) atTop (𝓝 0)

theorem Nice.approx (ha : Nice a) : ∃ u, Approx u a := by
  choose u hs le hc _ using fun n : ℕ => ha.2.exists_hasCompactSupport_integral_sub_le (ε := 1 / (n + 1)) (by positivity)
  exact ⟨u, ha, fun n => ⟨hc n, hs n⟩, squeeze_zero (fun _ => l1_nonneg _) le tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem IsContinuousCompactSupport.approx (ha : IsContinuousCompactSupport a) : Approx (fun _ => a) a := ⟨ha.nice, fun _ => ha, by simp⟩

namespace Approx
variable {u v : ℕ → ℝ → ℂ}

theorem tendsto_l1 (h : Approx u a) : Tendsto (fun n => l1 (u n)) atTop (𝓝 (l1 a)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h.lim)
  have h1 := l1_add (h.cc n).nice (h.nice.sub (h.cc n).nice)
  have h2 := l1_add h.nice ((h.cc n).nice.sub h.nice)
  rw [add_sub_cancel] at h1 h2
  rw [l1_sub_comm] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem add (h : Approx u a) (h' : Approx v b) : Approx (fun n => u n + v n) (a + b) :=
  ⟨h.1.add h'.1, fun n => (h.2 n).add (h'.2 n), squeeze_zero (fun _ => l1_nonneg _)
    (fun n => add_sub_add_comm a b _ _ ▸ l1_add (h.1.sub (h.2 n).nice) (h'.1.sub (h'.2 n).nice))
    (by simpa using h.3.add h'.3)⟩

theorem mul (h : Approx u a) (h' : Approx v b) : Approx (fun n => lineConvolution (u n) (v n)) (lineConvolution a b) := by
  have lim := (h.3.mul_const (l1 b)).add (h.tendsto_l1.mul h'.3)
  simp only [zero_mul, mul_zero, add_zero] at lim
  refine ⟨h.1.lineConvolution h'.1, fun n => (h.2 n).lineConvolution (h'.2 n), squeeze_zero (fun _ => l1_nonneg _) (fun n => ?_) lim⟩
  have hu := (h.2 n).nice; have hv := (h'.2 n).nice
  grw [← l1_lineConvolution (h.1.sub hu) h'.1, ← l1_lineConvolution hu (h'.1.sub hv),
    ← l1_add ((h.1.sub hu).lineConvolution h'.1) (hu.lineConvolution (h'.1.sub hv)), sub_lineConvolution h.1 hu h'.1, lineConvolution_sub h'.1 hv hu,
    sub_add_sub_cancel]

end Approx

variable (h : Semi IsContinuousCompactSupport p C)
include h

theorem Semi.le_add_l1 (ha : IsContinuousCompactSupport a) (hb : IsContinuousCompactSupport b) : p a ≤ p b + C * l1 (a - b) := by
  grw [← h.le_l1 (ha.sub hb), ← h.add hb (ha.sub hb), add_sub_cancel]

theorem Semi.extend : ∃ q : (ℝ → ℂ) → ℝ, ∀ {u a}, Approx u a → Tendsto (fun n => p (u n)) atTop (𝓝 (q a)) := by
  refine ⟨fun a => ⨅ b : {b : ℝ → ℂ // IsContinuousCompactSupport b}, p b.1 + C * l1 (a - b.1), fun {u a} hu => ?_⟩
  have hC := h.pos
  have : Nonempty {b : ℝ → ℂ // IsContinuousCompactSupport b} := ⟨⟨0, .zero⟩⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using hu.lim.const_mul C))
  have low (b : {b : ℝ → ℂ // IsContinuousCompactSupport b}) : p (u n) - C * l1 (a - u n) ≤ p b.1 + C * l1 (a - b.1) := by
    have := l1_add ((hu.2 n).nice.sub hu.1) (hu.1.sub b.2.nice)
    rw [sub_add_sub_cancel, l1_sub_comm _ a] at this
    nlinarith [h.le_add_l1 (hu.2 n) b.2]
  have := ciInf_le ⟨_, forall_mem_range.2 low⟩ ⟨u n, hu.2 n⟩
  exact abs_sub_le_iff.2 ⟨by linarith [le_ciInf low], by linarith⟩

theorem Semi.near (hZ : ∀ t, ∀ᶠ s in 𝓝 t, s ∈ Z → s = t)
    (out : ∀ t ∉ Z, ∃ a : ℝ → ℂ, IsContinuousCompactSupport a ∧ 𝓕 a t = 1 ∧ ∀ b, IsContinuousCompactSupport b → p (lineConvolution a b) ≤ 1 / 2 * p b) (ha : IsContinuousCompactSupport a) : Near p a := by
  obtain ⟨q, lim⟩ := h.extend
  have hC := h.pos
  have eq {a} (ha : IsContinuousCompactSupport a) : p a = q a := tendsto_nhds_unique tendsto_const_nhds (lim ha.approx)
  have hq : Semi Nice q C := by
    refine ⟨hC, fun ha => ?_, fun ha => ?_, fun ha hb => ?_, fun ha hb => ?_⟩ <;> obtain ⟨u, hu⟩ := ha.approx
    · exact ge_of_tendsto' (lim hu) fun n => h.nonneg (hu.2 n)
    · exact le_of_tendsto_of_tendsto' (lim hu) (hu.tendsto_l1.const_mul C) fun n => h.le_l1 (hu.2 n)
    all_goals obtain ⟨v, hv⟩ := hb.approx
    · exact le_of_tendsto_of_tendsto' (lim (hu.add hv)) ((lim hu).add (lim hv)) fun n => h.add (hu.2 n) (hv.2 n)
    · exact le_of_tendsto_of_tendsto' (lim (hu.mul hv)) ((hu.tendsto_l1.const_mul C).mul (lim hv))
        fun n => h.mul (hu.2 n) (hv.2 n)
  have out (t) (ht : t ∉ Z) : ∃ a, Nice a ∧ 𝓕 a t = 1 ∧ ∀ b, Nice b → q (lineConvolution a b) ≤ 1 / 2 * q b := by
    obtain ⟨e, he, one, small⟩ := out t ht
    refine ⟨e, he.nice, one, fun b hb => ?_⟩
    obtain ⟨v, hv⟩ := hb.approx
    exact le_of_tendsto_of_tendsto' (lim (he.approx.mul hv)) ((lim hv).const_mul _) fun n => small _ (hv.2 n)
  intro δ hδ
  obtain ⟨F, m, n⟩ := hq.near_nice out hZ ha.nice δ hδ
  exact ⟨F, m, (n.and (eventually_flat 0)).mono fun w k => (eq (ha.sub (k.2.cc m))).trans_le k.1⟩

end GaussianFoundations.Zeros.Formula
end
end

-- Zeros/Binomial/RiemannSums.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Binom
open MeasureTheory Filter Topology Set Real
variable {u δ r V : ℝ}

abbrev HasLogShiftSum (f : ℝ → ℝ) (ξ s : ℝ) : Prop := HasSum (fun n : ℕ => f (ξ + log (n + 1))) s

def Lip (f : ℝ → ℝ) : Prop := ∃ K, LipschitzWith K f

theorem Lip.add {f g} (a : Lip f) (b : Lip g) : Lip fun ξ => f ξ + g ξ := ⟨_, a.choose_spec.add b.choose_spec⟩
theorem Lip.mul {f} (a : Lip f) (c : ℝ) : Lip fun ξ => c * f ξ := ⟨_, (lipschitzWith_smul c).comp a.choose_spec⟩
theorem Lip.continuous {f} (a : Lip f) : Continuous f := a.choose_spec.continuous

def saw (y : ℝ) : ℝ := Int.fract y * (1 - Int.fract y)

theorem sawtooth_nonneg (y) : 0 ≤ saw y := mul_nonneg (Int.fract_nonneg y) (sub_nonneg.2 (Int.fract_lt_one y).le)
theorem sawtooth_le_quarter (y) : saw y ≤ 1 / 4 := by unfold saw; nlinarith [sq_nonneg (Int.fract y - 1 / 2)]

theorem sawtooth_sub_le_abs_sub (y z) : saw y - saw z ≤ |y - z| := by
  have := sawtooth_nonneg z; have := le_abs_self (y - z); have := neg_le_abs (y - z)
  have := Int.floor_add_fract y; have := Int.floor_add_fract z
  have := Int.fract_nonneg y; have := Int.fract_nonneg z; have := Int.fract_lt_one y; have := Int.fract_lt_one z
  unfold saw at *
  rcases lt_trichotomy ⌊y⌋ ⌊z⌋ with h | h | h
  · have : (⌊y⌋ : ℝ) + 1 ≤ ⌊z⌋ := mod_cast h
    linarith [sq_nonneg (1 - Int.fract y)]
  · have : (⌊y⌋ : ℝ) = ⌊z⌋ := mod_cast h
    rcases le_total (Int.fract y) (Int.fract z) with l | l <;> nlinarith
  · have : (⌊z⌋ : ℝ) + 1 ≤ ⌊y⌋ := mod_cast h
    linarith [sq_nonneg (Int.fract y)]

theorem continuous_sawtooth : Continuous saw :=
  (LipschitzWith.of_le_add fun y z => sub_le_iff_le_add'.1 (sawtooth_sub_le_abs_sub y z)).continuous

def rem (u ξ : ℝ) : ℝ := exp ξ * saw (u / exp ξ) / 2

theorem abs_rem_le (u ξ) : |rem u ξ| ≤ exp ξ := by
  have := sawtooth_nonneg (u / exp ξ)
  rw [rem, abs_of_nonneg (by positivity)]; nlinarith [sawtooth_le_quarter (u / exp ξ), exp_pos ξ]

theorem abs_rem_sub_le (h : 0 ≤ u) (ξ η) : |rem u ξ - rem u η| ≤ u * |ξ - η| := by
  wlog l : η ≤ ξ
  · rw [abs_sub_comm, abs_sub_comm ξ]; exact this h _ _ (le_of_not_ge l)
  have m : u / exp ξ ≤ u / exp η := by gcongr
  have a := sawtooth_sub_le_abs_sub (u / exp ξ) (u / exp η); have b := sawtooth_sub_le_abs_sub (u / exp η) (u / exp ξ)
  rw [abs_sub_comm] at a; rw [abs_of_nonneg (sub_nonneg.2 m)] at a b
  have c : saw (u / exp ξ) ≤ u / exp ξ := by
    simpa [abs_div, abs_of_nonneg h, show saw 0 = 0 by simp [saw]] using sawtooth_sub_le_abs_sub (u / exp ξ) 0
  have d := mul_le_mul_of_nonneg_left (add_one_le_exp (η - ξ)) h
  have e : exp η * (u / exp η - u / exp ξ) = u - u * exp (η - ξ) := by rw [exp_sub]; field_simp
  have f : (exp ξ - exp η) * (u / exp ξ) = u - u * exp (η - ξ) := by rw [exp_sub]; field_simp
  have p := sub_nonneg.2 (exp_le_exp.2 l)
  have := mul_le_mul_of_nonneg_left a (exp_pos η).le; have := mul_le_mul_of_nonneg_left b (exp_pos η).le
  have := mul_le_mul_of_nonneg_left c p; have := mul_nonneg p (sawtooth_nonneg (u / exp ξ))
  rw [abs_of_nonneg (sub_nonneg.2 l), abs_le, rem, rem]; constructor <;> linarith

theorem hasLogShiftSum_poly (h : 0 ≤ u) (a b ξ : ℝ) : HasLogShiftSum (fun ξ => (a + b * exp ξ) * max (u - exp ξ) 0) ξ
    (let k : ℝ := ⌊u / exp ξ⌋; a * u * k + (b * u - a) * exp ξ * k * (k + 1) / 2 - b * exp ξ ^ 2 * k * (k + 1) * (2 * k + 1) / 6) := by
  have p : 0 ≤ u / exp ξ := by positivity
  have m (n : ℕ) : n < ⌊u / exp ξ⌋₊ ↔ exp ξ * (n + 1) ≤ u := by
    rw [← Nat.add_one_le_iff, Nat.le_floor_iff p, le_div_iff₀' (exp_pos _)]; simp
  simp only [HasLogShiftSum, exp_add, exp_log (Nat.cast_add_one_pos _), ← natCast_floor_eq_intCast_floor p]
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := .range ⌊u / exp ξ⌋₊) fun n hn => ?_ using 1
  · rw [Finset.sum_congr rfl fun n hn => by rw [max_eq_left (sub_nonneg.2 ((m n).1 (Finset.mem_range.1 hn)))]]
    induction ⌊u / exp ξ⌋₊ with
    | zero => simp
    | succ k e => rw [Finset.sum_range_succ, ← e]; push_cast; ring
  · rw [Finset.mem_range, m] at hn; rw [max_eq_right (by linarith), mul_zero]

theorem teeth_posPart_sub_exp (h : 0 ≤ u) (ξ) : HasLogShiftSum (fun ξ => max (u - exp ξ) 0) ξ (u ^ 2 / 2 / exp ξ - u / 2 + rem u ξ) := by
  convert hasLogShiftSum_poly h 1 0 ξ using 1
  · simp
  · simp only [rem, saw, ← Int.self_sub_floor]; field_simp; ring

theorem hasLogShiftSum_ramps {k u : ℝ → ℝ} {a b : ℝ} (ck : Continuous k) (cu : Continuous u) (l : a ≤ b) (p : ∀ v ∈ Ioc a b, 0 ≤ u v) :
    ∃ R, Lip R ∧ ∀ ξ, |R ξ| ≤ (∫ v in a..b, |k v|) * exp ξ ∧ HasLogShiftSum (fun ξ => ∫ v in a..b, k v * max (u v - exp ξ) 0) ξ
      ((∫ v in a..b, k v * (u v ^ 2 / 2 / exp ξ - u v / 2)) + R ξ) := by
  have i {f : ℝ → ℝ} (c : Continuous f) : IntervalIntegrable f volume a b := c.intervalIntegrable ..
  have c (ξ) : Continuous fun v => rem (u v) ξ := by unfold rem; (have fRule := @continuous_sawtooth; fun_prop)
  refine ⟨fun ξ => ∫ v in a..b, k v * rem (u v) ξ, ⟨_, .of_dist_le' (K := ∫ v in a..b, |k v| * u v) fun ξ η => ?_⟩, fun ξ => ⟨?_, ?_⟩⟩
  · rw [dist_eq_norm, ← intervalIntegral.integral_sub (i (by fun_prop)) (i (by fun_prop)), ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le l (.of_forall fun v m => ?_) (i (by fun_prop))
    rw [← mul_sub, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (abs_rem_sub_le (p v m) ..) (abs_nonneg _)
  · rw [← intervalIntegral.integral_mul_const, ← norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le l (.of_forall fun v m => ?_) (i (by fun_prop))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (abs_rem_le ..) (abs_nonneg _)
  · rw [← uIoc_of_le l] at p
    have := c ξ
    dsimp only; rw [← intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop))]
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun (n : ℕ) v => |k v| * max (u v - exp (ξ + log (n + 1))) 0)
      (fun _ => by fun_prop) (fun _ => .of_forall fun _ _ => by simp [abs_of_nonneg])
      (.of_forall fun v m => ((teeth_posPart_sub_exp (p v m) ξ).mul_left _).summable) ?_
      (.of_forall fun v m => by rw [← mul_add]; exact (teeth_posPart_sub_exp (p v m) ξ).mul_left _)
    exact (intervalIntegrable_congr fun v m => ((teeth_posPart_sub_exp (p v m) ξ).mul_left |k v|).tsum_eq).2 (i (by fun_prop))

theorem hasLogShiftSum_parabola (h : 0 < δ) : ∃ R, Lip R ∧ ∀ ξ, HasLogShiftSum (fun ξ => exp ξ * max (δ - exp ξ) 0) ξ (δ ^ 3 / 6 / exp ξ - R ξ) ∧
    R ξ ≤ δ * exp ξ / 6 ∧ (exp ξ ≤ δ → δ * exp ξ / 48 ≤ R ξ) := by
  obtain ⟨R, l, s⟩ := hasLogShiftSum_ramps (k := fun _ => 2) continuous_const continuous_id h.le fun _ m => m.1.le
  have t (ξ) : HasLogShiftSum (fun ξ => exp ξ * max (δ - exp ξ) 0) ξ (δ ^ 3 / 6 / exp ξ - (R ξ + -δ * rem δ ξ)) := by
    have e {x : ℝ} (p : 0 < x) : ∫ v in 0..δ, 2 * max (v - x) 0 = max (δ - x) 0 ^ 2 := by
      have z {b} (l : b ≤ x) : ∫ v in 0..b, 2 * max (v - x) 0 = 0 :=
        intervalIntegral.integral_zero_ae (.of_forall fun v m => by simp [m.2.trans (max_le p.le l)])
      rcases le_total δ x with l | l
      · rw [z l]; simp [l]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..), z le_rfl,
        intervalIntegral.integral_congr (g := fun v => 2 * (v - x)) fun v m => by simp [(uIcc_of_le l ▸ m).1]]
      simp [l]; ring
    convert ((teeth_posPart_sub_exp h.le ξ).mul_left δ).sub (s ξ).2 using 1
    · ext n; simp only [id, e (exp_pos _)]
      rcases le_total (δ - exp (ξ + log (n + 1))) 0 with l | l <;> simp only [max_eq_left, max_eq_right, l] <;> ring
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..)]
      simp; ring
  refine ⟨_, l.add (Lip.mul ⟨_, .of_dist_le' (abs_rem_sub_le h.le)⟩ (-δ)), fun ξ => ⟨t ξ, ?_⟩⟩
  have e := (t ξ).unique (by simpa using hasLogShiftSum_poly h.le 0 1 ξ)
  obtain ⟨y, rfl⟩ : ∃ y, δ = y * exp ξ := ⟨δ / exp ξ, by simp⟩
  replace e : R ξ + -(y * exp ξ) * rem (y * exp ξ) ξ = (⌊y⌋ * (1 - 3 * saw y) + Int.fract y ^ 3) * exp ξ * exp ξ / 6 := by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', mul_div_cancel_right₀ _ (exp_ne_zero _)] at e
    rw [← e, saw, ← Int.self_sub_floor]; field_simp; ring
  have := Int.floor_add_fract y; have f := Int.fract_nonneg y; have g := Int.fract_lt_one y
  rw [e]; refine ⟨?_, fun l => ?_⟩
  · have : (0 : ℝ) ≤ ⌊y⌋ := mod_cast Int.floor_nonneg.2 (pos_of_mul_pos_left h (exp_pos _).le).le
    gcongr; nlinarith [sawtooth_nonneg y, pow_le_of_le_one f g.le three_ne_zero]
  · have : (1 : ℝ) ≤ ⌊y⌋ := mod_cast Int.le_floor.2 (by simpa using (le_mul_iff_one_le_left (exp_pos _)).1 l)
    calc _ = y / 8 * exp ξ * exp ξ / 6 := by ring
      _ ≤ _ := by gcongr; nlinarith [sawtooth_le_quarter y, pow_nonneg f 3]

theorem hasLogShiftSum_smooth {A g k : ℝ → ℝ} (d : ∀ v, HasDerivAt A (exp v * g v) v) (d' : ∀ v, HasDerivAt g (k v) v) (c : Continuous k)
    (n : 0 ≤ A) (p : 0 ≤ r) (z : ∀ v, r ≤ |v| → A v = 0) :
    ∃ R, Lip R ∧ ∀ ξ, |R ξ| ≤ (∫ v in -r..r, |k v|) * exp ξ ∧ HasLogShiftSum A ξ ((∫ v in -r..r, exp v * A v) / exp ξ + R ξ) := by
  obtain ⟨R, l, s⟩ := hasLogShiftSum_ramps c continuous_exp (neg_le_self p) fun v _ => (exp_pos v).le
  have cA : Continuous A := continuous_iff_continuousAt.2 fun v => (d v).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.2 fun v => (d' v).continuousAt
  have z' (v) (h : r ≤ |v|) : g v = 0 := by
    simpa using IsLocalMin.hasDerivAt_eq_zero (.of_forall fun x => (z v h).trans_le (n x)) (d v)
  have r₁ := le_abs_self r; have r₂ : r ≤ |-r| := by simpa using r₁
  have e (ξ) : ∫ v in -r..r, k v * max (exp v - exp ξ) 0 = A ξ := by
    rw [integral_eq_of_hasDerivAt_off_countable (fun v => g v * max (exp v - exp ξ) 0 - A (max v ξ)) _ (countable_singleton ξ)
      (by fun_prop) (fun v m => ?_) (Continuous.intervalIntegrable (by fun_prop) ..)]
    · rw [z' _ r₁, z' _ r₂, z (max r ξ) (by simp [le_abs])]
      rcases le_total (-r) ξ with l | l
      · simp [l]
      · simp [l, z _ r₂, z ξ (by rw [le_abs]; right; linarith)]
    rcases Ne.lt_or_gt m.2 with l | l
    · refine ((hasDerivAt_const v (-A ξ)).congr_deriv (by simp [l.le])).congr_of_eventuallyEq ?_
      filter_upwards [eventually_le_nhds l] with x l using by simp [l]
    · refine ((((d' v).mul ((hasDerivAt_exp v).sub_const (exp ξ))).sub (d v)).congr_deriv (by simp [l.le]; ring)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ge_nhds l] with x l using by simp [l]
  refine ⟨R, l, fun ξ => ⟨(s ξ).1, ?_⟩⟩
  have t := (s ξ).2; simp only [e] at t
  convert t using 2
  rw [eq_comm, ← sub_eq_zero, ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ =>
      (((d' v).mul (((((hasDerivAt_exp v).pow 2).div_const 2).div_const (exp ξ)).sub ((hasDerivAt_exp v).div_const 2))).sub
        ((d v).mul (((hasDerivAt_exp v).div_const (exp ξ)).sub_const (1 / 2)))).congr_deriv (by simp; ring))
      (Continuous.intervalIntegrable (by fun_prop) ..)]
  simp [z _ r₁, z _ r₂, z' _ r₁, z' _ r₂]

end GaussianFoundations.Zeros.Binom
end
end

-- Motives/Readings/Values/FiniteSampleSpaces.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Function Finset
open scoped BigOperators
variable {Ω Ω' α β S : Type} {p q r : Ω → Prop} {f : Ω → α}

def pr (p : Ω → Prop) : ℝ := Nat.card {x // p x} / Nat.card Ω

def Uniform (f : Ω → α) : Prop := ∀ p : α → Prop, pr (fun x => p (f x)) = pr p

theorem prob_nonneg₇ (p : Ω → Prop) : 0 ≤ pr p := by unfold pr; positivity
theorem prob_congr₈ (h : ∀ x, p x ↔ q x) : pr p = pr q := congrArg pr (funext fun x => propext (h x))
@[simp] theorem prob_false₂ : pr (fun _ : Ω => False) = 0 := by simp [pr]
@[simp] theorem prob_single (a : Ω) : pr (· = a) = (Nat.card Ω : ℝ)⁻¹ := by simp [pr]

theorem prob_eq_expect₃ [Fintype Ω] (p : Ω → Prop) [DecidablePred p] : pr p = 𝔼 x, if p x then 1 else 0 := by
  simp [pr, expect_eq_sum_div_card, Fintype.card_subtype]

theorem Uniform.comp {g : α → β} (k : Uniform g) (h : Uniform f) : Uniform fun x => g (f x) := fun p => (h (p <| g ·)).trans (k p)
theorem Uniform.equiv (e : Ω ≃ α) : Uniform e := fun p => by rw [pr, pr, Nat.card_congr e, Nat.card_congr e.subtypeEquivOfSubtype]
theorem Uniform.fibre (h : Uniform f) (a) : pr (f · = a) = (Nat.card α : ℝ)⁻¹ := (h (· = a)).trans (prob_single a)

theorem Uniform.of_comp {g : α → β} (h : Uniform f) (k : Uniform fun x => g (f x)) : Uniform g := fun p => (h (p <| g ·)).symm.trans (k p)

theorem prob_prod₂ (p : Ω → Prop) (q : Ω' → Prop) : pr (fun x : Ω × Ω' => p x.1 ∧ q x.2) = pr p * pr q := by
  simp [pr, Nat.card_congr (Equiv.subtypeProdEquivProd (p := p) (q := q)), mul_div_mul_comm]

theorem prob_pi₃ [Fintype α] (p : α → Ω → Prop) : pr (fun x : α → Ω => ∀ i, p i (x i)) = ∏ i, pr (p i) := by
  simp [pr, Nat.card_congr (Equiv.subtypePiEquivPi (p := p)), Nat.card_pi]

variable [Finite Ω] [Finite Ω']

theorem prob_mono₈ (h : ∀ x, p x → q x) : pr p ≤ pr q := by
  unfold pr; gcongr; exact Nat.card_mono (Set.toFinite _) h

@[simp] theorem prob_true₃ [Nonempty Ω] : pr (fun _ : Ω => True) = 1 := by simp [pr, Nat.card_pos.ne']

theorem prob_pos₅ {x} (h : p x) : 0 < pr p :=
  have : Nonempty Ω := ⟨x⟩; have : Nonempty {x // p x} := ⟨x, h⟩; div_pos (mod_cast Nat.card_pos) (mod_cast Nat.card_pos)

theorem prob_and_add_prob_and_not (p q : Ω → Prop) : pr (fun x => p x ∧ q x) + pr (fun x => p x ∧ ¬q x) = pr p := by
  classical
  have := Fintype.ofFinite Ω
  simp only [prob_eq_expect₃, ← expect_add_distrib]; exact expect_congr rfl fun x _ => by grind

theorem prob_not₄ [Nonempty Ω] (p : Ω → Prop) : pr (¬p ·) = 1 - pr p := by simpa [eq_sub_iff_add_eq'] using prob_and_add_prob_and_not (fun _ => True) p

theorem prob_le_add₄ (h : ∀ x, p x → q x ∨ r x) : pr p ≤ pr q + pr r :=
  prob_and_add_prob_and_not p q ▸ add_le_add (prob_mono₈ (by grind)) (prob_mono₈ (by grind))

theorem sum_prob_fiber [Fintype α] (f : Ω → α) (p : Ω → Prop) : ∑ a, pr (fun x => p x ∧ f x = a) = pr p := by
  classical
  have := Fintype.ofFinite Ω
  simp only [prob_eq_expect₃, ← expect_sum_comm]; exact expect_congr rfl fun x _ => by by_cases h : p x <;> simp [h]

theorem prob_exists_le_sum [Fintype α] (p : α → Ω → Prop) : pr (fun x => ∃ a, p a x) ≤ ∑ a, pr (p a) := by
  simp only [pr, ← sum_div]; gcongr; rw [← Nat.cast_sum, ← Nat.card_sigma, Nat.cast_le]
  exact Nat.card_le_card_of_surjective (fun x => ⟨x.2, x.1, x.2.2⟩) fun ⟨x, a, h⟩ => ⟨⟨a, x, h⟩, rfl⟩

theorem fubini_pr_prod_eq_expect_pr [Fintype α] (p : α × Ω → Prop) : pr p = 𝔼 a, pr fun x => p (a, x) := by
  classical
  have := Fintype.ofFinite Ω
  simp only [prob_eq_expect₃, ← univ_product_univ, expect_product]

theorem markov_mul_pr_le_pr (p : Ω' × Ω → Prop) (c : ℝ) : c * pr (fun a => c < pr fun x => p (a, x)) ≤ pr p := by
  have := Fintype.ofFinite Ω'
  rw [fubini_pr_prod_eq_expect_pr p, prob_eq_expect₃, mul_expect]; gcongr; split_ifs with h <;> simp [prob_nonneg₇, le_of_lt, h]

theorem markov_pr_le_add_pr [Nonempty Ω] [Nonempty Ω'] (p : Ω' × Ω → Prop) {c : ℝ} (h : 0 ≤ c) : pr p ≤ c + pr fun a => c < pr fun x => p (a, x) := by
  have := Fintype.ofFinite Ω'
  rw [fubini_pr_prod_eq_expect_pr p, prob_eq_expect₃, ← sub_le_iff_le_add, ← expect_sub_distrib]
  refine expect_le univ_nonempty fun a _ => ?_
  split_ifs <;> linarith [prob_not₄ fun x => p (a, x), prob_nonneg₇ fun x => ¬p (a, x)]

namespace Uniform

theorem of_fibre [Finite α] (h : ∀ a, pr (f · = a) = (Nat.card α : ℝ)⁻¹) : Uniform f := fun p => by
  have := Fintype.ofFinite α
  rw [← sum_prob_fiber f, ← sum_prob_fiber id p]; refine sum_congr rfl fun a _ => ?_
  rw [prob_congr₈ (q := fun x => p a ∧ f x = a) (by grind), prob_congr₈ (Ω := α) (q := fun x => p a ∧ x = a) (by grind)]
  by_cases k : p a <;> simp [k, h]

theorem fst [Nonempty Ω'] : Uniform (Prod.fst : α × Ω' → α) := fun p => by simpa using prob_prod₂ p fun _ : Ω' => True
theorem snd [Nonempty Ω'] : Uniform (Prod.snd : Ω' × α → α) := fun p => by simpa using prob_prod₂ (fun _ : Ω' => True) p

theorem prod [Finite α] [Finite β] {g : Ω' → β} (h : Uniform f) (k : Uniform g) : Uniform fun x : Ω × Ω' => (f x.1, g x.2) :=
  of_fibre fun a => by simpa [Prod.ext_iff, h.fibre, k.fibre, mul_comm] using prob_prod₂ (f · = a.1) (g · = a.2)

theorem pi [Finite α] [Finite β] (h : Uniform f) : Uniform fun (x : β → Ω) i => f (x i) :=
  have := Fintype.ofFinite β
  of_fibre fun a => by simpa [funext_iff, h.fibre, Nat.card_fun] using prob_pi₃ fun i x => f x = a i

theorem restrict [Nonempty Ω] [Finite β] {e : α → β} (h : Injective e) : Uniform fun (x : β → Ω) i => x (e i) := by
  classical
  have a := fst.comp (equiv (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) fun _ => Ω))
  have b := (equiv ((Equiv.ofInjective e h).symm.arrowCongr (.refl Ω))).comp a
  exact b

theorem surjective [Finite α] {Ω : Type} {f : Ω → α} (h : Uniform f) : Surjective f := fun a => by
  by_contra! n; exact (prob_pos₅ (p := (· = a)) rfl).ne (by simp only [← h (· = a), n, prob_false₂])

end Uniform

theorem exists_coupling (c : Nat.card Ω = Nat.card Ω') (f : Ω → α) (g : Ω' → α) : ∃ e : Ω ≃ Ω', ∀ a x,
    (pr (f · = a) ≤ pr (g · = a) → f x = a → g (e x) = a) ∧ (pr (g · = a) ≤ pr (f · = a) → g (e x) = a → f x = a) := by
  classical
  have : Nonempty (Ω ≃ Ω') := Finite.card_eq.1 c
  obtain ⟨e, max⟩ := Finite.exists_max (α := Ω ≃ Ω') (β := ℕ) fun e => {x : Ω | f x = g (e x)}.ncard
  have key a x y (hx : f x = a ∧ ¬g (e x) = a) (hy : g (e y) = a ∧ ¬f y = a) : False := by
    have : {z | f z = g (e z)} ⊂ {z | f z = g (e (Equiv.swap x y z))} := by
      refine ⟨fun z (h : f z = g (e z)) => ?_, fun h => hx.2 ((@h x (by simp [hx.1, hy.1])).symm.trans hx.1)⟩
      rwa [Set.mem_ofPred_eq, Equiv.swap_apply_of_ne_of_ne] <;> rintro rfl; exacts [hx.2 (h ▸ hx.1), hy.2 (h ▸ hy.1)]
    exact (Set.ncard_lt_ncard this (Set.toFinite _)).not_ge (by simpa only [Equiv.trans_apply] using max ((Equiv.swap x y).trans e))
  refine ⟨e, fun a x => ?_⟩
  have u := prob_and_add_prob_and_not (f · = a) fun x => g (e x) = a
  have v := prob_and_add_prob_and_not (fun x => g (e x) = a) (f · = a)
  rw [Uniform.equiv e (g · = a), prob_congr₈ fun x => and_comm (b := f x = a)] at v
  constructor <;> intro l h <;> by_contra n
  · have : 0 < pr fun x => f x = a ∧ ¬g (e x) = a := prob_pos₅ (x := x) ⟨h, n⟩
    have : pr (fun x => g (e x) = a ∧ ¬f x = a) ≤ 0 := (prob_mono₈ fun y => key a x y ⟨h, n⟩).trans_eq prob_false₂
    linarith
  · have : 0 < pr fun x => g (e x) = a ∧ ¬f x = a := prob_pos₅ (x := x) ⟨h, n⟩
    have : pr (fun x => f x = a ∧ ¬g (e x) = a) ≤ 0 := (prob_mono₈ fun y k => key a y x k ⟨h, n⟩).trans_eq prob_false₂
    linarith

theorem Uniform.exists_equiv {g : Ω' → α} (h : Uniform f) (k : Uniform g) (c : Nat.card Ω = Nat.card Ω') : ∃ e : Ω ≃ Ω', ∀ x, g (e x) = f x :=
  (exists_coupling c f g).imp fun _ e x => (e _ x).1 (by rw [h.fibre, k.fibre]) rfl

theorem exists_rare [Finite S] [Nonempty Ω'] (c : Nat.card Ω = Nat.card (Ω' × S)) (o : S) (h : pr p ≤ (Nat.card S : ℝ)⁻¹) :
    ∃ e : Ω ≃ Ω' × S, ∀ x, p x → (e x).2 = o :=
  (exists_coupling c p (·.2 = o)).imp fun _ e x => by simpa using (e True x).1 (by simpa [Uniform.snd.fibre])

theorem exists_uniform [Nonempty Ω] [Finite α] {g : Ω → Ω'} {u : Ω' → α} (hf : Uniform f) (hg : Uniform g) (hu : Uniform u) (φ : Ω' → α) :
    ∃ ψ, Uniform ψ ∧ pr (fun x => f x ≠ ψ (g x)) ≤ 2 * pr fun x => f x ≠ φ (g x) := by
  have := Fintype.ofFinite α
  obtain ⟨e, h⟩ := exists_coupling rfl φ u
  have l : pr (fun x => f x = φ (g x)) ≤ pr fun x => φ x = u (e x) := by
    rw [← sum_prob_fiber f, ← sum_prob_fiber φ]; gcongr with a
    obtain l | l := le_total (pr (φ · = a)) (pr (u · = a))
    · rw [← hg]; exact prob_mono₈ fun x => by have := (h a (g x)).1 l; grind
    · refine (prob_mono₈ fun _ => And.right).trans (.trans ?_ (prob_mono₈ (p := fun x => u (e x) = a) fun x => by have := (h a x).2 l; grind))
      rw [hf.fibre, (hu.comp (.equiv e)).fibre]
  refine ⟨_, hu.comp (.equiv e), (prob_le_add₄ (q := fun x => f x ≠ φ (g x)) (r := fun x => φ (g x) ≠ u (e (g x))) (by grind)).trans ?_⟩
  rw [← hg] at l; simp only [Ne, prob_not₄]; linarith

end GaussianFoundations.Motives.Readings.Values
end
end

-- Motives/Readings/Values/TypicalRegisters.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Function Finset Filter Topology
open scoped BigOperators
variable {Ω α β : Type} [Fintype Ω] [Nonempty Ω] [Finite α] {ℓ : ℕ} {η δ : ℝ}

theorem large_numbers (h : Ω → ℝ) (pos : 0 < η) : Tendsto (fun m => pr fun x : Fin m → Ω => (𝔼 a, h a + η) * m < ∑ i, h (x i)) atTop (𝓝 0) := by
  obtain ⟨g, zero, e⟩ : ∃ g : Ω → ℝ, 𝔼 a, g a = 0 ∧ ∀ a, g a = h a - 𝔼 a, h a := ⟨_, by simp [expect_sub_distrib], fun _ => rfl⟩
  have var m c : 𝔼 x : Fin m → Ω, (c + ∑ i, g (x i)) ^ 2 = c ^ 2 + m * 𝔼 a, g a ^ 2 := by
    induction m generalizing c with
    | zero => simp
    | succ m ih =>
      rw [← Fintype.expect_equiv (Fin.consEquiv fun _ => Ω) (fun x => (c + g x.1 + ∑ i, g (x.2 i)) ^ 2) _ (by simp [Fin.sum_univ_succ, add_assoc]),
        ← univ_product_univ, expect_product]
      simp only [ih]; simp [add_sq, expect_add_distrib, ← mul_expect, zero]; ring
  refine squeeze_zero' (.of_forall fun _ => prob_nonneg₇ _) ?_ (tendsto_const_div_atTop_nhds_zero_nat ((𝔼 a, g a ^ 2) / η ^ 2))
  filter_upwards [eventually_gt_atTop 0] with m p
  rw [prob_eq_expect₃, show (𝔼 a, g a ^ 2) / η ^ 2 / m = (0 ^ 2 + m * 𝔼 a, g a ^ 2) / (η * m) ^ 2 by simp [field], ← var, expect_div]
  gcongr; split_ifs with l
  · rw [one_le_div (by positivity)]; gcongr; simp [e]; linarith
  · positivity

theorem exists_above [Finite β] (f : Ω → α) {u : Ω → β} (hu : Uniform u) (pos : 0 < η) : ∃ (r : Ω → β) (ψ : β → α), Uniform r ∧
    pr (fun x => f x ≠ ψ (r x)) ≤ pr (fun x => pr (f · = f x) < η) + (η * Nat.card β)⁻¹ := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  have : Nonempty β := .map u ‹_›
  have big : (0 : ℝ) < Nat.card β := mod_cast Nat.card_pos
  have total : ∑ a, pr (f · = a) = 1 := by simpa using sum_prob_fiber f fun _ => True
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (α := Σ a, Fin ⌊pr (f · = a) * Nat.card β⌋₊) (β := β) <| by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Nat.cast_le (α := ℝ), Nat.cast_sum]
    exact (sum_le_sum fun a _ => Nat.floor_le (mul_nonneg (prob_nonneg₇ _) big.le)).trans (by simp [← sum_mul, total])
  let ψ := extend i (·.1) fun _ => f (Classical.arbitrary Ω)
  have large a : pr (f · = a) ≤ pr (ψ · = a) + (Nat.card β : ℝ)⁻¹ := by
    rw [pr.eq_1 (ψ · = a), ← one_div, ← add_div, le_div_iff₀ big]; refine (Nat.lt_floor_add_one _).le.trans ?_; gcongr
    exact (Nat.card_fin _).ge.trans (Nat.card_le_card_of_injective (fun k => ⟨i ⟨a, k⟩, i.injective.extend_apply ..⟩) (by simp [Injective]))
  obtain ⟨e, h⟩ := exists_coupling rfl f fun x => ψ (u x)
  have v := hu.comp (.equiv e)
  refine ⟨_, ψ, v, (prob_le_add₄ (q := fun x => pr (f · = f x) < η) (r := fun x => η ≤ pr (f · = f x) ∧ f x ≠ ψ (u (e x)))
    fun x n => (lt_or_ge ..).imp_right (⟨·, n⟩)).trans (add_le_add le_rfl ?_)⟩
  rw [← sum_prob_fiber f, ← one_div, ← total, sum_div]; gcongr with a
  by_cases l : η ≤ pr (f · = a) ∧ pr (fun x => ψ (u x) = a) < pr (f · = a)
  · have s := prob_and_add_prob_and_not (f · = a) fun x => ψ (u (e x)) = a
    rw [prob_congr₈ fun x => and_iff_right_of_imp ((h a x).2 l.2.le), v (ψ · = a)] at s
    grw [← l.1, div_mul_cancel_left₀ pos.ne']
    exact (prob_mono₈ (q := fun x => f x = a ∧ ¬ψ (u (e x)) = a) fun x k => ⟨k.2, fun e => k.1.2 (k.2.trans e.symm)⟩).trans (by linarith [large a])
  · refine ((prob_mono₈ ?_).trans_eq prob_false₂).trans (div_nonneg (prob_nonneg₇ _) (by positivity))
    rintro x ⟨k, rfl⟩; exact l ⟨k.1, not_le.1 fun l => k.2 ((h _ x).1 l rfl).symm⟩

def entropy (ℓ : ℕ) (f : Ω → α) : ℝ := 𝔼 x, -Real.logb ℓ (pr (f · = f x))

omit [Finite α] in
theorem entropy_nonneg (two : 1 < ℓ) (f : Ω → α) : 0 ≤ entropy ℓ f :=
  expect_nonneg fun _ _ => neg_nonneg.2 (Real.logb_nonpos (mod_cast two) (prob_nonneg₇ _) ((prob_mono₈ fun _ _ => trivial).trans_eq prob_true₃))

theorem above (two : 1 < ℓ) {w} (c : Nat.card Ω = ℓ ^ w) (f : Ω → α) (pos : 0 < η) (p : 0 < δ) : ∀ᶠ m : ℕ in atTop,
    ∃ (b : ℕ) (r : (Fin m → Ω) → Fin b → Fin ℓ) (ψ : _ → Fin m → α), b ≤ (entropy ℓ f + η) * m ∧ Uniform r ∧
      pr (fun x => (fun i => f (x i)) ≠ ψ (r x)) ≤ δ := by
  have : NeZero ℓ := ⟨by lia⟩
  have real : (1 : ℝ) < ℓ := mod_cast two
  obtain ⟨j, small⟩ := exists_pow_lt_of_lt_one (half_pos p) (inv_lt_one_of_one_lt₀ real)
  filter_upwards [(large_numbers (fun x => -Real.logb ℓ (pr (f · = f x))) (half_pos pos)).eventually_le_const (half_pos p),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos pos)).eventually_ge_atTop (j + 1)] with m rare big
  rw [← entropy] at rare; set t := (entropy ℓ f + η / 2) * m
  have le : (⌈t⌉₊ + j : ℕ) ≤ (entropy ℓ f + η) * m := by
    have := entropy_nonneg two f; push_cast; unfold t; linarith [Nat.ceil_lt_add_one (a := (entropy ℓ f + η / 2) * m) (by positivity)]
  have size : Nat.card (Fin m → Ω) = ℓ ^ (w * m) := by rw [Nat.card_fun, c, Nat.card_fin, pow_mul]
  obtain l | l := le_total (w * m) (⌈t⌉₊ + j)
  · obtain ⟨e⟩ := (Finite.card_eq (β := Fin (w * m) → Fin ℓ)).1 (size.trans (by simp))
    exact ⟨_, e, fun y i => f (e.symm y i), (Nat.cast_le.2 l).trans le, .equiv e, by simp [p.le]⟩
  obtain ⟨k, l⟩ := exists_add_of_le l
  obtain ⟨e⟩ := (Finite.card_eq (β := (Fin (⌈t⌉₊ + j) → Fin ℓ) × (Fin k → Fin ℓ))).1 (size.trans (by simp [l, pow_add]))
  obtain ⟨r, ψ, u, h⟩ := exists_above (η := ℓ ^ (-t)) (fun (x : Fin m → Ω) i => f (x i)) (Uniform.fst.comp (.equiv e)) (by positivity)
  refine ⟨_, r, ψ, le, u, h.trans ((add_le_add ((prob_mono₈ fun x l => ?_).trans rare) (small.le.trans' ?_)).trans_eq (add_halves δ))⟩
  · rw [← Real.logb_lt_iff_lt_rpow real (prob_pos₅ (x := x) (by rfl))] at l; simp only [funext_iff] at l
    rwa [prob_pi₃ fun i y => f y = f (x i), Real.logb_prod _ _ fun i _ => (prob_pos₅ (p := (f · = f (x i))) rfl).ne', lt_neg, ← sum_neg_distrib] at l
  · rw [inv_pow]; gcongr
    simp only [Nat.card_fun, Nat.card_fin, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_add (one_pos.trans real)]
    exact Real.rpow_le_rpow_of_exponent_le real.le (by push_cast; linarith [Nat.le_ceil t])

end GaussianFoundations.Motives.Readings.Values
end
end

-- Motives/ArtinInduction/FreudenthalIdentity.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Induction
open InnerProductSpace
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (M N : V →L[ℝ] V)

def mat : (V →L[ℝ] V) ≃ₐ[ℝ] Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
  (Module.End.toContinuousLinearMap V).symm.trans (LinearMap.toMatrixAlgEquiv ((stdOrthonormalBasis ℝ V)).toBasis)

theorem mat_apply (i j) : mat M i j = ⟪(stdOrthonormalBasis ℝ V) i, M ((stdOrthonormalBasis ℝ V) j)⟫ :=
  (LinearMap.toMatrix_apply ((stdOrthonormalBasis ℝ V)).toBasis ((stdOrthonormalBasis ℝ V)).toBasis M.toLinearMap i j).trans (((stdOrthonormalBasis ℝ V)).repr_apply_apply _ i)

theorem det_mat : M.det = (mat M).det := (LinearMap.det_toMatrix ((stdOrthonormalBasis ℝ V)).toBasis M.toLinearMap).symm

theorem contDiff_det : ContDiff ℝ 1 fun M : V →L[ℝ] V => M.det := by
  simp only [det_mat, Matrix.det_apply', mat_apply]
  exact .sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => contDiff_const.inner ℝ (by fun_prop))

def detFDeriv : (V →L[ℝ] V) →L[ℝ] ℝ := fderiv ℝ ContinuousLinearMap.det M

theorem continuous_detDeriv : Continuous (detFDeriv (V := V)) := contDiff_det.continuous_fderiv one_ne_zero

theorem hasDerivAt_det {f : ℝ → V →L[ℝ] V} {N t} (h : HasDerivAt f N t) : HasDerivAt (fun t => (f t).det) (detFDeriv (f t) N) t :=
  (contDiff_det.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h

open Polynomial in
theorem detDeriv_mul : detFDeriv M (N * M) = M.det * ∑ i, ⟪(stdOrthonormalBasis ℝ V) i, N ((stdOrthonormalBasis ℝ V) i)⟫ := by
  have a := hasDerivAt_det ((((hasDerivAt_id (0 : ℝ)).smul_const N).const_add 1).mul_const M)
  have b := ((1 + (X : ℝ[X]) • (mat N).map C).det.hasDerivAt 0).const_mul M.det
  rw [Matrix.derivative_det_one_add_X_smul] at b
  simpa [Matrix.trace, mat_apply] using a.unique (b.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [det_mat, map_mul, Matrix.det_mul, ← coe_evalRingHom, RingHom.map_det]
    rw [mul_comm]
    congr 2
    rw [map_add, map_add, map_one, map_one, map_smul]
    ext; simp [-X_mul_C]))

omit [FiniteDimensional ℝ V] in
theorem inner_self_eq_zero_of_skew {N : V →L[ℝ] V} (h : ∀ X Y, ⟪N X, Y⟫ = -⟪X, N Y⟫) (X) : ⟪X, N X⟫ = 0 := by
  linarith [h X X, real_inner_comm X (N X)]

theorem det_ne_zero {M : V →L[ℝ] V} (h : ∀ X, M X = 0 → X = 0) : M.det ≠ 0 :=
  fun e => (LinearMap.bot_lt_ker_of_det_eq_zero e).ne' (LinearMap.ker_eq_bot'.2 h)

theorem det_one_sub_nonneg (h : ∀ X, ‖M X‖ ≤ ‖X‖) : 0 ≤ (1 - M).det := by
  by_contra! n
  obtain ⟨t, ⟨p, l⟩, e⟩ := intermediate_value_Ioo' zero_le_one (f := fun t : ℝ => (1 - t • M).det)
    (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn (a := 0) ⟨by simpa using n, by simp [det_mat]⟩
  refine det_ne_zero (fun X e => norm_le_zero_iff.1 ?_) e
  have : ‖X‖ = t * ‖M X‖ := by rw [← norm_smul_of_nonneg p.le]; exact congrArg _ (sub_eq_zero.1 e)
  nlinarith [h X]

theorem freudenthal_identity {T : Submodule ℝ V} {ι : Type*} [Fintype ι] (f : OrthonormalBasis ι ℝ T) (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (fix : ∀ X ∈ T, A X = X) (iso : ∀ X Y, ⟪A X, A Y⟫ = ⟪X, Y⟫) (h : ∀ X Y, B X (A Y) - B X Y = ⟪X, N Y⟫) (m : M = 1 - A * (1 - T.starProjection)) :
    M.det * ∑ i, B ((stdOrthonormalBasis ℝ V) i) ((stdOrthonormalBasis ℝ V) i) = M.det * ∑ j, B (f j) (f j) - detFDeriv M N := by
  obtain ⟨b, k⟩ : ∃ b : V →L[ℝ] V, ∀ X Y, ⟪X, b Y⟫ = B X Y :=
    ⟨continuousLinearMapOfBilin B.flip, fun X Y => by rw [real_inner_comm, continuousLinearMapOfBilin_apply]; rfl⟩
  have p (X) := fix _ (T.starProjection_apply_mem X)
  have q (X) : T.starProjection (A X) = T.starProjection X := by simp [f.starProjection_eq_sum_rankOne, ← iso _ X, fix]
  have : b * M = b * T.starProjection * M - N := ContinuousLinearMap.ext fun Y => ext_inner_left ℝ fun X => by
    simp [m, p, q, inner_sub_right, k, ← h, T.starProjection_eq_self_iff.2 (T.starProjection_apply_mem Y)]; ring
  have := congrArg (detFDeriv M) this
  rw [map_sub, detDeriv_mul, detDeriv_mul] at this
  simp only [← k, this]
  congr 2
  refine (LinearMap.trace_eq_sum_inner (b ∘L T.starProjection).toLinearMap _).symm.trans ?_
  simp only [f.starProjection_eq_sum_rankOne, ContinuousLinearMap.comp_finsetSum, comp_rankOne, ContinuousLinearMap.toLinearMap_sum, map_sum, trace_rankOne]

end GaussianFoundations.Motives.Induction
end
end

-- Motives/EllipticExample/Degree.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k]

theorem degree_add_lt' {a b : k[X]} {d} (ha : a.degree < d) (hb : b.degree < d) : (a + b).degree < d :=
  (degree_add_le _ _).trans_lt (max_lt ha hb)

theorem degree_mul_lt {a b c d : k[X]} (h : a.degree ≤ c.degree) (h' : b.degree < d.degree) (hc : c ≠ 0) :
    (a * b).degree < (c * d).degree := by
  rw [degree_mul, degree_mul]
  exact (add_le_add h le_rfl).trans_lt (WithBot.add_lt_add_left (by simpa) h')

theorem degree_C_mul_le' (c : k) (a : k[X]) : (C c * a).degree ≤ a.degree := by
  rw [C_mul']; exact degree_smul_le _ _

theorem exists_factor {a b c u v : k[X]} (hu : u ≠ 0) (h : IsCoprime u v) (e : a * v ^ 2 - b * u * v + c * u ^ 2 = 0) :
    ∃ r s, a = u * r ∧ b = u * s + v * r ∧ c = v * s := by
  obtain ⟨r, rfl⟩ : u ∣ a := (h.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨b * v - c * u, by linear_combination e⟩
  have e' : (b - v * r) * v = u * c := mul_left_cancel₀ hu (by linear_combination -e)
  obtain ⟨s, hs⟩ := h.dvd_of_dvd_mul_right ⟨c, e'⟩
  exact ⟨r, s, rfl, by linear_combination hs, mul_left_cancel₀ hu (by linear_combination v * hs - e')⟩

variable {W : Affine k}

variable (W) in
theorem exists_point [IsAlgClosed k] [W.IsElliptic] (x : k) : ∃ y, W.Nonsingular x y := by
  have : (X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).degree = 2 := by
    generalize W.a₁ * x + W.a₃ = a, x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = b
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ (this.trans_ne (by decide))
  refine ⟨y, equation_iff_nonsingular.1 ((equation_iff ..).2 ?_)⟩
  simp at hy
  linear_combination hy

variable [DecidableEq k] {φ ψ : Module.End ℤ W.Point} {u v : k[X]} {a b c : ℤ}

structure IsRep (φ : Module.End ℤ W.Point) (u v : k[X]) : Prop where
  lt : v.degree < u.degree
  eval {x y} (h : W.Nonsingular x y) : ∃ t ≠ 0, u.eval x = t * (φ (.some x y h)).xRep 0 ∧ v.eval x = t * (φ (.some x y h)).xRep 1

def HasDeg (φ : Module.End ℤ W.Point) (d : ℤ) : Prop := ∃ u v, IsRep φ u v ∧ u.natDegree = d

theorem IsRep.ne_zero (h : IsRep φ u v) : u ≠ 0 := ne_zero_of_degree_gt h.lt

theorem HasDeg.nonneg (h : HasDeg φ a) : 0 ≤ a := by
  obtain ⟨u, v, -, rfl⟩ := h; positivity

theorem HasDeg.congr (h : HasDeg φ a) (e : φ = ψ) (e' : a = b) : HasDeg ψ b := e ▸ e' ▸ h

theorem hasDeg_zero : HasDeg (0 : Module.End ℤ W.Point) 0 := ⟨1, 0, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem hasDeg_one : HasDeg (1 : Module.End ℤ W.Point) 1 := ⟨X, 1, ⟨by simp, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem HasDeg.eq_zero (h : HasDeg φ 0) : φ = 0 := by
  obtain ⟨u, v, h, hu⟩ := h
  obtain rfl : v = 0 := by
    by_contra hv
    have := natDegree_lt_natDegree hv h.lt
    omega
  ext (_ | ⟨x, y, hx⟩)
  · exact map_zero φ
  obtain ⟨t, ht, -, e⟩ := h.eval hx
  rcases hP : φ (.some x y hx) with _ | _
  · rfl
  · simp [hP, ht.symm] at e

theorem HasDeg.mul (hφ : HasDeg φ a) (hψ : HasDeg ψ b) : HasDeg (φ * ψ) (a * b) := by
  obtain ⟨u, v, hφ, rfl⟩ := hφ
  obtain ⟨r, s, hψ, rfl⟩ := hψ
  set d := u.natDegree
  have hr := hψ.ne_zero
  have hu : u.coeff d ≠ 0 := leadingCoeff_ne_zero.2 hφ.ne_zero
  have hv : v.coeff d = 0 := coeff_natDegree_eq_zero_of_degree_lt hφ.lt
  let low (w : k[X]) := ∑ i ∈ .range d, C (w.coeff i) * (r ^ i * s ^ (d - i))
  have hlow (w) : (low w).degree < (r ^ d).degree := by
    refine Finset.sum_induction _ (degree · < _) (fun _ _ => degree_add_lt') (degree_zero.trans_lt
      (Ne.bot_lt (degree_ne_bot.2 (pow_ne_zero _ hr)))) fun i hi => (degree_C_mul_le' _ _).trans_lt ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [show d - i = j + 1 by omega, hj, pow_succ, pow_succ, ← mul_assoc]
    refine degree_mul_lt ?_ hψ.lt (pow_ne_zero _ hr)
    simp only [pow_add, degree_mul, degree_pow]
    exact add_le_add le_rfl (nsmul_le_nsmul_right hψ.lt.le _)
  let H (w : k[X]) := low w + C (w.coeff d) * r ^ d
  have hH : (H u).degree = (r ^ d).degree := by
    rw [degree_add_eq_right_of_degree_lt] <;> rw [degree_C_mul hu]
    exact hlow u
  refine ⟨H u, H v, ⟨?_, fun {x y} h => ?_⟩, by simp [natDegree_eq_of_degree_eq hH]⟩
  · rw [hH]; simpa only [H, hv, C_0, zero_mul, add_zero] using hlow v
  obtain ⟨t, ht, e₁, e₂⟩ := hψ.eval h
  rw [show (φ * ψ) (.some x y h) = φ (ψ (.some x y h)) from rfl]
  generalize ψ (.some x y h) = Q at e₁ e₂
  rcases Q with _ | ⟨x', y', h'⟩ <;> simp [← Point.zero_def] at e₁ e₂
  · have (w : k[X]) : (low w).eval x = 0 := by
      rw [eval_finsetSum]
      exact Finset.sum_eq_zero fun i hi => by simp [e₂, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]
    exact ⟨u.coeff d * t ^ d, by simp [H, this, hu, hv, ht, e₁, ← Point.zero_def]⟩
  have (w : k[X]) (hw : w.natDegree ≤ d) : (H w).eval x = t ^ d * w.eval x' := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.sum_range_succ, mul_add, Finset.mul_sum, eval_add, eval_finsetSum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (by simp [e₁]; ring)
    rw [← pow_mul_pow_sub t (Finset.mem_range.1 hi).le]
    simp [e₁, e₂]; ring
  obtain ⟨t', ht', f₁, f₂⟩ := hφ.eval h'
  exact ⟨t ^ d * t', by simp [ht, ht'], by rw [this u le_rfl, f₁, mul_assoc],
    by rw [this v (natDegree_le_natDegree hφ.lt.le), f₂, mul_assoc]⟩

theorem sum_and_difference (P Q : W.Point) {t t' s m w : k} (ht : t ≠ 0) (ht' : t' ≠ 0) (hs : s = t * P.xRep 0 * (t' * Q.xRep 0))
    (hm : m = t * P.xRep 0 * (t' * Q.xRep 1) + t' * Q.xRep 0 * (t * P.xRep 1)) (hw : w = t * P.xRep 1 * (t' * Q.xRep 1)) :
    ∃ c ≠ 0, s * s - (W.b₄ * (s * w) + W.b₆ * (m * w) + W.b₈ * (w * w)) = c * ((P + Q).xRep 0 * (P - Q).xRep 0) ∧
      2 * (s * m) + W.b₂ * (s * w) + W.b₄ * (m * w) + W.b₆ * (w * w) =
        c * ((P + Q).xRep 0 * (P - Q).xRep 1 + (P + Q).xRep 1 * (P - Q).xRep 0) ∧
      m * m - 4 * (s * w) = c * ((P + Q).xRep 1 * (P - Q).xRep 1) := by
  obtain ⟨c, hc, e⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x Q
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  have e₂ := congrFun e 2
  simp [addSubMap, Point.sym2x_eq] at e₀ e₁ e₂
  subst hs hm hw
  exact ⟨(t * t') ^ 2 * c, by simp [ht, ht', hc], by linear_combination -(t * t') ^ 2 * e₀,
    by linear_combination -(t * t') ^ 2 * e₁, by linear_combination -(t * t') ^ 2 * e₂⟩

omit [DecidableEq k] in
theorem xRep_ne (P : W.Point) : P.xRep 0 ≠ 0 ∨ P.xRep 1 ≠ 0 := by cases P <;> simp [← Point.zero_def]

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.eval_ne (h : IsRep φ u v) (x : k) : u.eval x ≠ 0 ∨ v.eval x ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_point W x
  obtain ⟨t, ht, e₁, e₂⟩ := h.eval hy
  simpa [e₁, e₂, ht] using xRep_ne _

theorem IsRep.isCoprime (h : IsRep φ u v) : IsCoprime u v :=
  (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k u v).2 h.eval_ne

theorem HasDeg.add (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ - ψ) c) : HasDeg (φ + ψ) (2 * a + 2 * b - c) := by
  obtain ⟨u₁, v₁, h₁, rfl⟩ := hφ
  obtain ⟨u₂, v₂, h₂, rfl⟩ := hψ
  obtain ⟨u, v, h, rfl⟩ := h
  let s := u₁ * u₂
  let m := u₁ * v₂ + u₂ * v₁
  let w := v₁ * v₂
  let A := s * s - (C W.b₄ * (s * w) + C W.b₆ * (m * w) + C W.b₈ * (w * w))
  let B := C 2 * (s * m) + C W.b₂ * (s * w) + C W.b₄ * (m * w) + C W.b₆ * (w * w)
  let D := m * m - C 4 * (s * w)
  have key {x y} (hx : W.Nonsingular x y) : let R := ((φ + ψ) (.some x y hx)).xRep
      ∃ c ≠ 0, A.eval x = c * (R 0 * u.eval x) ∧ B.eval x = c * (R 0 * v.eval x + R 1 * u.eval x) ∧ D.eval x = c * (R 1 * v.eval x) := by
    obtain ⟨t₁, ht₁, e₁, f₁⟩ := h₁.eval hx
    obtain ⟨t₂, ht₂, e₂, f₂⟩ := h₂.eval hx
    obtain ⟨t, ht, e, f⟩ := h.eval hx
    obtain ⟨c, hc, hA, hB, hD⟩ := sum_and_difference (φ (.some x y hx)) (ψ (.some x y hx)) (s := s.eval x) (m := m.eval x)
      (w := w.eval x) ht₁ ht₂ (by simp [s, e₁, e₂]) (by simp [m, e₁, e₂, f₁, f₂]) (by simp [w, f₁, f₂])
    refine ⟨c / t, div_ne_zero hc ht, ?_⟩
    simp only [A, B, D, eval_add, eval_sub, eval_mul, eval_C, hA, hB, hD, e, f,
      show ∀ P, (φ - ψ) P = φ P - ψ P from fun _ => rfl, show ∀ P, (φ + ψ) P = φ P + ψ P from fun _ => rfl]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨u', v', hA, hB, hD⟩ := exists_factor (a := A) (b := B) (c := D) h.ne_zero h.isCoprime <| Polynomial.funext fun x => by
    obtain ⟨y, hx⟩ := exists_point W x
    obtain ⟨c, -, hA, hB, hD⟩ := key hx
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_zero, hA, hB, hD]
    ring
  have hs : s ≠ 0 := mul_ne_zero h₁.ne_zero h₂.ne_zero
  have hm : m.degree < s.degree := degree_add_lt' (degree_mul_lt le_rfl h₂.lt h₁.ne_zero)
    (by simpa only [mul_comm u₂ u₁] using degree_mul_lt le_rfl h₁.lt h₂.ne_zero)
  have hw : w.degree < s.degree := degree_mul_lt h₁.lt.le h₂.lt h₁.ne_zero
  have l {c} {a b : k[X]} (ha : a.degree ≤ s.degree) (hb : b.degree < s.degree) : (C c * (a * b)).degree < (s * s).degree :=
    (degree_C_mul_le' _ _).trans_lt (degree_mul_lt ha hb hs)
  have dA : (u * u').degree = (s * s).degree :=
    hA ▸ degree_sub_eq_left_of_degree_lt (degree_add_lt' (degree_add_lt' (l le_rfl hw) (l hm.le hw)) (l hw.le hw))
  have dB : B.degree < (s * s).degree :=
    degree_add_lt' (degree_add_lt' (degree_add_lt' (l le_rfl hm) (l le_rfl hw)) (l hm.le hw)) (l hw.le hw)
  have hu' : u' ≠ 0 := fun e => mul_ne_zero hs hs (degree_eq_bot.1 (by rw [← dA, e, mul_zero, degree_zero]))
  refine ⟨u', v', ⟨?_, fun {x y} hx => ?_⟩, ?_⟩
  · have : (u * v').degree < (u * u').degree := by
      rw [show u * v' = B + u' * -v by linear_combination -hB]
      exact degree_add_lt' (dA ▸ dB) (mul_comm u' u ▸ degree_mul_lt le_rfl (by simpa using h.lt) hu')
    rw [degree_mul, degree_mul] at this
    exact lt_of_add_lt_add_left this
  · obtain ⟨c, hc, eA, eB, eD⟩ := key hx
    rw [hA] at eA
    rw [hB] at eB
    rw [hD] at eD
    simp only [eval_add, eval_mul] at eA eB eD
    have := h.eval_ne x
    clear * - hc eA eB eD this
    exact ⟨c, hc, by grind, by grind⟩
  · have := natDegree_eq_of_degree_eq dA
    rw [natDegree_mul h.ne_zero hu', natDegree_mul hs hs, natDegree_mul h₁.ne_zero h₂.ne_zero] at this
    omega

theorem HasDeg.line (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (n : ℤ) :
    HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) := by
  suffices HasDeg (φ + n • ψ) (a + n * c + n ^ 2 * b) ∧ HasDeg (φ + (n + 1) • ψ) (a + (n + 1) * c + (n + 1) ^ 2 * b) from this.1
  induction n with
  | zero => simpa using ⟨hφ, h⟩
  | succ n ih => exact ⟨ih.2, (ih.2.add hψ (ih.1.congr (by module) rfl)).congr (by module) (by ring)⟩
  | pred n ih =>
    have : HasDeg (-ψ) b := by
      obtain ⟨u, v, h, e⟩ := hψ
      exact ⟨u, v, ⟨h.lt, fun hx => by simpa only [show ∀ P, (-ψ) P = -ψ P from fun _ => rfl, Point.xRep_neg] using h.eval hx⟩, e⟩
    exact ⟨(ih.1.add this (ih.2.congr (by module) rfl)).congr (by module) (by ring), ih.1.congr (by module) (by ring)⟩

theorem HasDeg.plane (hφ : HasDeg φ a) (hψ : HasDeg ψ b) (h : HasDeg (φ + ψ) (a + c + b)) (m n : ℤ) :
    HasDeg (m • φ + n • ψ) (m ^ 2 * a + m * n * c + n ^ 2 * b) := by
  have h₁ : HasDeg (m • φ) (m ^ 2 * a) := (hasDeg_zero.line (c := 0) hφ (by simpa) m).congr (zero_add _) (by ring)
  have h₂ := hψ.line (c := c) hφ (h.congr (add_comm _ _) (by ring)) m
  exact (h₁.line (c := m * c) hψ (h₂.congr (add_comm _ _) (by ring)) n).congr rfl (by ring)

theorem hasDeg_int (n : ℤ) : HasDeg (n : Module.End ℤ W.Point) (n ^ 2) := by
  simpa using hasDeg_zero.line (c := 0) (hasDeg_one (W := W)) (by simpa using hasDeg_one) n

theorem HasDeg.affine (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (m n : ℤ) :
    HasDeg (m • φ - n • 1) (m ^ 2 * b - m * n * a + n ^ 2) :=
  (hφ.plane (c := -a) (hasDeg_int (-1)) (h.congr (by simp [sub_eq_add_neg]) (by ring)) m n).congr (by simp [sub_eq_add_neg]) (by ring)

theorem HasDeg.sq_le (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) : a ^ 2 ≤ 4 * b := by
  linarith [(hφ.affine h 2 a).nonneg]

theorem HasDeg.quadratic (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) : ∃ j ≠ (0 : ℤ), j • (φ * φ - a • φ + b • 1) = 0 := by
  have H (m : ℤ) : HasDeg (φ * φ - a • φ + (m * (a - m)) • 1) ((b - m * (a - m)) ^ 2) := by
    refine ((hφ.affine h 1 m).mul (hφ.affine h 1 (a - m))).congr ?_ (by ring)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  obtain ⟨m, hm⟩ : ∃ m, m * (a - m) ≠ 0 := ⟨|a| + 1, mul_ne_zero (by positivity) (by grind)⟩
  have h₀ := H 0
  have h₁ := H m
  generalize m * (a - m) = j at hm h₁
  rw [zero_mul, zero_smul, add_zero] at h₀
  exact ⟨j, hm, ((h₀.plane (c := -2 * b * j) ((hasDeg_int j).congr (zsmul_one j).symm rfl) (h₁.congr rfl (by ring)) j b).congr
    (by module) (by ring)).eq_zero⟩

end GaussianFoundations.Motives.Example
end
end

-- Motives/EllipticExample/KernelSize.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine Filter

variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k} {φ : Module.End ℤ W.Point} {u v : k[X]} {x y c z : k}

theorem IsRep.root_iff (h : IsRep φ u v) (hx : W.Nonsingular x y) (hc : W.Nonsingular c z) :
    (u - C c * v).IsRoot x ↔ φ (.some x y hx) = .some c z hc ∨ φ (.some x y hx) = -.some c z hc := by
  obtain ⟨t, ht, e, f⟩ := h.eval hx
  rw [← Point.xRep_eq_xRep_iff, IsRoot, eval_sub, eval_C_mul, e, f]
  cases φ (.some x y hx) <;> simp [← Point.zero_def, ht, sub_eq_zero, mul_comm c]

theorem IsRep.degree_sub (h : IsRep φ u v) (c : k) : (u - C c * v).degree = u.degree :=
  degree_sub_eq_left_of_degree_lt ((degree_C_mul_le' _ _).trans_lt h.lt)

theorem IsRep.sub_ne_zero (h : IsRep φ u v) (c : k) : u - C c * v ≠ 0 := ne_zero_of_degree_gt (h.degree_sub c ▸ h.lt)

variable [IsAlgClosed k] [W.IsElliptic]

theorem IsRep.exists_preimage (h : IsRep φ u v) (hc : W.Nonsingular c z) (hx : (u - C c * v).IsRoot x) :
    ∃ P, φ P = .some c z hc ∧ P.xRep 0 = x := by
  obtain ⟨y, hy⟩ := exists_point W x
  rcases (h.root_iff hy hc).1 hx with e | e
  · exact ⟨_, e, by simp⟩
  · exact ⟨-.some x y hy, by rw [map_neg, e, neg_neg], by simp⟩

theorem IsRep.surjective (h : IsRep φ u v) (hu : 0 < u.natDegree) : Function.Surjective φ := by
  rintro (_ | ⟨c, z, hc⟩)
  · exact ⟨0, map_zero φ⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ ((h.degree_sub c).trans_ne (natDegree_pos_iff_degree_pos.1 hu).ne')
  exact (h.exists_preimage hc hx).imp fun _ => And.left

theorem IsRep.encard_ker (h : IsRep φ u v) (hu : 0 < u.natDegree) (h2 : (2 : k) ≠ 0) :
    ∀ᶠ c in cofinite, {P | φ P = 0}.encard = (u - C c * v).roots.toFinset.card := by
  have hg : W.Ψ₂Sq ≠ 0 := W.Ψ₂Sq_ne_zero fun e => mul_ne_zero h2 h2 (by linear_combination e)
  filter_upwards [(finite_setOf_isRoot hg).eventually_cofinite_notMem] with c hg
  obtain ⟨z, hc⟩ := exists_point W c
  have hQ : Point.some c z hc ≠ -.some c z hc := fun e =>
    hg (by simpa [Ψ₂Sq] using (den_duplication_eq_zero_iff hc.1).2 (Point.some.inj e).2)
  obtain ⟨R, hR⟩ := h.surjective hu (.some c z hc)
  have h0 : φ .zero ≠ .some c z hc := by rw [← Point.zero_def, map_zero]; exact (Point.some_ne_zero _).symm
  have : Set.BijOn (fun P : W.Point => P.xRep 0) {P | φ P = .some c z hc} (u - C c * v).roots.toFinset := by
    refine ⟨?_, ?_, fun x hx => h.exists_preimage hc (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx))⟩
    · rintro (_ | ⟨x, y, hx⟩) e
      · exact (h0 e).elim
      · exact Multiset.mem_toFinset.2 ((mem_roots (h.sub_ne_zero c)).2 (by simpa using (h.root_iff hx hc).2 (.inl e)))
    · rintro (_ | ⟨x, y, hx⟩) e (_ | ⟨x', y', hx'⟩) e' f <;> try first | exact (h0 e).elim | exact (h0 e').elim
      refine (Point.X_eq_iff.1 (by simpa using f)).resolve_right fun f => hQ ?_
      exact e.symm.trans (by rw [f, map_neg, e'])
  rw [← Set.encard_coe_eq_coe_finsetCard, ← this.image_eq, this.injOn.encard_image]
  exact Set.encard_congr ((Equiv.addRight R).subtypeEquiv fun P => by simp [hR])

theorem HasDeg.encard_le {d : ℕ} (h : HasDeg φ d) (hd : 0 < d) (h2 : (2 : k) ≠ 0) : {P | φ P = 0}.encard ≤ d := by
  obtain ⟨u, v, h, e⟩ := h
  obtain rfl := Nat.cast_injective e
  obtain ⟨c, hc⟩ := (h.encard_ker hd h2).exists
  rw [hc, Nat.cast_le, ← natDegree_eq_of_degree_eq (h.degree_sub c)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem IsRep.card_ker (h : IsRep φ u v) (h2 : (2 : k) ≠ 0) (hs : (u.natDegree : k) ≠ v.natDegree) :
    Nat.card {P | φ P = 0} = u.natDegree := by
  have hu : 0 < u.natDegree := by
    have := natDegree_le_natDegree h.lt.le
    have := ne_of_apply_ne _ hs
    omega
  have hw : wronskian u v ≠ 0 := fun e => by
    have (w : k[X]) (hw : derivative w = 0) : (w.natDegree : k) = 0 := by
      rcases hn : w.natDegree with _ | n
      · simp
      have h0 : w.coeff (n + 1) ≠ 0 := hn ▸ leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
      simpa [hw, h0] using (coeff_derivative w n).symm
    obtain ⟨e, f⟩ := h.isCoprime.wronskian_eq_zero_iff.1 e
    exact hs (by rw [this u e, this v f])
  obtain ⟨c, hc, hn⟩ := ((h.encard_ker hu h2).and
    ((finite_setOf_isRoot hw).image fun x => u.eval x / v.eval x).eventually_cofinite_notMem).exists
  rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_eq_of_degree_eq (h.degree_sub c)]
  refine nodup_roots ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_)
  by_contra! e
  simp [sub_eq_zero] at e
  have hv : v.eval x ≠ 0 := by have := h.eval_ne x; grind
  exact hn ⟨x, by simp [wronskian, e]; ring, by simp [e, hv]⟩

variable (W) in
theorem torsion [CharZero k] {n : ℕ} (hn : 0 < n) :
    (∀ P : W.Point, ∃ Q, n • Q = P) ∧ Nat.card {P : W.Point | n • P = 0} = n ^ 2 := by
  obtain ⟨u, v, h, e⟩ := hasDeg_int (W := W) n
  rw [Int.cast_natCast] at h
  have e : u.natDegree = n ^ 2 := mod_cast e
  have hu : 0 < u.natDegree := by rw [e]; positivity
  refine ⟨h.surjective hu, (h.card_ker two_ne_zero (Nat.cast_injective.ne (ne_of_gt ?_))).trans e⟩
  obtain rfl | hv := eq_or_ne v 0
  exacts [hu, natDegree_lt_natDegree hv h.lt]

end GaussianFoundations.Motives.Example
end
end

