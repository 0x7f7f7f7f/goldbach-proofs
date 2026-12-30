import Conjectures.Bsd.PortErStripZeroFree.L014
import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L026
import Conjectures.Bsd.PortErStripZeroFree.L027
import Conjectures.Bsd.PortErStripZeroFree.L038

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/Margin/PositivePrincipalFunctions.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology Set ComplexConjugate
open Complex (I)
open scoped Convolution

def zetaZeros : Set ℝ := {t | riemannZeta (1 / 2 + t * I) = 0}

structure IsBoundedOnHalfLine (φ : ℝ → ℝ) : Prop where
  measurable : Measurable φ
  bdd (x) : |φ x| ≤ 1
  zero (x) : x < 0 → φ x = 0

theorem IsBoundedOnHalfLine.integrable {φ} (h : IsBoundedOnHalfLine φ) {s ε : ℝ} (hs : ε < s) :
    Integrable fun x => |φ x| * Real.exp (-s * x + ε * |x|) := by
  have := h.measurable
  refine integrable_of_decay 1 (s - ε) (by linarith) (by fun_prop) fun x => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  rcases lt_or_ge x 0 with hx | hx
  · simp [h.zero x hx, Real.exp_nonneg]
  · rw [abs_of_nonneg hx]; gcongr; exacts [h.bdd x, by linarith]

theorem IsBoundedOnHalfLine.differentiableAt {φ} (h : IsBoundedOnHalfLine φ) {t : ℂ} (ht : 0 < t.im) : DifferentiableAt ℂ (ft φ) t :=
  differentiableAt_fourierTransform (ε := t.im / 4) (by positivity) h.measurable (h.integrable (by linarith))

def cubic (u : ℝ) : ℝ := u * (1 - u) * (2 * u - 1)

def seed (x : ℝ) : ℝ := if 0 ≤ x then cubic (Real.exp (-x)) else 0

def cubicSum (N u : ℝ) : ℝ := N * (N + 1) * u / 2 * (1 - N * u) * ((N + 1) * u - 1)

def comb (x : ℝ) : ℝ := cubicSum ⌊Real.exp x⌋₊ (Real.exp (-x))

theorem sum_cubic (N : ℕ) (u : ℝ) : ∑ n ∈ Finset.range N, cubic ((n + 1) * u) = cubicSum N u := by
  induction N with
  | zero => simp [cubicSum]
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [cubic, cubicSum]; push_cast; ring

theorem tsum_seed (x : ℝ) : ∑' n : ℕ, seed (x - Real.log (n + 1)) = comb x := by
  have key (n : ℕ) : 0 ≤ x - Real.log (n + 1) ↔ n ∈ Finset.range ⌊Real.exp x⌋₊ := by
    rw [sub_nonneg, Real.log_le_iff_le_exp (by positivity), Finset.mem_range, ← Nat.add_one_le_iff,
      Nat.le_floor_iff (Real.exp_nonneg _)]; simp
  simp only [seed, key]
  rw [tsum_eq_sum (s := .range ⌊Real.exp x⌋₊) fun n hn => by simp only [hn, ite_false], comb, ← sum_cubic]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [hn, ite_true]
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]

theorem isBoundedOnHalfLine_seed : IsBoundedOnHalfLine seed := by
  refine ⟨.ite measurableSet_Ici (by unfold cubic; fun_prop) measurable_const, fun x => ?_,
    fun x hx => by simp [seed, hx]⟩
  unfold seed cubic
  split_ifs with h
  · have := Real.exp_pos (-x)
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 h)
    rw [abs_mul, abs_mul]
    refine le_trans ?_ (by simp : (1 : ℝ) * 1 * 1 ≤ 1)
    gcongr <;> rw [abs_le] <;> constructor <;> linarith
  · simp

theorem comb_of_neg {x : ℝ} (h : x < 0) : comb x = 0 := by
  simp [comb, cubicSum, Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 h)]

theorem comb_bounds {x : ℝ} (h : 0 ≤ x) : 0 ≤ comb x ∧ comb x ≤ Real.exp (-x) ∧ comb x ≤ x := by
  have hu := Real.exp_pos (-x)
  have e : Real.exp x * Real.exp (-x) = 1 := by simp [← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_nonneg x)) hu.le
  have h2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (Real.exp x)).le hu.le
  have h3 : (1 : ℝ) ≤ ⌊Real.exp x⌋₊ := by simpa using h
  have h4 := Real.add_one_le_exp (-x)
  rw [e] at h1 h2
  unfold comb cubicSum
  generalize (⌊Real.exp x⌋₊ : ℝ) = N at *
  generalize Real.exp (-x) = u at *
  have a := sub_nonneg.2 h1
  have b := sub_nonneg.2 h2
  have c : u ≤ N * u := by nlinarith
  have key : N * (N + 1) * u / 2 * (1 - N * u) * ((N + 1) * u - 1) ≤ 1 - N * u := calc
    _ ≤ N * 2 / 2 * (1 - N * u) * u := by rw [mul_assoc N]; gcongr <;> linarith
    _ ≤ _ := by nlinarith
  exact ⟨by positivity, by linarith, by linarith⟩

set_option maxHeartbeats 1200000 in
theorem isBoundedOnHalfLine_comb : IsBoundedOnHalfLine comb := by
  refine ⟨?_, fun x => ?_, fun _ => comb_of_neg⟩
  · have hN : Measurable fun x => (⌊Real.exp x⌋₊ : ℝ) := measurable_from_nat.comp Real.measurable_exp.nat_floor
    have hu : Measurable fun x : ℝ => Real.exp (-x) := Real.measurable_exp.comp measurable_neg
    unfold comb cubicSum
    exact ((((hN.mul (hN.add measurable_const)).mul hu).div_const _).mul
      (measurable_const.sub (hN.mul hu))).mul (((hN.add measurable_const).mul hu).sub measurable_const)
  rcases lt_or_ge x 0 with h | h
  · simp [comb_of_neg h]
  · rw [abs_of_nonneg (comb_bounds h).1]; exact (comb_bounds h).2.1.trans (by simpa)

theorem fourier_comb_eq_zeta_mul {s : ℂ} (hs : 1 < s.re) : ft comb (s * I) = riemannZeta s * ft seed (s * I) := by
  let g (x : ℝ) := seed x * Complex.exp (s * I * x * I)
  have := isBoundedOnHalfLine_seed.measurable
  have hg : Integrable g := (isBoundedOnHalfLine_seed.integrable (s := s.re) (ε := 0) (by linarith)).mono' (by fun_prop)
    (.of_forall fun x => by simp [g, Complex.norm_exp])
  have e (n : ℕ) (x : ℝ) : seed (x - Real.log (n + 1)) * Complex.exp (s * I * x * I) =
      1 / (n + 1 : ℂ) ^ s * g (x - Real.log (n + 1)) := by
    simp only [g]
    rw [mul_left_comm, Complex.cpow_def_of_ne_zero n.cast_add_one_ne_zero, one_div, ← Complex.exp_neg,
      ← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_log (by positivity)]
    congr 2; push_cast; linear_combination s * Complex.log (n + 1) * Complex.I_sq
  have hs' : Summable fun n : ℕ => 1 / (n + 1 : ℂ) ^ s := by
    simpa using (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
  rw [ft]
  simp only [← tsum_seed, Complex.ofReal_tsum, ← tsum_mul_right, e]
  rw [← integral_tsum_of_summable_integral_norm (fun n => (hg.comp_sub_right _).const_mul _)]
  · simp only [integral_const_mul, integral_sub_right_eq_self g, tsum_mul_right]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; rfl
  · simp only [norm_mul, integral_const_mul, integral_sub_right_eq_self fun x => ‖g x‖]
    exact hs'.norm.mul_right _

theorem fourier_comb_eq_zero_of_zeta_zero {s : ℂ} (hs : 0 < s.re) (h : riemannZeta s = 0) : ft comb (s * I) = 0 := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd {φ} (h : IsBoundedOnHalfLine φ) : DifferentiableOn ℂ (fun s => ft φ (s * I)) {s | 0 < s.re} := fun s hs =>
    ((h.differentiableAt (by simpa using hs)).comp s (differentiableAt_id.mul_const I)).differentiableWithinAt
  have hz {s : ℂ} (h : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    simp [riemannZeta₁, riemannZeta₀, h, mul_sub, sub_ne_zero.2 h]
  have s1 : s ≠ 1 := fun e => riemannZeta_one_ne_zero (e ▸ h)
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 2)
    (((differentiableOn_id.sub_const 1).mul (hd isBoundedOnHalfLine_comb)).analyticOnNhd ho)
    ((differentiable_riemannZeta₁.differentiableOn.mul (hd isBoundedOnHalfLine_seed)).analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) (by
      filter_upwards [(Complex.continuous_re.tendsto 2).eventually_const_lt (u := 1) (by simp)] with s hs
      simp [fourier_comb_eq_zeta_mul hs, hz (s := s) (by rintro rfl; simp at hs), mul_assoc]) hs
  simpa [hz s1, h, sub_ne_zero.2 s1] using this

def edge (x : ℝ) : ℝ := Real.exp (-x / 2) * comb x

theorem edge_of_neg {x : ℝ} (h : x < 0) : edge x = 0 := by simp [edge, comb_of_neg h]

theorem edge_nonneg (x : ℝ) : 0 ≤ edge x := by
  rcases lt_or_ge x 0 with h | h
  exacts [(edge_of_neg h).ge, mul_nonneg (Real.exp_nonneg _) (comb_bounds h).1]

theorem edge_le_self {x : ℝ} (h : 0 ≤ x) : edge x ≤ x :=
  (mul_le_of_le_one_left (comb_bounds h).1 (Real.exp_le_one_iff.2 (by linarith))).trans (comb_bounds h).2.2

theorem edge_le (x : ℝ) : edge x * Real.exp |x| ≤ Real.exp (-(1 / 2) * |x|) := by
  rcases lt_or_ge x 0 with h | h
  · simp [edge_of_neg h, Real.exp_nonneg]
  calc _ ≤ Real.exp (-x / 2) * Real.exp (-x) * Real.exp |x| := by unfold edge; gcongr; exact (comb_bounds h).2.1
    _ = _ := by simp only [← Real.exp_add, abs_of_nonneg h]; congr 1; ring

theorem le_edge {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 4) : x / 8 ≤ edge x := by
  have e : Real.exp x * Real.exp (-x) = 1 := by simp [← Real.exp_add]
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.add_one_le_exp x
  have h3 := Real.add_one_le_exp (-x / 2)
  have h4 : 3 / 4 * x ≤ 1 - Real.exp (-x) := by nlinarith
  have h5 : 0 ≤ 1 - Real.exp (-x) := by linarith
  have : ⌊Real.exp x⌋₊ = 1 := (Nat.floor_eq_iff (Real.exp_nonneg _)).2 ⟨by simpa, by push_cast; nlinarith⟩
  calc x / 8 ≤ 7 / 8 * (3 / 4 * (3 / 4 * x) * (1 / 2)) := by linarith
    _ ≤ Real.exp (-x / 2) * (Real.exp (-x) * (1 - Real.exp (-x)) * (2 * Real.exp (-x) - 1)) := by gcongr <;> linarith
    _ = _ := by simp only [edge, comb, cubicSum, this]; ring

set_option maxHeartbeats 1200000 in
theorem principal_edge : Principal zetaZeros edge := by
  have := isBoundedOnHalfLine_comb.measurable
  refine ⟨integrable_of_decay 1 (1 / 2) (by norm_num) (by unfold edge; fun_prop) fun x => ?_, fun {t} ht => ?_⟩
  · rw [Real.norm_of_nonneg (edge_nonneg x), one_mul]
    exact (le_mul_of_one_le_right (edge_nonneg x) (by simp)).trans (edge_le x)
  · rw [← map_eq_zero (starRingEnd ℂ), ← fourier_neg_eq_conj, ← fourier_comb_eq_zero_of_zeta_zero (by simp) ht]
    unfold ft edge
    congr 1; ext x
    push_cast
    rw [mul_comm _ (comb x : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2; linear_combination -(1 / 2 + t * I) * x * Complex.I_sq

theorem zero_notMem_zetaZeros : 0 ∉ zetaZeros := fun h => by
  have h0 : ∫ x, edge x = 0 := by simpa [fourierTransform_zero] using principal_edge.2 h
  refine h0.not_gt ((integral_pos_iff_support_of_nonneg edge_nonneg principal_edge.1).2 ?_)
  exact (by simp : 0 < volume (Ioc (0 : ℝ) (1 / 4))).trans_le (measure_mono fun x hx =>
    (lt_of_lt_of_le (by linarith [hx.1]) (le_edge hx.1.le hx.2)).ne')

theorem exists_right_majorant : ∃ C > 0, ∀ w, Weight w → ∃ a, Principal zetaZeros a ∧ ∀ x,
    min 1 (max x 0) * w x ≤ a x ∧ a x ≤ C * (min 1 (max x 0) * w x) := by
  let A := ∫ x : ℝ, Real.exp (-(1 / 2) * |x|)
  have hA : 0 ≤ A := by positivity
  have le1 (x : ℝ) : edge x * Real.exp |x| ≤ 1 := (edge_le x).trans (by simp)
  refine ⟨2000 * (A + 4), by positivity, fun w hw => ?_⟩
  let v := (Ici 0).indicator w
  have hv : Integrable v := hw.1.indicator measurableSet_Ici
  refine ⟨_, ((principal_edge.const_mul (w 0)).add (principal_edge.convolution hv)).const_mul 2000, fun x => ?_⟩
  let g (t : ℝ) := edge t * v (x - t)
  rw [show (edge ⋆ v) x = ∫ t, g t from rfl]
  have wx := hw.nonneg x
  have w0 := mul_nonneg (hw.nonneg 0) (edge_nonneg x)
  have hg : g = (Icc 0 x).indicator fun t => edge t * w (x - t) := by
    ext t
    rcases lt_or_ge t 0 with h | h
    · simp [g, edge_of_neg h, h]
    · simp [g, v, indicator, h]
  rcases lt_or_ge x 0 with hx | hx
  · simp [hg, hx, hx.le, edge_of_neg hx]
  have g0 (t) : 0 ≤ g t := hg ▸ indicator_nonneg (fun t _ => mul_nonneg (edge_nonneg t) (hw.nonneg _)) t
  have g1 (t) : edge t * w (x - t) ≤ edge t * Real.exp |t| * w x := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hw.le (x - t) x) (edge_nonneg t)
  have g2 (t) : g t ≤ w x * Real.exp (-(1 / 2) * |t|) := hg ▸
    indicator_apply_le' (fun _ => by nlinarith [g1 t, edge_le t]) fun _ => by positivity
  have gi : Integrable g := integrable_of_decay _ (1 / 2) (by norm_num) (principal_edge.1.1.mul (hv.comp_sub_left x).1)
    fun t => (Real.norm_of_nonneg (g0 t)).trans_le (g2 t)
  have ind {a b : ℝ} (c : ℝ) : Integrable ((Icc a b).indicator fun _ => c) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have i0 : 0 ≤ ∫ t, g t := integral_nonneg g0
  rw [max_eq_left hx]
  constructor
  · rcases le_total x (1 / 4) with h | h
    · have := hw.near (x := x) (y := 0) (by rw [abs_le]; constructor <;> linarith)
      rw [min_eq_right (by linarith)]; nlinarith [le_edge hx h, hw.nonneg 0]
    · have := integral_mono (ind (a := 1 / 8) (b := 1 / 4) (w x / 200)) gi fun t =>
        indicator_apply_le' (fun ⟨a, b⟩ => by
          have := hw.near (x := x) (y := x - t) (by rw [abs_le]; constructor <;> linarith)
          rw [hg, indicator_of_mem (mem_Icc.2 ⟨by linarith, by linarith⟩)]
          nlinarith [le_edge (by linarith) b, hw.nonneg (x - t)]) fun _ => g0 t
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at this
      nlinarith [min_le_left 1 x]
  · rcases le_total x 1 with h | h
    · have := integral_mono gi (ind (a := 0) (b := x) (w x)) fun t => hg ▸
        indicator_le_indicator (by nlinarith [g1 t, le1 t])
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hx, smul_eq_mul] at this
      have := mul_le_mul (hw.near (x := 0) (y := x) (by rw [abs_le]; constructor <;> linarith)) (edge_le_self hx)
        (edge_nonneg x) (by positivity)
      rw [min_eq_right h]; nlinarith [mul_nonneg hA (mul_nonneg hx wx)]
    · have : ∫ t, g t ≤ w x * A := (integral_mono gi ((integrable_decay (by norm_num)).const_mul _) g2).trans_eq
        (integral_const_mul ..)
      have := sub_self x ▸ g1 x
      rw [min_eq_left h]; nlinarith [le1 x]

theorem exists_majorant : ∃ C > 0, ∀ w, Weight w → ∀ y, ∃ a, Principal zetaZeros a ∧ ∀ x,
    min 1 |x - y| * w x ≤ a x ∧ a x ≤ C * (min 1 |x - y| * w x) := by
  obtain ⟨C, hC, h⟩ := exists_right_majorant
  refine ⟨C, hC, fun w hw y => ?_⟩
  obtain ⟨a, ha, A⟩ := h _ (hw.shift y)
  obtain ⟨b, hb, B⟩ := h _ (hw.shift y).reflect
  refine ⟨_, (ha.add hb.reflect).shift y, fun x => ?_⟩
  have A := A (x - y)
  have B := B (-(x - y))
  simp only [neg_neg, sub_add_cancel] at A B
  rw [show min 1 |x - y| = min 1 (max (x - y) 0) + min 1 (max (-(x - y)) 0) by grind]
  constructor <;> linarith [A.1, A.2, B.1, B.2]

end GaussianFoundations.Zeros.Margins
end
end

-- Zeros/Margin/Complement.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Margins
open MeasureTheory Filter Topology Set
open Complex (I)
open scoped ContDiff Convolution

variable {Γ : Set ℝ} {φ a b : ℝ → ℝ} {δ : ℝ}

theorem Sparse.exists_one (hΓ : Sparse Γ) :
    ∃ C ≥ 0, ∃ K, Principal Γ K ∧ (∀ x, |K x| * Real.exp |x| ≤ C) ∧ ∀ x, |x| ≤ 1 → |K x - 1| ≤ |x| := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, C0, b, hb, hp⟩ := hΓ.dense φ.contDiff φ.hasCompactSupport one_half_pos
  obtain ⟨D, hD⟩ := (φ.continuous.abs.mul continuous_abs.rexp).bddAbove_range_of_hasCompactSupport
    φ.hasCompactSupport.abs.mul_right
  have hD (x : ℝ) : |φ x| * Real.exp |x| ≤ |D| := (hD (mem_range_self x)).trans (le_abs_self D)
  have w0 : wt (1 / 2) C 0 ≤ 1 / 2 := by simp [wt]
  have b0 : 1 / 2 ≤ 1 - b 0 := by linarith [(abs_le.1 (hb 0).1).2]
  have k : |(1 - b 0)⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_nonneg (by linarith)]; exact inv_le_of_inv_le₀ two_pos (by linarith)
  refine ⟨2 * (|D| + (1 / 2 + C)), by positivity, _, hp.const_mul (1 - b 0)⁻¹, fun x => ?_, fun x hx => ?_⟩
  · rw [abs_mul, mul_assoc]; gcongr
    have : Real.exp |x| * wt (1 / 2) C x ≤ 1 / 2 + C := by
      rcases le_total x 0 with h | h
      · rw [abs_of_nonpos h, ← neg_one_mul, exp_mul_wt]; exact min_le_of_left_le (min_le_of_left_le (by simpa))
      · rw [(abs_of_nonneg h).trans (one_mul x).symm, exp_mul_wt]; exact min_le_of_right_le (by simp)
    nlinarith [hD x, abs_sub (φ x) (b x), (hb x).1, Real.exp_pos |x|]
  · have e : (1 - b 0)⁻¹ * (φ x - b x) - 1 = (1 - b 0)⁻¹ * -(b (0 + x) - b 0) := by
      have : 1 - b 0 ≠ 0 := by linarith
      rw [φ.one_of_mem_closedBall (by simpa), zero_add]; field_simp; ring
    rw [e, abs_mul, abs_neg]
    nlinarith [mul_le_mul k ((hb 0).2 x hx) (abs_nonneg _) zero_le_two, abs_nonneg x]

theorem Sparse.complement (hΓ : Sparse Γ) (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ y, ∃ a b : ℝ → ℝ, Principal zetaZeros a ∧ (Principal Γ fun x => φ x + b x) ∧
      ∀ x, |b x| ≤ a x ∧ a x ≤ min 1 |x - y| * wt δ C x := by
  obtain ⟨A, A0, hA⟩ := exists_majorant
  obtain ⟨B, B0, K, hK, K1, K2⟩ := hΓ.exists_one
  obtain ⟨d, d0, rfl⟩ : ∃ d > 0, (B + 6) * A * d = δ := ⟨δ / ((B + 6) * A), by positivity, by field_simp⟩
  obtain ⟨C, C0, b, hb, hp⟩ := hΓ.dense h hs d0
  refine ⟨(B + 6) * A * C, by positivity, fun y => ?_⟩
  simp only [wt_mul (by positivity : 0 ≤ (B + 6) * A)]
  have hw := weight_wt d0.le C0
  generalize wt d C = w at *
  obtain ⟨a, ha, H⟩ := hA w hw y
  refine ⟨_, fun x => b y * K (x - y) - b x, ha.const_mul (B + 6), ?_, fun x => ⟨?_, by nlinarith [(H x).2]⟩⟩
  · convert hp.add ((hK.shift y).const_mul (b y)) using 2; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H x).1 (by positivity))
  have wx := hw.nonneg x
  rcases le_total |x - y| 1 with h | h
  · have h1 := (hb y).2 _ h
    rw [add_sub_cancel] at h1
    have h2 := mul_le_mul (hb y).1 (K2 _ h) (abs_nonneg _) (hw.nonneg y)
    have h3 := mul_le_mul_of_nonneg_left (hw.near (abs_sub_comm x y ▸ h)) (abs_nonneg (x - y))
    have h4 := abs_sub (b y * (K (x - y) - 1)) (b x - b y)
    rw [abs_mul, mul_sub_one, sub_sub_sub_cancel_right] at h4
    rw [min_eq_right h]; linarith [mul_nonneg B0 (mul_nonneg (abs_nonneg (x - y)) wx)]
  · have h1 := mul_le_mul_of_nonneg_right ((hb y).1.trans (hw.le y x)) (abs_nonneg (K (x - y)))
    have h4 := abs_sub (b y * K (x - y)) (b x)
    rw [abs_mul] at h4; rw [abs_sub_comm y] at h1
    rw [min_eq_left h]; linarith [mul_le_mul_of_nonneg_right (K1 (x - y)) wx, (hb x).1]

def bump (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨1 / (n + 1) / 2, 1 / (n + 1), by positivity, half_lt_self (by positivity)⟩

def smooth (n T : ℕ) (a : ℝ → ℝ) : ℝ → ℝ := (bump n).normed volume ⋆ (Icc (-T : ℝ) T).indicator a

variable (n T : ℕ)

theorem contDiff_smooth (h : Integrable a) : ContDiff ℝ ∞ (smooth n T a) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left _ (bump n).contDiff_normed
    (h.indicator measurableSet_Icc).locallyIntegrable

theorem compact_smooth (a : ℝ → ℝ) : HasCompactSupport (smooth n T a) :=
  (bump n).hasCompactSupport_normed.convolution _ (.intro isCompact_Icc fun _ h => indicator_of_notMem h _)

theorem integrable_smooth (h : Integrable a) (x : ℝ) :
    Integrable fun t => (bump n).normed volume t * (Icc (-T : ℝ) T).indicator a (x - t) :=
  (bump n).hasCompactSupport_normed.convolutionExists_left (.lsmul ℝ ℝ) (bump n).continuous_normed
    (h.indicator measurableSet_Icc).locallyIntegrable x

theorem abs_smooth_le (ha : Integrable a) {k : ℝ} (h : ∀ x, |b x * k| ≤ a x) (x : ℝ) :
    |smooth n T b x * k| ≤ smooth n T a x := by
  rw [smooth, convolution_lsmul, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_smooth n T ha x) (.of_forall fun t => ?_)
  rw [smul_eq_mul, mul_assoc, norm_mul, Real.norm_of_nonneg ((bump n).nonneg_normed t)]
  refine mul_le_mul_of_nonneg_left ?_ ((bump n).nonneg_normed t)
  change ‖(Icc (-T : ℝ) T).indicator b (x - t) * k‖ ≤ (Icc (-T : ℝ) T).indicator a (x - t)
  by_cases m : x - t ∈ Icc (-T : ℝ) T
  · simpa [m] using h (x - t)
  · simp [m]

theorem smooth_le (ha : Integrable a) {M x : ℝ} (hM : 0 ≤ M) (h : ∀ y, |y - x| ≤ 1 / (n + 1) → a y ≤ M) :
    smooth n T a x ≤ M := by
  refine (integral_mono (integrable_smooth n T ha x) ((bump n).integrable_normed.mul_const M) fun t => ?_).trans_eq
    (by rw [integral_mul_const, ContDiffBump.integral_normed, one_mul])
  by_cases h0 : (bump n).normed volume t = 0
  · simp [h0]
  have : |t| < 1 / (n + 1) := mem_ball_zero_iff.1 ((bump n).support_normed_eq.le h0)
  exact mul_le_mul_of_nonneg_left (indicator_apply_le' (fun _ => h _ (by simpa using this.le)) fun _ => hM)
    ((bump n).nonneg_normed t)

structure DependsContinuouslyOn (Γ : Set ℝ) (q : (ℝ → ℂ) → ℝ) : Prop where
  zero : q 0 = 0
  tendsto {h : ℕ → ℝ → ℂ} {g : ℝ → ℂ} (C : ℝ) : (∀ n t, (1 + t ^ 2) * ‖h n t‖ ≤ C) →
    (∀ t ∈ Γ, Tendsto (h · t) atTop (𝓝 (g t))) → Tendsto (fun n => q (h n)) atTop (𝓝 (q g))

theorem fourier_quadratic_decay_real (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ C > 0, ∀ t : ℝ, (1 + t ^ 2) * ‖ft φ t‖ ≤ C := by
  obtain ⟨C, C0, hC⟩ := fourier_rapid_decay_on_strip h hs 1
  exact ⟨C, C0, fun t => by simpa using hC t (by simp [strip])⟩

theorem DependsContinuouslyOn.smooth {q} (hq : DependsContinuouslyOn Γ q) (h : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hb : Integrable b)
    (hp : Principal Γ fun x => φ x + b x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ T in atTop, q (fun t => ft (fun x => φ x + smooth n T b x) t) < ε := by
  obtain ⟨C, -, hC⟩ := fourier_quadratic_decay_real h hs
  have iφ : Integrable φ := h.continuous.integrable_of_hasCompactSupport hs
  have one (n) (t : ℝ) : ‖ft ((bump n).normed volume) t‖ ≤ 1 := (norm_fourierTransform_le _ t).trans_eq <| by
    simp only [abs_of_nonneg ((bump n).nonneg_normed _), ContDiffBump.integral_normed]
  have lim := hq.tendsto (h := fun n t => ft φ t * (1 - ft ((bump n).normed volume) t)) (g := 0) (C * (1 + 1))
    (fun n t => by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg (hC t) (norm_sub_le_of_le norm_one.le (one n t)) (by positivity) (by simp))
    fun t _ => by
      have := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := bump)
        (g := fun x : ℝ => Complex.exp (-(t * x * I))) tendsto_one_div_add_atTop_nhds_zero_nat (by fun_prop) 0
      simpa [convolution_def, ft] using (this.const_sub 1).const_mul (ft φ t)
  filter_upwards [lim.eventually_lt_const (hq.zero.trans_lt hε)] with n hn
  obtain ⟨D, D0, hD⟩ := fourier_quadratic_decay_real (bump n).contDiff_normed ((bump n).hasCompactSupport_normed (μ := volume))
  have e (T : ℕ) (t : ℝ) : ft (fun x => φ x + Margins.smooth n T b x) t =
      ft φ t + ft ((bump n).normed volume) t * ft ((Icc (-T : ℝ) T).indicator b) t := by
    rw [fourierTransform_add iφ ((contDiff_smooth n T hb).continuous.integrable_of_hasCompactSupport (compact_smooth ..)),
      Margins.smooth, fourier_convolution_eq_mul (bump n).integrable_normed (hb.indicator measurableSet_Icc)]
  refine (hq.tendsto (C + D * ∫ x, |b x|) (fun T t => ?_) fun t ht => ?_).eventually_lt_const hn
  · have : ‖ft ((Icc (-T : ℝ) T).indicator b) t‖ ≤ ∫ x, |b x| := (norm_fourierTransform_le _ t).trans
      (integral_mono (hb.indicator measurableSet_Icc).abs hb.abs (norm_indicator_le_norm_self b))
    rw [e]
    grw [norm_add_le, norm_mul, mul_add, ← mul_assoc, hC t, hD t, this]
  · have := (aecover_Icc (μ := volume) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop).integral_tendsto_of_countably_generated (integrable_term hb t)
    convert (this.const_mul (ft ((bump n).normed volume) t)).const_add (ft φ t) using 2 with T
    · rw [e, ← integral_indicator measurableSet_Icc]
      congr 2; unfold ft; congr 1; ext x
      simp only [indicator, Function.comp]; split_ifs <;> simp
    · have := (fourierTransform_add iφ hb t).symm.trans (hp.2 ht)
      change _ = _ + _ * ft b t
      linear_combination -ft ((bump n).normed volume) t * this

end GaussianFoundations.Zeros.Margins
end
end

-- LargeExtensions/Existence/ExistentiallyClosed.lean
section
noncomputable section
namespace GaussianFoundations.Large
open Set Function Filter

class Str (R : outParam (ℕ → Type)) (E : Type) where
  Holds {n : ℕ} : R n → (Fin n → E) → Prop

export Str (Holds)

section
variable {R : ℕ → Type} {E F K : Type} [Str R E] [Str R F] {s : Set E}

def Keeps (s : Set E) (g : E → F) : Prop := ∀ ⦃n⦄ (r : R n) (x : Fin n → E), (∀ i, x i ∈ s) → Holds r x → Holds r fun i => g (x i)

theorem keeps_of_eq {g : E → E} (h : ∀ a ∈ s, g a = a) : Keeps s g := fun _ r x m k => by simpa only [h _ (m _)]

def Rich (t : Set E) : Prop := ∀ s : Set E, s.Countable → ∃ g : E → E, Keeps s g ∧ (∀ a, g a ∈ t) ∧ ∀ a ∈ s, a ∈ t → g a = a

abbrev Cond (R : ℕ → Type) (K : Type) := Set (Σ n, R n × (Fin n → K))

def Cond.Sat (c : Cond R K) (z : K → E) : Prop := ∀ a ∈ c, Holds a.2.1 fun i => z (a.2.2 i)

def diagram (s : Set E) (ρ : E → K) : Cond R K := {a | ∃ x, (∀ i, x i ∈ s) ∧ Holds a.2.1 x ∧ a.2.2 = fun i => ρ (x i)}

theorem sat_diagram {ρ : E → K} {z : K → F} : (diagram s ρ).Sat z ↔ Keeps s fun a => z (ρ a) :=
  ⟨fun h n r x m k => h ⟨n, r, _⟩ ⟨x, m, k, rfl⟩, fun h _ ⟨x, m, k, e⟩ => e ▸ h _ x m k⟩

inductive Skolem (R : ℕ → Type)
  | leaf (n : ℕ)
  | node (c : Cond R ℕ) (S : Set ℕ) (p : ℕ → Skolem R) (n : ℕ)

instance : Nonempty (Skolem R) := ⟨.leaf 0⟩

def Skolem.eval [Nonempty E] (x : ℕ → E) : Skolem R → E
  | leaf n => x n
  | node c S p n => Classical.epsilon (fun z : ℕ → E => c.Sat z ∧ ∀ k ∈ S, z k = (p k).eval x) n

theorem exists_hull [Nonempty E] (c : s.Countable) : ∃ y : Skolem R → E, s ⊆ range y ∧ Rich (range y) := by
  obtain ⟨x₀, h⟩ := countable_iff_exists_subset_range.1 c
  let y : Skolem R → E := Skolem.eval x₀
  refine ⟨y, h.trans (range_subset_iff.2 fun n => ⟨.leaf n, rfl⟩), fun s c => ?_⟩
  obtain ⟨x, h⟩ := countable_iff_exists_subset_range.1 c
  have e a (m : a ∈ s) : x (invFun x a) = a := invFun_eq (h m)
  obtain ⟨k, f⟩ := Classical.epsilon_spec (p := fun z : ℕ → E => (diagram s (invFun x)).Sat z ∧ ∀ k ∈ x ⁻¹' range y, z k = y (invFun y (x k)))
    ⟨x, sat_diagram.2 (keeps_of_eq e), fun k m => (invFun_eq m).symm⟩
  refine ⟨_, sat_diagram.1 k, fun a => ⟨.node _ _ (fun k => invFun y (x k)) _, rfl⟩, fun a m t => (f _ (by rwa [mem_preimage, e a m])).trans ?_⟩
  rw [e a m, invFun_eq t]

end

theorem exists_greedy {T : Type} [LinearOrder T] [WellFoundedLT T] (P : Set T → Prop) (mono : ∀ s t, s ⊆ t → P t → P s) (empty : P ∅) :
    ∃ A : Set T, (∀ s : Finset T, P (s ∩ A)) ∧ ∀ t, P (insert t (A ∩ Iio t)) → t ∈ A := by
  obtain ⟨A, h⟩ : ∃ A : T → Prop, ∀ t, A t = P (insert t {s | ∃ _ : s < t, A s}) :=
    ⟨_, WellFoundedLT.fix_eq fun t A => P (insert t {s | ∃ h, A s h})⟩
  refine ⟨{t | A t}, fun s => ?_, fun t p => (h t).mpr (mono _ _ (by grind) p)⟩
  obtain e | n := (↑s ∩ {t | A t} : Set T).eq_empty_or_nonempty
  · rwa [e]
  obtain ⟨t, m, l⟩ := exists_max_image _ id (s.finite_toSet.inter_of_left _) n
  refine mono _ _ (fun u k => ?_) ((h t).mp m.2)
  exact (l u k).eq_or_lt.imp id (⟨·, k.2⟩)

inductive Task (C K : Type)
  | mk (c : C) (S : Set K) (p : S → Task C K) (q : S → K)

namespace Task
variable {C K : Type}

def cond : Task C K → C | ⟨c, _, _, _⟩ => c

open Classical in
def var : Task C K → K → Task C K × K | ⟨c, S, p, q⟩, k => if h : k ∈ S then (p ⟨k, h⟩, q ⟨k, h⟩) else (⟨c, S, p, q⟩, k)

theorem exists_order (C K : Type) : ∃ _ : LinearOrder (Task C K), WellFoundedLT (Task C K) ∧ ∀ c S p q k, p k < (⟨c, S, p, q⟩ : Task C K) := by
  let r (s : Task C K) : Task C K → Prop | ⟨_, _, p, _⟩ => s ∈ range p
  have : WellFounded r := ⟨fun t => by induction t with | mk c S p q h => exact ⟨_, by rintro _ ⟨k, rfl⟩; exact h k⟩⟩
  obtain ⟨s, l, w⟩ := WellFounded.exists_well_order_ge r
  exact ⟨IsWellOrder.linearOrder s, w.wf, fun c S p q k => l _ _ ⟨k, rfl⟩⟩

end Task

variable {M : Type 1} [Nonempty M] (E : M → Type) [∀ m, Nonempty (E m)]

theorem exists_generic {C K : Type} (H : ∀ m, C → (K → E m) → Prop)
    (limits : ∀ (I : Type) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (m : I → M), ∃ (m' : M) (lim : (∀ i, E (m i)) → E m'),
      ∀ c (x : ∀ i, K → E (m i)), (∀ᶠ i in 𝒰, H _ c (x i)) → H _ c fun k => lim (x · k)) :
    ∃ (m : M) (A : Set (E m)), ∀ m' (f : E m → E m'), (∀ c x, (∀ k, x k ∈ A) → H _ c x → H _ c fun k => f (x k)) →
      ∀ c y, H m' c y → ∃ z, H m c z ∧ (∀ k, z k ∈ A) ∧ ∀ k, y k ∈ f '' A → f (z k) = y k := by
  obtain ⟨_, _, lt⟩ := Task.exists_order C K
  have le (t : Task C K) k : (t.var k).1 ≤ t := by cases t; simp only [Task.var]; split; exacts [(lt ..).le, le_rfl]
  obtain ⟨A, fin, max⟩ := exists_greedy (fun s : Set (Task C K) => ∃ (m : M) (v : _ → E m), ∀ t ∈ s, H m t.cond fun k => v (t.var k))
    (fun _ _ l ⟨m, v, h⟩ => ⟨m, v, fun t k => h t (l k)⟩) ⟨Classical.arbitrary _, Classical.arbitrary _, nofun⟩
  choose m v h using fin
  have : Unbounded (atTop : Filter (Finset (Task C K) × ℕ)) := ⟨Prod.snd, by rw [← prod_atTop_atTop_eq]; exact tendsto_snd⟩
  obtain ⟨n, lim, l⟩ := limits (Finset (Task C K) × ℕ) (.of atTop) (m ·.1)
  let w u := lim fun i => v i.1 u
  have sat t (a : t ∈ A) : H n t.cond fun k => w (t.var k) := l _ (fun i k => v i.1 (t.var k)) <|
    ((eventually_ge_atTop ({t}, 0)).filter_mono (Ultrafilter.of_le _)).mono fun i g => h _ t ⟨g.1 (Finset.mem_singleton_self t), a⟩
  refine ⟨n, range w, fun m' f keep c y hy => ?_⟩
  let S := {k | ∃ u, f (w u) = y k}
  choose u e using fun k : S => k.2
  let t : Task C K := ⟨c, S, fun k => (u k).1, fun k => (u k).2⟩
  refine ⟨_, sat t (max t ⟨m', fun u => if u.1 < t then f (w u) else y u.2, forall_mem_insert.2 ⟨?_, fun s k => ?_⟩⟩), by simp, fun k m => ?_⟩
  · change H m' c _
    convert hy using 2 with k
    by_cases m : k ∈ S
    · have : (u ⟨k, m⟩).1 < t := lt c S (fun k => (u k).1) _ _
      simp [show t.var k = u ⟨k, m⟩ by simp [t, Task.var, m], this, e]
    · simp [t, Task.var, m]
  · simpa [(le s _).trans_lt k.2] using keep _ _ (by simp) (sat s k.1)
  · replace m : k ∈ S := by simpa [S] using m
    simp [t, Task.var, m, e]

variable {R : ℕ → Type} [∀ m, Str R (E m)]

variable {E} in
def Generic {m : M} (A : Set (E m)) : Prop :=
  ∀ m' (f : E m → E m'), Keeps A f → ∀ s : Set (E m'), s.Countable →
    ∃ (t : Set (E m')) (g : E m' → E m), s ⊆ t ∧ Rich t ∧ Keeps t g ∧ (∀ a, g a ∈ A) ∧ ∀ a ∈ t, a ∈ f '' A → f (g a) = a

omit [Nonempty M] [∀ m, Nonempty (E m)] in
variable {E} in
theorem Generic.rich {m : M} {A : Set (E m)} (h : Generic A) : Rich A := fun s c =>
  let ⟨_, g, l, _, k, a, e⟩ := h m id (keeps_of_eq fun _ _ => rfl) s c
  ⟨g, fun _ r x m => k r x fun i => l (m i), a, fun a m n => e a (l m) ⟨a, n, rfl⟩⟩

theorem Generic.exists
    (limits : ∀ (I : Type) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (m : I → M), ∃ (m' : M) (lim : (∀ i, E (m i)) → E m'),
      ∀ m₀ (t : Set (E m₀)) (g : ∀ i, E m₀ → E (m i)), Rich t → (∀ᶠ i in 𝒰, Keeps t (g i)) → Keeps t fun a => lim (g · a)) :
    ∃ (m : M) (A : Set (E m)), Generic A := by
  let C := {c : Cond R (Skolem R) // ∃ (m : M) (t : Set (E m)) (ρ : _), Rich t ∧ c = diagram t ρ}
  obtain ⟨m, A, h⟩ := exists_generic E (fun _ (c : C) => c.1.Sat) fun I 𝒰 _ m => by
    obtain ⟨m', lim, h⟩ := limits I 𝒰 m
    refine ⟨m', lim, ?_⟩
    rintro ⟨_, m₀, t, ρ, r, rfl⟩ x s
    exact sat_diagram.2 (h m₀ t _ r (s.mono fun _ => sat_diagram.1))
  refine ⟨m, A, fun m' f k s c => ?_⟩
  obtain ⟨y, l, r⟩ := exists_hull c
  obtain ⟨z, sat, a, e⟩ := h m' f (fun c x m s a n => k _ _ (fun _ => m _) (s a n)) ⟨_, m', _, invFun y, r, rfl⟩ y
    (sat_diagram.2 (keeps_of_eq fun _ => invFun_eq))
  exact ⟨_, _, l, r, sat_diagram.1 sat, fun _ => a _, fun a m => by simpa only [invFun_eq m] using e (invFun y a)⟩

end GaussianFoundations.Large
end
end

-- LargeExtensions/Roots/UniformIntegrability.lean
section
noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Topology Limit
open Filter hiding map comap
variable {L : Lin} [Ranked L] [Degrees L] {ι I : Type} [Finite ι] {A A' B B' X X' Y Z : L.Sub ι} {D : ι → L.Div} {a m s : ℝ}
  {c : I → Cut L} {l : Filter I}

theorem eventually_ht_lt {X : I → L.Sub ι} (t : Tendsto X l (𝓝 A)) (b : ∀ i, Bdl (X i)) (p : 0 < m) : ∀ᶠ i in l, ht A - m < ht (X i) := by
  by_contra h
  linarith [(bdl_and_height_le_of_tendsto t tendsto_const_nhds ((not_eventually.1 h).mono fun i k => ⟨b i, not_lt.1 k⟩)).2]

structure Cut.HasProportionalRankAndDegree (c : Cut L) (D : ι → L.Div) (X : L.Sub ι) : Prop extends c.Even X where
  deg_eq : deg D (c.part X) = rk c.E * deg D X

structure Uniform (c : I → Cut L) (D : ι → L.Div) (A : L.Sub ι) : Prop where
  bdl : Bdl A
  fair (i) : (c i).HasProportionalRankAndDegree D A
  stable : ∀ m > 0, ∀ᶠ a in atTop, ∀ i, Stable (2 * a) (rk (c i).E * m) ((c i).part A)

def Near (c : I → Cut L) (l : Filter I) (A B : L.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ i in l, dist ((c i).part A) ((c i).part B) ≤ rk (c i).E * ε

theorem Near.symm (h : Near c l A B) : Near c l B A := by simpa only [Near, dist_comm] using h

theorem Uniform.compare (u' : Uniform c D B') (u : Uniform c D B) (le : B' ≤ B) (pos : ∃ᶠ i in l, 0 < rk (c i).E) (n' : Near c l A' B')
    (n : Near c l A B) (H : SlopesLe D B' B s) (z : Bdl Z) (f : ∀ i, (c i).HasProportionalRankAndDegree D Z) (lo : A' ≤ Z) (hi : Z ≤ A) :
    deg D Z - deg D B' ≤ s * (rk Z - rk B') := by
  obtain ⟨V, v0, v⟩ := exists_abs_le D
  replace v0 := divisor_degree_nonneg v0
  refine le_of_forall_pos_le_add fun m m0 => ?_
  have m3 : 0 < m / 3 := by positivity
  obtain ⟨a, a0, k', k⟩ := ((eventually_ge_atTop 0).and ((u'.stable _ m3).and (u.stable _ m3))).exists
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt m3 (2 * (2 * a + ddeg V + |s|))
  obtain ⟨i, e, d', d⟩ := (pos.and_eventually ((n'.symm ε ε0).and (n ε ε0))).exists
  have q := (c i).isSubbundlePair_part ⟨u'.bdl, u.bdl, le⟩
  have z1 := (c i).bundle_part z; have z2 := Bdl.inf z1 q.right
  have h := (c i).slopesLe H ⟨u'.bdl, u.bdl, le⟩ _ (Bdl.sup z2 q.left) le_sup_right (sup_le inf_le_right q.le)
  have h1 := ((k i).high q.right).2 _ z1; have h2 := ((k' i).low q.left).2 _ z2
  replace d := ((excess_mono₃ ((c i).mono hi) le_rfl).trans (excess_le_dist₂ ..)).trans d
  replace d' := ((excess_mono₃ le_rfl ((c i).mono lo)).trans (excess_le_dist₂ ..)).trans d'
  have d2 := excess_inf_le₂ ((c i).part B') ((c i).part Z) ((c i).part B)
  rw [excess_eq_zero₂.2 q.le, exc, sup_comm] at d2; rw [excess_eq_rank_sub_rank_inf₂] at d
  have fd := (f i).deg_eq; have fr := (f i).rk_eq
  rw [(u'.fair i).deg_eq, (u'.fair i).rk_eq, deg] at h; rw [deg] at fd
  generalize (c i).part Z = Z1 at *
  have t := dist_triangle_left (Z1 ⊓ (c i).part B ⊔ (c i).part B') Z1 (Z1 ⊓ (c i).part B)
  rw [dist_of_le le_sup_left, dist_of_le inf_le_left] at t
  generalize Z1 ⊓ (c i).part B ⊔ (c i).part B' = Z3 at *
  have t' : dist Z3 Z1 ≤ 2 * (rk (c i).E * ε) := by linarith
  have w := neg_le_of_abs_le (abs_vol_sub_le v Z3 Z1)
  have r : s * (rk Z3 - rk Z1) ≤ |s| * dist Z3 Z1 := (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_rk_sub_le ..)
  rw [fr] at r
  refine le_of_mul_le_mul_left ?_ e
  linarith [mul_le_mul_of_nonneg_left t' (add_nonneg v0 (abs_nonneg s)), mul_le_mul_of_nonneg_left d a0,
    mul_le_mul_of_nonneg_left d2 a0, mul_le_mul_of_nonneg_left d' a0, mul_lt_mul_of_pos_left small e]

theorem Uniform.of_approx {B : ℝ → L.Sub ι} {δ : ℝ → ℝ} (b : Bdl A) (g : ∀ i, (c i).HasProportionalRankAndDegree D A) (f : ∀ i, (c i).HasProportionalRankAndDegree 0 A)
    (b' : ∀ a, Bdl (B a)) (f' : ∀ a i, (c i).HasProportionalRankAndDegree 0 (B a)) (t : Tendsto B atTop (𝓝 A)) (s : ∀ a ≥ 0, Stable (2 * a) 0 (B a))
    (d : ∀ a i, dist ((c i).part (B a)) ((c i).part A) ≤ rk (c i).E * δ a) (t' : Tendsto (fun a => a * δ a) atTop (𝓝 0)) : Uniform c D A := by
  refine ⟨b, g, fun m m0 => ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ht_lt t b' (half_pos m0), t'.eventually_le_const (half_pos (half_pos m0))] with a a0 h k i Z z
  have e := (f i).deg_eq; have e' := (f' a i).deg_eq
  simp only [deg_zero] at e e'
  linarith [(f' a i).splits.stable (b' a) (by positivity) (s a a0) Z z, mul_le_mul_of_nonneg_left (d a i) a0,
    mul_le_mul_of_nonneg_left (dist_triangle_right Z ((c i).part (B a)) ((c i).part A)) a0,
    mul_le_mul_of_nonneg_left h.le (rk_nonneg (c i).E), mul_le_mul_of_nonneg_left k (rk_nonneg (c i).E)]

def trim (a : ℝ) (X : L.Sub ι) : L.Sub ι := step ⊥ (step X ⊤ a) (-a)

structure Evenly (c : I → Cut L) (Q : L.Sub ι → Prop) : Prop where
  bot : Q ⊥
  top : Q ⊤
  bdl {X : L.Sub ι} : Q X → Bdl X
  inf {X Y : L.Sub ι} : Q X → Q Y → Q (X ⊓ Y)
  step {X Y : L.Sub ι} (D : ι → L.Div) (t) : Q X → Q Y → X ≤ Y → Q ((hn D).step X Y t)
  even {X : L.Sub ι} : Q X → ∀ i, (c i).Even X

theorem Evenly.trim {Q} (h : Evenly c Q) (x : Q X) (a) : Q (trim a X) := h.step 0 _ h.bot (h.step 0 _ x h.top le_top) bot_le

theorem Evenly.isSubbundlePair_of_evenly {Q} (h : Evenly c Q) (x : HarderNarasimhanLattice.Pair Q X' X) : IsSubbundlePair X' X := ⟨h.bdl x.1, h.bdl x.2, x.le⟩

variable [Complete L]

section
variable (b : Bdl X)
include b

theorem finiteHeight_trim (a) : Bdl (trim a X) := bundle_step (isSubbundlePair_bot (bundle_step (isSubbundlePair_top b) a)) _

theorem trim_mono (b' : Bdl Y) (l : X ≤ Y) (a) : trim a X ≤ trim a Y :=
  step_mono (isSubbundlePair_bot (bundle_step (isSubbundlePair_top b) a)) (isSubbundlePair_bot (bundle_step (isSubbundlePair_top b') a)) le_rfl (step_mono (isSubbundlePair_top b) (isSubbundlePair_top b') l le_rfl a) _

theorem stable_trim (a0 : 0 ≤ a) : Stable a 0 (trim a X) := fun Z z => by
  have p := isSubbundlePair_top b; have q := isSubbundlePair_bot (bundle_step p a); have y := finiteHeight_trim b a
  have h := slopesGe_zero.1 (slopesGe_step q (-a)) _ (Bdl.inf z y) bot_le inf_le_right
  have k := slopesLe_zero.1 (((slopesLe_step q (-a)).mono (neg_le_self a0)).trans (slopesLe_step p a) (subquotient_step_right q _) (subquotient_step_right p a))
    _ (Bdl.sup z y) le_sup_right le_top
  rw [← trim] at h k
  rw [dist_eq_rk]; linarith [ht_sup_add_inf z y]

theorem ht_trim (a0 : 0 ≤ a) : ht (trim a X) + a * dist (trim a X) X ≤ ht X := by
  have p := isSubbundlePair_top b; have q := isSubbundlePair_bot (bundle_step p a)
  have t := mul_le_mul_of_nonneg_left (dist_triangle_right (trim a X) X (step X ⊤ a)) a0
  unfold trim at *
  rw [dist_of_le (step_le q _), dist_of_le (le_step p a)] at t
  linarith [ht_step_le_left p a, ht_step_le_right q (-a)]

theorem tendsto_trim : Tendsto (trim · X) atTop (𝓝 X) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (by simp) ((eventually_gt_atTop 0).mono fun a p =>
    (le_div_iff₀' p).2 (by linarith [ht_trim b p.le, ht_nonneg (finiteHeight_trim b a)])) (tendsto_id.const_div_atTop (ht X))

theorem tendsto_mul_dist_trim : Tendsto (fun a => a * dist (trim a X) X) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun m p => (eventually_ge_atTop 0).mono fun a _ => p.trans_le (by positivity), fun m p => ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ht_lt (tendsto_trim b) (finiteHeight_trim b) p] with a a0 _
  linarith [ht_trim b a0]

end

variable {Q : L.Sub ι → Prop} (h : Evenly c Q) (x : Q X)
include h x

omit [Complete L] in
theorem Evenly.dist_eq (y : Q Y) (i) : dist ((c i).part X) ((c i).part Y) = rk (c i).E * dist X Y :=
  (h.even x i).dist_eq (h.even y i) (h.even (h.inf x y) i)

theorem Evenly.hasProportionalRankAndDegree_cut (i) : (c i).HasProportionalRankAndDegree D X := ⟨h.even x i, (h.even x i).deg_eq (h.bdl x) fun t => h.even (h.step D t h.bot x bot_le) i⟩

theorem Evenly.uniform : Uniform c D X :=
  have b := h.bdl x
  .of_approx b (h.hasProportionalRankAndDegree_cut x) (h.hasProportionalRankAndDegree_cut x) (finiteHeight_trim b) (fun a => h.hasProportionalRankAndDegree_cut (h.trim x a)) (tendsto_trim b)
    (fun a p Z z => (stable_trim b p Z z).trans (by gcongr; linarith)) (fun a i => (h.dist_eq (h.trim x a) x i).le) (tendsto_mul_dist_trim b)

omit x in
theorem Evenly.pair_trim (x : HarderNarasimhanLattice.Pair Q X' X) (a) : HarderNarasimhanLattice.Pair Q (Roots.trim a X') (Roots.trim a X) :=
  ⟨h.trim x.1 a, h.trim x.2 a, trim_mono (h.bdl x.1) (h.bdl x.2) x.le a⟩

end GaussianFoundations.Roots
end
end

-- Motives/ArtinInduction/EulerProduct.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Induction
open Complex Filter Set

variable {a b : Nat.Primes → ℕ → ℂ} {s : ℂ}

def term (a : Nat.Primes → ℕ → ℂ) (s : ℂ) (q : Nat.Primes × ℕ) : ℂ := a q.1 q.2 * ((((q.1 : ℕ) : ℂ) ^ (-s)) ^ (q.2 + 1) / (q.2 + 1))

theorem exists_bound {t : Set ℕ} {C σ : ℝ} (pos : 0 < σ) (sum : Summable (t.indicator fun p => (p : ℝ) ^ (-σ))) (le : ∀ p k, ‖a p k‖ ≤ C)
    (zero : ∀ p : Nat.Primes, p.1 ∉ t → a p = 0) : ∃ u, Summable u ∧ ∀ q s, σ ≤ s.re → ‖term a s q‖ ≤ u q := by
  refine ⟨_, summable_mul_of_summable_norm ((sum.comp_injective Nat.Primes.coe_nat_injective).mul_left C).norm
    (summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos pos))).norm, fun ⟨p, k⟩ s l => ?_⟩
  change _ ≤ C * t.indicator (fun p => (p : ℝ) ^ (-σ)) p.1 * (2 ^ (-σ)) ^ k
  by_cases m : p.1 ∈ t
  swap; · simp [term, zero p m, m]
  have two : (2 : ℝ) ≤ (p : ℕ) := mod_cast p.2.two_le
  have x : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) :=
    (norm_natCast_cpow_of_pos p.2.pos _).trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa))
  have y := x.trans (Real.rpow_le_rpow_of_nonpos two_pos two (by linarith))
  have := (norm_nonneg _).trans (le p k)
  simp only [term, indicator_of_mem m, norm_mul, norm_div, mul_assoc]
  gcongr ?_ * ?_
  · exact le p k
  refine (div_le_self (norm_nonneg _) (by norm_cast; simp)).trans ?_
  rw [norm_pow, pow_succ']; gcongr

theorem summable_term {C : ℝ} (le : ∀ p k, ‖a p k‖ ≤ C) (l : 1 < s.re) : Summable (term a s) :=
  have ⟨_, u, h⟩ := exists_bound (t := univ) (zero_lt_one.trans l) (by simpa) le (by simp)
  u.of_norm_bounded fun q => h q s le_rfl

def obey : AddSubgroup (Nat.Primes → ℕ → ℂ) :=
  { carrier := {a | ∃ f : ℂ → ℂ, MeromorphicOn f {s | 0 < s.re} ∧ (∀ s : ℂ, 1 < s.re → ∃ l, HasSum (term a s) l ∧ f s = exp l) ∧
      ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → s ≠ 1 → AnalyticAt ℂ f s ∧ f s ≠ 0}
    zero_mem' := ⟨fun _ => 1, .const _, fun _ _ => ⟨0, by unfold term; simp⟩, by simp [analyticAt_const]⟩, add_mem' := fun ⟨f, m, e, r⟩ ⟨f', m', e', r'⟩ => ⟨f * f', m.mul m', fun s h =>
      have ⟨l, a, b⟩ := e s h
      have ⟨l', a', b'⟩ := e' s h
      ⟨_, (a.add a').congr_fun fun _ => add_mul .., by simp [b, b', exp_add]⟩,
      fun s a b c => ⟨(r s a b c).1.mul (r' s a b c).1, mul_ne_zero (r s a b c).2 (r' s a b c).2⟩⟩
    neg_mem' := fun ⟨f, m, e, r⟩ => ⟨f⁻¹, m.inv, fun s h =>
      have ⟨l, a, b⟩ := e s h
      ⟨_, a.neg.congr_fun fun _ => neg_mul .., by simp [b, exp_neg]⟩, fun s a b c => ⟨(r s a b c).1.inv (r s a b c).2, inv_ne_zero (r s a b c).2⟩⟩ }

theorem summable_sparse {t : Set ℕ} (h : Sparse t) {σ : ℝ} (pos : 0 < σ) : Summable (t.indicator fun p => (p : ℝ) ^ (-σ)) := by
  classical
  refine (LSeriesSummable_of_sum_norm_bigO (f := t.indicator 1) (s := σ) ((Asymptotics.isBigO_of_le _ fun x => ?_).trans (h _ (half_pos pos)))
    (half_pos pos).le (half_lt_self pos)).norm.congr fun n => ?_
  · simp only [indicator_apply, apply_ite, Pi.one_apply, norm_one, norm_zero, Finset.sum_boole, Real.norm_natCast, Nat.cast_le, ← ncard_coe_finset]
    exact ncard_le_ncard (fun _ => by simp +contextual) (toFinite _)
  · rw [LSeries.norm_term_eq]
    by_cases m : n ∈ t <;> simp +contextual [m, Real.rpow_neg, pos.ne']

theorem obey_of_sparse {t : Set ℕ} (h : Sparse t) (x : ∃ C, ∀ p k, ‖a p k‖ ≤ C) (y : ∃ C, ∀ p k, ‖b p k‖ ≤ C)
    (e : ∀ᶠ p in atTop, ∀ q : p.Prime, p ∉ t → b ⟨p, q⟩ = a ⟨p, q⟩) (m : a ∈ obey) : b ∈ obey := by
  obtain ⟨⟨A, x⟩, B, y⟩ := And.intro x y
  have le (p k) : ‖(b - a) p k‖ ≤ B + A := norm_sub_le_of_le (y p k) (x p k)
  have an (s : ℂ) (pos : 0 < s.re) : AnalyticAt ℂ (fun s => exp (∑' q, term (b - a) s q)) s := by
    obtain ⟨N, e⟩ := eventually_atTop.1 e
    obtain ⟨u, sum, k⟩ := exists_bound (t := t ∪ Iio N) (half_pos pos) ((summable_sparse h (half_pos pos)).congr_atTop
      ((eventually_ge_atTop N).mono fun p l => by by_cases m : p ∈ t <;> simp [m, l.not_gt])) le
      fun p n => sub_eq_zero.2 (e p (not_lt.1 (not_or.1 n).2) p.2 (not_or.1 n).1)
    have o : IsOpen {z : ℂ | s.re / 2 < z.re} := isOpen_lt continuous_const continuous_re
    exact ((differentiableOn_tsum_of_summable_norm sum (fun q => (((differentiableOn_id.neg.const_cpow (.inl (mod_cast q.1.2.ne_zero))).pow _).div_const
      _).const_mul _) o fun q z m => k q z (le_of_lt m)).analyticAt (o.mem_nhds (half_lt_self pos))).cexp
  simpa using obey.add_mem m (y := b - a) ⟨_, fun s p => (an s p).meromorphicAt, fun s l => ⟨_, (summable_term le l).hasSum, rfl⟩,
    fun s p _ _ => ⟨an s p, exp_ne_zero _⟩⟩

def powers (A : Nat.Primes → Multiset ℂ) (p : Nat.Primes) (k : ℕ) : ℂ := ((A p).map (· ^ (k + 1))).sum

variable {A : Nat.Primes → Multiset ℂ} {n : ℕ}

theorem norm_powers (h : ∀ p, ∀ z ∈ A p, ‖z‖ ≤ 1) (c : ∀ p, (A p).card ≤ n) (p k) : ‖powers A p k‖ ≤ n :=
  (norm_multiset_sum_le _).trans <| (Multiset.sum_le_card_nsmul _ 1 (by simpa using fun z m => pow_le_one₀ (norm_nonneg z) (h p z m))).trans (by simpa using c p)

theorem hasProd_powers (h : ∀ p, ∀ z ∈ A p, ‖z‖ ≤ 1) (pos : 1 < s.re) {l} (sum : HasSum (term (powers A) s) l) :
    HasProd (fun p => ((A p).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) (exp l) := by
  refine (sum.prod_fiberwise fun p => (sum.summable.prod_factor p).hasSum).cexp.congr_fun fun p => ?_
  have : Real.log (p : ℕ) ≠ 0 := (Real.log_pos (mod_cast p.2.one_lt)).ne'
  rw [← Zeros.factorAt_roots (a := fun x => ((A p).map (· ^ ⌊x / Real.log (p : ℕ)⌋₊)).sum) p.2 (h p) (by simp [this]) (by linarith),
    Statement.factorAt, ← Equiv.pnatEquivNat.symm.tsum_eq]
  simp only [mul_div_cancel_right₀ _ this, Nat.floor_natCast, neg_mul_comm, cpow_nat_mul]
  exact congrArg exp (tsum_congr fun k => by simp [term, powers]; ring)

theorem hasProd_iff {P : ℕ → Prop} [DecidablePred P] (h : ∀ p, P p → p.Prime) (A : ℕ → Multiset ℂ) {z : ℂ} :
    HasProd (fun p : {p // P p} => ((A p).map fun z => 1 - z * (p.1 : ℂ) ^ (-s)).prod⁻¹) z ↔
      HasProd (fun p : Nat.Primes => ((if P p then A p else 0).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) z := by
  let e (p : {p // P p}) : Nat.Primes := ⟨p, h p p.2⟩
  rw [← Function.Injective.hasProd_iff (g := e) (Subtype.impEmbedding _ _ h).injective]
  · exact iff_of_eq (congrArg (HasProd · z) (funext fun p =>
      congrArg (fun A => (Multiset.map (fun z => 1 - z * (p.1 : ℂ) ^ (-s)) A).prod⁻¹) (show A p = if P p then A p else 0 by simp [p.2])))
  · exact fun p n => by simp [show ¬P p from fun m => n ⟨⟨p, m⟩, rfl⟩]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {N : ℕ} {g : ℕ → G} {φ : G → ℂ}

theorem bounded (c : Continuous φ) (g : ℕ → G) : ∃ C, ∀ (p : Nat.Primes) (k : ℕ), ‖φ (g p ^ (k + 1))‖ ≤ C :=
  (c.bounded_above_of_compact_support (.of_compactSpace _)).imp fun _ h _ _ => h _

open scoped Matrix.Norms.L2Operator in
theorem norm_root (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (g) : ∀ z ∈ (π g).charpoly.roots, ‖z‖ ≤ 1 := fun z m => not_lt.1 fun l => by
  obtain ⟨C, le⟩ := (map_continuous π).bounded_above_of_compact_support (.of_compactSpace _)
  obtain ⟨k, h⟩ := pow_unbounded_of_one_lt (C * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) l
  have := spectrum.norm_le_norm_mul_of_mem (spectrum.pow_mem_pow _ k (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m)))
  rw [norm_pow, ← map_pow] at this
  exact h.not_ge (this.trans (by gcongr; exact le _))

def Obeys (g : ℕ → G) : Prop := ∀ (n : ℕ) (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), (fun (p : Nat.Primes) k => (π (g p ^ (k + 1))).trace) ∈ obey

omit [CompactSpace G] in
theorem obey_rational (h : Obeys g) (r : IsRationalCharacter φ) :
    Continuous φ ∧ ∃ m > 0, (m : ℕ) • (fun (p : Nat.Primes) k => φ (g p ^ (k + 1))) ∈ obey := by
  induction r using Submodule.span_induction with
  | mem _ m => obtain ⟨n, π, rfl⟩ := m; exact ⟨(map_continuous π).matrix_trace, 1, one_pos, by simpa only [one_smul] using h n π⟩
  | zero => exact ⟨continuous_const, 1, one_pos, obey.nsmul_mem obey.zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨c, m, p, a⟩, d, n, q, b⟩ := And.intro a b
    refine ⟨c.add d, m * n, by positivity, ?_⟩
    convert add_mem (nsmul_mem a n) (nsmul_mem b m)
    ext; simp; ring
  | smul q φ _ a =>
    obtain ⟨c, m, p, a⟩ := a
    refine ⟨c.const_smul q, m * q.den, by positivity, ?_⟩
    convert zsmul_mem a q.num using 1
    rw [smul_comm, mul_smul, ← Int.cast_smul_eq_zsmul ℚ, ← q.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul]; rfl

end Induction

open Induction Filter in
theorem GaloisData.obeysRiemann_of_trace {ℓ r : ℕ} [Fact ℓ.Prime] (S : GaloisData ℓ r) {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {g : ℕ → G} {φ : G → ℂ} {t : Set ℕ} (h : Obeys g) (rat : IsRationalCharacter φ) (sparse : Sparse t)
    (e : ∀ᶠ p in atTop, S.Good p → p ∉ t → ∀ k ≥ 1, S.trace p k = φ (g p ^ k)) : S.ObeysRiemann := by
  classical
  obtain ⟨c, m, pos, o⟩ := obey_rational h rat
  let A (p : Nat.Primes) := if S.Good p then m • S.angles p else 0
  have norm (p) : ∀ z ∈ A p, ‖z‖ ≤ 1 := by
    unfold A; split; exacts [fun z m => (GaloisData.Good.norm_angle ‹_› (Multiset.mem_of_mem_nsmul m)).le, by simp]
  have le := norm_powers (n := m * r) norm fun p => by unfold A; split; exacts [by simp [GaloisData.Good.card_angles ‹_›], by simp]
  obtain ⟨f, a, b, z⟩ := obey_of_sparse sparse (bounded (c.nsmul m) g) ⟨_, le⟩ ((e.and S.pure).mono fun p ⟨e, good⟩ q n => funext fun k => by
    simp [powers, A, good q, ← e (good q) n, GaloisData.trace, Multiset.map_nsmul, Multiset.sum_nsmul]) o
  refine ⟨m, pos, f, a, fun s l => ?_, z⟩
  obtain ⟨_, sum, e⟩ := b s l
  simpa [e, Multiset.map_nsmul, Multiset.prod_nsmul] using (hasProd_iff (P := S.Good) (fun _ => (·.prime)) (m • S.angles ·)).2 (hasProd_powers norm l sum)

end GaussianFoundations.Motives
end
end

-- Motives/NumberFields/Embedding/SubfieldMatrices.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open NumberField IsDedekindDomain Module
open Finsupp hiding some
variable {K E F : Type} [Field K] [Field E] [Field F] (f : K →+* E)

def under (w : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 K) := letI := f.toAlgebra; w.under (𝓞 K)

theorem under_comp (g : E →+* F) : under (g.comp f) = under f ∘ under g := rfl

theorem under_surjective : (under f).Surjective := fun v => by
  let _ := f.toAlgebra
  obtain ⟨P, p, h⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  exact ⟨⟨P, p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, HeightOneSpectrum.ext h.1.symm⟩

variable [NumberField K] [NumberField E]

def weight : Spot K → ℕ
  | some p => p.asIdeal.ramificationIdx ℤ * p.asIdeal.inertiaDeg ℤ
  | none => finrank ℚ K

theorem weight_pos : ∀ u : Spot K, 0 < weight u
  | some p => mul_pos (p.asIdeal.ramificationIdx_pos ℤ) (p.asIdeal.inertiaDeg_pos ℤ)
  | none => finrank_pos

theorem weight_le (p) : weight (K := K) (some p) ≤ finrank ℚ K := by
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (p.asIdeal.under ℤ)).fintype
  rw [← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank (p.asIdeal.under ℤ)]
  exact Finset.single_le_sum_of_canonicallyOrdered (f := fun q : (p.asIdeal.under ℤ).primesOver (𝓞 K) => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
    (Finset.mem_univ ⟨p.asIdeal, p.isPrime, ⟨rfl⟩⟩)

theorem weight_tower [Algebra K E] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal] :
    weight (some w) = weight (some v) * (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K)) := by
  rw [weight, weight, Ideal.ramificationIdx_tower v.asIdeal w.asIdeal, Ideal.inertiaDeg_tower (R := ℤ) v.asIdeal w.asIdeal]; ring

theorem abs_map_le (v : Spot E) {x : K} {c : ℝ} (h : Spot.abs (v.map (under f)) x ≤ Real.exp c) :
    v.abs (f x) ≤ Real.exp (weight v / weight (v.map (under f)) * c) := by
  let _ := f.toAlgebra
  obtain ⟨k, e, l⟩ : ∃ k, weight v = weight (v.map (under f)) * k ∧ v.abs (f x) ≤ Spot.abs (v.map (under f)) x ^ k := by
    obtain _ | w := v
    · refine ⟨finrank K E, (finrank_mul_finrank ℚ K E).symm, ?_⟩
      simp only [Option.map, Spot.abs, ← pow_mul, finrank_mul_finrank]
      exact pow_le_pow_left₀ (house_nonneg _) ((canonicalEmbedding.norm_le_iff ..).2 fun σ => norm_embedding_le_house x (σ.comp f)) _
    have : w.asIdeal.LiesOver (under f w).asIdeal := ⟨rfl⟩
    refine ⟨_, weight_tower (under f w) w, ?_⟩
    have := (FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (under f w) w x).le
    simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding] using! this
  rw [e, Nat.cast_mul, mul_div_cancel_left₀ _ (mod_cast (weight_pos _).ne'), Real.exp_nat_mul]
  exact l.trans (pow_le_pow_left₀ (Spot.abs_nonneg ..) h k)

theorem exists_fibre (u : Spot K) : ∃ s : Finset (Spot E), (∀ v, v ∈ s ↔ v.map (under f) = u) ∧ finrank ℚ K * ∑ v ∈ s, weight v = finrank ℚ E * weight u := by
  obtain _ | v := u
  · exact ⟨{none}, by simp, by simp [weight, mul_comm]⟩
  let _ := f.toAlgebra
  let i (q : v.asIdeal.primesOver (𝓞 E)) : HeightOneSpectrum (𝓞 E) := ⟨q, q.2.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot q.2⟩
  have e q := have : (i q).asIdeal.LiesOver v.asIdeal := q.2.2; weight_tower v (i q)
  classical
  refine ⟨Finset.univ.image fun q => some (i q), ?_, ?_⟩
  · rintro (_ | w) <;> simp
    exact ⟨fun ⟨_, h, e⟩ => e ▸ HeightOneSpectrum.ext h.2.1.symm, fun h => ⟨w.asIdeal, ⟨w.isPrime, ⟨(let hCongr1 := h.symm; congr(($hCongr1).1))⟩⟩, rfl⟩⟩
  rw [Finset.sum_image (by simp [Set.InjOn, i]), ← RingOfIntegers.rank, ← RingOfIntegers.rank,
    ← finrank_mul_finrank' (S := 𝓞 K) (𝓞 E), ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal]
  simp only [e, ← Finset.mul_sum]; simp only [i]; ring

theorem exists_restrict {L : Lin} [World L] (𝓜 : LargeMatrices E L) {s : Spot K → Finset (Spot E)} (hs : ∀ u v, v ∈ s u ↔ v.map (under f) = u) :
    ∃ φ : Large K →+* Large E, (∀ a n, (φ a).1 n = (a.1 n).map f) ∧ ∀ {a D}, SizeLe a.1 D → deg (Sum.elim (fun _ => 0) fun _ =>
      linearCombination ℝ (fun u => (weight u : ℝ)⁻¹ • ∑ v ∈ s u, (weight v : ℝ) • 𝓜.div v) D) (𝓜.graph (φ a)) = 0 := by
  classical
  let P := linearCombination ℝ fun u => (weight u : ℝ)⁻¹ • ∑ v ∈ s u, single v (weight v : ℝ)
  have e D v : P D v = weight v / weight (v.map (under f)) * D (v.map (under f)) := by
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add _ _ a b => simp [a, b, mul_add]
    | single u c => by_cases h : v.map (under f) = u <;> simp [P, single_apply, hs, eq_comm (a := u), h]; ring
  refine ⟨(RingHom.pi fun n => f.mapMatrix.comp (Pi.evalRingHom _ n)).restrict (Large K) (Large E) fun a ⟨D, h⟩ =>
    ⟨P D, fun v n i j => by rw [e, mul_assoc]; exact abs_map_le f v (h ..)⟩, fun _ _ => rfl, fun {a D} h => ?_⟩
  refine Eq.trans (by simp [P, apply_linearCombination, Function.comp_def]; rfl) (𝓜.deg_graph (D := P D) (a := ⟨fun n => (a.1 n).map f, ?_⟩) fun v c l => ?_)
  have p : (0 : ℝ) < weight v / weight (v.map (under f)) := div_pos (mod_cast weight_pos _) (mod_cast weight_pos _)
  exact (h _ _ ((lt_div_iff₀' p).2 (e D v ▸ l))).mono fun n h i j => (abs_map_le f v (h i j)).trans_eq (by rw [← mul_assoc, mul_div_cancel₀ _ p.ne'])

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
end
end

-- Motives/EllipticExample/TateModule.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Example
open PadicInt Matrix Filter Topology

variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {A : Type*} [AddCommGroup A]

theorem pow_dvd_iff {x : ℤ_[ℓ]} {n : ℕ} : (ℓ : ℤ_[ℓ]) ^ n ∣ x ↔ toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]

theorem pow_dvd_iff_norm {x : ℤ_[ℓ]} {n : ℕ} : (ℓ : ℤ_[ℓ]) ^ n ∣ x ↔ ‖x‖ ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  rw [norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

def Embeds (q : ℕ → (Fin r → ℤ_[ℓ]) →+ A) : Prop := ∀ n v, q n v = 0 ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ n ∣ v i

variable {q : ℕ → (Fin r → ℤ_[ℓ]) →+ A} {v w : Fin r → ℤ_[ℓ]} {n : ℕ}

theorem Embeds.eq_iff (h : Embeds q) : q n v = q n w ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ n ∣ v i - w i := by
  rw [← sub_eq_zero, ← map_sub, h]; rfl

theorem Embeds.dist_le (h : Embeds q) : q n v = q n w ↔ dist v w ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  rw [h.eq_iff, dist_pi_le_iff (by positivity)]
  simp only [pow_dvd_iff_norm, dist_eq_norm]

theorem Embeds.ext (h : Embeds q) (e : ∀ n, q n v = q n w) : v = w :=
  funext fun i => ext_of_toZModPow.1 fun n => by simpa [pow_dvd_iff, sub_eq_zero] using h.eq_iff.1 (e n) i

theorem Embeds.of_one (zero : ∀ v, q 0 v = 0) (succ : ∀ n v, ℓ • q (n + 1) v = q n v)
    (one : ∀ v, q 1 v = 0 → ∀ i, (ℓ : ℤ_[ℓ]) ∣ v i) : Embeds q := by
  have add (m n v) : ℓ ^ n • q (m + n) v = q m v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ← add_assoc, succ, ih]
  intro n
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    intro v
    suffices (∀ i, (ℓ : ℤ_[ℓ]) ∣ v i) → (q (n + 1) v = 0 ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ (n + 1) ∣ v i) from
      ⟨fun e => (this (one v (by rw [← add 1 n, add_comm, e, smul_zero]))).1 e,
        fun e => (this fun i => (dvd_pow_self _ n.succ_ne_zero).trans (e i)).2 e⟩
    intro h
    choose w hw using h
    obtain rfl : v = ℓ • w := by ext1 i; simp [hw]
    rw [map_nsmul, succ, ih]
    exact forall_congr' fun i => by rw [hw, pow_succ', mul_dvd_mul_iff_left (mod_cast hℓ.out.ne_zero)]

variable (ℓ r A) in
structure Frame where
  pt : ℕ → (Fin r → ℤ_[ℓ]) →+ A
  succ : ∀ n v, ℓ • pt (n + 1) v = pt n v
  embeds : Embeds pt
  one (P) : ℓ • P = 0 → ∃ v, pt 1 v = P

theorem exists_basis [Module (ZMod ℓ) A] (card : Nat.card A = ℓ ^ r) : Nonempty ((Fin r → ZMod ℓ) ≃+ A) := by
  have : Finite A := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ hℓ.out.ne_zero)
  rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod] at card
  exact ⟨(Module.finBasisOfFinrankEq (ZMod ℓ) A (Nat.pow_right_injective hℓ.out.two_le card)).equivFun.symm.toAddEquiv⟩

theorem exists_frame (div : ∀ P : A, ∃ Q, ℓ • Q = P) (card : Nat.card {P : A | ℓ • P = 0} = ℓ ^ r) : Nonempty (Frame ℓ r A) := by
  let T := (nsmulAddMonoidHom ℓ : A →+ A).ker
  obtain ⟨e⟩ := @exists_basis ℓ r _ T _ (AddCommGroup.zmodModule fun x => Subtype.ext x.2) card
  choose d hd using div
  let t (n : ℕ) (i : Fin r) : A := ℓ • d^[n] (e (Pi.single i 1))
  have ts (n i) : ℓ • t (n + 1) i = t n i := by simp only [t, Function.iterate_succ_apply', hd]
  have t0 (n i) : ℓ ^ n • t n i = 0 := by
    induction n with
    | zero => rw [pow_zero, one_smul]; exact (e _).2
    | succ n ih => rw [pow_succ, mul_smul, ts, ih]
  have cong {n i} {a b : ℕ} (h : (a : ZMod (ℓ ^ n)) = b) : a • t n i = b • t n i := by
    rw [nsmul_eq_mod_nsmul a (t0 n i), nsmul_eq_mod_nsmul b (t0 n i), (ZMod.natCast_eq_natCast_iff' ..).1 h]
  let q (n : ℕ) : (Fin r → ℤ_[ℓ]) →+ A := .mk' (fun v => ∑ i, (toZModPow n (v i)).val • t n i) fun v w => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (cong (by simp)).trans (add_smul ..)
  have succ (n v) : ℓ • q (n + 1) v = q n v := by
    simp only [q, AddMonoidHom.mk'_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, ts]
    exact cong (by rw [ZMod.natCast_zmod_val, ZMod.natCast_val, cast_toZModPow _ _ n.le_succ])
  have sum (z : Fin r → ℕ) : ∑ i, z i • t 1 i = e fun i => z i := by
    rw [show (fun i => (z i : ZMod ℓ)) = ∑ i, z i • Pi.single i 1 by ext; simp [Pi.single_apply]]
    simp only [t, Function.iterate_one, hd, map_sum, map_nsmul, AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_nsmul]
  refine ⟨q, succ, .of_one (fun v => ?_) succ fun v h i => ?_, fun P hP => ?_⟩
  · simp only [q, AddMonoidHom.mk'_apply, show ∀ i, t 0 i = 0 from fun i => (e _).2, smul_zero, Finset.sum_const_zero]
  · have := congrFun (e.map_eq_zero_iff.1 (Subtype.ext ((sum _).symm.trans h))) i
    rw [← pow_one (ℓ : ℤ_[ℓ]), pow_dvd_iff, ← ZMod.natCast_zmod_val (toZModPow 1 (v i)), ZMod.natCast_eq_zero_iff]
    exact (pow_one ℓ).dvd.trans ((ZMod.natCast_eq_zero_iff ..).1 this)
  · refine ⟨fun i => ((e.symm ⟨P, hP⟩ i).val : ℕ), Eq.trans ?_ ((sum fun i => (e.symm ⟨P, hP⟩ i).val).trans (by simp))⟩
    simp only [q, AddMonoidHom.mk'_apply]
    exact Finset.sum_congr rfl fun i _ => cong (by simp only [ZMod.natCast_zmod_val, map_natCast])

namespace Frame
variable (F : Frame ℓ r A)

theorem zero (v) : F.pt 0 v = 0 := (F.embeds 0 v).2 (by simp)

theorem exists_eq {P} (h : P ∈ tateModule ℓ A) : ∃ v, ∀ n, F.pt n v = P n := by
  have one (n v) : F.pt (n + 1) (ℓ ^ n • v) = F.pt 1 v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, map_nsmul, F.succ, ih]
  have ex (n) : ∃ v, F.pt n v = P n := by
    induction n with
    | zero => exact ⟨0, by simp [h.1]⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := F.one (P (n + 1) - F.pt (n + 1) v) (by rw [smul_sub, h.2, F.succ, hv, sub_self])
      exact ⟨v + ℓ ^ n • w, by rw [map_add, one, hw, add_sub_cancel]⟩
  have closed (n) : IsClosed {v | F.pt n v = P n} := by
    obtain ⟨w, hw⟩ := ex n
    simp only [← hw, F.embeds.dist_le]
    exact Metric.isClosed_closedBall
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {v | F.pt n v = P n})
    (fun n v (e : _ = _) => show _ = _ by rw [← F.succ, e, h.2]) ex (closed 0).isCompact closed
  exact ⟨v, Set.mem_iInter.1 hv⟩

def equiv : (Fin r → ℤ_[ℓ]) ≃+ tateModule ℓ A :=
  .ofBijective ((AddMonoidHom.pi F.pt).codRestrict (tateModule ℓ A) fun v => ⟨F.zero v, (F.succ · v)⟩)
    ⟨fun _ _ e => F.embeds.ext (congrFun (congrArg Subtype.val e)), fun P => (F.exists_eq P.2).imp fun _ e => Subtype.ext (funext e)⟩

theorem pt_smul (c : ℤ_[ℓ]) : F.pt n (c • v) = c.appr n • F.pt n v := by
  rw [← map_nsmul, F.embeds.eq_iff]
  exact fun i => by simpa [sub_mul] using (Ideal.mem_span_singleton.1 (appr_spec n c)).mul_right (v i)

theorem exists_matrix (φ : A →+ A) : ∃ M : Matrix (Fin r) (Fin r) ℤ_[ℓ], ∀ n v, φ (F.pt n v) = F.pt n (M *ᵥ v) := by
  choose M hM using fun i => F.exists_eq (P := fun n => φ (F.pt n (Pi.single i 1)))
    ⟨by simp [F.zero], fun n => by rw [← map_nsmul, F.succ]⟩
  refine ⟨(Matrix.of M)ᵀ, fun n v => ?_⟩
  rw [mulVec_transpose, vecMul_eq_sum]
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, F.pt_smul, map_nsmul, ← hM]
  rfl

theorem exists_rep {G : Type*} [Monoid G] [TopologicalSpace G] (act : G → A →+ A) (one : ∀ P, act 1 P = P)
    (mul : ∀ g h P, act (g * h) P = act g (act h P)) (cont : ∀ P g, ∀ᶠ h in 𝓝 g, act h P = act g P) :
    ∃ ρ : G →ₜ* Matrix (Fin r) (Fin r) ℤ_[ℓ], ∀ g n v, act g (F.pt n v) = F.pt n (ρ g *ᵥ v) := by
  choose ρ h using fun g => F.exists_matrix (act g)
  refine ⟨⟨⟨⟨ρ, ?_⟩, fun a b => ?_⟩, continuous_matrix fun i j => ?_⟩, h⟩
  · exact mulVec_injective (funext fun v => F.embeds.ext fun n => by rw [← h, one, one_mulVec])
  · exact mulVec_injective (funext fun v => F.embeds.ext fun n => by simp only [← mulVec_mulVec, ← h, mul])
  have : Continuous fun g => ρ g *ᵥ Pi.single j 1 := continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_neg_lt ℓ hε
    filter_upwards [cont (F.pt n (Pi.single j 1)) g] with a e
    rw [h, h, F.embeds.dist_le] at e
    exact e.trans_lt hn
  exact ((continuous_apply i).comp this).congr (by simp)

end Frame
end GaussianFoundations.Motives.Example
end
end

-- Motives/EllipticExample/Charpoly.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine Matrix PadicInt

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] {W : Affine k} [W.IsElliptic] {φ : Module.End ℤ W.Point} {a b : ℤ}
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℕ → (Fin 2 → ℤ_[ℓ]) →+ W.Point}

theorem HasDeg.le_of_kills (h : HasDeg φ b) (hb : 0 < b) (h2 : (2 : k) ≠ 0) (hq : Embeds q) {n} (e : ∀ v, φ (q n v) = 0) :
    ((ℓ : ℤ) ^ n) ^ 2 ≤ b := by
  lift b to ℕ using hb.le
  let f (z : Fin 2 → ZMod (ℓ ^ n)) := q n fun i => ((z i).val : ℕ)
  have : f.Injective := fun z w e => funext fun i => by
    simpa only [pow_dvd_iff, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using hq.eq_iff.1 e i
  have := (Set.encard_le_encard_of_injOn (s := .univ) (f := f) (t := {P | φ P = 0}) (fun z _ => e _) this.injOn).trans (h.encard_le (mod_cast hb) h2)
  simp at this
  exact_mod_cast this

theorem HasDeg.charpoly (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (ne : a ^ 2 ≠ 4 * b) (h2 : (2 : k) ≠ 0) (hq : Embeds q)
    {M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hM : ∀ n v, φ (q n v) = q n (M *ᵥ v)) : M.trace = a ∧ M.det = b := by
  obtain ⟨j, j0, hj⟩ := hφ.quadratic h
  have e : j • (M * M - a • M + b • 1) = 0 := mulVec_injective <| funext fun v => hq.ext fun n => by
    simpa only [smul_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, one_mulVec, zero_mulVec, map_zsmul, map_add, map_sub, map_zero, ← hM,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, LinearMap.zero_apply]
      using LinearMap.congr_fun hj (q n v)
  replace e (i j) := congrFun₂ ((smul_eq_zero_iff_right j0).1 e) i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at e
  simp [Matrix.mul_apply] at e
  rw [trace_fin_two, det_fin_two]
  by_contra H
  obtain ⟨e₁, e₂, e₃⟩ : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 := by
    have : M 0 0 + M 1 1 - a ≠ 0 := by clear * - e H; grind
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ this <;> clear * - e <;> grind
  have lt := (hφ.sq_le h).lt_of_ne ne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * b) (mod_cast hℓ.out.one_lt : (1 : ℤ) < ℓ)
  have big (m : ℤ) (hm : (ℓ : ℤ_[ℓ]) ^ n ∣ M 0 0 - m) := (hφ.affine h 1 m).le_of_kills (n := n) (by nlinarith [sq_nonneg (2 * m - a)]) h2 hq
    fun v => by
      change (1 : ℤ) • φ (q n v) - m • q n v = 0
      rw [one_smul, hM, ← map_zsmul, sub_eq_zero, hq.eq_iff]
      refine fun i => (hm.mul_right (v i)).trans (dvd_of_eq ?_)
      fin_cases i <;> simp [e₁, e₂, e₃, sub_mul]
  have hm := Ideal.mem_span_singleton.1 (appr_spec n (M 0 0))
  have l : ((M 0 0).appr n : ℤ) < ℓ ^ n := mod_cast appr_lt _ n
  generalize (M 0 0).appr n = m at hm l
  have b₁ := big m (by simpa)
  have b₂ := big (m - ℓ ^ n) (by simpa [← sub_add] using hm)
  generalize (ℓ : ℤ) ^ n = N at b₁ b₂ l hn
  have : N ^ 2 ≤ m * (N - m) + b := le_of_mul_le_mul_left (a := N)
    (by linarith [mul_le_mul_of_nonneg_left b₁ (sub_pos.2 l).le, mul_le_mul_of_nonneg_left b₂ m.cast_nonneg]) (by omega)
  linarith [sq_nonneg (2 * m - N), Int.le_self_sq N, sq_nonneg a]

end GaussianFoundations.Motives.Example
end
end

-- SlidingFunctions/EllipticCurves/Kernel.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Filter Matrix PadicInt Motives.Example

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] {W : Affine k} [W.IsElliptic] {φ : Module.End ℤ W.Point} {u v : k[X]}

theorem encard_ker (h : IsRep φ u v) (hu : 0 < u.natDegree) :
    ∀ᶠ c in cofinite, {P | φ P = 0}.encard = (u - C c * v).roots.toFinset.card := by
  have hg : W.Ψ₂Sq ≠ 0 := fun e => W.isUnit_Δ.ne_zero <| by
    have h₀ : W.b₆ = 0 := by simpa [Ψ₂Sq] using congrArg (fun a : k[X] => a.coeff 0) e
    have h₂ : W.b₂ = 0 := by simpa [Ψ₂Sq, -map_mul] using congrArg (fun a : k[X] => a.coeff 2) e
    have h₃ : (4 : k) = 0 := by simpa using congrArg (fun a : k[X] => a.coeff 3) e
    rw [Δ, h₀, h₂]
    linear_combination -2 * W.b₄ ^ 3 * h₃
  filter_upwards [(finite_setOfPred_isRoot hg).eventually_cofinite_notMem] with c hg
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

theorem encard_le {d : ℕ} (h : HasDeg φ d) (hd : 0 < d) : {P | φ P = 0}.encard ≤ d := by
  obtain ⟨u, v, h, e⟩ := h
  obtain rfl := Nat.cast_injective e
  obtain ⟨c, hc⟩ := (encard_ker h hd).exists
  rw [hc, Nat.cast_le, ← natDegree_eq_of_degree_eq (h.degree_sub c)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem card_ker (h : IsRep φ u v) (hs : (u.natDegree : k) ≠ v.natDegree) :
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
  obtain ⟨c, hc, hn⟩ := ((encard_ker h hu).and
    ((finite_setOfPred_isRoot hw).image fun x => u.eval x / v.eval x).eventually_cofinite_notMem).exists
  rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast, Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_eq_of_degree_eq (h.degree_sub c)]
  refine nodup_roots ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_)
  by_contra! e
  simp [sub_eq_zero] at e
  have hv : v.eval x ≠ 0 := by have := h.eval_ne x; grind
  exact hn ⟨x, by simp [wronskian, e]; ring, by simp [e, hv]⟩

variable {a b : ℤ} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℕ → (Fin 2 → ℤ_[ℓ]) →+ W.Point}

theorem le_of_kills (h : HasDeg φ b) (hb : 0 < b) (hq : Embeds q) {n} (e : ∀ v, φ (q n v) = 0) :
    ((ℓ : ℤ) ^ n) ^ 2 ≤ b := by
  lift b to ℕ using hb.le
  let f (z : Fin 2 → ZMod (ℓ ^ n)) := q n fun i => ((z i).val : ℕ)
  have : f.Injective := fun z w e => funext fun i => by
    simpa only [pow_dvd_iff, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using hq.eq_iff.1 e i
  have := (Set.encard_le_encard_of_injOn (s := .univ) (f := f) (t := {P | φ P = 0}) (fun z _ => e _) this.injOn).trans (encard_le h (mod_cast hb))
  simp at this
  exact_mod_cast this

theorem trace_det (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (hq : Embeds q)
    {M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hM : ∀ n v, φ (q n v) = q n (M *ᵥ v)) : M.trace = a ∧ M.det = b := by
  obtain ⟨j, j0, hj⟩ := hφ.quadratic h
  have e : j • (M * M - a • M + b • 1) = 0 := mulVec_injective <| funext fun v => hq.ext fun n => by
    simpa only [smul_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, one_mulVec, zero_mulVec, map_zsmul, map_add, map_sub, map_zero, ← hM,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, LinearMap.zero_apply]
      using LinearMap.congr_fun hj (q n v)
  replace e (i j) := congrFun₂ ((smul_eq_zero_iff_right j0).1 e) i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at e
  simp [Matrix.mul_apply] at e
  rw [trace_fin_two, det_fin_two]
  by_contra H
  obtain ⟨e₁, e₂, e₃⟩ : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 := by
    have : M 0 0 + M 1 1 - a ≠ 0 := by clear * - e H; grind
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ this <;> clear * - e <;> grind
  have lt := (hφ.sq_le h).lt_of_ne fun d => H <| by
    replace d : (a : ℤ_[ℓ]) ^ 2 = 4 * b := mod_cast d
    have : 2 * M 0 0 - a = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination 4 * e.1.1 + d - 4 * M 1 0 * e₁)
    clear * - this e e₁ e₃
    grind
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * b) (mod_cast hℓ.out.one_lt : (1 : ℤ) < ℓ)
  have big (m : ℤ) (hm : (ℓ : ℤ_[ℓ]) ^ n ∣ M 0 0 - m) := le_of_kills (hφ.affine h 1 m) (n := n) (by nlinarith [sq_nonneg (2 * m - a)]) hq
    fun v => by
      change (1 : ℤ) • φ (q n v) - m • q n v = 0
      rw [one_smul, hM, ← map_zsmul, sub_eq_zero, hq.eq_iff]
      refine fun i => (hm.mul_right (v i)).trans (dvd_of_eq ?_)
      fin_cases i <;> simp [e₁, e₂, e₃, sub_mul]
  have hm := Ideal.mem_span_singleton.1 (appr_spec n (M 0 0))
  have l : ((M 0 0).appr n : ℤ) < ℓ ^ n := mod_cast appr_lt _ n
  generalize (M 0 0).appr n = m at hm l
  have b₁ := big m (by simpa)
  have b₂ := big (m - ℓ ^ n) (by simpa [← sub_add] using hm)
  generalize (ℓ : ℤ) ^ n = N at b₁ b₂ l hn
  have : N ^ 2 ≤ m * (N - m) + b := le_of_mul_le_mul_left (a := N)
    (by linarith [mul_le_mul_of_nonneg_left b₁ (sub_pos.2 l).le, mul_le_mul_of_nonneg_left b₂ m.cast_nonneg]) (by omega)
  linarith [sq_nonneg (2 * m - N), Int.le_self_sq N, sq_nonneg a]

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- Motives/EllipticExample/Hasse.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine

variable {k : Type*} [Field k] [DecidableEq k]

section Law
variable {W : Affine k} {x₁ y₁ x₂ y₂ A B e u v : k} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
  (hA : A = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈)
  (hB : B = 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆)
  (he : e = (2 * y₁ + W.a₁ * x₁ + W.a₃) * (2 * y₂ + W.a₁ * x₂ + W.a₃))
include h₁ h₂ hA hB he

omit [DecidableEq k] in
theorem difference_det : (B + e) * (B - e) = 2 * A * (2 * (x₁ - x₂) ^ 2) := by
  rw [← sq_sub_sq, he, mul_pow, ← den_duplication_eq h₁.1, ← den_duplication_eq h₂.1, hA, hB]
  linear_combination (x₁ - x₂) ^ 2 * W.b_relation

theorem difference_law (h2 : (2 : k) ≠ 0) (h : u ≠ 0 ∨ v ≠ 0) (e₁ : u * (2 * (x₁ - x₂) ^ 2) = v * (B + e)) (e₂ : u * (B - e) = v * (2 * A)) :
    ∃ t ≠ 0, u = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 ∧ v = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 := by
  suffices u * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 = v * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 by
    generalize Point.some _ _ h₁ - .some _ _ h₂ = P at this
    clear * - this h
    cases P <;> simp [← Point.zero_def] at this ⊢ <;> grind
  have g₁ := den_duplication_eq h₁.1
  obtain rfl | hx := eq_or_ne x₁ x₂
  · obtain rfl | hy := eq_or_ne y₁ y₂
    · rw [sub_self]
      suffices v = 0 by simp [this]
      subst hA hB he
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero h₁ with g | g <;> apply mul_left_cancel₀ (mul_ne_zero h2 g)
      · linear_combination v * g₁ - e₁
      · linear_combination u * g₁ - e₂
    obtain rfl := (Y_eq_of_X_eq h₂.1 h₁.1 rfl).resolve_left hy.symm
    rw [← Point.neg_some h₁, sub_neg_eq_add, Point.xRep_add_self_of_Y_ne h₁ hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_assoc', eq_div_iff ((den_duplication_eq_zero_iff h₁.1).not.2 hy)]
    rw [hA, hB, he, negY] at e₂
    exact mul_left_cancel₀ h2 (by linear_combination e₂ + u * g₁)
  rw [Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 hx))]
  rw [hB, he, b₂, b₄, b₆] at e₁
  exact mul_left_cancel₀ h2 (by linear_combination e₁ - 2 * v * (equation_iff ..).1 h₁.1 - 2 * v * (equation_iff ..).1 h₂.1)

end Law

variable {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F] [Algebra R k] [Algebra F k]
  [IsScalarTower R F k]

variable (k) in
def frob : Module.End ℤ (W⁄k).Point := (Point.map (W' := W) (FiniteField.frobeniusAlgHom F k)).toIntLinearMap

theorem frob_some {x y : k} (h) : ∃ h', frob k W F (.some x y h) = .some (x ^ Fintype.card F) (y ^ Fintype.card F) h' := ⟨_, rfl⟩

theorem hasDeg_frob : HasDeg (frob k W F) (Fintype.card F) := by
  refine ⟨X ^ Fintype.card F, 1, ⟨by simp [Fintype.card_pos], fun h => ⟨1, ?_⟩⟩, by simp⟩
  obtain ⟨h', e⟩ := frob_some W F h
  simp [e]

theorem mem_range_of_pow_card {x : k} (h : x ^ Fintype.card F = x) : x ∈ Set.range (algebraMap F k) := by
  have : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
    rfl
  exact this.mem_range_of_isRoot (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card) (by simp [h])

theorem card_fixed : Nat.card {P | (frob k W F - 1) P = 0} = Nat.card (W⁄F).Point := by
  classical
  rw [← Nat.card_range_of_injective (Point.map_injective (W' := W) (Algebra.ofId F k))]
  congr 2
  ext P
  refine sub_eq_zero.trans ⟨fun e => ?_, fun ⟨Q, e⟩ => e ▸ Point.map_baseChange _ Q⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  obtain ⟨x, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).1
  obtain ⟨y, rfl⟩ := mem_range_of_pow_card F (Point.some.inj e).2
  exact ⟨.some x y ((W.baseChange_nonsingular (Algebra.ofId F k).injective x y).1 h), rfl⟩

theorem hasDeg_frob_sub [IsAlgClosed k] [(W⁄k).IsElliptic] (hq : Odd (Fintype.card F)) :
    HasDeg (frob k W F - 1) (Nat.card (W⁄F).Point) := by
  obtain ⟨m, hm⟩ := hq
  have hm0 : 0 < m := by have := Fintype.one_lt_card (α := F); omega
  have h2 : (2 : k) ≠ 0 := fun e => by
    have := congrArg (algebraMap F k) (FiniteField.cast_card_eq_zero F)
    rw [map_natCast, hm] at this
    simp [e] at this
  let E := W⁄k
  let Q : k[X] := X ^ (2 * m + 1)
  let A := (Q * X) ^ 2 - C E.b₄ * (Q * X) - C E.b₆ * (Q + X) - C E.b₈
  let B := C 2 * (Q + X) * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆
  let e := E.Ψ₂Sq ^ (m + 1)
  have he {x y} (h : E.Nonsingular x y) :
      e.eval x = (2 * y ^ Fintype.card F + E.a₁ * x ^ Fintype.card F + E.a₃) * (2 * y + E.a₁ * x + E.a₃) := by
    have h₁ : E.Ψ₂Sq.eval x = (2 * y + E.a₁ * x + E.a₃) ^ 2 := by simpa [Ψ₂Sq] using den_duplication_eq h.1
    let f := (FiniteField.frobeniusAlgHom F k).restrictScalars R
    have h₂ : f (2 * y + algebraMap R k W.a₁ * x + algebraMap R k W.a₃) = 2 * f y + algebraMap R k W.a₁ * f x + algebraMap R k W.a₃ := by
      simp only [map_add, map_mul, map_ofNat, f.commutes]
    change (2 * y + E.a₁ * x + E.a₃) ^ Fintype.card F = 2 * y ^ Fintype.card F + E.a₁ * x ^ Fintype.card F + E.a₃ at h₂
    rw [← h₂, eval_pow, h₁, hm, ← pow_mul, ← pow_succ]
    rfl
  have dN : (B + e).natDegree = 4 * m + 3 := by
    have de : e.natDegree ≤ (m + 1) * 3 := natDegree_pow_le_of_le _ E.natDegree_Ψ₂Sq_le
    have dB : (C 2 * X * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆).natDegree ≤ 4 * m + 2 := by
      unfold Q
      compute_degree
      omega
    have dC := natDegree_C_mul_X_pow (4 * m + 3) _ h2
    rw [show B + e = C 2 * X ^ (4 * m + 3) + (C 2 * X * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆ + e) by
      unfold B Q; ring, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega)), dC]
  have dD : (C 2 * (Q - X) ^ 2).natDegree = 4 * m + 2 := by
    rw [natDegree_C_mul h2, natDegree_pow, Polynomial.natDegree_X_pow_sub_X (by omega)]; ring
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd (B + e) (C 2 * (Q - X) ^ 2)
  generalize gcd (B + e) (C 2 * (Q - X) ^ 2) = w at hu hv
  rw [hu] at dN
  rw [hv] at dD
  obtain ⟨w0, u0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * u) (by omega))
  obtain ⟨-, v0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * v) (by omega))
  have hd : u.natDegree = v.natDegree + 1 := by rw [natDegree_mul w0 ‹_›] at dN dD; omega
  have hw : u * (B - e) = v * (2 * A) := by
    suffices (B + e) * (B - e) = 2 * A * (C 2 * (Q - X) ^ 2) from mul_left_cancel₀ w0 (by rw [hu, hv] at this; linear_combination this)
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, h⟩ := exists_point E x
    obtain ⟨h', -⟩ := frob_some W F h
    simpa [Q, hm] using difference_det (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, hm]) (by simp [B, Q, E, hm]) (he h)
  have H : IsRep (frob k W F - 1) u v := by
    refine ⟨degree_lt_degree (by omega), fun {x y} h => ?_⟩
    obtain ⟨h', -⟩ := frob_some W F h
    have : u * (C 2 * (Q - X) ^ 2) = v * (B + e) := by rw [hu, hv]; ring
    have hcop : IsCoprime u v := (gcd_isUnit_iff u v).1 huv
    exact difference_law (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, hm]) (by simp [B, Q, E, hm]) (he h) h2
      (aeval_ne_zero_of_isCoprime hcop x) (by simpa [Q, hm] using congrArg (eval x) this)
      (by simpa using congrArg (eval x) hw)
  exact ⟨u, v, H, by rw [← H.card_ker h2 (by simp [hd]), card_fixed]⟩

end GaussianFoundations.Motives.Example
end
end

-- SlidingFunctions/EllipticCurves/Hasse.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial WeierstrassCurve Affine Motives.Example

variable {k : Type*} [Field k]

theorem exists_powerSum (W : Affine k) (n : ℕ) :
    ∃ s : k[X], 2 * s.natDegree ≤ 3 * n ∧ ∀ {x y}, W.Equation x y → s.eval x = y ^ n + W.negY x y ^ n := by
  obtain ⟨h, dh, eh⟩ : ∃ h : k[X], h.natDegree ≤ 1 ∧ ∀ x, h.eval x = -W.a₁ * x - W.a₃ := ⟨C (-W.a₁) * X - C W.a₃, by compute_degree, by simp⟩
  obtain ⟨g, dg, eg⟩ : ∃ g : k[X], g.natDegree ≤ 3 ∧ ∀ x, g.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    ⟨X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆, by compute_degree, by simp⟩
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨C 2, by simp, fun _ => by norm_num⟩
  | one => exact ⟨h, by omega, fun _ => by rw [eh, negY]; ring⟩
  | more n hs ht =>
    obtain ⟨s, ds, es⟩ := hs
    obtain ⟨t, dt, et⟩ := ht
    refine ⟨h * t + g * s, ?_, fun {x y} e => ?_⟩
    · have := natDegree_add_le_of_le (natDegree_mul_le (p := h) (q := t)) (natDegree_mul_le (p := g) (q := s))
      omega
    have : -W.a₁ * x - W.a₃ = y + W.negY x y := by rw [negY]; ring
    rw [eval_add, eval_mul, eval_mul, es e, et e, eh, eg, this, ← (equation_iff ..).1 e,
      show y ^ 2 + W.a₁ * x * y + W.a₃ * y = -(y * W.negY x y) by rw [negY]; ring]
    ring

section Law
variable {W : Affine k} {x₁ y₁ x₂ y₂ A B G u v : k} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
  (hA : A = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.b₆ * (x₁ + x₂) - W.b₈)
  (hB : B = 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆)
  (hG : G = (x₁ + x₂ + 2 * W.a₂) * (x₁ * x₂) + W.a₄ * (x₁ + x₂) + 2 * W.a₆ + (y₁ * y₂ + W.negY x₁ y₁ * W.negY x₂ y₂))
include h₁ h₂ hA hB hG

theorem sub_det : G * (B - G) = A * (x₁ - x₂) ^ 2 := by
  have e₁ := (equation_iff ..).1 h₁.1
  have e₂ := (equation_iff ..).1 h₂.1
  subst hA hB hG
  simp only [negY, b₂, b₄, b₆, b₈]
  linear_combination -(2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 * e₁ -
    ((W.a₁ * x₁ + W.a₃) ^ 2 + 4 * (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) * e₂

theorem sub_law [DecidableEq k] (h : u ≠ 0 ∨ v ≠ 0) (e₁ : u * (x₁ - x₂) ^ 2 = v * G) (e₂ : u * (B - G) = v * A) :
    ∃ t ≠ 0, u = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 ∧ v = t * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 := by
  suffices u * (Point.some _ _ h₁ - .some _ _ h₂).xRep 1 = v * (Point.some _ _ h₁ - .some _ _ h₂).xRep 0 by
    generalize Point.some _ _ h₁ - .some _ _ h₂ = P at this
    clear * - this h
    cases P <;> simp [← Point.zero_def] at this ⊢ <;> grind
  have g₁ := (equation_iff ..).1 h₁.1
  obtain rfl | hx := eq_or_ne x₁ x₂
  · obtain rfl | hy := eq_or_ne y₁ y₂
    · rw [sub_self]
      suffices v = 0 by simp [this]
      obtain rfl : G = B := by rw [hG, hB, negY, b₂, b₄, b₆]; linear_combination 2 * g₁
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero h₁ with g | g <;> apply mul_left_cancel₀ g
      · linear_combination -v * hB - e₁
      · linear_combination -v * hA - e₂
    obtain rfl := (Y_eq_of_X_eq h₂.1 h₁.1 rfl).resolve_left hy.symm
    rw [← Point.neg_some h₁, sub_neg_eq_add, Point.xRep_add_self_of_Y_ne h₁ hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_assoc', eq_div_iff ((den_duplication_eq_zero_iff h₁.1).not.2 hy)]
    obtain rfl : G = 0 := by simp only [hG, negY]; linear_combination -2 * g₁
    linear_combination e₂ - u * hB + v * hA
  rw [Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 hx))]
  simp only [hG, negY] at e₁
  linear_combination e₁ - v * g₁ - v * (equation_iff ..).1 h₂.1

end Law

theorem degree_frob_sub [DecidableEq k] [IsAlgClosed k] {R : Type*} [CommRing R] (W : Affine R) (F : Type*) [Field F] [Fintype F] [Algebra R F]
    [Algebra R k] [Algebra F k] [IsScalarTower R F k] [(W⁄k).IsElliptic] : HasDeg (frob k W F - 1) (Nat.card (W⁄F).Point) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let E := W⁄k
  obtain ⟨s, ds, es⟩ := exists_powerSum E (q + 1)
  let Q : k[X] := X ^ q
  let A := (Q * X) ^ 2 - C E.b₄ * (Q * X) - C E.b₆ * (Q + X) - C E.b₈
  let B := C 2 * (Q + X) * (Q * X) + C E.b₂ * (Q * X) + C E.b₄ * (Q + X) + C E.b₆
  let G := (Q + X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s
  have hG {x y} (h : E.Nonsingular x y) : G.eval x =
      (x ^ q + x + 2 * E.a₂) * (x ^ q * x) + E.a₄ * (x ^ q + x) + 2 * E.a₆ + (y ^ q * y + E.negY (x ^ q) (y ^ q) * E.negY x y) := by
    have : E.negY (x ^ q) (y ^ q) = E.negY x y ^ q := W.baseChange_negY (FiniteField.frobeniusAlgHom F k) x y
    simp only [G, Q, eval_add, eval_mul, eval_C, eval_pow, eval_X, es h.1, this, pow_succ]
  have dN : G.natDegree = 2 * q + 1 := by
    have dB : ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆)).natDegree ≤ 2 * q := by
      unfold Q
      compute_degree
      omega
    have dC := natDegree_X_pow (R := k) (2 * q + 1)
    rw [show G = X ^ (2 * q + 1) + ((X + C (2 * E.a₂)) * (Q * X) + C E.a₄ * (Q + X) + C (2 * E.a₆) + s) by
      unfold G Q; ring, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega)), dC]
  have dD : ((Q - X) ^ 2).natDegree = 2 * q := by rw [natDegree_pow, Polynomial.natDegree_X_pow_sub_X hq]
  obtain ⟨u, v, hu, hv, huv⟩ := extract_gcd G ((Q - X) ^ 2)
  generalize gcd G ((Q - X) ^ 2) = w at hu hv
  rw [hu] at dN
  rw [hv] at dD
  obtain ⟨w0, u0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * u) (by omega))
  obtain ⟨-, v0⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := w * v) (by omega))
  have hd : u.natDegree = v.natDegree + 1 := by rw [natDegree_mul w0 ‹_›] at dN dD; omega
  have hw : u * (B - G) = v * A := by
    suffices G * (B - G) = A * (Q - X) ^ 2 from mul_left_cancel₀ w0 (by linear_combination this + A * hv - (B - G) * hu)
    refine Polynomial.funext fun x => ?_
    obtain ⟨y, h⟩ := exists_point E x
    obtain ⟨h', -⟩ := frob_some W F h
    simpa [Q] using sub_det (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
  have H : IsRep (frob k W F - 1) u v := by
    refine ⟨degree_lt_degree (by omega), fun {x y} h => ?_⟩
    obtain ⟨h', -⟩ := frob_some W F h
    have : u * (Q - X) ^ 2 = v * G := by rw [hu, hv]; ring
    exact sub_law (A := A.eval x) (B := B.eval x) h' h (by simp [A, Q, E, q]) (by simp [B, Q, E, q]) (hG h)
      (aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 huv) x) (by simpa [Q] using congrArg (eval x) this)
      (by simpa using congrArg (eval x) hw)
  exact ⟨u, v, H, by rw [← card_ker H (by simp [hd]), card_fixed]⟩

theorem hasse {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card F + 1 - Nat.card W.toAffine.Point : ℤ) ^ 2 ≤ 4 * Nat.card F := by
  classical
  have := Fintype.ofFinite F
  let k := AlgebraicClosure F
  have : (W.toAffine⁄k).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  refine ((hasDeg_frob (k := k) W.toAffine F).congr rfl (by simp)).sq_le ((degree_frob_sub W.toAffine F).congr rfl ?_)
  change (Nat.card W.toAffine.Point : ℤ) = _
  ring

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- Motives/Limits/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open Filter Topology Lin.Sub

structure GaussianFoundations.Motives.SubspaceLimitRule (𝒰 : Ultrafilter ℕ) (L L' : Lin) [World L] [World L'] where
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  To {ι : Type} [Finite ι] (X : ℕ → L.Sub ι) (Y : L'.Sub ι) : Prop
  to_top {ι : Type} [Finite ι] : To (ι := ι) (fun _ => ⊤) ⊤
  to_inf {ι : Type} [Finite ι] {X X' Y Y'} : To (ι := ι) X Y → To X' Y' → To (fun n => X n ⊓ X' n) (Y ⊓ Y')
  to_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} : To X Y → To (fun n => (X n).map f) (Y.map f)
  to_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} : To X Y → To (fun n => (X n).comap f) (Y.comap f)
  to_perm {ι : Type} [Finite ι] (g) {X Y} : To (ι := ι) X Y → To (fun n => perm g (X n)) (perm g Y)
  tendsto_rk {ι : Type} [Finite ι] {X Y} : To (ι := ι) X Y → Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y))
  complete {ι : Type} [Finite ι] {X : ℕ → L.Sub ι} : (∀ ε > 0, ∃ X' Y', To X' Y' ∧ ∀ᶠ n in 𝒰, dist (X' n) (X n) ≤ ε) → ∃ Y, To X Y
  ht_le {ι : Type} [Finite ι] {X Y} {C : ℝ} : To (ι := ι) X Y →
    (∀ ε > 0, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z ≤ C + ε) → Bdl Y ∧ ht Y ≤ C
  divs : Submodule ℝ (L.Div × L'.Div)
  tendsto_vol {ι : Type} [Finite ι] {D : ι → L.Div} {D' : ι → L'.Div} {X Y} : To X Y → (∀ i, (D i, D' i) ∈ divs) →
    Tendsto (fun n => vol D (X n)) 𝒰 (𝓝 (vol D' Y))

namespace GaussianFoundations.Motives.SubspaceLimitRule
end GaussianFoundations.Motives.SubspaceLimitRule
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.SubspaceLimitRule
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] {Λ : SubspaceLimitRule 𝒰 L L'} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]
  {X X' : ℕ → L.Sub ι} {Y Y' : L'.Sub ι} {C : ℝ}

variable (𝒰) in
def GaussianFoundations.Motives.SubspaceLimitRule.IsTame (X : ℕ → L.Sub ι) : Prop := ∀ ε > 0, ∃ C, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z ≤ C

theorem GaussianFoundations.Motives.SubspaceLimitRule.IsTame.of_ht_le (h : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) ≤ C) : IsTame 𝒰 X :=
  fun _ e => ⟨C, h.mono fun n h => ⟨X n, h.1, by simpa using e.le, h.2⟩⟩

def GaussianFoundations.Motives.SubspaceLimitRule.lim (Λ : SubspaceLimitRule 𝒰 L L') (X : ℕ → L.Sub ι) : L'.Sub ι := Classical.epsilon (Λ.To X)

theorem GaussianFoundations.Motives.SubspaceLimitRule.to_lim (h : ∃ Y, Λ.To X Y) : Λ.To X (Λ.lim X) := Classical.epsilon_spec h

theorem GaussianFoundations.Motives.SubspaceLimitRule.to_bot (Λ : SubspaceLimitRule 𝒰 L L') : Λ.To (ι := ι) (fun _ => ⊥) ⊥ := by
  have e {L : Lin} : (⊤ : L.Sub ι).map (0 : Mat ι ι) = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [eq_comm]
  simpa only [e] using Λ.to_map (0 : Mat ι ι) Λ.to_top

namespace GaussianFoundations.Motives.SubspaceLimitRule.To
end GaussianFoundations.Motives.SubspaceLimitRule.To
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.SubspaceLimitRule GaussianFoundations.Motives.SubspaceLimitRule.To

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.inf (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => X n ⊓ X' n) (Y ⊓ Y') := Λ.to_inf h h'
protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.map (h : Λ.To X Y) (f : Mat ι κ) : Λ.To (fun n => (X n).map f) (Y.map f) := Λ.to_map f h
protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.comap (h : Λ.To X Y) (f : Mat κ ι) : Λ.To (fun n => (X n).comap f) (Y.comap f) := Λ.to_comap f h
protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.perm (h : Λ.To X Y) (g) : Λ.To (fun n => perm g (X n)) (perm g Y) := Λ.to_perm g h

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.prod {X'} {Y' : L'.Sub κ} (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => (X n).prod (X' n)) (Y.prod Y') :=
  (h.comap _).inf (h'.comap _)

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.sup (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => X n ⊔ X' n) (Y ⊔ Y') := by
  simpa only [Lin.Sub.sup_eq_map] using (h.prod h').map _

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.finsetInf {β : Type*} {s : Finset β} {X : β → ℕ → L.Sub ι} {Y} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n => s.inf (X · n)) (s.inf Y) := by
  induction s using Finset.cons_induction with
  | empty => exact Λ.to_top
  | cons a s _ i => rw [Finset.forall_mem_cons] at h; simpa only [Finset.inf_cons] using h.1.inf (i h.2)

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.finsetSup {β : Type*} {s : Finset β} {X : β → ℕ → L.Sub ι} {Y} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n => s.sup (X · n)) (s.sup Y) := by
  induction s using Finset.cons_induction with
  | empty => exact Λ.to_bot
  | cons a s _ i => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sup_cons] using h.1.sup (i h.2)

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.inter {X : α → ℕ → L.Sub ι} {Y} (h : ∀ a, Λ.To (X a) (Y a)) : Λ.To (fun n => inter (X · n)) (inter Y) :=
  .finsetInf fun a _ => h a

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.pi {X : α → ℕ → L.Sub ι} {Y} (h : ∀ a, Λ.To (X a) (Y a)) : Λ.To (fun n => Lin.Sub.pi (X · n)) (Lin.Sub.pi Y) :=
  .inter fun a => (h a).comap _

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, ℕ → L.Sub (ι a)} {Y : ∀ a, L'.Sub (ι a)} (h : ∀ a, Λ.To (X a) (Y a)) :
    Λ.To (fun n => sigma (X · n)) (sigma Y) := .inter fun a => (h a).comap _

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.reindex (h : Λ.To X Y) (e : ι ≃ κ) : Λ.To (fun n => (X n).reindex e) (Y.reindex e) := h.comap _
protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.left (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).left κ) (Y.left κ) := .inter fun _ => h.comap _
protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.right (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).right κ) (Y.right κ) := .inter fun _ => h.comap _

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.pow {X} {Y : L'.Sub Unit} (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).pow κ) (Y.pow κ) :=
  .inter fun _ => h.comap _

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.tens {X'} {Y' : L'.Sub κ} (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => (X n).tens (X' n)) (Y.tens Y') :=
  (h.left κ).inf (h'.right ι)

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.relImage {R} {R' : L'.Sub (ι ⊕ κ)} (r : Λ.To R R') (h : Λ.To X Y) : Λ.To (fun n => (R n).relImage (X n)) (R'.relImage Y) :=
  ((h.comap _).inf r).map _

protected theorem GaussianFoundations.Motives.SubspaceLimitRule.To.relPreimage {R} {R' : L'.Sub (κ ⊕ ι)} (r : Λ.To R R') (h : Λ.To X Y) :
    Λ.To (fun n => (R n).relPreimage (X n)) (R'.relPreimage Y) := ((h.comap _).inf r).map _

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.aut {X} {Y : L'.Sub Unit} (h : Λ.To X Y) {τ : ℕ → Aut L} {τ' : Aut L'} (g : Λ.To (fun n => Aut.graph (τ n)) (Aut.graph τ')) :
    Λ.To (fun n => τ n • X n) (τ' • Y) := g.relImage h

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.tendsto_rk (h : Λ.To X Y) : Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y)) := Λ.tendsto_rk h

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.tendsto_excess₂ (h : Λ.To X Y) (h' : Λ.To X' Y') : Tendsto (fun n => exc (X n) (X' n)) 𝒰 (𝓝 (exc Y Y')) :=
  (h.sup h').tendsto_rk.sub h'.tendsto_rk

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.tendsto_dist (h : Λ.To X Y) (h' : Λ.To X' Y') : Tendsto (fun n => dist (X n) (X' n)) 𝒰 (𝓝 (dist Y Y')) :=
  (h.tendsto_excess₂ h').add (h'.tendsto_excess₂ h)

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.dist_le (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ᶠ n in 𝒰, dist (X n) (X' n) ≤ C) : dist Y Y' ≤ C :=
  le_of_tendsto (h.tendsto_dist h') e

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.le' (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ᶠ n in 𝒰, X n ≤ X' n) : Y ≤ Y' :=
  excess_eq_zero₂.1 ((le_of_tendsto (h.tendsto_excess₂ h') (e.mono fun _ e => (excess_eq_zero₂.2 e).le)).antisymm (exc_nonneg ..))

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.le (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ n, X n ≤ X' n) : Y ≤ Y' := h.le' h' (.of_forall e)
theorem GaussianFoundations.Motives.SubspaceLimitRule.To.unique (h : Λ.To X Y) (h' : Λ.To X Y') : Y = Y' := (h.le h' fun _ => le_rfl).antisymm (h'.le h fun _ => le_rfl)
theorem GaussianFoundations.Motives.SubspaceLimitRule.To.lim_eq (h : Λ.To X Y) : Λ.lim X = Y := (to_lim ⟨_, h⟩).unique h

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.of_near (h : ∀ ε > 0, ∃ X' Y', Λ.To X' Y' ∧ (∀ᶠ n in 𝒰, dist (X' n) (X n) ≤ ε) ∧ dist Y' Y ≤ ε) : Λ.To X Y := by
  obtain ⟨Z, z⟩ := Λ.complete fun ε e => let ⟨_, _, t, a, _⟩ := h ε e; ⟨_, _, t, a⟩
  convert z
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨X', Y', t, a, b⟩ := h _ (half_pos e)
  linarith [t.dist_le z a, dist_triangle_left Y Z Y']

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.congr_dist (h : Λ.To X Y) (e : Tendsto (fun n => dist (X n) (X' n)) 𝒰 (𝓝 0)) : Λ.To X' Y :=
  of_near fun _ p => ⟨_, _, h, e.eventually_le_const p, by simpa using p.le⟩

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.congr (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, X n = X' n) : Λ.To X' Y :=
  h.congr_dist (tendsto_const_nhds.congr' (e.mono fun n e => by simp [e]))

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.ht_le (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) ≤ C) : Bdl Y ∧ ht Y ≤ C :=
  Λ.ht_le h fun ε p => e.mono fun n e => ⟨X n, e.1, by simpa using p.le, by linarith⟩

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.ht_le_of_tendsto {a : ℕ → ℝ} (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) ≤ a n) (t : Tendsto a 𝒰 (𝓝 C)) : Bdl Y ∧ ht Y ≤ C :=
  Λ.ht_le h fun ε p => (e.and (t.eventually_le_const (lt_add_of_pos_right C p))).mono fun n e =>
    ⟨X n, e.1.1, by simpa using p.le, e.1.2.trans e.2⟩

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.neutral (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Neutral (X n)) : Neutral Y := neutral_iff_le.2 (h.ht_le (e.mono fun _ => neutral_iff_le.1))

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.on {S : Set Site} (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, On S (X n)) : On S Y := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable_family fun n : {n // On S (X n)} => n.2
  exact ⟨T, l, c, fun g f => ((h.perm g).congr (e.mono fun n e => On.fixed (o ⟨n, e⟩) f)).unique h⟩

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.tendsto_vol {D : ι → L.Div} {D' : ι → L'.Div} (h : Λ.To X Y) (d : ∀ i, (D i, D' i) ∈ Λ.divs) :
    Tendsto (fun n => vol D (X n)) 𝒰 (𝓝 (vol D' Y)) := Λ.tendsto_vol h d

variable {V : L.Div} {V' : L'.Div}

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.tendsto_lenAt (h : Λ.To X Y) (d : (V, V') ∈ Λ.divs) (f : Mat ι κ) : Tendsto (fun n => lenAt V f (X n)) 𝒰 (𝓝 (lenAt V' f Y)) :=
  ((h.map _).tendsto_vol (by rintro (i | i); exacts [zero_mem Λ.divs, neg_mem d])).neg

theorem GaussianFoundations.Motives.SubspaceLimitRule.degree_eq₂ (d : (V, V') ∈ Λ.divs) : ddeg V = ddeg V' := by
  simpa using Λ.tendsto_vol (ι := Unit) Λ.to_top fun _ => d

theorem GaussianFoundations.Motives.SubspaceLimitRule.To.tendsto_distAt (h : Λ.To X Y) (h' : Λ.To X' Y') (d : (V, V') ∈ Λ.divs) :
    Tendsto (fun n => distAt V (X n) (X' n)) 𝒰 (𝓝 (distAt V' Y Y')) := by
  simp only [distAt, degree_eq₂ d]
  exact (((((h.prod h').tendsto_lenAt d _).const_mul _).div_const _).sub h.tendsto_rk).sub h'.tendsto_rk

end

theorem GaussianFoundations.Motives.SubspaceLimitRule.smul_mem_divisors {V : L.Div} {V' : L'.Div} (d : (V, V') ∈ Λ.divs) (c : ℝ) : (c • V, c • V') ∈ Λ.divs := Λ.divs.smul_mem c d

def GaussianFoundations.Motives.SubspaceLimitRule.fixed (Λ : SubspaceLimitRule 𝒰 L L) : Class L := ⟨fun X => Λ.To (fun _ => X) X, Λ.to_top, To.inf, (To.map · _), (To.comap · _)⟩

theorem GaussianFoundations.Motives.SubspaceLimitRule.closed_fixed (Λ : SubspaceLimitRule 𝒰 L L) : Λ.fixed.Closed := fun _ _ => isClosed_of_closure_subset fun _ h => To.of_near fun ε e =>
  let ⟨_, m, d⟩ := Metric.mem_closure_iff.1 h ε e
  have d := (dist_comm ..).trans_le d.le
  ⟨_, _, m, .of_forall fun _ => d, d⟩

end
end
end
end

-- Motives/Limits/Flags.lean
section
noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set GaussianFoundations.Flag
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] {Λ : SubspaceLimitRule 𝒰 L L'} {ι : Type} [Finite ι]
  {y z : ℕ → Flag (L.Sub ι)} {v w : Flag (L'.Sub ι)} {t : ℝ}

structure Tends (Λ : SubspaceLimitRule 𝒰 L L') (y : ℕ → Flag (L.Sub ι)) (w : Flag (L'.Sub ι)) : Prop where
  unifSq : UnifSq 𝒰 y
  step : ∀ᵐ t, Λ.To (y · t) (w t)

theorem To.squeeze {X : ℕ → L.Sub ι} {Y} (h : ∀ ε > 0, ∃ A A' B B', Λ.To A A' ∧ Λ.To B B' ∧ (∀ n, A n ≤ X n ∧ X n ≤ B n) ∧ A' ≤ Y ∧ Y ≤ B' ∧
    rk B' - rk A' < ε) : Λ.To X Y := .of_near fun ε e => by
  obtain ⟨A, A', B, B', a, b, l, l', l'', r⟩ := h ε e
  refine ⟨A, A', a, ((b.tendsto_rk.sub a.tendsto_rk).eventually_le_const r).mono fun n r => ?_, ?_⟩
  · linarith [dist_of_le (l n).1, rk_mono (l n).2]
  · linarith [dist_of_le l', rk_mono l'']

theorem countable_jumps (w : Flag (L.Sub ι)) : {t | ¬ContinuousAt (fun t => rk (w t)) t}.Countable :=
  Antitone.countable_not_continuousAt fun _ _ l => rk_mono (w.antitone l)

theorem ae_continuousAt (w : Flag (L.Sub ι)) : ∀ᵐ t, ContinuousAt (fun t => rk (w t)) t := (countable_jumps w).measure_zero _

theorem exists_sub_lt {f : ℝ → ℝ} (c : ContinuousAt f t) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, f (t - δ) - f (t + δ) < ε := by
  have : Tendsto (fun δ => f (t - δ) - f (t + δ)) (𝓝 0) (𝓝 (f t - f t)) :=
    (c.tendsto.comp (Continuous.tendsto' (by fun_prop) _ _ (by simp))).sub (c.tendsto.comp (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
  exact (this.eventually_lt_const (by simpa)).exists_gt

theorem to_step {Y : ℝ → L'.Sub ι} (n : Near w Y) (d : Dense {s | Λ.To (y · s) (Y s)}) (c : ContinuousAt (fun t => rk (w t)) t) :
    Λ.To (y · t) (w t) := .squeeze fun ε e => by
  obtain ⟨δ, p, r⟩ := exists_sub_lt c e
  obtain ⟨a, ha, a₁, a₂⟩ := d.exists_between (lt_add_of_pos_right t p)
  obtain ⟨b, hb, b₁, b₂⟩ := d.exists_between (sub_lt_self t p)
  exact ⟨_, _, _, _, ha, hb, fun n => ⟨(y n).antitone a₁.le, (y n).antitone b₂.le⟩, (n a₁).2, (n b₂).1, by linarith [rk_mono (n a₂).1, rk_mono (n b₁).2]⟩

theorem near_self (w : Flag (L.Sub ι)) : Near w w := fun _ _ l => ⟨w.antitone l.le, w.antitone l.le⟩

theorem exists_shift {P : ℝ → Prop} (h : ∀ᵐ t, P t) : ∃ θ : ℝ, ∀ q : ℚ, P (q - θ) :=
  (ae_all_iff.2 fun q : ℚ => (Measure.measurePreserving_sub_left volume (q : ℝ)).quasiMeasurePreserving.ae h).exists

theorem unifSq_comp (h : UnifSq 𝒰 y) {φ : ℝ → ℝ} (s : Score φ) : UnifSq 𝒰 fun n => (y n).comp φ s := fun ε e => by
  obtain ⟨C, D, g⟩ := s.growth
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (2 * C ^ 2)
  obtain ⟨R, r⟩ := h δ p
  refine ⟨2 * C ^ 2 * R + 2 * D ^ 2, r.mono fun n r => le_trans ?_ ((mul_le_mul_of_nonneg_left r (by positivity)).trans lt.le)⟩
  rw [sqTail, sqTail, integral_comp _ _ _, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) ((integrable_sqTail ..).const_mul _) (.of_forall fun x => ?_)
  refine max_le ?_ (by positivity)
  have a := pow_le_pow_left₀ (abs_nonneg _) (g x) 2
  have b := mul_le_mul_of_nonneg_left (le_max_left (x ^ 2 - R) 0) (sq_nonneg C)
  nlinarith [sq_nonneg (C * |x| - D), sq_abs (φ x), (let hCongr1 := sq_abs x; congr(C ^ 2 * ($hCongr1)))]

namespace Tends

theorem of_dense {Y : ℝ → L'.Sub ι} (u : UnifSq 𝒰 y) (n : Near w Y) (d : Dense {s | Λ.To (y · s) (Y s)}) : Λ.Tends y w :=
  ⟨u, (ae_continuousAt w).mono fun _ => to_step n d⟩

theorem to_step (h : Λ.Tends y w) (c : ContinuousAt (fun t => rk (w t)) t) : Λ.To (y · t) (w t) :=
  SubspaceLimitRule.to_step (near_self w) (Measure.dense_of_ae h.step) c

theorem unique (h : Λ.Tends y v) (h' : Λ.Tends y w) : v = w := ext_ae ((h.step.and h'.step).mono fun _ h => h.1.unique h.2)

theorem congr (h : Λ.Tends y w) (e : ∀ᶠ n in 𝒰, y n = z n) : Λ.Tends z w :=
  ⟨fun ε p => (h.unifSq ε p).imp fun _ r => (r.and e).mono fun _ h => h.2 ▸ h.1, h.step.mono fun t h => h.congr (e.mono fun _ e => by rw [e])⟩

theorem integral_joint (h : Λ.Tends y v) (h' : Λ.Tends z w) {f : ℝ × ℝ → ℝ} (c : Continuous f) (C : ℝ)
    (g : ∀ p, |f p| ≤ C * (p.1 ^ 2 + p.2 ^ 2 + 1)) : Tendsto (fun n => ∫ p, f p ∂joint (y n) (z n)) 𝒰 (𝓝 (∫ p, f p ∂joint v w)) := by
  refine tendsto_integral_plane (Measure.dense_of_ae (h.step.and h'.step)) (by simp) (fun s a t b => ?_) c (fun _ => integrable_joint _ _ c g)
    (integrable_joint _ _ c g) fun ε pos => ?_
  · simpa only [joint_quadrant] using (a.1.inf b.2).tendsto_rk
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (8 * C)
  have : 0 ≤ C := by simpa using (abs_nonneg _).trans (g 0)
  obtain ⟨R, r, ⟨a, b⟩, c, d⟩ := ((eventually_ge_atTop 1).and (((h.unifSq.eventually p).and (h'.unifSq.eventually p)).and
    ((v.tendsto_sqTail.eventually_le_const p).and (w.tendsto_sqTail.eventually_le_const p)))).exists
  exact ⟨_, isCompact_closedBall 0 (2 * R), (integral_outside v w R r g).trans (by nlinarith),
    (a.and b).mono fun i h => (integral_outside _ _ R r g).trans (by nlinarith)⟩

protected theorem pair (h : Λ.Tends y v) (h' : Λ.Tends z w) : Tendsto (fun n => pair (y n) (z n)) 𝒰 (𝓝 (pair v w)) :=
  h.integral_joint h' (by fun_prop) 1 fun p => abs_le.2 ⟨by nlinarith [sq_nonneg (p.1 + p.2)], by nlinarith [sq_nonneg (p.1 - p.2)]⟩

protected theorem dist (h : Λ.Tends y v) (h' : Λ.Tends z w) : Tendsto (fun n => dist (y n) (z n)) 𝒰 (𝓝 (dist v w)) :=
  h.integral_joint h' (by fun_prop) 1 fun p => by
    rw [abs_abs]; nlinarith [abs_sub p.1 p.2, sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - 1), sq_nonneg (|p.2| - 1)]

protected theorem d2 (h : Λ.Tends y v) (h' : Λ.Tends z w) : Tendsto (fun n => d2 (y n) (z n)) 𝒰 (𝓝 (d2 v w)) :=
  (h.integral_joint h' (by fun_prop) 2 fun p => by rw [abs_sq]; nlinarith [sq_nonneg (p.1 + p.2)]).sqrt

protected theorem integral (h : Λ.Tends y v) {f : ℝ → ℝ} (c : Continuous f) (C : ℝ) (g : ∀ x, |f x| ≤ C * (x ^ 2 + 1)) :
    Tendsto (fun n => ∫ x, f x ∂(y n).law) 𝒰 (𝓝 (∫ x, f x ∂v.law)) := by
  have : 0 ≤ C := by simpa using (abs_nonneg _).trans (g 0)
  simpa only [integral_fst _ _ f] using h.integral_joint h (f := fun p => f p.1) (by fun_prop) C fun p => by nlinarith [g p.1, sq_nonneg p.2]

protected theorem mean (h : Λ.Tends y v) : Tendsto (fun n => (y n).mean) 𝒰 (𝓝 v.mean) :=
  h.integral (by fun_prop) 1 fun x => by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

protected theorem norm (h : Λ.Tends y v) : Tendsto (fun n => ‖y n‖) 𝒰 (𝓝 ‖v‖) := by simpa using (h.pair h).sqrt

protected theorem comp (h : Λ.Tends y w) {φ : ℝ → ℝ} (s : Score φ) (c : Continuous φ) : Λ.Tends (fun n => (y n).comp φ s) (w.comp φ s) := by
  refine ⟨unifSq_comp h.unifSq s, (((countable_jumps w).image φ).ae_notMem volume).mono fun t m => ?_⟩
  obtain e | e | ⟨a, e⟩ := s.cases t
  · simpa only [comp_apply_bot _ s fun x => not_le.1 (e x)] using Λ.to_bot
  · simpa only [comp_apply_top _ s e] using Λ.to_top
  simp only [comp_apply _ s e]
  refine h.to_step (by_contra fun j => m ⟨a, j, le_antisymm ?_ ((e a).2 le_rfl)⟩)
  exact le_of_tendsto (c.continuousWithinAt (s := Iio a)) (eventually_nhdsWithin_of_forall fun x l => (not_le.1 (mt (e x).1 l.not_ge)).le)

protected theorem shift (h : Λ.Tends y w) (c : ℝ) : Λ.Tends (fun n => (y n).shift c) (w.shift c) := h.comp _ (by fun_prop)
protected theorem smul (h : Λ.Tends y w) (c : ℝ) : Λ.Tends (fun n => c • y n) (c • w) := h.comp _ (by fun_prop)

private theorem to_add (h : ∀ q : ℚ, Λ.To (y · q) (v q) ∧ Λ.To (z · (t - q)) (w (t - q))) (c : ContinuousAt (fun t => rk ((v + w) t)) t) :
    Λ.To (fun n => (y n + z n) t) ((v + w) t) := .squeeze fun ε e => by
  obtain ⟨δ, p, r⟩ := exists_sub_lt c e
  have low : Tendsto (fun A : Finset ℚ => rk (A.sup fun a => v a ⊓ w (t - a))) atTop (𝓝 ((joint v w).real {p | ∃ a : ℚ, a ≤ p.1 ∧ t - a ≤ p.2})) := by
    simp only [← joint_finsetSup]
    refine tendsto_real _ (fun A => by measurability) fun x => ?_
    by_cases k : ∃ a : ℚ, a ≤ x.1 ∧ t - a ≤ x.2
    · obtain ⟨a, k⟩ := k; exact (eventually_mem_finset a).mono fun A m => iff_of_true ⟨a, m, k⟩ ⟨a, k⟩
    · exact .of_forall fun A => iff_of_false (fun ⟨a, _, m⟩ => k ⟨a, m⟩) k
  have le : rk ((v + w) (t + δ)) ≤ (joint v w).real {p | ∃ a : ℚ, a ≤ p.1 ∧ t - a ≤ p.2} := by
    rw [rk_add]; refine measureReal_mono fun x (l : t + δ ≤ x.1 + x.2) => ?_
    obtain ⟨a, _, _⟩ := exists_rat_btwn (show t - x.2 < x.1 by linarith)
    exact ⟨a, by linarith, by linarith⟩
  have up := (continuous_rk.tendsto _).comp (tendsto_finset_inf_glb fun a : ℚ => v a ⊔ w (t - a))
  rw [← Flag.add_apply] at up
  obtain ⟨A, lt⟩ := ((up.sub low).eventually_lt_const (u := ε) (by linarith [rk_mono ((v + w).antitone (sub_le_self t p.le))])).exists
  refine ⟨_, _, _, _, .finsetSup (s := A) fun a _ => (h a).1.inf (h a).2, .finsetInf (s := A) fun a _ => (h a).1.sup (h a).2, fun n => ⟨?_, ?_⟩, ?_, ?_, lt⟩
  all_goals first | exact Finset.sup_le fun a _ => inf_le_add _ _ (by simp) | exact Finset.le_inf fun a _ => add_le_sup _ _ (by simp)

protected theorem add (h : Λ.Tends y v) (h' : Λ.Tends z w) : Λ.Tends (fun n => y n + z n) (v + w) := by
  refine ⟨h.unifSq.add h'.unifSq, (ae_continuousAt (v + w)).mono fun t c => ?_⟩
  obtain ⟨θ, k⟩ := exists_shift (h.step.and ((Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae h'.step))
  have e {L : Lin} [World L] (a b : Flag (L.Sub ι)) : a.shift θ + b.shift (-θ) = a + b := by simp [shift_add, add_shift]
  simpa only [e] using to_add (Λ := Λ) (t := t) (y := fun n => (y n).shift θ) (z := fun n => (z n).shift (-θ)) (v := v.shift θ) (w := w.shift (-θ))
    (fun q => by simpa only [shift_apply, sub_neg_eq_add, sub_add] using k q) (by rwa [e])

protected theorem map (h : Λ.Tends y w) {f : ℕ → Flag.Map (L.Sub ι) (L.Sub ι)} {f' : Flag.Map (L'.Sub ι) (L'.Sub ι)} (s : ∀ n, (f n).IsSpec)
    (k : ∀ X Y, Λ.To X Y → Λ.To (fun n => f n (X n)) (f' Y)) : Λ.Tends (fun n => (y n).map (f n)) (w.map f') :=
  ⟨by simpa only [UnifSq, sqTail, (s _).law] using h.unifSq, h.step.mono fun _ => k _ _⟩

protected theorem perm (h : Λ.Tends y w) (g) : Λ.Tends (fun n => (y n).map (.ofEmb (perm g))) (w.map (.ofEmb (perm g))) :=
  h.map (fun _ => Map.isSpec_ofSpec _) fun _ _ k => k.perm g

theorem aut {y : ℕ → L.SubspaceFlag} {w : L'.SubspaceFlag} (h : Λ.Tends y w) {τ : ℕ → Aut L} {τ' : Aut L'} (g : Λ.To (fun n => Aut.graph (τ n)) (Aut.graph τ')) :
    Λ.Tends (fun n => τ n • y n) (τ' • w) := h.map (fun n => ⟨Aut.rk_smul (τ n)⟩) fun _ _ k => k.aut g

theorem neutral (h : Λ.Tends y w) (e : ∀ᶠ n in 𝒰, (y n).In (Neutral ·)) : w.In (Neutral ·) :=
  in_of_ae _ (closed_neutral ι) (h.step.mono fun t k => k.neutral (e.mono fun _ e => e t))

theorem on {S : Set Site} (h : Λ.Tends y w) (e : ∀ᶠ n in 𝒰, (y n).In (On S ·)) : w.In (On S ·) :=
  in_of_ae _ (On.closed S ι) (h.step.mono fun t k => k.on (e.mono fun _ e => e t))

end Tends
end GaussianFoundations.Motives.SubspaceLimitRule
end
end

-- Motives/Limits/Rounding.lean
section
noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set GaussianFoundations.Flag
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] {Λ : SubspaceLimitRule 𝒰 L L'} {y : ℕ → L.SubspaceFlag} {w : L'.SubspaceFlag}

structure Stepwise (Λ : SubspaceLimitRule 𝒰 L L') (S : Finset ℝ) (y : ℕ → L.SubspaceFlag) (w : L'.SubspaceFlag) : Prop where
  lawSupportedInSeq (n) : (y n).LawSupportedIn S
  w_lawSupportedIn : w.LawSupportedIn S
  step (t) : Λ.To (y · t) (w t)

theorem Stepwise.mono {S T} (h : Λ.Stepwise S y w) (l : S ⊆ T) : Λ.Stepwise T y w := ⟨fun n => (h.1 n).mono l, h.2.mono l, h.3⟩

theorem Tends.exists_round (h : Λ.Tends y w) {ε : ℝ} (e : 0 < ε) :
    ∃ z v, (∀ᶠ S in atTop, Λ.Stepwise S z v) ∧ (∀ᶠ n in 𝒰, d2 (z n) (y n) ≤ ε) ∧ d2 v w ≤ ε := by
  obtain ⟨θ, lim⟩ := exists_shift h.step
  obtain ⟨δ, p, small⟩ := exists_rat_btwn (half_pos e)
  have q : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨R, r, a, b⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((tendsto_pow_atTop two_ne_zero).eventually
    ((h.unifSq.eventually q).and (w.tendsto_sqTail.eventually_le_const q)))).exists
  let ψ (x : ℝ) : ℝ := δ * ⌊(δ : ℝ)⁻¹ * (x + θ)⌋ + -θ
  let φ x := max (min (ψ x) R) (-R)
  have s : Score φ := (Score.max _).comp ((Score.min _).comp ((Score.add _).comp ((Score.mul p.le).comp
    (Score.floor.comp ((Score.mul (by positivity)).comp (.add _))))))
  have near x : x - δ < ψ x ∧ ψ x ≤ x := by
    constructor <;> linarith [(le_inv_mul_iff₀ p).1 (Int.floor_le ((δ : ℝ)⁻¹ * (x + θ))), (inv_mul_lt_iff₀ p).1 (Int.lt_floor_add_one ((δ : ℝ)⁻¹ * (x + θ)))]
  have fin : (range φ).Finite := by
    refine ((((finite_Icc ⌊(δ : ℝ)⁻¹ * (-R + θ)⌋ ⌊(δ : ℝ)⁻¹ * (R + δ + θ)⌋).image fun k : ℤ => (δ : ℝ) * k + -θ).insert R).insert (-R)).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain k | k | ⟨k, _, _⟩ : φ x = -R ∨ φ x = R ∨ ψ x = φ x ∧ -R ≤ ψ x ∧ ψ x ≤ R := by simp only [φ]; generalize ψ x = u; clear * - r; grind
    exacts [.inl k, .inr (.inl k), .inr (.inr ⟨_, by constructor <;> gcongr <;> linarith [near x], k⟩)]
  have d {L : Lin} [World L] (z : L.SubspaceFlag) (l : z.sqTail (R ^ 2) ≤ ε ^ 2 / 4) : d2 (z.comp φ s) z ≤ ε := by
    refine le_of_sq_le_sq ?_ e.le
    have i := (z.integrable_sqTail (R ^ 2)).const_mul 2
    rw [d2_comp_sq]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (i.add (integrable_const (2 * δ ^ 2 : ℝ))) (.of_forall fun x => ?_)).trans ?_
    · have u : |φ x - x| ≤ max (|x| - R) 0 + δ := by
        have k := near x; simp only [φ]; generalize ψ x = u at k; generalize (δ : ℝ) = d at k; clear * - k r; grind
      have v : max (|x| - R) 0 ^ 2 ≤ max (x ^ 2 - R ^ 2) 0 := by
        obtain k | k := le_total (|x| - R) 0
        · simp [max_eq_right k]
        · rw [max_eq_left k]; exact le_max_of_le_left (by nlinarith [sq_abs x])
      simp only [Pi.add_apply]
      linarith [pow_le_pow_left₀ (abs_nonneg _) u 2, sq_abs (φ x - x), sq_nonneg (max (|x| - R) 0 - δ)]
    · rw [integral_add' i (integrable_const _), integral_const_mul, ← sqTail]; simp; nlinarith
  have sc {L : Lin} [World L] (z : L.SubspaceFlag) : (z.comp φ s).LawSupportedIn fin.toFinset := z.lawSupportedIn_comp s (Finset.measurableSet _) (by simp)
  refine ⟨fun n => (y n).comp φ s, w.comp φ s, (eventually_ge_atTop _).mono fun _ => Stepwise.mono ⟨fun _ => sc _, sc _, fun t => ?_⟩, a.mono fun _ => d _, d _ b⟩
  obtain e | e | ⟨a, e⟩ := s.cases t
  · simpa only [comp_apply_bot _ s fun x => not_le.1 (e x)] using Λ.to_bot
  · simpa only [comp_apply_top _ s e] using Λ.to_top
  have : ψ a = a := (near a).2.antisymm ((e _).1 (by simpa [φ, ψ, p.ne'] using (e a).2 le_rfl))
  simp only [comp_apply _ s e]
  rw [← this]; simpa using! lim (δ * ⌊(δ : ℝ)⁻¹ * (a + θ)⌋)

set_option maxHeartbeats 900000 in
theorem exists_coefficients (S : Finset ℝ) (f : ℝ × ℝ → ℝ) : ∃ c : ℝ × ℝ →₀ ℝ, ∀ {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α},
    y.LawSupportedIn S → z.LawSupportedIn S → ∫ p, f p ∂joint y z = ∑ q ∈ c.support, c q * rk (y q.1 ⊓ z q.2) := by
  obtain ⟨c, h⟩ : ∃ c : ℝ × ℝ →₀ ℝ, ∀ p ∈ S ×ˢ S, f p = c.sum fun q r => r * (Ici q).indicator 1 p := by
    induction S ×ˢ S using Finset.induction_on_max_value (f := fun p : ℝ × ℝ => toLex p) with
    | empty => simp
    | insert a T n m i =>
    obtain ⟨c, h⟩ := i
    refine ⟨c + .single a (f a - c.sum fun q r => r * (Ici q).indicator 1 a), fun p k => ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (by simp)]
    obtain rfl | k := Finset.mem_insert.1 k
    · simp
    · simp [← h p k, show ¬a ≤ p from fun l => n (toLex.injective ((m p k).antisymm (Prod.Lex.toLex_mono l)) ▸ k)]
  refine ⟨c, fun {_ _ _ _ y z} a b => ?_⟩
  rw [integral_congr_ae (((ae_fst y z a).and (ae_snd y z b)).mono fun p m => h p (Finset.mem_product.2 m))]
  refine (integral_finsetSum (μ := joint y z) (f := fun q p => c q * (Ici q).indicator 1 p) c.support
    fun q _ => ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul (c q)).trans (Finset.sum_congr rfl fun q _ => ?_)
  simp [integral_const_mul, ← joint_quadrant]

end GaussianFoundations.Motives.SubspaceLimitRule
end
end

-- Motives/ArtinInduction/CurveLFunctions.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Complex Filter Set Induction
variable {G : Type*} [Group G] [TopologicalSpace G] {χ : G → ℂ} {n : ℕ} {s : ℂ}

theorem IsRationalCharacter.eq_of_isConj (h : IsRationalCharacter χ) {a b : G} (c : IsConj a b) : χ a = χ b := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 c
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨n, π, rfl⟩ := h; dsimp only; rw [map_mul π, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  | zero => rfl
  | add _ _ _ _ x y => simp [x, y]
  | smul _ _ _ x => simp [x]

namespace Induction
variable (U : Set Nat.Primes) (g : Nat.Primes → G)

def coeffs (χ : G → ℂ) : Nat.Primes → ℕ → ℂ := U.indicator fun p k => χ (g p ^ (k + 1))

def logCurveLFunction (χ : G → ℂ) (s : ℂ) : ℂ := ∑' q, term (coeffs U g χ) s q

variable [CompactSpace G]

theorem coeffs_le (c : Continuous χ) : ∃ C, ∀ p k, ‖coeffs U g χ p k‖ ≤ C :=
  (c.bounded_above_of_compact_support (.of_compactSpace _)).imp fun C h p k => by
    by_cases m : p ∈ U <;> simp [coeffs, m, h, (norm_nonneg _).trans (h 1)]

theorem hasSum_logCurveLFunction (c : Continuous χ) (l : 1 < s.re) : HasSum (term (coeffs U g χ) s) (logCurveLFunction U g χ s) :=
  (summable_term (coeffs_le U g c).choose_spec l).hasSum

open Polynomial in
theorem hasProd_det (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (l : 1 < s.re) :
    HasProd (fun p : U => (1 - (p.1.1 : ℂ) ^ (-s) • π (g p)).det⁻¹) (exp (logCurveLFunction U g (π · |>.trace) s)) := by
  let A := U.indicator fun p => (π (g p)).charpoly.roots
  have e : powers A = coeffs U g (π · |>.trace) := by ext p k; by_cases m : p ∈ U <;> simp [powers, A, coeffs, m, trace_pow]
  refine (hasProd_subtype_iff_mulIndicator (f := fun p : Nat.Primes => (1 - (p.1 : ℂ) ^ (-s) • π (g p)).det⁻¹)).2 <|
    (hasProd_powers (A := A) (fun p => ?_) l (e ▸ hasSum_logCurveLFunction U g (map_continuous π).matrix_trace l)).congr_fun fun p => ?_
  all_goals by_cases m : p ∈ U; swap; simp [A, m]
  · simpa only [A, indicator_of_mem m] using norm_root π (g p)
  · simp only [A, indicator_of_mem m, mulIndicator_of_mem m]; congr 1
    convert det_aeval (π (g p)) (1 - (p.1 : ℂ) ^ (-s) • X) <;> simp [mul_comm]

end Induction

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {c : Curve D Z} {ℓ r : ℕ} [Fact ℓ.Prime]

theorem Curve.isConj_frob {g : Z.ker} {p : Nat.Primes} {v} (h : IsConj g (c.colour (p, v))) : IsConj (Z.real (Real.log p) * g) (c.frob (p, v)) := by
  obtain ⟨u, e⟩ := isConj_iff.1 h
  refine isConj_iff.2 ⟨u, ?_⟩
  rw [← Z.real_mul_phase (c.frob _), c.pos_frob, ← show u * g * u.1⁻¹ = Z.phase (c.frob (p, v)) from congrArg Subtype.val e, ← mul_assoc, ← Z.real_comm]
  simp only [mul_assoc]

theorem Curve.HasLFunctions.oneClass : c.HasLFunctions → c.OneClass := fun ⟨_, h, _⟩ => ⟨fun p g => ⟨_, (h p g).mono fun _ => isConj_frob⟩⟩

theorem Curve.HasLFunctions.obeysRiemann {S : GaloisData ℓ r} : c.HasLFunctions → c.HasTraces S → S.ObeysRiemann := by
  rintro ⟨g, conj, H⟩ ⟨φ, t, rat, sparse, h⟩
  obtain ⟨g, rfl⟩ := Nat.Primes.coe_nat_injective.surjective_comp_right g
  have good : ∀ᶠ p in atTop, ∀ q : p.Prime, ⟨p, q⟩ ∈ c.good :=
    Nat.cofinite_eq_atTop ▸ ((eventually_cofinite.1 c.eventually_good).image (·.1)).eventually_cofinite_notMem.mono fun p n q =>
      by_contra fun m => n ⟨_, m, rfl⟩
  refine S.obeysRiemann_of_trace (g := g) (fun n π => ?_) rat sparse (good.mono fun p m good i k _ => ?_)
  · obtain ⟨k, f, d, zero, prod⟩ := H n π
    have cont := (map_continuous π).matrix_trace
    have an (s : ℂ) (p : 0 < s.re) := d.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds p)
    refine obey_of_sparse (t := ∅) (fun _ _ => by simp [Asymptotics.isBigO_zero]) (coeffs_le c.good (g ·) cont) (bounded cont g)
      (good.mono fun p m q _ => (indicator_of_mem (m q) (fun (p : Nat.Primes) k => (π (g p ^ (k + 1))).trace)).symm)
      ⟨fun s => f s / (s - 1) ^ k, fun s p => (an s p).meromorphicAt.div (by fun_prop),
        fun s l => ⟨_, hasSum_logCurveLFunction _ _ cont l, (prod s l).unique (hasProd_det c.good (g ·) π l)⟩, fun s p a b => ?_⟩
    have := pow_ne_zero k (sub_ne_zero.2 b)
    exact ⟨(an s p).div (by fun_prop) this, div_ne_zero (mt (zero s p) a) this⟩
  let P : Nat.Primes := ⟨p, good.prime⟩
  obtain ⟨v, j, h⟩ := ((conj P (m good.prime)).and (h P i)).exists
  obtain ⟨σ, f⟩ := exists_isFrobenius good.prime
  obtain ⟨t, x, y⟩ := h σ f k
  rw [← map_pow, good.trace_pow f.mod, Int.cast_inj] at x
  rw [← x, good.intTrace_eq, ← rat.eq_of_isConj (j.pow k)] at y
  exact mul_left_cancel₀ (mod_cast (good.rpow_pos _).ne') y

end GaussianFoundations.Motives
end
end

