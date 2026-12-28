import Mathlib

open MeasureTheory Set Filter Complex
open scoped Real Topology ComplexConjugate

noncomputable section
namespace BT01

/-!
# Noisy Poisson data on the positive integers

Write g = f - 1. Its even Poisson extension is the real part of an analytic
transform F. Contract F into the disk and divide out the first N samples by
Schwarz's lemma, carrying an explicit error at every division. On the scale
L = log (log m) / 16 this gives exponential decay away from the imaginary
axis. A rectangle and an integrable estimate near the axis recover the mass.

For sharpness, take the boundary real part of an exponential times a finite
Blaschke product. The exponential suppresses the remaining samples and sets
the phase at i. Integrating the derivative along [0,i] recovers a weighted
mass exactly. The weight differs from a constant by an error with integral
at most 5/6.
-/

def hp : Set ℂ := {z | 0 < z.re}

lemma hp_open : IsOpen hp := Complex.isOpen_re_gt 0

lemma real_mem {a : ℝ} (ha : 0 < a) : (a : ℂ) ∈ hp := by
  simpa [hp] using ha

lemma rc_ne {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  intro e
  simp [e] at h

def fac (a : ℝ) (z : ℂ) := ((a : ℂ) - z) / (a + z)

lemma den_ne {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.re) :
    (a : ℂ) + z ≠ 0 := rc_ne (by simp only [add_re, ofReal_re]; linarith)

lemma fac_d {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ (fac a) z := by
  unfold fac
  fun_prop (disch := exact den_ne ha hz)

lemma fac_eq (a : ℝ) (z : ℂ) :
    ‖(a : ℂ) + z‖ ^ 2 - ‖(a : ℂ) - z‖ ^ 2 = 4 * a * z.re := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im]
  ring

lemma fac_norm {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.re) : ‖fac a z‖ ≤ 1 := by
  rw [fac, norm_div, div_le_iff₀ (norm_pos_iff.mpr (den_ne ha hz)), one_mul]
  exact le_of_sq_le_sq (by nlinarith [fac_eq a z]) (norm_nonneg _)

lemma fac_lt {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ hp) : ‖fac a z‖ < 1 := by
  change 0 < z.re at hz
  rw [fac, norm_div, div_lt_iff₀ (norm_pos_iff.mpr (den_ne ha hz.le)), one_mul]
  nlinarith [fac_eq a z, norm_nonneg ((a : ℂ) - z), norm_nonneg ((a : ℂ) + z)]

lemma fac_decay {a : ℝ} (ha : 1 ≤ a) {z : ℂ}
    (hx : 0 < z.re) (hu : z.re ≤ 1) (hy : |z.im| ≤ 1) :
    ‖fac a z‖ ≤ Real.exp (-z.re / 4 * a⁻¹) := by
  have ha' : 0 < a := by linarith
  have h := norm_pos_iff.mpr (den_ne ha' hx.le)
  have he : ‖(a : ℂ) + z‖ ^ 2 ≤ 5 * a ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, ofReal_re, ofReal_im]
    rcases abs_le.mp hy with ⟨hy₁, hy₂⟩
    nlinarith [sq_nonneg (a - z.re), mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+z.re by linarith)]
  have h1 : ‖fac a z‖ ^ 2 ≤ 1 + 2 * (-z.re / 4 * a⁻¹) := by
    rw [fac, norm_div, div_pow, div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left he hx.le
    field_simp
    nlinarith [congrArg (fun t : ℝ => t * a) (fac_eq a z)]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [← Real.exp_nat_mul]
  push_cast
  exact h1.trans (by linarith [Real.add_one_le_exp (2 * (-z.re / 4 * a⁻¹))])

def blas (n : ℕ) (z : ℂ) := ∏ k ∈ Finset.range n, fac (↑k + 1) z

lemma blas_decay (n : ℕ) {z : ℂ}
    (hx : 0 < z.re) (hu : z.re ≤ 1) (hy : |z.im| ≤ 1) :
    ‖blas n z‖ ≤ Real.exp (-z.re / 4 * (harmonic n : ℝ)) := by
  simp only [blas, norm_prod, harmonic, Rat.cast_sum, Rat.cast_inv,
    Nat.cast_add, Nat.cast_one, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => fac_decay (by simp) hx hu hy)

/- Disk coordinates centered at a positive real sample. The divided
difference at zero also handles the removable singularity. -/

def cay (a : ℝ) (w : ℂ) : ℂ := a * (1 - w) / (1 + w)

lemma one_add_ne {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 + w ≠ 0 := by
  have hw' := mem_ball_zero_iff.mp hw
  intro e
  have : w = -1 := by linear_combination e
  simp [this] at hw'

lemma cay_mem {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cay a w ∈ hp := by
  have hw' := mem_ball_zero_iff.mp hw
  have h := normSq_pos.mpr (one_add_ne hw)
  change 0 < (cay a w).re
  rw [cay, div_re, ← add_div]
  apply div_pos _ h
  have he : ‖w‖^2 < 1 := by nlinarith [norm_nonneg w]
  rw [Complex.sq_norm, normSq_apply] at he
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im, add_re, add_im]
  nlinarith [mul_pos ha (sub_pos.mpr he)]

lemma cay_fac {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ hp) : cay a (fac a z) = z := by
  have hf := one_add_ne (mem_ball_zero_iff.mpr (fac_lt ha hz))
  have hn := den_ne ha (show 0 < z.re from hz).le
  rw [cay, div_eq_iff hf, fac]
  field_simp
  ring

lemma split_step {F : ℂ → ℂ} {B a : ℝ} (ha : 0 < a)
    (hd : DifferentiableOn ℂ F hp) (hb : ∀ z ∈ hp, ‖F z‖ ≤ B) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G hp ∧
      (∀ z ∈ hp, ‖G z‖ ≤ B + ‖F a‖) ∧
      ∀ z ∈ hp, F z = F a + fac a z * G z := by
  let H := F ∘ cay a
  have hc : DifferentiableOn ℂ (cay a) (Metric.ball 0 1) := by
    intro w hw
    unfold cay
    fun_prop (disch := exact one_add_ne hw)
  have hh : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    hd.comp hc (fun _ hw => cay_mem ha hw)
  have h0 : H 0 = F a := by simp [H, cay]
  have hm : MapsTo H (Metric.ball 0 1) (Metric.closedBall (H 0) (B + ‖F a‖)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm_sub, h0]
    exact (norm_sub_le _ _).trans (add_le_add_left (hb _ (cay_mem ha hw)) _)
  have hfs : MapsTo (fac a) hp (Metric.ball 0 1) :=
    fun _ hz => mem_ball_zero_iff.mpr (fac_lt ha hz)
  refine ⟨dslope H 0 ∘ fac a, ?_, ?_, ?_⟩
  · exact ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).mpr hh).comp
      (fun z hz => (fac_d ha (show 0 < z.re from hz).le).differentiableWithinAt) hfs
  · intro z hz
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hh hm (hfs hz)
  · intro z hz
    have h := sub_smul_dslope H 0 (fac a z)
    rw [sub_zero, smul_eq_mul, h0, show H (fac a z) = F z from congrArg F (cay_fac ha hz)] at h
    rw [Function.comp_apply, h]
    ring

/- Each step costs at most 4(N+1) in the bound on the remaining samples. -/

lemma blas_le (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) : ‖blas n z‖ ≤ 1 := by
  rw [blas, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => fac_norm (by positivity) hz)

lemma fac_gap {N k j : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ N) :
    1 ≤ (2 * ((N : ℝ) + 1)) * ‖fac (↑j) (↑k)‖ := by
  have ha : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hb : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have hc : (k : ℝ) ≤ N := by exact_mod_cast hk
  rw [fac, norm_div, ← ofReal_natCast, ← ofReal_sub, ← ofReal_add,
    norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_neg (by linarith : (j : ℝ) - k < 0), abs_of_pos (by linarith : 0 < (j : ℝ) + k),
    ← mul_div_assoc, le_div_iff₀ (by linarith)]
  nlinarith

def err (N : ℕ) (e : ℝ) (i : ℕ) : ℝ := (4 * (N + 1 : ℝ)) ^ i * e

lemma err_step (N : ℕ) (e : ℝ) (i : ℕ) :
    err N e (i+1) = (4 * (N + 1 : ℝ)) * err N e i := by
  unfold err
  rw [pow_succ]
  ring

lemma split_samples {F : ℂ → ℂ} {N : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hd : DifferentiableOn ℂ F hp) (hb : ∀ z ∈ hp, ‖F z‖ ≤ 1)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ N → ‖F k‖ ≤ e)
    (i : ℕ) (hi : i ≤ N) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G hp ∧
      (∀ z ∈ hp, ‖G z‖ ≤ 1 + err N e i) ∧
      (∀ k : ℕ, i < k → k ≤ N → ‖G k‖ ≤ err N e i) ∧
      ∀ z ∈ hp, ‖F z - blas i z * G z‖ ≤ err N e i := by
  induction i with
  | zero =>
    refine ⟨F, hd, ?_, ?_, ?_⟩
    · intro z hz
      simpa [err] using (hb z hz).trans (le_add_of_nonneg_right he)
    · intro k hk hk'
      simpa [err] using hs k hk hk'
    · intro z _
      simpa [blas, err] using he
  | succ i ih =>
    obtain ⟨G, hdG, hbG, hsG, hFG⟩ := ih (by omega)
    have h₀ : 0 ≤ err N e i := by unfold err; positivity
    have h₁ := hsG (i+1) (by omega) hi
    have h₂ : 2 * err N e i ≤ err N e (i+1) := by
      rw [err_step]
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) N]
    obtain ⟨H, hdH, hbH, hGH⟩ := split_step (show 0 < ((i+1 : ℕ) : ℝ) by positivity) hdG hbG
    simp only [ofReal_natCast] at hbH hGH
    refine ⟨H, hdH, ?_, ?_, ?_⟩
    · intro z hz
      exact (hbH z hz).trans (by linarith)
    · intro k hki hk
      have hkp : (↑k : ℂ) ∈ hp := by simp [hp]; omega
      have h₃ : ‖fac (↑(i+1 : ℕ)) (↑k)‖ * ‖H k‖ ≤ 2 * err N e i := by
        rw [← norm_mul, eq_sub_of_add_eq' (hGH _ hkp).symm]
        exact (norm_sub_le _ _).trans (by linarith [hsG k (by omega) hk])
      have hg := fac_gap (show 1 ≤ i+1 by omega) hki hk
      rw [err_step]
      calc
        _ ≤ (2 * ((N : ℝ) + 1)) * ‖fac (↑(i+1 : ℕ)) (↑k)‖ * ‖H k‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hg
        _ ≤ (2 * ((N : ℝ) + 1)) * (2 * err N e i) := by
          rw [mul_assoc]
          gcongr
        _ = _ := by ring
    · intro z hz
      have h₃ : blas (i+1) z = blas i z * fac (↑(i+1 : ℕ)) z := by
        simp [blas, Finset.prod_range_succ]
      rw [h₃, show F z - blas i z * fac (↑(i+1 : ℕ)) z * H z =
          F z - blas i z * G z + blas i z * G (↑(i+1 : ℕ)) by rw [hGH z hz]; ring]
      refine (norm_add_le _ _).trans (le_trans ?_ h₂)
      rw [norm_mul, two_mul]
      apply add_le_add (hFG z hz)
      exact (mul_le_of_le_one_left (norm_nonneg _) (blas_le i (show 0 < z.re from hz).le)).trans h₁

lemma interp {F : ℂ → ℂ} {N : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hd : DifferentiableOn ℂ F hp) (hb : ∀ z ∈ hp, ‖F z‖ ≤ 1)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ N → ‖F k‖ ≤ e)
    {z : ℂ} (hx : 0 < z.re) (hu : z.re ≤ 1) (hy : |z.im| ≤ 1) :
    ‖F z‖ ≤ Real.exp (-z.re / 4 * (harmonic N : ℝ)) + 2 * err N e N := by
  obtain ⟨G, _, hbG, _, hFG⟩ := split_samples he hd hb hs N le_rfl
  have hb' := blas_le N hx.le
  have h₀ : 0 ≤ err N e N := by unfold err; positivity
  have h₁ := mul_le_mul_of_nonneg_left (hbG z hx) (norm_nonneg (blas N z))
  have h₂ := mul_le_of_le_one_left h₀ hb'
  have h₃ := norm_le_norm_sub_add (F z) (blas N z * G z)
  rw [norm_mul] at h₃
  linarith [hFG z hx, blas_decay N hx hu hy]

/- With m = exp(exp(16 L)), the choice N = floor(exp(4 L)) absorbs the
accumulated error. The contraction z/(8+z) only needs Re z >= -4. -/

lemma parameters {L : ℝ} {m : ℕ} (hL : 8 ≤ L) (hm : (m : ℝ) = Real.exp (Real.exp (16*L))) :
    ∃ N : ℕ, N ≤ m ∧ 4 * L ≤ (harmonic N : ℝ) ∧ err N (1 / m) N ≤ Real.exp (-L) := by
  let t := Real.exp (4 * L)
  let N := ⌊t⌋₊
  have ht : 4 * L + 1 ≤ t := Real.add_one_le_exp _
  have ht' : 4 ≤ t := by linarith
  have hn : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hp : (0 : ℝ) ≤ N := by positivity
  have hq : t ^ 4 = Real.exp (16 * L) := by
    unfold t
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hu : t ≤ t ^ 4 := le_self_pow₀ (by linarith) (by decide)
  refine ⟨N, ?_, ?_, ?_⟩
  · have : (N : ℝ) ≤ (m : ℝ) := by
      rw [hm, ← hq]
      linarith [Real.add_one_le_exp (t ^ 4)]
    exact_mod_cast this
  · refine le_trans ?_ (log_add_one_le_harmonic N)
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    push_cast
    exact (Nat.lt_floor_add_one t).le
  · have hn' : (0:ℝ) < 4 * (N + 1 : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_self hn'.le) hp
    have h2 : (N : ℝ) * (4 * (N + 1 : ℝ)) ≤ t * (4 * (t + 1)) := by gcongr
    have h3 : 16 * t ^ 2 ≤ t ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show 16 ≤ t ^ 2 by nlinarith) (sq_nonneg t)]
    rw [err, hm, one_div, ← Real.exp_neg, ← Real.exp_log hn', ← Real.exp_nat_mul,
      ← Real.exp_add, Real.exp_le_exp, ← hq]
    nlinarith

lemma decay {F : ℂ → ℂ} {L : ℝ} {m : ℕ} (hL : 8 ≤ L) (hm : (m : ℝ) = Real.exp (Real.exp (16*L)))
    (hd : DifferentiableOn ℂ F hp) (hb : ∀ z ∈ hp, ‖F z‖ ≤ 1)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ m → ‖F k‖ ≤ 1 / m)
    {z : ℂ} (hx : 0 < z.re) (hu : z.re ≤ 1) (hy : |z.im| ≤ 1) :
    ‖F z‖ ≤ 3 * Real.exp (-z.re * L) := by
  obtain ⟨N, hn, hh, he⟩ := parameters hL hm
  have hi := interp (e := 1 / (m : ℝ)) (N := N) (by positivity) hd hb
    (fun k hk hk' => hs k hk (le_trans hk' hn)) hx hu hy
  have h1 : Real.exp (-z.re / 4 * (harmonic N : ℝ)) ≤ Real.exp (-z.re * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-L) ≤ Real.exp (-z.re * L) := Real.exp_le_exp.mpr (by nlinarith)
  linarith

def shrink (z : ℂ) : ℂ := z / (8 + z)

lemma shrink_ne {z : ℂ} (hz : -4 ≤ z.re) : 8 + z ≠ 0 :=
  rc_ne (by norm_num; linarith)

lemma shrink_le {z : ℂ} (hz : -4 ≤ z.re) : ‖shrink z‖ ≤ 1 := by
  rw [shrink, norm_div, div_le_iff₀ (norm_pos_iff.mpr (shrink_ne hz)), one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im]
  norm_num
  nlinarith

lemma shrink_small {z : ℂ} (hz : -4 ≤ z.re) : ‖shrink z‖ ≤ ‖z‖ := by
  rw [shrink, norm_div, div_le_iff₀ (norm_pos_iff.mpr (shrink_ne hz))]
  apply le_mul_of_one_le_right (norm_nonneg _)
  refine le_trans ?_ (re_le_norm _)
  norm_num
  linarith

lemma unshrink {z : ℂ} (hz : -4 ≤ z.re) (hs : ‖shrink z‖ ≤ 1 / 2) :
    ‖z‖ ≤ 16 * ‖shrink z‖ := by
  have h0 : z = shrink z * (8 + z) := (div_mul_cancel₀ z (shrink_ne hz)).symm
  have h1 := congrArg norm h0
  rw [norm_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (norm_add_le (8 : ℂ) z) (norm_nonneg (shrink z))
  norm_num at h2
  nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg z)]

lemma small_strip {F : ℂ → ℂ} {L : ℝ} {m : ℕ} (hL : 8 ≤ L)
    (hm : (m : ℝ) = Real.exp (Real.exp (16*L))) (hd : DifferentiableOn ℂ F hp)
    (hb : ∀ z ∈ hp, -4 ≤ (F z).re)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ m → ‖F k‖ ≤ 1 / m)
    {z : ℂ} (hx : 8 / L ≤ z.re) (hu : z.re ≤ 1) (hy : |z.im| ≤ 1) :
    ‖F z‖ ≤ 48 * Real.exp (-z.re * L) := by
  have hL' : 0 < L := by linarith
  have hz : z ∈ hp := lt_of_lt_of_le (by positivity : 0 < 8 / L) hx
  have hd' : DifferentiableOn ℂ (shrink ∘ F) hp :=
    hd.div ((differentiableOn_const (8 : ℂ)).add hd) (fun x h => shrink_ne (hb x h))
  have h : ‖shrink (F z)‖ ≤ 3 * Real.exp (-z.re * L) :=
    decay hL hm hd' (fun x h => shrink_le (hb x h))
      (fun k hk hk' => (shrink_small (hb k (by simp [hp]; omega))).trans (hs k hk hk'))
      hz hu hy
  have h1 : ‖shrink (F z)‖ ≤ 1 / 2 := by
    apply h.trans
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (z.re * L), (div_le_iff₀ hL').mp hx]
  linarith [unshrink (hb z hz) h1]

/- Real Poisson kernels and even reflection. -/

def pk (x t : ℝ) := x / (x ^ 2 + t ^ 2)

lemma pk_pos {x : ℝ} (hx : 0 < x) (t : ℝ) : 0 < pk x t := by
  unfold pk
  positivity

lemma pk_cts {x : ℝ} (hx : 0 < x) : Continuous (pk x) := by
  unfold pk
  fun_prop (disch := intro t; positivity)

lemma pk_eq {x : ℝ} (hx : 0 < x) :
    pk x = fun t => x⁻¹ * (1 + (x⁻¹ * t)^2)⁻¹ := by
  ext t
  unfold pk
  field_simp

lemma pk_int {x : ℝ} (hx : 0 < x) : Integrable (pk x) := by
  rw [pk_eq hx]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hx.ne')).const_mul x⁻¹

lemma pk_mass {x : ℝ} (hx : 0 < x) : (∫ t : ℝ, pk x t) = π := by
  rw [pk_eq hx, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (by positivity)]
  field_simp

lemma fold_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) :
    (∫ t in Ici (0:ℝ), f t + f (-t)) = ∫ t, f t := by
  rw [integral_Ici_eq_integral_Ioi, integral_add hf.integrableOn hf.comp_neg.integrableOn,
    integral_comp_neg_Ioi, neg_zero, ← compl_Ioi, integral_add_compl measurableSet_Ioi hf]

def pairK (x y h : ℝ) := pk x (y + h) + pk x (y - h)

lemma pair_pos {x : ℝ} (hx : 0 < x) (y h : ℝ) : 0 < pairK x y h := by
  unfold pairK pk
  positivity

lemma pair_int {x : ℝ} (hx : 0 < x) (y : ℝ) : Integrable (pairK x y) :=
  ((pk_int hx).comp_add_left y).add ((pk_int hx).comp_sub_left y)

lemma pair_mass {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (∫ h in Ici (0:ℝ), pairK x y h) = π := by
  have h := fold_int ((pk_int hx).comp_add_left y)
  simp only [← sub_eq_add_neg, integral_add_left_eq_self, pk_mass hx] at h
  exact h

lemma even_mass {x : ℝ} (hx : 0 < x) :
    (∫ t in Ici (0:ℝ), 2 * pk x t) = π := by
  convert pair_mass hx 0 using 1
  congr 1
  ext t
  simp [pairK, pk, two_mul]

def profile (g : ℝ → ℝ) : Prop := Measurable g ∧ ∀ t, |g t| ≤ 1

lemma pw_dom {g : ℝ → ℝ} (hg : profile g) {x : ℝ} (hx : 0 < x) (y t : ℝ) :
    ‖g t * pairK x y t‖ ≤ pairK x y t := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pair_pos hx _ _)]
  exact mul_le_of_le_one_left (pair_pos hx _ _).le (hg.2 _)

lemma pw_int {g : ℝ → ℝ} (hg : profile g) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Integrable (fun t => g t * pairK x y t) := by
  refine (pair_int hx y).mono' ?_ (Eventually.of_forall (pw_dom hg hx y))
  have hg' := hg.1
  unfold pairK pk
  exact Measurable.aestronglyMeasurable (by fun_prop)

/- Pair opposite poles before integration so that the complex kernel is
absolutely integrable, even though the two summands need not be. -/

def pole (z : ℂ) (t : ℝ) := z + t * I

lemma pole_re (z : ℂ) (t : ℝ) : (pole z t).re = z.re := by simp [pole]
lemma pole_im (z : ℂ) (t : ℝ) : (pole z t).im = z.im + t := by simp [pole]

lemma pole_ne {z : ℂ} (hz : 0 < z.re) (t : ℝ) : pole z t ≠ 0 :=
  rc_ne (by rwa [pole_re])

lemma pole_sq (z : ℂ) (t : ℝ) :
    ‖pole z t‖ ^ 2 = z.re ^ 2 + (z.im + t) ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, pole_re, pole_im, sq, sq]

lemma pole_pk (z : ℂ) (t : ℝ) :
    pk z.re (z.im + t) = z.re * ‖(pole z t)⁻¹‖ ^ 2 := by
  rw [pk, norm_inv, inv_pow, pole_sq, div_eq_mul_inv]

def ker (z : ℂ) (t : ℝ) := (pole z t)⁻¹ + (pole z (-t))⁻¹

lemma ker_re (z : ℂ) (t : ℝ) : (ker z t).re = pairK z.re z.im t := by
  simp only [ker, add_re, inv_re, pole_re, Complex.normSq_eq_norm_sq, pole_sq,
    pairK, pk, sub_eq_add_neg]

lemma ker_real (x t : ℝ) : ker x t = (↑(2 * pk x t) : ℂ) := by
  apply Complex.ext
  · simp only [ker_re, ofReal_re, ofReal_im]
    simp [pairK, pk, two_mul]
  · simp [ker, inv_im, Complex.normSq_eq_norm_sq, pole_sq, pole_im, neg_div]

lemma ker_alt {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    ker z t = 2 * z * (pole z t)⁻¹ * (pole z (-t))⁻¹ := by
  have h1 := pole_ne hz t
  have h2 := pole_ne hz (-t)
  have he : 2 * z = pole z t + pole z (-t) := by simp [pole]; ring
  rw [ker, he]
  field_simp
  ring

lemma pair_pole (z : ℂ) (t : ℝ) :
    pairK z.re z.im t = z.re * (‖(pole z t)⁻¹‖ ^ 2 + ‖(pole z (-t))⁻¹‖ ^ 2) := by
  rw [pairK, sub_eq_add_neg, pole_pk, pole_pk, mul_add]

lemma ker_dom {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    ‖ker z t‖ ≤ (‖z‖ / z.re) * pairK z.re z.im t := by
  rw [ker_alt hz, pair_pole, ← mul_assoc, div_mul_cancel₀ _ hz.ne']
  simp only [norm_mul, Complex.norm_ofNat]
  nlinarith [mul_nonneg (norm_nonneg z)
    (sq_nonneg (‖(pole z t)⁻¹‖ - ‖(pole z (-t))⁻¹‖))]

def integrand (g : ℝ → ℝ) (z : ℂ) (t : ℝ) := (g t : ℂ) * ker z t

def transf (g : ℝ → ℝ) (z : ℂ) := ∫ t in Ici (0:ℝ), integrand g z t

lemma g_norm {g : ℝ → ℝ} (hg : profile g) (t : ℝ) : ‖(g t : ℂ)‖ ≤ 1 := by
  simpa only [norm_real, Real.norm_eq_abs] using hg.2 t

lemma int_meas {g : ℝ → ℝ} (hg : profile g) (z : ℂ) : Measurable (integrand g z) := by
  have h := hg.1
  unfold integrand ker pole
  fun_prop

lemma int_int {g : ℝ → ℝ} (hg : profile g) {z : ℂ} (hz : 0 < z.re) :
    Integrable (integrand g z) := by
  refine ((pair_int hz z.im).const_mul (‖z‖ / z.re)).mono'
    (int_meas hg z).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [integrand, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (g_norm hg _)).trans (ker_dom hz t)

lemma trans_re {g : ℝ → ℝ} (hg : profile g) {z : ℂ} (hz : 0 < z.re) :
    (transf g z).re = ∫ t in Ici (0:ℝ), g t * pairK z.re z.im t := by
  have h := integral_re (μ := volume.restrict (Ici (0:ℝ))) (int_int hg hz).integrableOn
  change (∫ t in Ici (0:ℝ), (integrand g z t).re) = (transf g z).re at h
  rw [← h]
  simp only [integrand, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ker_re]

lemma trans_bound {g : ℝ → ℝ} (hg : profile g) (z : ℂ) (hz : z ∈ hp) :
    -4 ≤ (transf g z).re := by
  change 0 < z.re at hz
  rw [trans_re hg hz]
  have hb := norm_integral_le_of_norm_le (μ := volume.restrict (Ici (0 : ℝ)))
    (f := fun t => g t * pairK z.re z.im t) (pair_int hz z.im).integrableOn
      (Eventually.of_forall (pw_dom hg hz z.im))
  rw [Real.norm_eq_abs, pair_mass hz] at hb
  linarith [(abs_le.mp hb).1, Real.pi_lt_four]

lemma trans_real (g : ℝ → ℝ) (x : ℝ) :
    transf g x = ((∫ t in Ici (0:ℝ), 2 * x * g t / (x^2 + t^2) : ℝ) : ℂ) := by
  rw [transf, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [integrand, ker_real, ← ofReal_mul]
  congr 1
  unfold pk
  ring

/- Local domination of the derivative by the kernels at a fixed center. -/

def ipDer (g : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (g t : ℂ) * (-1 / (pole z t)^2 + -1 / (pole z (-t))^2)

lemma ip_hasDer (g : ℝ → ℝ) {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    HasDerivAt (fun w => integrand g w t) (ipDer g z t) z := by
  have hk (r : ℝ) : HasDerivAt (fun w => (pole w r)⁻¹) (-1 / (pole z r)^2) z :=
    ((hasDerivAt_id' z).add_const ((r : ℂ) * I)).inv (pole_ne hz r)
  exact ((hk t).add (hk (-t))).const_mul _

lemma local_pole {z w : ℂ} (hz : 0 < z.re) (hw : w ∈ Metric.ball z (z.re / 2)) (t : ℝ) :
    ‖(pole w t)⁻¹‖ ≤ 2 * ‖(pole z t)⁻¹‖ := by
  have hdist : ‖pole z t - pole w t‖ < z.re / 2 := by
    simpa only [pole, add_sub_add_right_eq_sub, dist_eq_norm_sub, norm_sub_rev z w]
      using Metric.mem_ball.mp hw
  have h1 := norm_le_norm_sub_add (pole z t) (pole w t)
  have h2 : z.re ≤ ‖pole z t‖ := by simpa only [pole_re] using re_le_norm (pole z t)
  have h3 : 0 < ‖pole w t‖ := by linarith
  have h4 : 0 < ‖pole z t‖ := by linarith
  rw [norm_inv, norm_inv]
  field_simp
  linarith

lemma ip_dom {g : ℝ → ℝ} (hg : profile g) {z w : ℂ} (hz : 0 < z.re)
    (hw : w ∈ Metric.ball z (z.re / 2)) (t : ℝ) :
    ‖ipDer g w t‖ ≤ 4 / z.re * pairK z.re z.im t := by
  rw [ipDer, norm_mul, pair_pole, ← mul_assoc, div_mul_cancel₀ _ hz.ne']
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (g_norm hg t)) ?_
  refine (norm_add_le _ _).trans ?_
  have h (r : ℝ) : ‖(-1 : ℂ) / (pole w r)^2‖ ≤ 4 * ‖(pole z r)⁻¹‖ ^ 2 := by
    rw [norm_div, norm_neg, norm_one, one_div, norm_pow, ← inv_pow, ← norm_inv]
    have hb := local_pole hz hw r
    nlinarith [norm_nonneg ((pole w r)⁻¹)]
  rw [mul_add]
  exact add_le_add (h t) (h (-t))

lemma trans_diff {g : ℝ → ℝ} (hg : profile g) : DifferentiableOn ℂ (transf g) hp := by
  intro z hz
  change 0 < z.re at hz
  have hm : Measurable (ipDer g z) := by
    have h := hg.1
    unfold ipDer pole
    fun_prop
  have hw : ∀ w ∈ Metric.ball z (z.re / 2), 0 < w.re := by
    intro w h
    rw [Metric.mem_ball, dist_comm, dist_eq_norm_sub] at h
    have h' := re_le_norm (z - w)
    rw [sub_re] at h'
    linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0:ℝ))) (F := integrand g) (F' := ipDer g)
    (Metric.ball_mem_nhds z (by positivity : 0 < z.re / 2))
    (Eventually.of_forall fun w => (int_meas hg w).aestronglyMeasurable)
    (int_int hg hz).integrableOn hm.aestronglyMeasurable
    (Eventually.of_forall fun t w hw => ip_dom hg hz hw t)
    ((pair_int hz z.im).const_mul (4 / z.re)).integrableOn
    (Eventually.of_forall fun t w h => ip_hasDer g (hw w h) t)
  exact h.2.differentiableAt.differentiableWithinAt

lemma trans_real_im (g : ℝ → ℝ) (x : ℝ) : (transf g x).im = 0 := by
  rw [trans_real, ofReal_im]

/- Comparing the kernel at x with the one at d costs a square-root ratio.
This bound is integrable all the way to x = 0. -/

def pt (x y : ℝ) : ℂ := x + y * I

@[simp] lemma pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] lemma pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]

lemma pole_gap {x d : ℝ} (hx : 0 < x) (hxd : x ≤ d) (y t : ℝ) :
    ‖(pole (pt x y) t)⁻¹ - (pole (pt d y) t)⁻¹‖ ≤
      (√d / √x) * (pk x (y+t) + pk d (y+t)) := by
  have hd := hx.trans_le hxd
  have ha := pole_ne (z := pt x y) (by simpa) t
  have hb := pole_ne (z := pt d y) (by simpa) t
  have he : (pole (pt x y) t)⁻¹ - (pole (pt d y) t)⁻¹ =
      ((d - x : ℝ) : ℂ) * (pole (pt x y) t)⁻¹ * (pole (pt d y) t)⁻¹ := by
    field_simp
    simp [pole, pt]
  have hpk (r : ℝ) : pk r (y+t) = r * ‖(pole (pt r y) t)⁻¹‖ ^ 2 := by
    simpa only [pt_re, pt_im] using pole_pk (pt r y) t
  rw [he, norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hxd), hpk, hpk]
  generalize ‖(pole (pt x y) t)⁻¹‖ = a
  generalize ‖(pole (pt d y) t)⁻¹‖ = b
  have h1 : √x * √d * a * b ≤ x * a^2 + d * b^2 := by
    have h2 : (√x * a)^2 = x * a^2 := by rw [mul_pow, Real.sq_sqrt hx.le]
    have h3 : (√d * b)^2 = d * b^2 := by rw [mul_pow, Real.sq_sqrt hd.le]
    nlinarith [sq_nonneg (√x * a - √d * b)]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg d)
  have h3 : √d * (√x * √d * a * b) = d * a * b * √x := by
    rw [show √d * (√x * √d * a * b) = (√d)^2 * a * b * √x by ring, Real.sq_sqrt hd.le]
  rw [h3] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  by_cases h : 0 ≤ a*b
  · nlinarith [mul_nonneg (mul_nonneg hx.le h) (Real.sqrt_nonneg x)]
  · have h4 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxd) (le_of_not_ge h)
    rw [mul_assoc (d-x)]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg h4 (Real.sqrt_nonneg x)) (by positivity)

lemma ker_gap {x d : ℝ} (hx : 0 < x) (hxd : x ≤ d) (y t : ℝ) :
    ‖ker (pt x y) t - ker (pt d y) t‖ ≤
      (√d / √x) * (pairK x y t + pairK d y t) := by
  rw [ker, ker, add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (pole_gap hx hxd y t) (pole_gap hx hxd y (-t))).trans_eq (by
    unfold pairK
    rw [sub_eq_add_neg]
    ring)

lemma trans_gap {g : ℝ → ℝ} (hg : profile g) {x d : ℝ}
    (hx : 0 < x) (hxd : x ≤ d) (y : ℝ) :
    ‖transf g (pt x y) - transf g (pt d y)‖ ≤ (√d / √x) * (π+π) := by
  have hd := hx.trans_le hxd
  have h1 := int_int hg (z := pt x y) (by simpa)
  have h2 := int_int hg (z := pt d y) (by simpa)
  rw [transf, transf, ← integral_sub h1.integrableOn h2.integrableOn]
  have h := ((pair_int hx y).add (pair_int hd y)).const_mul (√d / √x)
  refine (norm_integral_le_of_norm_le h.integrableOn (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · simp only [integrand, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (g_norm hg t)).trans (ker_gap hx hxd y t)
  · simp only [Pi.add_apply, integral_const_mul, integral_add (pair_int hx y).integrableOn
      (pair_int hd y).integrableOn, pair_mass hx, pair_mass hd]

/- Split the upper horizontal edge of the rectangle at d = 8/L. -/

lemma near_bound {g : ℝ → ℝ} (hg : profile g) {d e : ℝ}
    (he : 0 < e) (hed : e ≤ d) (hb : ‖transf g (pt d 1)‖ ≤ 48) :
    ‖∫ x in e..d, transf g (pt x 1)‖ ≤ 112 * d := by
  have hd := he.trans_le hed
  have hp (x : ℝ) (hx : x ∈ uIcc e d) : 0 < x := by
    rw [uIcc_of_le hed] at hx
    exact he.trans_le hx.1
  have hi : IntervalIntegrable (fun x => 112 * √d * (1 / (2 * √x))) volume e d := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.mul (Real.continuous_sqrt.continuousOn))
      (fun x hx => by
        change (2:ℝ) * √x ≠ 0
        have := hp x hx
        positivity))
  have hv : (∫ x in e..d, 112 * √d * (1 / (2 * √x))) =
      112 * √d * √d - 112 * √d * √e :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => 112 * √d * √x)
      (fun x hx => (Real.hasDerivAt_sqrt (hp x hx).ne').const_mul _) hi
  refine (intervalIntegral.norm_integral_le_of_norm_le hed
    (Eventually.of_forall fun x hx => ?_) hi).trans ?_
  · have hx' := he.trans hx.1
    have hs : 1 ≤ √d / √x := (one_le_div (by positivity)).mpr (Real.sqrt_le_sqrt hx.2)
    have h1 := trans_gap hg hx' hx.2 1
    have h2 := norm_le_norm_sub_add (transf g (pt x 1)) (transf g (pt d 1))
    rw [show 112 * √d * (1 / (2 * √x)) = 56 * (√d / √x) by ring]
    nlinarith [Real.pi_lt_four]
  · rw [hv, mul_assoc, Real.mul_self_sqrt hd.le]
    exact sub_le_self _ (by positivity)

lemma far_bound {F : ℝ → ℂ} {L d : ℝ} (hL : 0 < L) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hb : ∀ x ∈ Icc d 1, ‖F x‖ ≤ 48 * Real.exp (-x * L)) :
    ‖∫ x in d..1, F x‖ ≤ 48 / L := by
  have hi : IntervalIntegrable (fun x => 48 * Real.exp (-x * L)) volume d 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le hd1
    (Eventually.of_forall fun x hx => hb x ⟨hx.1.le, hx.2⟩) hi).trans ?_
  have hder (x : ℝ) : HasDerivAt (fun x => -(48 / L) * Real.exp (-x * L))
      (48 * Real.exp (-x * L)) x := by
    convert! (((hasDerivAt_id' x).neg.mul_const L).exp.const_mul (-(48 / L))) using 1
    simp only [Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) hi]
  have h : Real.exp (-d * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp : 0 < 48 / L := by positivity
  nlinarith [Real.exp_pos (-1 * L)]

lemma line_bound {L : ℝ} (hL : 0 < L) {F : ℝ → ℂ}
    (hb : ∀ y ∈ Icc (0:ℝ) 1, ‖F y‖ ≤ 48 * Real.exp (-1 * L)) :
    ‖∫ y in (0:ℝ)..1, F y‖ ≤ 48 / L := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (a := 0) (b := 1)
    (C := 48 * Real.exp (-1 * L)) (by
      intro y hy
      rw [uIoc_of_le zero_le_one] at hy
      exact hb y ⟨hy.1.le, hy.2⟩)
  refine h.trans ?_
  rw [sub_zero, abs_one, mul_one, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hL (by linarith [Real.add_one_le_exp L])

/- The lower horizontal edge is real. The imaginary part of the rectangle
identity therefore controls the desired vertical average. -/

lemma rect (F : ℂ → ℂ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hd : DifferentiableOn ℂ F {z : ℂ | a ≤ z.re}) :
    (∫ x in a..b, F (pt x c)) - (∫ x in a..b, F (pt x d)) +
    I * (∫ y in c..d, F (pt b y)) - I * (∫ y in c..d, F (pt a y)) = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (pt a c) (pt b d)
  simp only [pt_re, pt_im, uIcc_of_le hab, uIcc_of_le hcd, smul_eq_mul] at h
  apply h
  exact hd.mono (fun _ hz => hz.1.1)

lemma hInt {g : ℝ → ℝ} (hg : profile g) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (y : ℝ) : IntervalIntegrable (fun x => transf g (pt x y)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  apply (trans_diff hg).continuousOn.comp
    (show ContinuousOn (fun x => pt x y) (Icc a b) by unfold pt; fun_prop)
  intro x hx
  change 0 < (pt x y).re
  rw [pt_re]
  exact ha.trans_le hx.1

lemma vCts {g : ℝ → ℝ} (hg : profile g) {x : ℝ} (hx : 0 < x) :
    Continuous (fun y => transf g (pt x y)) := by
  apply (trans_diff hg).continuousOn.comp_continuous
    (show Continuous (pt x) by unfold pt; fun_prop)
  intro y
  simpa [hp]

def vert (g : ℝ → ℝ) (x : ℝ) := (∫ y in (0:ℝ)..1, transf g (pt x y)).re

lemma rect_bound {g : ℝ → ℝ} (hg : profile g) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    |vert g e| ≤ ‖∫ x in e..1, transf g (pt x 1)‖ + ‖∫ y in (0:ℝ)..1, transf g (pt 1 y)‖ := by
  have hd : DifferentiableOn ℂ (transf g) {z : ℂ | e ≤ z.re} :=
    (trans_diff hg).mono (fun _ hz => he.trans_le hz)
  have h := congrArg Complex.im (rect (transf g) he1 zero_le_one hd)
  simp only [sub_im, add_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, zero_im] at h
  have h0 : (∫ x in e..1, transf g (pt x 0)).im = 0 := by
    rw [intervalIntegral.integral_of_le he1]
    have hi := integral_im (hInt hg he he1 0).1
    change (∫ x in Ioc e 1, (transf g (pt x 0)).im) =
      (∫ x in Ioc e 1, transf g (pt x 0)).im at hi
    rw [← hi]
    simp [pt, trans_real_im]
  have htop := abs_le.mp (abs_im_le_norm (∫ x in e..1, transf g (pt x 1)))
  have hright := abs_le.mp (abs_re_le_norm (∫ y in (0:ℝ)..1, transf g (pt 1 y)))
  unfold vert
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def samples (m : ℕ) (g : ℝ → ℝ) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ m →
    |∫ h in Ici (0:ℝ), 2 * (j:ℝ) * g h / ((j:ℝ)^2+h^2)| ≤ 1/(m:ℝ)

lemma trans_strip {g : ℝ → ℝ} (hg : profile g) {m : ℕ} (hs : samples m g)
    {L : ℝ} (hL : 8 ≤ L) (hm : (m : ℝ) = Real.exp (Real.exp (16 * L)))
    {x y : ℝ} (hx : x ∈ Icc (8 / L) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖transf g (pt x y)‖ ≤ 48 * Real.exp (-x * L) := by
  have h : ∀ k : ℕ, 1 ≤ k → k ≤ m → ‖transf g k‖ ≤ 1 / m := by
    intro k hk hk'
    rw [← ofReal_natCast, trans_real, norm_real, Real.norm_eq_abs]
    exact hs k hk hk'
  simpa only [pt_re] using small_strip hL hm (trans_diff hg) (trans_bound hg) h
    (z := pt x y) (by simpa using hx.1) (by simpa using hx.2)
    (by rw [pt_im, abs_of_nonneg hy.1]; exact hy.2)

lemma vert_bound {g : ℝ → ℝ} (hg : profile g) {m : ℕ} (hs : samples m g)
    {L : ℝ} (hL : 8 ≤ L) (hm : (m : ℝ) = Real.exp (Real.exp (16 * L)))
    {e : ℝ} (he : 0 < e) (hed : e ≤ 8 / L) : |vert g e| ≤ 1000 / L := by
  have hL' : 0 < L := by linarith
  have hd : 0 < 8 / L := by positivity
  have hd1 : 8 / L ≤ 1 := (div_le_one hL').mpr hL
  have h1 := trans_strip hg hs hL hm ⟨le_rfl, hd1⟩ ⟨zero_le_one, le_rfl⟩
  have h1' : ‖transf g (pt (8 / L) 1)‖ ≤ 48 := h1.trans
    (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by nlinarith)))
  have ha := near_bound hg he hed h1'
  have hb := far_bound (F := fun x => transf g (pt x 1)) hL' hd.le hd1
    (fun _ hx => trans_strip hg hs hL hm hx ⟨zero_le_one, le_rfl⟩)
  have hc := line_bound (F := fun y => transf g (pt 1 y)) hL'
    (fun _ hy => trans_strip hg hs hL hm ⟨hd1, le_rfl⟩ hy)
  refine (rect_bound hg he (hed.trans hd1)).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt hg he hed 1) (hInt hg hd hd1 1)]
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc).trans ?_
  field_simp
  norm_num

/- The integral in the vertical coordinate is an arctangent window. -/

def band (x t : ℝ) := Real.arctan ((1 + t) / x) + Real.arctan ((1 - t) / x)

lemma atan_pk {x : ℝ} (hx : 0 < x) (y t : ℝ) :
    HasDerivAt (fun u => Real.arctan ((u + t) / x)) (pk x (y + t)) y := by
  have h := (Real.hasDerivAt_arctan ((y+t)/x)).comp y
    (((hasDerivAt_id' y).add_const t).div_const x)
  have he : 1 / (1 + ((y+t)/x)^2) * (1/x) = pk x (y+t) := by
    rw [pk]
    field_simp
  exact he ▸ h

lemma band_formula {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (∫ y in (0:ℝ)..1, pairK x y t) = band x t := by
  let f := fun y : ℝ => Real.arctan ((y+t)/x) + Real.arctan ((y+ -t)/x)
  have hd (y : ℝ) : HasDerivAt f (pairK x y t) y := by
    rw [pairK, sub_eq_add_neg]
    exact (atan_pk hx y t).add (atan_pk hx y (-t))
  have hi : Continuous (fun y => pairK x y t) := by
    unfold pairK
    have h := pk_cts hx
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hi.intervalIntegrable _ _)]
  simp [f, band, neg_div, sub_eq_add_neg]

lemma pk_tail {x u t : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (ht : 2 ≤ t)
    (hu : t - 1 ≤ |u|) : pk x u ≤ 5 * (1 + t^2)⁻¹ := by
  have h : 1 + t ^ 2 ≤ 5 * u ^ 2 := by
    have h1 : (t - 1)^2 ≤ |u| ^ 2 := by gcongr; linarith
    rw [sq_abs] at h1
    nlinarith
  rw [pk, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg x, sq_nonneg t]

lemma band_bound {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |band x t| ≤ 20 * (1 + t^2)⁻¹ := by
  have h₀ : 0 ≤ band x t := by
    rw [← band_formula hx]
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => (pair_pos hx _ _).le)
  rw [abs_of_nonneg h₀]
  by_cases h : t < 2
  · have hb : band x t < 4 := by
      unfold band
      linarith [Real.arctan_lt_pi_div_two ((1+t)/x),
        Real.arctan_lt_pi_div_two ((1-t)/x), Real.pi_lt_four]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ 4 - band x t by linarith) (sq_nonneg t)]
  rw [← band_formula hx]
  have he : ∀ y ∈ Icc (0:ℝ) 1, pairK x y t ≤ 20 * (1 + t^2)⁻¹ := by
    intro y hy
    have h1 := pk_tail hx hx1 (not_lt.mp h) (u := y+t)
      (by linarith [hy.1, le_abs_self (y+t)])
    have h2 := pk_tail hx hx1 (not_lt.mp h) (u := y-t)
      (by linarith [hy.2, neg_le_abs (y-t)])
    unfold pairK
    linarith [show 0 < (1 + t^2)⁻¹ by positivity]
  have hi : Continuous (fun y => pairK x y t) := by
    unfold pairK
    have := pk_cts hx
    fun_prop
  simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hi.intervalIntegrable 0 1)
    intervalIntegrable_const he

lemma atan_pos_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ => Real.arctan (t / x)) (𝓝[>] (0 : ℝ)) (𝓝 (π / 2)) := by
  simp only [div_eq_mul_inv] at *
  exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop ht)

lemma band_limit {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≠ 1) :
    Tendsto (fun x => band x t) (𝓝[>] (0 : ℝ)) (𝓝 (if t ≤ 1 then π else 0)) := by
  have h1 := atan_pos_limit (show 0 < 1 + t by linarith)
  rcases lt_or_gt_of_ne ht1 with h | h
  · rw [ite_eq_left h.le, show π = π/2 + π/2 by ring]
    exact h1.add (atan_pos_limit (by linarith : 0 < 1-t))
  · rw [ite_eq_right (not_le.mpr h)]
    have h2 := (atan_pos_limit (by linarith : 0 < t-1)).neg
    simp only [← Real.arctan_neg, ← neg_div, neg_sub] at h2
    simpa only [band, neg_div, add_neg_cancel] using h1.add h2

/- Recover the mass by Fubini and dominated convergence. -/

lemma vert_formula {g : ℝ → ℝ} (hg : profile g) {x : ℝ} (hx : 0 < x) :
    vert g x = ∫ t in Ici (0:ℝ), g t * band x t := by
  let A := fun y t : ℝ => g t * pairK x y t
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let ν := volume.restrict (Ici (0:ℝ))
  have hm : AEStronglyMeasurable (Function.uncurry A) (μ.prod ν) := by
    have h := hg.1
    apply Measurable.aestronglyMeasurable
    unfold A Function.uncurry pairK pk
    fun_prop
  have hi : Integrable (Function.uncurry A) (μ.prod ν) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall (fun y => (pw_int hg hx y).integrableOn), ?_⟩
    have hπ : Integrable (fun _ => π) μ := integrableOn_const (by simp)
    refine hπ.mono' hm.norm.integral_prod_right' (Eventually.of_forall fun y => ?_)
    change ‖∫ t in Ici (0:ℝ), ‖g t * pairK x y t‖‖ ≤ π
    simpa only [norm_norm, pair_mass hx] using norm_integral_le_of_norm_le
      (f := fun t => ‖g t * pairK x y t‖) (μ := volume.restrict (Ici (0:ℝ)))
      (pair_int hx y).integrableOn (Eventually.of_forall fun t => by
        rw [norm_norm]; exact pw_dom hg hx y t)
  have h₁ := integral_re ((vCts hg hx).intervalIntegrable (0:ℝ) 1 (μ := volume)).1
  change (∫ y in Ioc (0:ℝ) 1, (transf g (pt x y)).re) =
    (∫ y in Ioc (0:ℝ) 1, transf g (pt x y)).re at h₁
  rw [vert, intervalIntegral.integral_of_le zero_le_one, ← h₁]
  calc
    _ = ∫ y, ∫ t, A y t ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [trans_re hg (by simpa), pt_re, pt_im]
    _ = ∫ t, ∫ y, A y t ∂μ ∂ν := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      change (∫ y in Ioc (0:ℝ) 1, g t * pairK x y t) = g t * band x t
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, band_formula hx]

lemma vert_limit {g : ℝ → ℝ} (hg : profile g) :
    Tendsto (vert g) (𝓝[>] (0:ℝ)) (𝓝 (π * ∫ t in Icc (0:ℝ) 1, g t)) := by
  let B := fun x t : ℝ => g t * band x t
  let b := (Icc (0:ℝ) 1).indicator (fun t => π * g t)
  have hB (x : ℝ) : Measurable (B x) := by
    have h := hg.1
    unfold B band
    fun_prop
  have hv : Tendsto (fun x => ∫ t in Ici (0:ℝ), B x t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t in Ici (0:ℝ), b t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => 20 * (1 + t^2)⁻¹) (Eventually.of_forall fun x => (hB x).aestronglyMeasurable)
      ?_ (integrable_inv_one_add_sq.const_mul 20).integrableOn ?_
    · refine (nhdsGT_basis (0:ℝ)).eventually_iff.mpr ⟨1, one_pos, ?_⟩
      intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      unfold B
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg.2 t)).trans (band_bound hx.1 hx.2.le ht)
    · have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae hn] with t ht ht1
      change 0 ≤ t at ht
      have h := (band_limit ht ht1).const_mul (g t)
      by_cases h' : t ≤ 1
      · simpa [B, b, h', ht, mul_comm] using h
      · simpa [B, b, h'] using h
  have he : (∫ t in Ici (0:ℝ), b t) = π * ∫ t in Icc (0:ℝ) 1, g t := by
    unfold b
    rw [setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right Icc_subset_Ici_self, integral_const_mul]
  rw [he] at hv
  apply hv.congr'
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  exact (vert_formula hg hx).symm

lemma upper {g : ℝ → ℝ} (hg : profile g) {m : ℕ} (hs : samples m g)
    {L : ℝ} (hL : 8 ≤ L) (hm : (m : ℝ) = Real.exp (Real.exp (16 * L))) :
    |∫ t in Icc (0:ℝ) 1, g t| ≤ 1000 / L := by
  have h := le_of_tendsto (vert_limit hg).abs (a := |π * ∫ t in Icc (0:ℝ) 1, g t|)
    (b := 1000 / L) ((nhdsGT_basis (0:ℝ)).eventually_iff.mpr
      ⟨8 / L, by have : 0 < L := by linarith
                 positivity, fun _ he => vert_bound hg hs hL hm he.1 he.2.le⟩)
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three] : 1 ≤ π)).trans h

/- For the converse, prove the half-plane Poisson formula by applying the
rectangle identity to (H(z)-H(a))/(z^2-a^2), continued across a. -/

def closedHP := {z : ℂ | 0 ≤ z.re}

structure boundedHP (H : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ H closedHP
  bound : ∀ z ∈ closedHP, ‖H z‖ ≤ 1
  symm : ∀ z, H (conj z) = conj (H z)

def reg (H : ℂ → ℂ) (a : ℝ) (z : ℂ) := dslope H a z / (a + z)

lemma reg_diff {H : ℂ → ℂ} (h : boundedHP H) {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (reg H a) closedHP := by
  have hm : closedHP ∈ 𝓝 (a : ℂ) :=
    mem_of_superset (hp_open.mem_nhds (real_mem ha)) (fun z hz => (show 0 < z.re from hz).le)
  exact ((Complex.differentiableOn_dslope hm).mpr h.diff).div
    ((differentiableOn_const (a : ℂ)).add differentiableOn_id) (fun _ hz => den_ne ha hz)

lemma reg_bound {H : ℂ → ℂ} (h : boundedHP H) {a R : ℝ} (ha : 0 < a)
    (hR : 2 * a ≤ R) {z : ℂ} (hz : z ∈ closedHP) (hzn : R ≤ ‖z‖) :
    ‖reg H a z‖ ≤ 8 / R ^ 2 := by
  have hr : 0 < R := by linarith
  have hc : ‖(a : ℂ)‖ = a := Complex.norm_of_nonneg ha.le
  have h1 : R / 2 ≤ ‖z - a‖ := by
    linarith [norm_le_norm_sub_add z (a : ℂ)]
  have h2 : R / 2 ≤ ‖(a : ℂ) + z‖ := by
    have h3 := norm_le_norm_sub_add z (-(a : ℂ))
    rw [sub_neg_eq_add, add_comm z, norm_neg] at h3
    linarith
  have hza : z ≠ (a : ℂ) := by intro e; rw [e] at hzn; linarith
  have ha' : (a : ℂ) ∈ closedHP := by simpa [closedHP] using ha.le
  have h3 : ‖H z - H a‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [h.bound z hz, h.bound _ ha'])
  rw [reg, dslope_of_ne _ hza, slope_def_field, norm_div, norm_div, div_div]
  have h4 : R ^ 2 / 4 ≤ ‖z - a‖ * ‖(a : ℂ) + z‖ := by
    nlinarith [mul_le_mul h1 h2 (by positivity) (norm_nonneg _)]
  rw [div_le_div_iff₀ (by nlinarith [sq_pos_of_pos hr]) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg R)]

lemma reg_side {H : ℂ → ℂ} (h : boundedHP H) {a R : ℝ} (ha : 0 < a)
    (hR : 2 * a ≤ R) :
    ‖∫ t in -R..R, reg H a (pt 0 t)‖ ≤ 32 / R := by
  have hr : 0 < R := by linarith
  have hr' : -R ≤ R := by linarith
  have htop (c : ℝ) (hc : |c| = R) :
      ‖∫ x in (0:ℝ)..R, reg H a (pt x c)‖ ≤ 8 / R ^ 2 * R := by
    simpa [abs_of_pos hr] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x => reg H a (pt x c)) (a := 0) (b := R) (C := 8 / R^2) (by
          intro x hx
          rw [uIoc_of_le hr.le] at hx
          exact reg_bound h ha hR (by simpa [closedHP] using hx.1.le)
            (by simpa only [pt_im, hc] using abs_im_le_norm (pt x c))))
  have hright : ‖∫ y in -R..R, reg H a (pt R y)‖ ≤ 8 / R ^ 2 * (R + R) := by
    have he : |R - -R| = R + R := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]
    simpa only [he] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y => reg H a (pt R y)) (a := -R) (b := R) (C := 8 / R^2) (by
          intro y _
          exact reg_bound h ha hR (by simpa [closedHP] using hr.le)
            (by simpa only [pt_re] using re_le_norm (pt R y))))
  have hrect := rect (reg H a) hr.le hr' (reg_diff h ha)
  have ht := htop (-R) (by rw [abs_neg, abs_of_pos hr])
  have hu := htop R (abs_of_pos hr)
  rw [← one_mul ‖∫ t in -R..R, reg H a (pt 0 t)‖, ← norm_I, ← norm_mul,
    ← sub_eq_zero.mp hrect]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ht hu)) hright).trans ?_
  field_simp
  linarith

/- The other three sides tend to zero. Symmetry folds the axis in half. -/

lemma axis_mem (t : ℝ) : pt 0 t ∈ closedHP := by simp [closedHP]

def traceR (H : ℂ → ℂ) (t : ℝ) : ℝ := (H (pt 0 t)).re

lemma axis_cts {H : ℂ → ℂ} (h : boundedHP H) : Continuous (fun t => H (pt 0 t)) :=
  h.diff.continuousOn.comp_continuous (by unfold pt; fun_prop : Continuous (pt 0)) axis_mem

lemma trace_ok {H : ℂ → ℂ} (h : boundedHP H) : profile (traceR H) :=
  ⟨(Complex.continuous_re.comp (axis_cts h)).measurable, fun t => (abs_re_le_norm _).trans (h.bound _ (axis_mem t))⟩

lemma trace_even {H : ℂ → ℂ} (h : boundedHP H) (t : ℝ) : traceR H (-t) = traceR H t := by
  have he : pt 0 (-t) = conj (pt 0 t) := by simp [pt]
  rw [traceR, he, h.symm, conj_re]
  rfl

lemma reg_axis (H : ℂ → ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    reg H a (pt 0 t) = (↑(pk a t) : ℂ) * (H a - H (pt 0 t)) / a := by
  have hn : pt 0 t ≠ (a : ℂ) := by
    intro e
    have he := congrArg Complex.re e
    simp only [pt_re, ofReal_re] at he
    linarith
  have hd : (pt 0 t - (a : ℂ)) * ((a : ℂ) + pt 0 t) = -((a : ℂ)^2+(t : ℂ)^2) := by
    simp only [pt, ofReal_zero, zero_add]
    linear_combination (t : ℂ)^2 * I_sq
  rw [reg, dslope_of_ne _ hn, slope_def_field, div_div, hd, pk]
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  push_cast
  rw [div_neg, ← neg_div, neg_sub]
  field_simp

lemma reg_int {H : ℂ → ℂ} (h : boundedHP H) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t => reg H a (pt 0 t)) := by
  have hc := (reg_diff h ha).continuousOn.comp_continuous
    (show Continuous (pt 0) by unfold pt; fun_prop) axis_mem
  refine ((pk_int ha).const_mul (2 / a)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [reg_axis H ha, norm_div, norm_mul, Complex.norm_of_nonneg (pk_pos ha t).le,
    Complex.norm_of_nonneg ha.le]
  have hb : ‖H a - H (pt 0 t)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [h.bound a (by simpa [closedHP] using ha.le), h.bound _ (axis_mem t)]
  rw [div_mul_eq_mul_div, mul_comm (2:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (pk_pos ha _).le) ha.le

lemma reg_zero {H : ℂ → ℂ} (h : boundedHP H) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, reg H a (pt 0 t)) = 0 := by
  have hl := intervalIntegral_tendsto_integral (reg_int h ha)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  apply tendsto_nhds_unique hl
  apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun R : ℝ => 32 / R) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (2*a)] with R hR
  exact reg_side h ha hR

lemma poisson {H : ℂ → ℂ} (h : boundedHP H) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ici (0:ℝ), 2 * a * traceR H t / (a^2 + t^2)) = π * (H a).re := by
  have hi : Integrable (fun t => pk a t * traceR H t) := by
    refine (pk_int ha).mono' ?_ (Eventually.of_forall fun t => ?_)
    · have hh := (trace_ok h).1
      exact ((pk_cts ha).measurable.mul hh).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pk_pos ha _)]
      exact mul_le_of_le_one_right (pk_pos ha _).le ((trace_ok h).2 t)
  have hh := integral_re (reg_int h ha)
  change (∫ t : ℝ, (reg H a (pt 0 t)).re) = (∫ t : ℝ, reg H a (pt 0 t)).re at hh
  rw [reg_zero h ha, zero_re] at hh
  have he (t : ℝ) : (reg H a (pt 0 t)).re =
      (pk a t * (H a).re - pk a t * traceR H t) / a := by
    rw [reg_axis H ha, div_ofReal_re]
    simp [traceR, mul_re, mul_sub]
  simp_rw [he] at hh
  rw [integral_div, integral_sub ((pk_int ha).mul_const _) hi, integral_mul_const, pk_mass ha] at hh
  have ht := (sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right ha.ne')).symm
  refine Eq.trans ?_ ((fold_int hi).trans ht)
  apply integral_congr_ae
  filter_upwards with t
  rw [trace_even h, pk, pk, neg_sq]
  ring

/- The first n samples vanish. Adjusting the exponential factor keeps the
other samples small while prescribing the endpoint value H(i) = i. -/

def wave (n : ℕ) (a : ℝ) (z : ℂ) := Complex.exp (-(a:ℂ)*z) * blas n z

lemma blas_d (n : ℕ) : DifferentiableOn ℂ (blas n) closedHP := by
  induction n with
  | zero =>
    have he : blas 0 = fun _ => 1 := by ext; simp [blas]
    rw [he]
    exact differentiableOn_const _
  | succ k ih =>
    have he : blas (k+1) = fun z => blas k z * fac (↑k+1) z := by
      ext z
      simp [blas, Finset.prod_range_succ]
    have hd : DifferentiableOn ℂ (fac (↑k+1)) closedHP := by
      intro z hz
      have h : 0 ≤ z.re := hz
      exact (fac_d (by positivity : 0 < (k:ℝ)+1) h).differentiableWithinAt
    rw [he]
    exact ih.mul hd

lemma wave_norm (n : ℕ) (a : ℝ) {z : ℂ} (hz : z ∈ closedHP) :
    ‖wave n a z‖ ≤ Real.exp (-a*z.re) := by
  rw [wave, norm_mul, Complex.norm_exp]
  simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (blas_le n hz)

lemma wave_ok (n : ℕ) {a : ℝ} (ha : 1 ≤ a) : boundedHP (wave n a) := by
  constructor
  · exact (show DifferentiableOn ℂ (fun z => Complex.exp (-(a:ℂ)*z)) closedHP by
      fun_prop).mul (blas_d n)
  · intro z hz
    exact (wave_norm n a hz).trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz))
  · intro z
    simp [wave, blas, fac, map_prod, ← Complex.exp_conj]

lemma blas_axis (n : ℕ) : ‖blas n I‖ = 1 := by
  rw [blas, norm_prod]
  apply Finset.prod_eq_one
  intro k _
  have he : ‖((↑k + 1 : ℝ) : ℂ) - I‖ = ‖((↑k + 1 : ℝ) : ℂ) + I‖ := by
    have h := fac_eq (↑k+1) I
    rw [I_re] at h
    nlinarith [norm_nonneg (((↑k + 1 : ℝ) : ℂ) - I),
      norm_nonneg (((↑k + 1 : ℝ) : ℂ) + I)]
  rw [fac, norm_div, he, div_self (norm_pos_iff.mpr (den_ne (by positivity)
    (by simp : 0 ≤ I.re))).ne']

lemma wave_zero (n : ℕ) (a : ℝ) : wave n a 0 = 1 := by
  have hb : blas n 0 = 1 := by
    apply Finset.prod_eq_one
    intro k _
    rw [fac, sub_zero, add_zero, div_self (ofReal_ne_zero.mpr (by positivity))]
  simp [wave, hb]

lemma choose_phase (n : ℕ) : ∃ a : ℝ, 1 ≤ a ∧ a ≤ 10 ∧ wave n a I = I := by
  let b := (blas n I).arg
  have h1 : -π < b := Complex.neg_pi_lt_arg _
  have h2 : b ≤ π := Complex.arg_le_pi _
  refine ⟨b + 3*π/2, by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_four], ?_⟩
  have hb : Complex.exp (↑b * I) = blas n I := by
    simpa only [blas_axis n, ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (blas n I)
  rw [wave, ← hb, ← Complex.exp_add]
  have he : -((↑(b + 3*π/2) : ℂ)) * I + ↑b * I =
      (π:ℂ) / 2 * I + -(2 * (π:ℂ) * I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_neg,
    Complex.exp_two_pi_mul_I, inv_one, mul_one]

lemma wave_vanish (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (a : ℝ) : wave n a j = 0 := by
  have hb : blas n j = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : j-1 < n))
    have he : ((j - 1 : ℕ) : ℝ) + 1 = j := by
      exact_mod_cast (by omega : j - 1 + 1 = j)
    simp [fac, he]
  rw [wave, hb, mul_zero]

lemma wave_samples {L : ℝ} {m n : ℕ}
    (hm : (m:ℝ) = Real.exp (Real.exp (16*L))) (hn : Real.exp (16*L) + 4 ≤ n)
    {a : ℝ} (ha : 1 ≤ a) : samples m (traceR (wave n a)) := by
  intro j hj _
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0:ℝ) < j := by linarith
  have hw := wave_ok n ha
  rw [poisson hw hj0, ofReal_natCast]
  by_cases h : j ≤ n
  · rw [wave_vanish n j hj h, zero_re, mul_zero, abs_zero]
    positivity
  have hjn : (n:ℝ) ≤ j := by exact_mod_cast (by omega : n ≤ j)
  have h1 := wave_norm n a (z := ↑j) (by simp [closedHP])
  rw [natCast_re] at h1
  have h2 : Real.exp (-a*j) ≤ Real.exp (-(4 + Real.exp (16*L))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_mul, abs_of_pos Real.pi_pos]
  refine (mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans (h1.trans h2)) Real.pi_pos.le).trans ?_
  rw [hm, Real.exp_neg, Real.exp_add, ← div_eq_mul_inv, div_le_div_iff₀
    (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right
    (show π ≤ Real.exp 4 by linarith [Real.pi_lt_four, Real.add_one_le_exp 4])
    (Real.exp_pos (Real.exp (16*L))).le]

/- The boundary phase has derivative -speed. -/

lemma pt_d (t : ℝ) : HasDerivAt (pt 0) I t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  unfold pt
  simpa using (h.mul_const I)

lemma fac_axis_d {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (fun x => fac b (pt 0 x)) (-I * ↑(2 * pk b t) * fac b (pt 0 t)) t := by
  have hp : (b:ℂ) + pt 0 t ≠ 0 := den_ne hb (axis_mem t)
  have hm : (b:ℂ) - pt 0 t ≠ 0 := rc_ne (by simpa only [sub_re, ofReal_re, pt_re, sub_zero])
  have hden : (b:ℂ)^2 + (t:ℂ)^2 = ((b:ℂ) - pt 0 t) * ((b:ℂ) + pt 0 t) := by
    simp only [pt, ofReal_zero, zero_add]
    linear_combination (t:ℂ)^2 * I_sq
  have h := ((pt_d t).const_sub (b:ℂ)).div ((pt_d t).const_add (b:ℂ)) hp
  have he : (-I * ((b:ℂ) + pt 0 t) - ((b:ℂ) - pt 0 t) * I) / ((b:ℂ) + pt 0 t)^2 =
      -I * ↑(2 * pk b t) * fac b (pt 0 t) := by
    rw [fac, pk]
    push_cast
    rw [hden]
    field_simp
    ring
  rw [← he]
  exact h

def speed (n : ℕ) (a t : ℝ) := a + ∑ k ∈ Finset.range n, 2 * pk (↑k + 1) t

lemma speed_cts (n : ℕ) (a : ℝ) : Continuous (speed n a) := by
  unfold speed
  have hi := continuous_finsetSum (f := fun k : ℕ => fun t : ℝ => 2 * pk (↑k+1) t)
    (Finset.range n) (fun k _ => continuous_const.mul (pk_cts (by positivity : 0 < (k:ℝ) + 1)))
  exact continuous_const.add hi

lemma wave_d (n : ℕ) (a t : ℝ) : HasDerivAt (fun u => wave n a (pt 0 u))
    (-I * ↑(speed n a t) * wave n a (pt 0 t)) t := by
  induction n with
  | zero =>
    have h := ((pt_d t).const_mul (-(a:ℂ))).cexp
    simp only [wave, blas, speed, Finset.range_zero, Finset.prod_empty,
      Finset.sum_empty, add_zero, mul_one]
    convert! h using 1
    ring
  | succ n ih =>
    have hw (u : ℝ) : wave (n+1) a (pt 0 u) =
        wave n a (pt 0 u) * fac (↑n+1) (pt 0 u) := by
      rw [wave, wave, blas, blas, Finset.prod_range_succ, mul_assoc]
    have hs : speed (n+1) a t = speed n a t + 2 * pk (↑n + 1) t := by
      rw [speed, speed, Finset.sum_range_succ, add_assoc]
    simp only [hw, hs, ofReal_add]
    convert! ih.mul (fac_axis_d (by positivity : 0 < (n:ℝ) + 1) t) using 1
    ring

lemma im_axis_rule {f : ℝ → ℂ} {t b : ℝ}
    (hd : HasDerivAt f (-I * ↑b * f t) t) :
    HasDerivAt (fun x => (f x).im) (-b * (f t).re) t := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have he : Complex.imCLM (-I * ↑b * f t) = -b * (f t).re := by
    change (-I * ↑b * f t).im = _
    simp [mul_im, mul_re]
  rw [he] at h
  exact h

lemma im_wave_d (n : ℕ) (a t : ℝ) :
    HasDerivAt (fun u => (wave n a (pt 0 u)).im)
      (-(speed n a t) * traceR (wave n a) t) t := by
  exact im_axis_rule (wave_d n a t)

lemma wave_integral (n : ℕ) {a : ℝ} (ha : 1 ≤ a) (he : wave n a I = I) :
    (∫ t in (0:ℝ)..1, -(speed n a t) * traceR (wave n a) t) = 1 := by
  have hc : Continuous (traceR (wave n a)) :=
    Complex.continuous_re.comp (axis_cts (wave_ok n ha))
  have hi := ((speed_cts n a).neg.mul hc).intervalIntegrable (0:ℝ) 1 (μ := volume)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => im_wave_d n a t) hi]
  simp [pt, he, wave_zero]

/- Separate the first two terms of the cubic reciprocal sum. The remaining
tail telescopes, giving |speed(0)-speed(t)| <= 5 t^2/2. -/

lemma pole_speed_diff {k : ℝ} (hk : 1 ≤ k) (t : ℝ) :
    |2 * k⁻¹ - 2 * pk k t| ≤ 2 * (k ^ 3)⁻¹ * t^2 := by
  have hk0 : 0 < k := by linarith
  have h : 2 * k⁻¹ - 2 * pk k t = 2 * t^2 / (k * (k^2+t^2)) := by
    rw [pk]
    field_simp
    ring
  rw [h, abs_of_nonneg (by positivity), show 2 * (k ^ 3)⁻¹ * t^2 = 2 * t^2 / k^3 by ring]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [mul_nonneg hk0.le (sq_nonneg t)]

lemma cube_step {x : ℝ} (hx : 1 ≤ x) :
    ((x+1)^3)⁻¹ ≤ 1 / (2*x^2) - 1 / (2*(x+1)^2) := by
  have h : 0 < x := by linarith
  field_simp
  nlinarith

lemma cube_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, (((k:ℝ) + 1)^3)⁻¹) ≤ 5 / 4 := by
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n =>
      suffices (∑ k ∈ Finset.range (n+1+1), (((k:ℝ) + 1)^3)⁻¹) ≤
          5 / 4 - 1 / (2*((n:ℝ)+1+1)^2) from this.trans (sub_le_self _ (by positivity))
      induction n with
      | zero => norm_num [Finset.sum_range_succ]
      | succ n ih =>
        rw [Finset.sum_range_succ _ (n+1+1)]
        simp only [Nat.cast_add, Nat.cast_one]
        linarith [cube_step (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ) + 1 + 1)]

def speed0 (n : ℕ) (a : ℝ) := a + 2 * (harmonic n : ℝ)

lemma speed_err (n : ℕ) (a t : ℝ) :
    |speed0 n a - speed n a t| ≤ 5 / 2 * t^2 := by
  simp only [speed0, speed, add_sub_add_left_eq_sub, harmonic, Rat.cast_sum, Rat.cast_inv,
    Nat.cast_add, Nat.cast_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun (k : ℕ) _ => pole_speed_diff (by simp : 1 ≤ (k:ℝ)+1) t)).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (by linarith [cube_sum n]) (sq_nonneg t)

lemma weighted_err (n : ℕ) {a : ℝ} (ha : 1 ≤ a) (he : wave n a I = I) :
    |1 + speed0 n a * ∫ t in (0:ℝ)..1, traceR (wave n a) t| ≤ 5 / 6 := by
  let g := traceR (wave n a)
  have hc : Continuous g := Complex.continuous_re.comp (axis_cts (wave_ok n ha))
  have hb : ∀ t, |g t| ≤ 1 := (trace_ok (wave_ok n ha)).2
  have hi : IntervalIntegrable (fun t => -(speed n a t) * g t) volume 0 1 :=
    ((speed_cts n a).neg.mul hc).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => speed0 n a * g t) volume 0 1 :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun t : ℝ => 5 / 2 * t^2) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h1 : (∫ t in (0:ℝ)..1, -(speed n a t) * g t) = 1 := wave_integral n ha he
  have h2 : (∫ t in (0:ℝ)..1, (5:ℝ) / 2 * t^2) = 5 / 6 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  change |1 + speed0 n a * ∫ t in (0:ℝ)..1, g t| ≤ _
  nth_rw 1 [← h1]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi hj,
    ← h2, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ hk
  filter_upwards with t _
  rw [show -(speed n a t) * g t + speed0 n a * g t =
    (speed0 n a - speed n a t) * g t by ring, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb t)).trans (speed_err n a t)

/- A uniform bound on speed(0) converts the weighted identity to the
lower estimate for the unweighted integral. -/

lemma speed_size {L : ℝ} (hL : 8 ≤ L) {n : ℕ}
    (hn : (n:ℝ) ≤ Real.exp (16*L) + 5) (hn0 : 0 < (n:ℝ))
    {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 10) :
    0 < speed0 n a ∧ speed0 n a ≤ 40 * L := by
  have h1 : 5 ≤ Real.exp (16*L) := by linarith [Real.add_one_le_exp (16*L)]
  have hn1 : (n:ℝ) ≤ Real.exp (16*L + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]
  have h2 := Real.log_le_log hn0 hn1
  rw [Real.log_exp] at h2
  have h3 : 0 ≤ (harmonic n : ℝ) := by
    rw [harmonic]
    positivity
  unfold speed0
  constructor <;> linarith [harmonic_le_one_add_log n]

lemma unweighted {n : ℕ} {a L : ℝ} (ha : 1 ≤ a) (he : wave n a I = I)
    (hs : 0 < speed0 n a ∧ speed0 n a ≤ 40 * L) :
    1 / (240 * L) ≤ |∫ t in Icc (0:ℝ) 1, traceR (wave n a) t| := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h := (abs_le.mp (weighted_err n ha he)).2
  have hl : 0 < L := by linarith [hs.1, hs.2]
  generalize (∫ t in (0:ℝ)..1, traceR (wave n a) t) = v at *
  rw [div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (neg_le_abs v) hs.1.le
  have h2 := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg v)
  linarith

lemma lower {m : ℕ} {L : ℝ} (hL : 8 ≤ L)
    (hm : (m:ℝ) = Real.exp (Real.exp (16*L))) :
    ∃ g : ℝ → ℝ, profile g ∧ samples m g ∧ 1 / (240 * L) ≤ |∫ t in Icc (0:ℝ) 1, g t| := by
  let n := ⌈Real.exp (16*L)⌉₊ + 4
  have h1 : Real.exp (16*L) + 4 ≤ n := by
    unfold n
    push_cast
    exact add_le_add_left (Nat.le_ceil _) _
  have h2 : (n:ℝ) ≤ Real.exp (16*L) + 5 := by
    unfold n
    push_cast
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (16*L)).le]
  have h3 : 0 < (n:ℝ) := by linarith [Real.exp_pos (16*L)]
  obtain ⟨a, ha, ha', he⟩ := choose_phase n
  exact ⟨traceR (wave n a), trace_ok (wave_ok n ha), wave_samples hm h1 ha,
    unweighted ha he (speed_size hL h2 h3 ha ha')⟩

lemma threshold : ∃ m₀ : ℕ, 16 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    ∃ L : ℝ, 8 ≤ L ∧ (m : ℝ) = Real.exp (Real.exp (16 * L)) ∧
      Real.log (Real.log m) = 16 * L := by
  refine ⟨max 16 ⌈Real.exp (Real.exp 128)⌉₊, le_max_left _ _, ?_⟩
  intro m hm
  have hm' : Real.exp (Real.exp 128) ≤ (m:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm0 : 0 < (m:ℝ) := (Real.exp_pos _).trans_le hm'
  have h1 := Real.log_le_log (Real.exp_pos _) hm'
  rw [Real.log_exp] at h1
  have hl0 : 0 < Real.log m := (Real.exp_pos _).trans_le h1
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  refine ⟨Real.log (Real.log m) / 16, by linarith, ?_, by ring⟩
  rw [mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0), Real.exp_log hl0, Real.exp_log hm0]

end BT01
end

theorem Conjectures.TriangleLogSaving.Bt01 : (open scoped Classical in
let ok := fun (m : ℕ) (f : ℝ → ℝ) =>
  Measurable f ∧ (∀ h, 0 ≤ f h ∧ f h ≤ 2) ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ m →
   |∫ h in Set.Ici (0:ℝ), 2 * (j:ℝ) * (f h - 1) / ((j:ℝ)^2+h^2)| ≤ 1/(m:ℝ)
let D := fun f : ℝ → ℝ => |∫ h in Set.Icc (0:ℝ) 1, f h - 1|
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, 16 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
  (∀ f, ok m f → D f ≤ C / Real.log (Real.log m)) ∧
  (∃ f, ok m f ∧ c / Real.log (Real.log m) ≤ D f)) := by
  refine ⟨1 / 15, 16000, by norm_num, by norm_num, ?_⟩
  obtain ⟨m₀, hm₀, hparam⟩ := BT01.threshold
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm
  obtain ⟨L, hL, hscale, hlog⟩ := hparam m hm
  have hL' : 0 < L := by linarith
  constructor
  · intro f hf
    obtain ⟨hf₁, hf₂, hf₃⟩ := hf
    have hg : BT01.profile (fun t => f t - 1) :=
      ⟨hf₁.sub measurable_const, fun t => abs_le.mpr
        ⟨by linarith [(hf₂ t).1], by linarith [(hf₂ t).2]⟩⟩
    refine (BT01.upper hg hf₃ hL hscale).trans ?_
    rw [hlog]
    exact le_of_eq (by ring)
  · obtain ⟨g, hg, hs, hm'⟩ := BT01.lower hL hscale
    refine ⟨fun t => g t + 1, ⟨hg.1.add measurable_const, ?_, ?_⟩, ?_⟩
    · intro t
      rcases abs_le.mp (hg.2 t) with ⟨h₁, h₂⟩
      constructor <;> linarith
    · intro j hj hj'
      simpa only [add_sub_cancel_right] using hs j hj hj'
    · simp only [add_sub_cancel_right, hlog]
      exact le_trans (le_of_eq (by ring : (1:ℝ) / 15 / (16 * L) = 1 / (240 * L))) hm'
