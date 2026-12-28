import Mathlib

import Conjectures.TriangleLogSaving.Bv01

/-!
Sharp peaks on a dyadic frequency interval.

The upper estimate reuses itskashira's public BV01 theorem. We also use it
on short prefixes to stabilize Gauss sums at a prescribed scale. At low
frequencies, analytic continuation gives a lower estimate independently
of arithmetic resonance and independently of the length of the sum.
-/
noncomputable section
namespace QuadraticPeaks

open Finset
open Complex.HadamardThreeLines

def freq (n : ℕ) : ℝ := 2 * Real.pi * ((n:ℝ) + Real.sqrt 2 * (n:ℝ)^2)
def term (w : ℝ) (n : ℕ) : ℂ := Complex.exp (Complex.I * (w * freq n : ℝ))
def S (M : ℕ) (w : ℝ) := ∑ j ∈ range M, term w (j+1)
def scale (M : ℕ) (W : ℝ) : ℝ := min (M:ℝ) (1/Real.sqrt W)

lemma mass (M : ℕ) (w : ℝ) : ‖S M w‖ ≤ M := by
  apply (norm_sum_le _ _).trans
  simp [term, Complex.norm_exp]

lemma basic :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ w : ℝ, 0 < w →
      ‖S M w‖ / M ≤ C * ((w/M)^((1:ℝ)/4)+1/((M:ℝ)*Real.sqrt w)) := by
  obtain ⟨C, hC, h⟩ := BvUpper.upper
  exact ⟨C,hC, fun M hM w hw => by
    simpa [S, term, freq, BvUpper.obs, abs_of_pos hw] using
      h 1 1 M le_rfl le_rfl le_rfl hM w hw.ne'⟩

section Strip

-- A sector followed by a fractional linear map sends the left boundary
-- into [1,2] and the interior point t₀ to the positive imaginary axis.
def angle := Real.arccos (-35/36)
def t₀ := Real.arccos (-17/18) / angle
def ray (s : ℂ) := (3/4:ℂ) * Complex.exp (Complex.I * angle * s)
def point (s : ℂ) := (1 + 2 * ray s) / (1 + ray s)
def weight (s : ℂ) := ray s / (1 + ray s)^2

lemma angles : 0 < angle ∧ angle < Real.pi ∧ 0 < t₀ ∧ t₀ < 1 := by
  have ha : 0 < angle := Real.arccos_pos.mpr (by norm_num)
  refine ⟨ha, Real.arccos_lt_pi.mpr (by norm_num),
    div_pos (Real.arccos_pos.mpr (by norm_num)) ha, ?_⟩
  rw [t₀, div_lt_iff₀ ha, one_mul]
  exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

lemma ray_data (s : ℂ) :
    0 < ‖ray s‖ ∧ (ray s).re = ‖ray s‖ * Real.cos (angle*s.re) ∧
    (ray s).im = ‖ray s‖ * Real.sin (angle*s.re) := by
  have he : ‖ray s‖ = 3/4 * Real.exp (-angle*s.im) := by
    simp [ray, Complex.norm_exp, neg_mul]
  rw [he]
  refine ⟨by positivity,?_,?_⟩ <;>
    simp [ray,Complex.exp_re,Complex.exp_im,neg_mul] <;> ring

lemma length_sq (s : ℂ) :
    ‖1 + ray s‖^2 = 1 + 2*(ray s).re + ‖ray s‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im]
  ring

lemma lower_den {s : ℂ} (hs : s ∈ verticalClosedStrip 0 1) :
    ‖ray s‖ ≤ 18 * ‖1 + ray s‖^2 := by
  obtain ⟨ha,hπ,_⟩ := angles
  have hc : -35/36 ≤ Real.cos (angle*s.re) := by
    calc
      -35/36 = Real.cos angle := (Real.cos_arccos (by norm_num) (by norm_num)).symm
      _ ≤ _ := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ha.le hs.1)
        hπ.le (mul_le_of_le_one_right ha.le hs.2)
  rw [length_sq, (ray_data s).2.1]
  nlinarith [sq_nonneg (‖ray s‖-1),mul_le_mul_of_nonneg_left hc (norm_nonneg (ray s))]

lemma denominator {s : ℂ} (hs : s ∈ verticalClosedStrip 0 1) : 1 + ray s ≠ 0 := by
  intro e
  have h := lower_den hs
  rw [e, norm_zero] at h
  linarith [(ray_data s).1]

lemma weight_bounds {s : ℂ} (hs : s ∈ verticalClosedStrip 0 1) :
    0 < ‖weight s‖ ∧ ‖weight s‖ ≤ 18 := by
  have h := norm_pos_iff.mpr (denominator hs)
  rw [weight, norm_div, norm_pow]
  exact ⟨div_pos (ray_data s).1 (by positivity),
    (div_le_iff₀ (by positivity)).mpr (lower_den hs)⟩

lemma image_height (s : ℂ) :
    (point s).im = ‖weight s‖ * Real.sin (angle*s.re) := by
  simp only [point, weight, norm_div, norm_pow, Complex.div_im,
    Complex.normSq_eq_norm_sq, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.mul_im, (ray_data s).2.2]
  ring

lemma nonnegative_height {s : ℂ} (hs : s ∈ verticalClosedStrip 0 1) : 0 ≤ (point s).im := by
  rw [image_height]
  have ha := angles.1.le
  exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg ha hs.1) ((mul_le_of_le_one_right ha hs.2).trans angles.2.1.le))

lemma left_edge (s : ℂ) (hs : s.re = 0) :
    ∃ x ∈ Set.Icc (1:ℝ) 2, point s = (x:ℂ) := by
  obtain ⟨hr,hr',hi⟩ := ray_data s
  have eq : ray s = (‖ray s‖:ℂ) := by
    apply Complex.ext <;> simp [hr',hi,hs]
  have hp : 0 < 1 + ‖ray s‖ := by positivity
  refine ⟨(1 + 2*‖ray s‖)/(1+‖ray s‖),
    ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
  unfold point
  rw [eq]
  push_cast
  rw [Complex.norm_of_nonneg hr.le]

lemma interior : (t₀:ℂ) ∈ verticalClosedStrip 0 1 :=
  show (t₀:ℂ).re ∈ Set.Icc (0:ℝ) 1 from by
    rw [Complex.ofReal_re]
    exact ⟨angles.2.2.1.le, angles.2.2.2.le⟩

lemma special : (point t₀).re = 0 ∧ 0 ≤ (point t₀).im ∧ (point t₀).im ≤ 18 := by
  have ht : angle*t₀ = Real.arccos (-17/18) :=
    mul_div_cancel₀ _ angles.1.ne'
  have r : ‖ray t₀‖ = 3/4 := by simp [ray, Complex.norm_exp]
  have a : (ray t₀).re = -17/24 := by
    rw [(ray_data _).2.1, Complex.ofReal_re, ht, r, Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num
  have b : (ray t₀).im ^ 2 = (3/4:ℝ)^2 - (-17/24:ℝ)^2 := by
    have h := Complex.sq_norm (ray t₀)
    rw [r, Complex.normSq_apply, a] at h
    nlinarith
  refine ⟨?_, nonnegative_height interior, ?_⟩
  · simp only [point, Complex.div_re, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.mul_im, a, ← add_div]
    exact div_eq_zero_iff.mpr (Or.inl (by nlinarith))
  · rw [image_height]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.sin_le_one _)).trans
      (weight_bounds interior).2

def laplace (M : ℕ) (W : ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ range M, Complex.exp (Complex.I * z * (W * freq (j+1) : ℝ))

lemma on_axis (M : ℕ) (W x : ℝ) : laplace M W x = S M (W*x) := by
  apply sum_congr rfl
  intro j _
  unfold term
  congr 1
  push_cast
  ring

def test (M : ℕ) (W : ℝ) (s : ℂ) := weight s * laplace M W (point s)

lemma regular (M : ℕ) (W : ℝ) :
    DiffContOnCl ℂ (test M W) (verticalStrip 0 1) := by
  have hsub : closure (verticalStrip 0 1) ⊆ verticalClosedStrip 0 1 :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have reg (s : ℂ) (hs : s ∈ verticalClosedStrip 0 1) : DifferentiableAt ℂ (test M W) s := by
    have hd : Differentiable ℂ ray := by unfold ray; fun_prop
    have he := denominator hs
    have hw : DifferentiableAt ℂ weight s := by
      unfold weight
      exact (hd s).div ((differentiableAt_const (1:ℂ)).add (hd s) |>.pow 2) (pow_ne_zero _ he)
    have hp : DifferentiableAt ℂ point s := by
      unfold point
      fun_prop (disch := assumption)
    have hl : Differentiable ℂ (laplace M W) := by unfold laplace; fun_prop
    exact hw.mul ((hl _).comp s hp)
  exact ⟨fun z hz => (reg z (hsub (subset_closure hz))).differentiableWithinAt,
    fun z hz => (reg z (hsub hz)).continuousAt.continuousWithinAt⟩

lemma frequency_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)^2 ≤ freq n ∧ freq n ≤ 24*(n:ℝ)^2 := by
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (1:ℝ) ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt]
  have hu : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  unfold freq
  constructor
  · calc
      _ ≤ (n:ℝ) + Real.sqrt 2 * n^2 := by
        nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (n:ℝ))]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
  · calc
      _ ≤ 8 * ((n:ℝ) + Real.sqrt 2 * n^2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (n:ℝ))]

lemma decay (M : ℕ) (a : ℝ) :
    a * (∑ j ∈ range M, Real.exp (-a * (↑(j+1 : ℕ):ℝ))) ≤ 1 := by
  suffices a * (∑ j ∈ range M, Real.exp (-a * (↑(j+1 : ℕ):ℝ))) ≤
      1 - Real.exp (-a*M) by linarith [Real.exp_pos (-a*M)]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, mul_add]
    push_cast at ih ⊢
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a)
      (Real.exp_pos (-a*((M:ℝ)+1))).le
    rw [← Real.exp_add, show a + -a*((M:ℝ)+1) = -a*M by ring] at h
    linarith

lemma laplace_le (M : ℕ) {W : ℝ} (hw : 0 < W) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖laplace M W z‖ ≤ M ∧
    (z.im ≤ 18 → z.im * Real.sqrt W * ‖laplace M W z‖ ≤ Real.exp 18) := by
  have e (n : ℕ) :
      ‖Complex.exp (Complex.I * z * (W * freq n : ℝ))‖ =
        Real.exp (-z.im * (W * freq n)) := by
    simp [Complex.norm_exp]
  constructor
  · apply (norm_sum_le _ _).trans
    have h (n : ℕ) : 0 ≤ freq (n+1) :=
      (sq_nonneg _).trans (frequency_bounds _ (by omega)).1
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun j _ => ?_).trans (by simp)
    rw [e, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (mul_nonneg hw.le (h _))
  · intro hu
    let a := z.im * Real.sqrt W
    have ha : 0 ≤ a := by unfold a; positivity
    have h (n : ℕ) (hn : 1 ≤ n) :
        -z.im * (W * freq n) ≤ 18 + -a * n := by
      have b : Real.sqrt W * n ≤ 1 + W * freq n := by
        have := mul_le_mul_of_nonneg_left (frequency_bounds _ hn).1 hw.le
        nlinarith [sq_nonneg (Real.sqrt W * n - 1/2),
          congrArg (· * (n:ℝ)^2) (Real.sq_sqrt hw.le)]
      unfold a
      nlinarith [mul_le_mul_of_nonneg_left b hz]
    calc
      _ ≤ a * (Real.exp 18 * ∑ j ∈ range M, Real.exp (-a * (↑(j+1 : ℕ):ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ ha
        apply (norm_sum_le _ _).trans
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        rw [e, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (h _ (by omega))
      _ = Real.exp 18 * (a * ∑ j ∈ range M, Real.exp (-a * (↑(j+1 : ℕ):ℝ))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le (decay M a)

lemma scale_info {M : ℕ} {W : ℝ} (hm : 1 ≤ M) (hw : 0 < W) (hu : W ≤ 1/4) :
    1 ≤ scale M W ∧ scale M W ≤ M ∧ scale M W ≤ 1/Real.sqrt W := by
  refine ⟨le_min (by exact_mod_cast hm) ?_, min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ (by positivity), one_mul]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

lemma mass_at_height (M : ℕ) (hm : 1 ≤ M) {W : ℝ} (hw : 0 < W) (hu : W ≤ 1/4) :
    Real.exp (-432) / 2 * scale M W ≤ ‖laplace M W (point t₀)‖ := by
  obtain ⟨hlo,hhi,hb⟩ := scale_info hm hw hu
  let m := ⌊scale M W⌋₊
  have hml : (m:ℝ) ≤ scale M W := Nat.floor_le (by linarith)
  have hn : 1 ≤ m := (Nat.le_floor (by simpa using hlo))
  have hmt : scale M W ≤ 2*m := by
    have g : (1:ℝ) ≤ m := by exact_mod_cast hn
    linarith [show scale M W < (m:ℝ)+1 from Nat.lt_floor_add_one _]
  have hsub : m ≤ M := by exact_mod_cast hml.trans hhi
  let v (j : ℕ) := Real.exp (-(point t₀).im * (W*freq (j+1)))
  have he : (laplace M W (point t₀)).re = ∑ j ∈ range M, v j := by
    rw [laplace, Complex.re_sum]
    apply sum_congr rfl
    intro j _
    simp [Complex.exp_re, special.1, v]
  apply le_trans _ (Complex.re_le_norm _)
  rw [he]
  calc
    _ ≤ ∑ _j ∈ range m, Real.exp (-432) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hmt (Real.exp_pos (-432)).le]
    _ ≤ ∑ j ∈ range m, v j := by
      apply sum_le_sum
      intro j hj
      let n := j+1
      have hnj : (n:ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
      have e : (n:ℝ) * Real.sqrt W ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (hnj.trans (hml.trans hb))
      have e' : W*(n:ℝ)^2 ≤ 1 := by
        have z := pow_le_pow_left₀ (by positivity) e 2
        rw [mul_pow, Real.sq_sqrt hw.le] at z
        linarith
      have g := mul_le_mul_of_nonneg_left (frequency_bounds n (by unfold n; omega)).2 hw.le
      have gl : W*freq n ≤ 24 := by linarith
      apply Real.exp_le_exp.mpr
      change -432 ≤ -(point t₀).im * (W * freq n)
      nlinarith [mul_le_mul_of_nonneg_left gl special.2.1, special.2.2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hsub)
      (fun _ _ _ => (Real.exp_pos _).le)

theorem analytic_peak :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ), 1 ≤ M → ∀ W : ℝ, 0 < W → W ≤ 1/4 →
      ∃ w ∈ Set.Icc W (2*W), c * scale M W ≤ ‖S M w‖ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi angles.1 angles.2.1
  let D := 18 + Real.exp 18 / Real.sin angle
  let b := ‖weight t₀‖ * (Real.exp (-432) / 2)
  have hD : 0 < D := by unfold D; positivity
  have hb : 0 < b := mul_pos (weight_bounds interior).1 (by positivity)
  let u := (b/2 / D^t₀)^((1-t₀)⁻¹)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^(1-t₀) * D^t₀ = b/2 := by
    unfold u
    rw [Real.rpow_inv_rpow (by positivity) (sub_pos.mpr angles.2.2.2).ne',
      div_mul_cancel₀ _ (by positivity)]
  refine ⟨u/18, by positivity, ?_⟩
  intro M hm W hw hW
  let L := scale M W
  have hL : 0 < L := lt_of_lt_of_le one_pos (scale_info hm hw hW).1
  have hbound (s : ℂ) (h : s ∈ verticalClosedStrip 0 1) : ‖test M W s‖ ≤ 18*M := by
    rw [test, norm_mul]
    exact mul_le_mul (weight_bounds h).2 (laplace_le M hw (nonnegative_height h)).1
      (norm_nonneg _) (by norm_num)
  have hB : BddAbove ((norm ∘ test M W) '' verticalClosedStrip 0 1) := by
    refine ⟨18*M, ?_⟩
    rintro _ ⟨s,h,rfl⟩
    exact hbound s h
  by_contra! hbad
  have left (s : ℂ) (h : s.re = 0) : ‖test M W s‖ ≤ u*L := by
    obtain ⟨x,hx,hp⟩ := left_edge s h
    have hwx : W*x ∈ Set.Icc W (2*W) :=
      ⟨le_mul_of_one_le_right hw.le hx.1, by rw [mul_comm]; gcongr; exact hx.2⟩
    rw [test, norm_mul, hp, on_axis]
    have ht : s ∈ verticalClosedStrip 0 1 := by
      change s.re ∈ Set.Icc (0:ℝ) 1
      simp [h]
    apply (mul_le_mul_of_nonneg_right (weight_bounds ht).2 (norm_nonneg _)).trans
    unfold L
    linarith [hbad _ hwx]
  have right (s : ℂ) (h : s.re = 1) : ‖test M W s‖ ≤ D*L := by
    have ht : s ∈ verticalClosedStrip 0 1 := by
      change s.re ∈ Set.Icc (0:ℝ) 1
      simp [h]
    unfold L scale
    rw [mul_min_of_nonneg _ _ hD.le]
    refine le_min ((hbound _ ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))) ?_
    have hi : (point s).im ≤ 18 := by
      rw [image_height]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.sin_le_one _)).trans
        (weight_bounds ht).2
    have hb' := (laplace_le M hw (nonnegative_height ht)).2 hi
    rw [image_height, h, mul_one] at hb'
    rw [test, norm_mul, ← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ (le_add_of_nonneg_left (show (0:ℝ) ≤ 18 by norm_num))
    rw [le_div_iff₀ hs]
    linarith
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' (test M W)
    interior (regular M W) hB (fun s hs' => left s hs') (fun s hs' => right s hs')
  rw [Complex.ofReal_re, Real.mul_rpow hu.le hL.le, Real.mul_rpow hD.le hL.le,
    mul_mul_mul_comm, hu', ← Real.rpow_add hL, sub_add_cancel, Real.rpow_one,
    test, norm_mul] at h
  have hh : b*L ≤ ‖weight t₀‖ * ‖laplace M W (point t₀)‖ := by
    unfold b
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mass_at_height M hm hw hW) (norm_nonneg _)
  nlinarith [mul_pos hb hL]

end Strip

section Arithmetic
open BvUpper (e e_add e_norm e_int e_low e_sub e_tel e_up)
open scoped ComplexConjugate

lemma e_nat (m : ℕ) : e (m:ℝ) = 1 := by exact_mod_cast e_int (m:ℤ)

/-- Plain quadratic Gauss sum indexed from 1. -/
def gauss (p b q j : ℕ) :=
  e (((p:ℝ)*(↑(j+1:ℕ):ℝ)^2 + b*↑(j+1:ℕ))/q)

lemma period (p b q : ℕ) (hq : 0 < q) (j : ℕ) :
    gauss p b q (j+q) = gauss p b q j := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  let u := 2*p*(j+1)+p*q+b
  unfold gauss
  rw [← mul_one (e (((p:ℝ)*(↑(j+1:ℕ):ℝ)^2+b*↑(j+1:ℕ))/q)),
    ← e_nat u, ← e_add]
  congr 1
  unfold u
  push_cast
  field_simp
  ring

lemma cyclic_sum {f : ℕ → ℂ} {q : ℕ} (h : ∀ j, f (j+q) = f j) (l : ℕ) :
    ∑ j ∈ range q, f (l+j) = ∑ j ∈ range q, f j := by
  have e1 := sum_range_add f l q
  rw [Nat.add_comm l q, sum_range_add] at e1
  have e2 : ∑ j ∈ range l, f (q+j) = ∑ j ∈ range l, f j :=
    sum_congr rfl fun j _ => by rw [add_comm q j, h]
  rw [e2, add_comm] at e1
  exact add_left_cancel e1.symm

lemma orthogonal (q a : ℕ) (hq : 0 < q) (ha : ¬q ∣ a) :
    ∑ j ∈ range q, e (((a:ℝ)/q) * ↑(1+j:ℕ)) = 0 := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hn : e ((a:ℝ)/q) - 1 ≠ 0 := by
    intro h
    have he := e_low ((a:ℝ)/q)
    rw [h, norm_zero] at he
    have hf : BvUpper.rho ((a:ℝ)/q) = 0 :=
      abs_nonpos_iff.mp (by linarith)
    unfold BvUpper.rho at hf
    have hg := (div_eq_iff hq').mp (sub_eq_zero.mp hf)
    have hd : (q:ℤ) ∣ (a:ℤ) := by
      refine ⟨⌊(a:ℝ)/q+1/2⌋, ?_⟩
      rw [mul_comm]
      exact_mod_cast hg
    exact ha (by exact_mod_cast hd)
  apply (mul_eq_zero.mp _).resolve_right hn
  rw [e_tel]
  push_cast
  rw [show (a:ℝ)/q * (1+q) = (a:ℝ)/q*1+a by field_simp,
    e_add, e_nat, mul_one, sub_self]

lemma autocorrelation (p b q : ℕ) (hq : 0 < q) (hp : q.Coprime (2*p))
    (h : ℕ) (hh : h ∈ range q) :
    (∑ j ∈ range q, gauss p b q (j+h) * conj (gauss p b q j)) =
      if h = 0 then (q:ℂ) else 0 := by
  by_cases h0 : h = 0
  · subst h
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, gauss, e_norm]
  simp only [h0, ite_false]
  let a := 2*p*h
  have ha : ¬ q ∣ a := fun d =>
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (mem_range.mp hh))
      (hp.dvd_of_dvd_mul_left d)
  let u := ((p:ℝ)*(h:ℝ)^2+b*h)/q
  calc
    _ = e u * ∑ j ∈ range q, e (((a:ℝ)/q)*↑(1+j:ℕ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      unfold gauss
      rw [← e_sub, ← e_add]
      congr 1
      unfold u a
      push_cast
      ring
    _ = 0 := by rw [orthogonal q a hq ha, mul_zero]

lemma gauss_norm (p b q : ℕ) (hq : 0 < q) (hp : q.Coprime (2*p)) :
    ‖∑ j ∈ range q, gauss p b q j‖ = Real.sqrt q := by
  let G := ∑ j ∈ range q, gauss p b q j
  have e0 : (0:ℕ) ∈ range q := mem_range.mpr hq
  have eq : (↑(Complex.normSq G):ℂ) = q := by
    rw [← Complex.mul_conj]
    calc
      _ = ∑ j ∈ range q, ∑ h ∈ range q, gauss p b q (j+h) * conj (gauss p b q j) := by
        unfold G
        rw [map_sum, mul_sum]
        exact sum_congr rfl fun j _ => by
          rw [← sum_mul, cyclic_sum (period p b q hq)]
      _ = _ := by
        rw [sum_comm]
        exact (sum_congr rfl (autocorrelation p b q hq hp)).trans (by simp [e0])
  have eq' : ‖G‖^2 = q := by rw [Complex.sq_norm]; exact_mod_cast eq
  rw [← eq', Real.sqrt_sq (norm_nonneg _)]

/-- Untwist a linear phase. The loss is controlled by its total
variation times the maximum of the *original* initial sums. -/
lemma remove_tilt (q : ℕ) (w t B : ℝ) (hB : 0 ≤ B)
    (h : ∀ n ≤ q, ‖S n w‖ ≤ B) :
    ‖∑ j ∈ range q, term w (j+1) * e (t*↑(j+1:ℕ))‖ ≤
      ‖S q w‖ + q * (B * (8*|t|)) := by
  let g (j : ℕ) := e (t * j)
  let f (j : ℕ) := S j w * g j
  have hvar (j : ℕ) : ‖g j - g (j+1)‖ ≤ 8 * |t| := by
    have hd : g (j+1) - g j = g j * (e t - 1) := by
      simp [g, mul_add, e_add, mul_sub]
    rw [norm_sub_rev, hd, norm_mul, show ‖g j‖ = 1 from e_norm _, one_mul]
    exact e_up t
  have eq (j : ℕ) :
      term w (j+1) * e (t * ↑(j+1:ℕ)) =
        (f (j+1) - f j) + S j w * (g j - g (j+1)) := by
    unfold f S g
    rw [sum_range_succ]
    ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_range_sub, show f 0 = 0 by simp [f,S], sub_zero]
  apply (norm_add_le _ _).trans
  have he : ‖f q‖ = ‖S q w‖ := by rw [show f q = S q w * g q from rfl,
    norm_mul, show ‖g q‖ = 1 from e_norm _, mul_one]
  rw [he]
  refine add_le_add (le_refl _) ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => B*(8*|t|)) fun j hj => ?_).trans (by simp)
  rw [norm_mul]
  exact mul_le_mul (h j (mem_range.mp hj).le) (hvar j) (norm_nonneg _) hB

structure Resonance (p b q : ℕ) (w δ : ℝ) : Prop where
  qpos : 0 < q
  copr : q.Coprime (2*p)
  quad : w * Real.sqrt 2 * q = p
  lin : w * q = b + δ

variable {p b q : ℕ} {w δ : ℝ}

lemma Resonance.phase (r : Resonance p b q w δ) (j : ℕ) :
    gauss p b q j = term w (j+1) * e ((-δ/q) * ↑(j+1:ℕ)) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast r.qpos.ne'
  have he (n : ℕ) : term w n = e (w * (n + Real.sqrt 2*(n:ℝ)^2)) := by
    unfold term e freq
    congr 1
    push_cast
    ring
  rw [gauss,he,← e_add]
  have e1 : (b:ℝ) = w*q-δ := by linarith [r.lin]
  congr 1
  rw [← r.quad, e1]
  field_simp
  ring

lemma Resonance.complete (r : Resonance p b q w δ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ n ≤ q, ‖S n w‖ ≤ B) :
    Real.sqrt q ≤ ‖S q w‖ + 8 * |δ| * B := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast r.qpos.ne'
  rw [← gauss_norm p b q r.qpos r.copr]
  simp_rw [r.phase]
  apply (remove_tilt q w _ B hB h).trans_eq
  rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  field_simp

lemma Resonance.shift (r : Resonance p b q w δ) (j : ℕ) :
    term w (j+q+1) = e δ * term w (j+1) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast r.qpos.ne'
  have he := period p b q r.qpos j
  rw [r.phase, r.phase] at he
  have hn : e (-δ/q * ↑(j+1:ℕ)) ≠ 0 :=
    norm_pos_iff.mp (by rw [e_norm]; norm_num)
  apply mul_right_cancel₀ hn
  rw [mul_assoc, ← he, mul_left_comm (e δ), ← e_add]
  congr 2
  push_cast
  field_simp
  ring

lemma Resonance.iterate (r : Resonance p b q w δ) (m j : ℕ) :
    term w (m*q+j+1) = e (δ*m) * term w (j+1) := by
  induction m with
  | zero => simp [e]
  | succ m ih =>
    rw [Nat.succ_mul, add_right_comm _ q j, r.shift, ih]
    push_cast
    rw [mul_add, mul_one, e_add]
    ring

lemma Resonance.partition (r : Resonance p b q w δ) (m l : ℕ) :
    S (m*q+l) w = (∑ i ∈ range m, e (δ*i)) * S q w + e (δ*m) * S l w := by
  have hs (k n : ℕ) : S (k*q+n) w = S (k*q) w + e (δ*k) * S n w := by
    unfold S
    rw [sum_range_add, mul_sum]
    simp_rw [r.iterate]
  rw [hs]
  congr 1
  induction m with
  | zero => simp [S]
  | succ k ih => rw [Nat.succ_mul, hs, ih, sum_range_succ, add_mul]

lemma slow (m : ℕ) (h : 16 * |δ| * m ≤ 1) :
    (m:ℝ)/2 ≤ ‖∑ i ∈ range m, e (δ*i)‖ := by
  have he : ‖∑ i ∈ range m, (e (δ*i)-1)‖ ≤ (m:ℝ)/2 := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g := fun _ => (1:ℝ)/2) ?_).trans (by simp; linarith)
    intro i hi
    apply (e_up _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)]
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
    nlinarith [mul_le_mul_of_nonneg_left hi' (abs_nonneg δ)]
  rw [sum_sub_distrib] at he
  have hh := norm_sub_norm_le (∑ _ ∈ range m, (1:ℂ)) (∑ i ∈ range m, e (δ*i))
  rw [norm_sub_rev] at hh
  have eq : ‖∑ _ ∈ range m, (1:ℂ)‖ = m := by simp
  rw [eq] at hh
  linarith

lemma Resonance.peak (r : Resonance p b q w δ) {D : ℝ} {M : ℕ}
    (hd : 1 ≤ D) (h : ∀ n ≤ q, ‖S n w‖ ≤ D * Real.sqrt q)
    (he : 16 * |δ| * D ≤ 1) (hm : 8 * D ≤ (↑(M/q):ℝ))
    (hs : 16 * |δ| * (↑(M/q):ℝ) ≤ 1) :
    (M:ℝ) ≤ 16 * ‖S M w‖ * Real.sqrt q := by
  let m := M/q
  let l := M % q
  have hl : l ≤ q := (Nat.mod_lt M r.qpos).le
  have eq : m*q+l = M := Nat.div_add_mod' _ _
  have eqr : (M:ℝ) = (m:ℝ)*q+l := by exact_mod_cast eq.symm
  change 8 * D ≤ (m:ℝ) at hm
  have hp : 0 ≤ D := by linarith
  have h1 := r.complete (mul_nonneg hp (Real.sqrt_nonneg _)) h
  have h2 : Real.sqrt q / 2 ≤ ‖S q w‖ := by
    linarith [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg q)]
  have h3 := mul_le_mul (slow m hs) h2 (by positivity) (norm_nonneg _)
  rw [← norm_mul] at h3
  have h4 := norm_sub_le (S M w) (e (δ*m) * S l w)
  have h5 := r.partition m l
  rw [eq] at h5
  rw [show S M w - e (δ*m) * S l w = _ from sub_eq_iff_eq_add.mpr h5,
    norm_mul (e _), e_norm, one_mul] at h4
  have hl' : (l:ℝ) ≤ q := by exact_mod_cast hl
  have h6 : (m:ℝ)*Real.sqrt q ≤ 8 * ‖S M w‖ := by
    linarith [h l hl, mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg q)]
  have h7 := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg (q:ℝ))
  rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at h7
  nlinarith [show (1:ℝ) ≤ m by linarith, Nat.cast_nonneg (α:=ℝ) q]

def size (M : ℕ) (W : ℝ) := (M:ℝ)*(W/M)^((1:ℝ)/4)

lemma power_size (M : ℕ) {W : ℝ} (hw : 0 < W) :
    size M W ^ 4 = (M:ℝ)^3 * W := by
  rcases M.eq_zero_or_pos with rfl|hm
  · simp [size]
  have e1 : ((W/M)^((1:ℝ)/4))^4 = W/M := by
    rw [one_div, show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  rw [size, mul_pow, e1]
  field_simp

lemma sq_size (M : ℕ) {W : ℝ} (hw : 0 < W) :
    size M W ^ 2 = M * Real.sqrt (M*W) := by
  have h : (size M W ^ 2)^2 = ((M:ℝ)* Real.sqrt (M*W))^2 := by
    rw [← pow_mul,show 2*2 = 4 by rfl,power_size M hw,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h

def Upper (C : ℝ) : Prop :=
  ∀ (M : ℕ), 1 ≤ M → ∀ w : ℝ, 0 < w →
      ‖S M w‖ / M ≤ C * ((w/M)^((1:ℝ)/4)+1/((M:ℝ)*Real.sqrt w))

lemma Upper.initial {C : ℝ} (uc : Upper C) (hc : 0 < C)
    (r : Resonance p b q w δ) (hw : 0 < w) (hp : 4 ≤ (p:ℝ)) :
    ∀ n ≤ q, ‖S n w‖ ≤ (2 * C * Real.sqrt p) * Real.sqrt q := by
  have hs : 1 ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt]
  have hs' : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have hq : (0:ℝ) < q := by exact_mod_cast r.qpos
  have h1 : (q:ℝ)*w ≤ p := by
    nlinarith [r.quad, mul_le_mul_of_nonneg_right hs (show 0 ≤ w*q by positivity)]
  have h2 : 1 ≤ (q:ℝ)*w := by
    nlinarith [r.quad, mul_le_mul_of_nonneg_right hs' (show 0 ≤ w*q by positivity)]
  intro n hn
  rcases n.eq_zero_or_pos with rfl|hn'
  · exact (mass 0 w).trans (by simp; positivity)
  have hnq : (n:ℝ) ≤ q := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have a : size n w ≤ Real.sqrt p * Real.sqrt q := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [sq_size n hw, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hq.le]
    have hsq : Real.sqrt (n*w) ≤ p := Real.sqrt_le_iff.mpr
      ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_right hnq hw.le]⟩
    rw [mul_comm (p:ℝ)]
    exact mul_le_mul hnq hsq (Real.sqrt_nonneg _) hq.le
  have a' : 1/Real.sqrt w ≤ Real.sqrt p * Real.sqrt q := by
    apply le_trans _ (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (Real.one_le_sqrt.mpr (show (1:ℝ) ≤ p by linarith)))
    rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul hq.le, Real.one_le_sqrt]
    exact h2
  have h := (div_le_iff₀ hn0).mp (uc n hn' w hw)
  apply h.trans
  calc
    _ = C * (size n w + 1/Real.sqrt w) := by unfold size; field_simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add a a') hc.le]

/-- A Pell numerator exists at every scale up to a factor of seven. -/
lemma pell (r : ℝ) (hr : 1 ≤ r) :
    ∃ x y : ℕ, x^2 = 2*y^2+1 ∧ r ≤ x ∧ (x:ℝ) ≤ 7*r := by
  suffices h : ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ n →
      ∃ x y : ℕ, x^2 = 2*y^2+1 ∧ t ≤ x ∧ (x:ℝ) ≤ 7*t from
    h ⌈r⌉₊ r hr (Nat.le_ceil _)
  intro n
  induction n with
  | zero => intro t h h'; norm_num at h'; linarith
  | succ n ih =>
    intro t ht hn
    push_cast at hn
    by_cases hl : t ≤ 3
    · refine ⟨3,2,by norm_num,?_,?_⟩ <;> push_cast <;> linarith
    obtain ⟨x,y,hp,hq,hs⟩ := ih (t/3) (by linarith) (by linarith)
    by_cases ht' : t ≤ x
    · exact ⟨x,y,hp,ht',by linarith⟩
    have hy : y ≤ x := by nlinarith
    refine ⟨3*x+4*y,2*x+3*y,?_,?_,?_⟩
    · nlinarith
    · push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) y]
    · push_cast
      linarith [show (y:ℝ) ≤ x by exact_mod_cast hy]

lemma pell_scale (R : ℝ) (hR : 1 ≤ R) :
    ∃ p b : ℕ, Even p ∧ 32*R ≤ p ∧ (p:ℝ) ≤ 224*R ∧
      |(p:ℝ)/Real.sqrt 2-b| * p ≤ 4 := by
  obtain ⟨x,y,hp,hq,hs⟩ := pell (16*R) (by linarith)
  refine ⟨2*x,2*y,even_two.mul_right _,?_,?_,?_⟩
  · push_cast; linarith
  · push_cast; linarith
  push_cast
  let u := 2*(x:ℝ) / Real.sqrt 2
  have he : u^2 = (2*(y:ℝ))^2 + 2 := by
    have h : (x:ℝ)^2 = 2*(y:ℝ)^2+1 := by exact_mod_cast hp
    unfold u
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hy : 2*(y:ℝ) ≤ u := by nlinarith
  have hx : (x:ℝ) ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity)]
    have h : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) x)]
  change |u-2*(y:ℝ)| * (2*(x:ℝ)) ≤ 4
  rw [abs_of_nonneg (sub_nonneg.mpr hy)]
  have hxy : (x:ℝ) ≤ u+2*(y:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) y]
  nlinarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hy)]

/-- Doubling a Pell numerator lets us choose an odd denominator in a
prescribed interval by just rounding one real number. -/
lemma choose_frequency {W : ℝ} (hW : 0 < W) (hu : W ≤ 1/4)
    (p b : ℕ) (he : Even p) (hp : 4 ≤ (p:ℝ)) :
    ∃ (q : ℕ) (w : ℝ), w ∈ Set.Icc W (2*W) ∧
      Resonance p b q w ((p:ℝ)/Real.sqrt 2-b) ∧
      p ≤ 4 * (q:ℝ) * W ∧ (q:ℝ)*W ≤ p := by
  let u := W * Real.sqrt 2
  have hu0 : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 3/8 := by
    have h : Real.sqrt 2 ≤ 3/2 := by norm_num [Real.sqrt_le_iff]
    unfold u
    nlinarith [mul_le_mul_of_nonneg_left h hW.le]
  let k := ⌈(1/2:ℝ)/u⌉₊
  let q := k*p+1
  have hq : 0 < q := Nat.succ_pos _
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hc : q.Coprime (2*p) := by
    apply Nat.Coprime.mul_right (Nat.coprime_two_right.mpr (he.mul_left k).add_one)
    rw [Nat.add_comm (k*p) 1, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hk0 : (1:ℝ)/2 ≤ k*u := (div_le_iff₀ hu0).mp (Nat.le_ceil _)
  have hk1 : (k:ℝ)*u ≤ 7/8 := by
    have h : (k:ℝ) < 1/2/u + 1 := Nat.ceil_lt_add_one (by positivity)
    have h' := mul_lt_mul_of_pos_right h hu0
    rw [add_mul,div_mul_cancel₀ _ hu0.ne'] at h'
    linarith
  have hq1 : (q:ℝ)*u ≤ p := by
    unfold q
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg (α:=ℝ) p)]
  have hq2 : (p:ℝ) ≤ 2*q*u := by
    unfold q
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk0 (Nat.cast_nonneg (α:=ℝ) p)]
  unfold u at hq1 hq2
  have hrt : 0 < Real.sqrt 2 * q := by positivity
  refine ⟨q,p/(Real.sqrt 2*q), ⟨(le_div_iff₀ hrt).mpr (by linarith),
    (div_le_iff₀ hrt).mpr (by linarith)⟩,⟨hq,hc,?_,?_⟩,?_,?_⟩
  · field_simp
  · field_simp
    ring
  · have h : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (q:ℝ)*W by positivity)]
  · have h : 1 ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (q:ℝ)*W by positivity)]

lemma counts {M : ℕ} {W : ℝ} (hw : 0 < W) (hq : 0 < q)
    (hp : 4 ≤ (p:ℝ)) (hl : 32*Real.sqrt (M*W) ≤ p) (hu : (p:ℝ) ≤ 224*Real.sqrt (M*W))
    (h1 : (p:ℝ) ≤ 4*q*W) (h2 : (q:ℝ)*W ≤ p) :
    256 * (↑(M/q):ℝ) ≤ p ∧ (p:ℝ) ≤ 50176*((↑(M/q):ℝ)+1) := by
  let m : ℝ := ↑(M/q)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hp0 : 0 < (p:ℝ) := by linarith
  have lo : m*q ≤ M := by unfold m; exact_mod_cast Nat.div_mul_le_self M q
  have hi : (M:ℝ) ≤ q*(m+1) := by unfold m; exact_mod_cast (Nat.lt_mul_div_succ M hq).le
  have a := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at a
  have b' := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at b'
  change 256 * m ≤ p ∧ (p:ℝ) ≤ 50176*(m+1)
  constructor
  · apply le_of_mul_le_mul_right _ hp0
    linarith [mul_le_mul_of_nonneg_left h1 hm, mul_le_mul_of_nonneg_right lo hw.le]
  · apply le_of_mul_le_mul_right _ hp0
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ m+1 by linarith),
      mul_le_mul_of_nonneg_right hi hw.le]

lemma size_compare (M : ℕ) {W : ℝ} (hw : 0 < W)
    (hu : (p:ℝ) ≤ 224*Real.sqrt (M*W)) (h2 : (q:ℝ)*W ≤ p) :
    size M W * Real.sqrt q ≤ 16*M := by
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [mul_pow, sq_size M hw, Real.sq_sqrt (Nat.cast_nonneg _)]
  apply le_of_mul_le_mul_right _ hw
  have h := mul_le_mul_of_nonneg_left (h2.trans hu)
    (show 0 ≤ (M:ℝ) * Real.sqrt (M*W) by positivity)
  have hh : (M:ℝ) * Real.sqrt (M*W) * (224 * Real.sqrt (M*W)) = 224 * (M:ℝ)^2 * W := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
    ring
  rw [hh] at h
  linarith [show 0 ≤ (M:ℝ)^2*W by positivity]

def threshold (C : ℝ) := (2000000 * (C+1))^2

theorem resonant_peak {C : ℝ} (hc : 0 < C) (uc : Upper C) (M : ℕ) {W : ℝ}
    (hw : 0 < W) (hW : W ≤ 1/4) (hh : threshold C ≤ Real.sqrt (M*W)) :
    ∃ w ∈ Set.Icc W (2*W), size M W ≤ 256 * ‖S M w‖ := by
  have th : 1 ≤ threshold C := by unfold threshold; nlinarith
  have hr := th.trans hh
  obtain ⟨p,b,he,hl,hu,hδ⟩ := pell_scale _ hr
  have hp : 4 ≤ (p:ℝ) := by linarith
  obtain ⟨q,w,hmem,r,h1,h2⟩ := choose_frequency hw hW p b he hp
  obtain ⟨lo,hi⟩ := counts hw r.qpos hp hl hu h1 h2
  have hrt : 2000000 * (C+1) ≤ Real.sqrt p := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    change threshold C ≤ (p:ℝ)
    linarith
  let D := 1 + 2*C*Real.sqrt p
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hd' : 500000 * D ≤ p := by
    unfold D
    have hh' := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg (p:ℝ))
    rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hh'
    linarith
  have hm : 8*D ≤ (↑(M/q):ℝ) := by linarith
  have he' : 16 * |(p:ℝ)/Real.sqrt 2-b| * D ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hd' (abs_nonneg ((p:ℝ)/Real.sqrt 2-b))]
  have hs : 16 * |(p:ℝ)/Real.sqrt 2-b| * (↑(M/q):ℝ) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left lo (abs_nonneg ((p:ℝ)/Real.sqrt 2-b))]
  have bound : ∀ n ≤ q, ‖S n w‖ ≤ D * Real.sqrt q := by
    intro n hn
    apply (uc.initial hc r (hw.trans_le hmem.1) hp _ hn).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)
  refine ⟨w,hmem,?_⟩
  have hq : 0 < (q:ℝ) := by exact_mod_cast r.qpos
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos hq)
  linarith [size_compare M hw hu h2, r.peak hd bound he' hm hs]

end Arithmetic

def target (M : ℕ) (W : ℝ) :=
  min 1 ((W/M)^(1/4:ℝ)+1/((M:ℝ)*Real.sqrt W))

lemma scaled {M : ℕ} (hm : 1 ≤ M) (W : ℝ) (hw : 0 < W) :
    (M:ℝ) * target M W = min (M:ℝ) (size M W + 1/Real.sqrt W) := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  rw [target, mul_min_of_nonneg _ _ hm'.le, mul_one, mul_add, size]
  congr 2
  field_simp

lemma middle (M : ℕ) {W : ℝ} (hw : 0 < W) :
    (size M W * Real.sqrt W)^2 = Real.sqrt (M*W)^3 := by
  rw [mul_pow, sq_size M hw, Real.sq_sqrt hw.le, pow_succ, Real.sq_sqrt (by positivity)]
  ring

lemma small_target {M : ℕ} (hm : 1 ≤ M) {W T : ℝ} (hw : 0 < W) (ht : 1 ≤ T)
    (hh : Real.sqrt (M*W) ≤ T) :
    M * target M W ≤ (T^2+1)*scale M W := by
  have ht' : 0 ≤ T := by linarith
  have hm' : (0:ℝ) ≤ M := by positivity
  rw [scaled hm W hw,scale,mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ((min_le_left _ _).trans (le_mul_of_one_le_left hm'
    (le_add_of_nonneg_left (sq_nonneg T)))) ((min_le_right _ _).trans ?_)
  have h : size M W * Real.sqrt W ≤ T^2 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (sq_nonneg T)
    rw [middle M hw]
    refine (pow_le_pow_left₀ (by positivity) hh 3).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (by decide)
  rw [add_mul, one_mul, ← mul_div_assoc, mul_one]
  exact add_le_add_left ((le_div_iff₀ (by positivity)).mpr h) _

lemma large_target {M : ℕ} (hm : 1 ≤ M) {W : ℝ} (hw : 0 < W)
    (hh : 1 ≤ Real.sqrt (M*W)) :
    M * target M W ≤ 2*size M W := by
  rw [scaled hm W hw]
  apply (min_le_right _ _).trans
  have h : 1/Real.sqrt W ≤ size M W := by
    rw [div_le_iff₀ (by positivity)]
    have hn : 0 ≤ size M W := by unfold size; positivity
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [middle M hw, one_pow]
    exact one_le_pow₀ hh
  linarith

lemma target_upper {C : ℝ} (uc : Upper C) (hc : 0 < C) {M : ℕ} (hm : 1 ≤ M)
    {W : ℝ} (hw : 0 < W) (w : ℝ) (h : w ∈ Set.Icc W (2*W)) :
    ‖S M w‖ / M ≤ (2*C+1) * target M W := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hw' := hw.trans_le h.1
  rw [target, mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min ((div_le_one_of_le₀ (mass M w) hm'.le).trans (by linarith)) ?_
  apply (uc M hm w hw').trans
  have h1 : (w/M)^((1:ℝ)/4) ≤ 2 * (W/M)^((1:ℝ)/4) := by
    refine (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right h.2 hm'.le) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    rw [mul_div_assoc,Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1:ℝ)/4 ≤ 1)
  have h2 : 1/((M:ℝ)*Real.sqrt w) ≤ 1/((M:ℝ)*Real.sqrt W) := by gcongr; exact h.1
  linarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le,
    show 0 < C*(1/((M:ℝ)*Real.sqrt W)) by positivity,
    show 0 < (W/M)^((1:ℝ)/4) + 1/((M:ℝ)*Real.sqrt W) by positivity]

end QuadraticPeaks

open QuadraticPeaks Finset in
theorem Conjectures.TriangleLogSaving.Uv01 : (open scoped Classical in
let e := fun x : ℝ => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * x)
let K := fun (M : ℕ) (w : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 M, e (w*((n:ℝ)+Real.sqrt 2*(n:ℝ)^2))‖ / (M:ℝ)
∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ W : ℝ, 0 < W → W ≤ 1/4 →
let F := min 1 ((W/M)^(1/4:ℝ)+1/((M:ℝ)*Real.sqrt W))
(∃ w ∈ Set.Icc W (2*W), c*F ≤ K M w) ∧ (∀ w ∈ Set.Icc W (2*W), K M w ≤ C*F)) := by
  intro e K
  have bridge (M : ℕ) (w : ℝ) : K M w = ‖S M w‖ / M := by
    unfold K S
    have eq : Icc 1 M = Ico 1 (M+1) := by ext i; simp
    rw [eq, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    congr 2
    apply sum_congr rfl
    intro j _
    unfold e term freq
    rw [Nat.add_comm 1 j]
    congr 1
    push_cast
    ring
  obtain ⟨C,hC,huc⟩ := QuadraticPeaks.basic
  obtain ⟨a,ha,hp⟩ := analytic_peak
  let T := threshold C
  have ht : 1 ≤ T := by unfold T threshold; nlinarith
  let c := min (a/(T^2+1)) (1/512)
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c*(T^2+1) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hc2 : c ≤ 1/512 := min_le_right _ _
  refine ⟨c, 2*C+1, hc, by linarith, ?_⟩
  intro M hM W hw hW F
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  change (∃ w ∈ Set.Icc W (2*W), c*target M W ≤ K M w) ∧
    (∀ w ∈ Set.Icc W (2*W), K M w ≤ (2*C+1)*target M W)
  refine ⟨?_, fun w h => by rw [bridge]; exact target_upper huc hC hM hw w h⟩
  by_cases h : T ≤ Real.sqrt (M*W)
  · obtain ⟨w,hw',hh⟩ := resonant_peak hC huc M hw hW h
    refine ⟨w,hw',?_⟩
    rw [bridge, le_div_iff₀ hm, mul_assoc, mul_comm (target M W)]
    apply (mul_le_mul_of_nonneg_left (large_target hM hw (ht.trans h)) hc.le).trans
    have hs : 0 ≤ size M W := by unfold size; positivity
    nlinarith [mul_le_mul_of_nonneg_right hc2 hs]
  · obtain ⟨w,hw',hh⟩ := hp M hM W hw hW
    refine ⟨w,hw',?_⟩
    rw [bridge, le_div_iff₀ hm, mul_assoc, mul_comm (target M W)]
    apply (mul_le_mul_of_nonneg_left (small_target hM hw ht (le_of_not_ge h)) hc.le).trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc1
      (show 0 ≤ scale M W by unfold scale; positivity)).trans hh
