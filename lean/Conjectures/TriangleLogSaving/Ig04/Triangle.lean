import Conjectures.TriangleLogSaving.Is5.Z03Mangoldt
import Conjectures.TriangleLogSaving.Ig04.Phase

noncomputable section
namespace Ig04Core
namespace Tri
open Finset Filter MeasureTheory
open scoped ComplexConjugate Topology

def F (z : ℂ) (x : ℝ) := (x : ℂ) ^ z / z
def k (z : ℂ) (x : ℝ) := (x : ℂ) ^ (z - 1)
def K (z w : ℂ) := Complex.Gamma z * Complex.Gamma w / Complex.Gamma (1+z+w)
def main (z w : ℂ) (x : ℝ) := (x : ℂ) ^ (z+w) * K z w

lemma k_int {z : ℂ} (hz : 0 < z.re) (x : ℝ) :
    IntervalIntegrable (k z) volume 0 x :=
  intervalIntegral.intervalIntegrable_cpow' (by rw [Complex.sub_re,Complex.one_re]; linarith)

lemma k_primitive {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Set.Ioc (0 : ℝ) x, k z t) = F z x := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hv : -1 < (z-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  unfold F k
  rw [← intervalIntegral.integral_of_le hx,integral_cpow (.inl hv),sub_add_cancel,
    Complex.ofReal_zero,Complex.zero_cpow hz0,sub_zero]

lemma k_mass {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Set.Ioc (0 : ℝ) x, ‖k z t‖) = x ^ z.re / z.re := by
  have hv : -1 < z.re - 1 := by linarith
  have he : (∫ t in Set.Ioc (0 : ℝ) x, ‖k z t‖) =
      ∫ t in Set.Ioc (0 : ℝ) x, t ^ (z.re - 1) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only [k]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1,Complex.sub_re,Complex.one_re]
  rw [he,← intervalIntegral.integral_of_le hx,integral_rpow (.inl hv),sub_add_cancel,
    Real.zero_rpow hz.ne',sub_zero]

lemma kF_int {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (x : ℝ) :
    IntegrableOn (fun t => k z t * F w (x-t)) (Set.Ioc 0 x) := by
  have hc : Continuous (fun t : ℝ => F w (x-t)) :=
    ((Complex.continuous_ofReal_cpow_const hw).comp (continuous_const.sub continuous_id)).div_const _
  exact ((k_int hz x).mul_continuousOn hc.continuousOn).1

lemma beta {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) {x : ℝ} (hx : 0 < x) :
    (∫ t in Set.Ioc (0 : ℝ) x, k z t * F w (x-t)) = main z w x := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hw1 : 0 < (w+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
  have he : (∫ t in Set.Ioc (0 : ℝ) x, k z t * F w (x-t)) =
      (∫ t in Set.Ioc (0 : ℝ) x, (t:ℂ)^(z-1)*((x:ℂ) - (t:ℂ))^(w+1-1)/w) := by
    simp only [k,F,Complex.ofReal_sub,add_sub_cancel_right,mul_div_assoc]
  rw [he,integral_div,← intervalIntegral.integral_of_le hx.le,Complex.betaIntegral_scaled z (w+1) hx,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ hz hw1,Complex.Gamma_add_one _ hw0,
    show z+(w+1)-1=z+w by ring,show z+(w+1)=1+z+w by ring,main,K]
  have hg : Complex.Gamma (1+z+w) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re,Complex.one_re];linarith)
  field_simp

lemma primitive_conj {z : ℂ} {x : ℝ} (hx : 0 ≤ x) : F (conj z) x = conj (F z x) := by
  have ha : Complex.arg (x : ℂ) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx]
    exact Real.pi_pos.ne
  rw [F,F,map_div₀,Complex.cpow_conj _ _ ha,Complex.conj_ofReal]

lemma primitive_floor {z : ℂ} (hz : 1 / 2 < z.re) (hz' : z.re ≤ 2 / 3)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖F z x - F z (⌊x⌋₊ : ℝ)‖ ≤ 2 := by
  have hz0 : 0 < z.re := by linarith
  have hz1 : z.re ≤ 1 := by linarith
  have hle := Nat.floor_le hx
  rcases lt_or_ge x 1 with h|h
  · rw [Nat.floor_eq_zero.mpr h,Nat.cast_zero,F,F,Complex.ofReal_zero,
      Complex.zero_cpow (show z ≠ 0 by intro he; simp [he] at hz0),zero_div,sub_zero]
    rcases hx.eq_or_lt with he|he
    · rw [← he,Complex.ofReal_zero,Complex.zero_cpow
        (show z ≠ 0 by intro he; simp [he] at hz0),zero_div,norm_zero]
      norm_num
    rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_pos he]
    have hb : 1 / 2 < ‖z‖ := hz.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [div_le_iff₀ (by linarith)]
    linarith [Real.rpow_le_one hx h.le hz0.le]
  · have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast ((Nat.one_le_floor_iff x).mpr h)
    have hv : -1 < (z-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
    have hh := integral_cpow (a := (⌊x⌋₊ : ℝ)) (b := x) (.inl hv)
    rw [sub_add_cancel,sub_div] at hh
    rw [F,F,← hh]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
    · intro y hy
      rw [Set.uIoc_of_le hle] at hy
      have hy' : 1 ≤ y := h1.trans hy.1.le
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hy'),Complex.sub_re,
        Complex.one_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hy' (sub_nonpos.mpr hz1)
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [Nat.lt_floor_add_one x]

def cum (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Icc 1 n, f i
def Close (f : ℕ → ℝ) (z : ℂ) (c D : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → |cum f n + 2 * (F z n).re| ≤ D * (n : ℝ)^c

lemma Close.all {z : ℂ} {c D : ℝ} {f : ℕ → ℝ} (h : Close f z c D)
    (hz : 0 < z.re) (hD : 0 ≤ D) (hc : 0 < c) {m n : ℕ} (hm : m ≤ n) :
    |cum f m + 2 * (F z m).re| ≤ D * (n : ℝ)^c := by
  rcases m.eq_zero_or_pos with rfl|hm0
  · have hz0 : z ≠ 0 := by intro he; simp [he] at hz
    simpa [cum,F,Complex.zero_cpow hz0] using
      (mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg n) c))
  exact (h m hm0).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm) hc.le) hD)

lemma discrepancy {z : ℂ} {c D : ℝ} {f : ℕ → ℝ} (h : Close f z c D)
    (hz : 1/2 < z.re) (hz' : z.re ≤ 2/3) (hD : 0 ≤ D) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hxn : x ≤ n) :
    ‖(cum f ⌊x⌋₊ : ℂ) + F z x + F (conj z) x‖ ≤ (D + 4) * (n : ℝ)^c := by
  have hs : 0 < z.re := by linarith
  have hh := h.all hs hD hc (Nat.floor_le_of_le hxn)
  have he := (Complex.abs_re_le_norm _).trans (primitive_floor hz hz' hx)
  rw [Complex.sub_re] at he
  have h1 := Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hc.le
  rw [add_assoc,primitive_conj hx,Complex.add_conj,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp he,h1]

def cut (z : ℂ) (f : ℕ → ℝ) (n i : ℕ) :=
  (Set.Ioc (0 : ℝ) ((n : ℝ) - i)).indicator (fun t => (f i : ℂ) * k z t)
def pieces (z : ℂ) (f : ℕ → ℝ) (n : ℕ) (t : ℝ) := ∑ i ∈ Icc 1 n, cut z f n i t
def weighted (z : ℂ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Icc 1 n, (f i : ℂ) * F z ((n-i : ℕ) : ℝ)

lemma cut_int {z : ℂ} (hz : 0 < z.re) (f : ℕ → ℝ) (n i : ℕ) :
    IntegrableOn (cut z f n i) (Set.Ioc 0 (n : ℝ)) :=
  (((k_int hz n).1.const_mul (f i : ℂ)).indicator measurableSet_Ioc)

lemma pieces_int {z : ℂ} (hz : 0 < z.re) (f : ℕ → ℝ) (n : ℕ) :
    IntegrableOn (pieces z f n) (Set.Ioc 0 (n : ℝ)) :=
  integrable_finsetSum _ (fun i _ => cut_int hz f n i)

lemma pieces_sum {z : ℂ} (hz : 0 < z.re) (f : ℕ → ℝ) (n : ℕ) :
    (∫ t in Set.Ioc (0 : ℝ) n, pieces z f n t) = weighted z f n := by
  unfold pieces weighted
  rw [integral_finsetSum _ (fun i _ => cut_int hz f n i)]
  apply sum_congr rfl
  intro i hi
  have hin := (mem_Icc.mp hi).2
  have h : Set.Ioc (0 : ℝ) ((n : ℝ)-i) ⊆ Set.Ioc 0 (n : ℝ) :=
    Set.Ioc_subset_Ioc_right (sub_le_self _ (Nat.cast_nonneg _))
  rw [cut,setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right h,
    integral_const_mul,Nat.cast_sub hin,k_primitive hz (sub_nonneg.mpr (by exact_mod_cast hin))]

lemma pieces_eq (z : ℂ) (f : ℕ → ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) n) :
    pieces z f n t = k z t * (cum f ⌊(n:ℝ)-t⌋₊ : ℂ) := by
  have he : Icc 1 ⌊(n:ℝ)-t⌋₊ =
      (Icc 1 n).filter (fun i : ℕ => t ∈ Set.Ioc (0 : ℝ) ((n : ℝ)-i)) := by
    ext i
    simp only [mem_Icc,mem_filter,Set.mem_Ioc,Nat.le_floor_iff (sub_nonneg.mpr ht.2)]
    constructor
    · rintro ⟨hi,h⟩
      have hin : (i:ℝ) ≤ n := by linarith [ht.1]
      exact ⟨⟨hi,by exact_mod_cast hin⟩,ht.1,by linarith⟩
    · rintro ⟨⟨hi,_⟩,_,h⟩
      exact ⟨hi,by linarith⟩
  rw [pieces,cum,he,Complex.ofReal_sum,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : t ∈ Set.Ioc (0 : ℝ) ((n : ℝ) - i) <;> simp [cut,Set.indicator,h,mul_comm]

lemma weighted_bound {z : ℂ} {c D : ℝ} {f : ℕ → ℝ} (h : Close f z c D)
    (hz : 1/2 < z.re) (hz' : z.re ≤ 2/3) (hD : 0 ≤ D) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖weighted z f n + main z z n + main z (conj z) n‖ ≤
      (n : ℝ)^z.re / z.re * ((D + 4) * (n : ℝ)^c) := by
  have hs : 0 < z.re := by linarith
  have hs' : 0 < (conj z).re := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : IntegrableOn (fun t => pieces z f n t + k z t * F z ((n:ℝ)-t)) (Set.Ioc 0 (n : ℝ)) :=
    (pieces_int hs f n).add (kF_int hs hs n)
  rw [← pieces_sum hs,← beta hs hs hn0,← beta hs hs' hn0,
    ← integral_add (pieces_int hs f n) (kF_int hs hs n),
    ← integral_add hi (kF_int hs hs' n),
    ← k_mass hs hn0.le,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (((k_int hs n).1.norm).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [pieces_eq z f n ht,← mul_add,← mul_add,norm_mul]
  exact mul_le_mul_of_nonneg_left (discrepancy h hz hz' hD hc hn
    (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1.le)) (norm_nonneg _)

def den (z : ℂ) := 1 + 2 * z
lemma den_re (z : ℂ) : (den z).re = 1 + 2 * z.re := by simp [den]
lemma den_im (z : ℂ) : (den z).im = 2 * z.im := by simp [den]

lemma den_pos {z : ℂ} (hz : 0 < z.re) : 0 < (den z).re := by
  rw [den_re]
  positivity

lemma norm_K_pos {z : ℂ} (hz : 0 < z.re) : 0 < ‖K z z‖ := by
  have h := Complex.Gamma_ne_zero_of_re_pos hz
  have hd := Complex.Gamma_ne_zero_of_re_pos (den_pos hz)
  rw [K,show 1+z+z = den z by unfold den; ring]
  exact norm_pos_iff.mpr (div_ne_zero (mul_ne_zero h h) hd)

lemma cross_K {z : ℂ} (hz : 0 < z.re) :
    (K z (conj z)).re = ‖K z z‖ * (‖Complex.Gamma (den z)‖ / Real.Gamma (den z).re) := by
  have he : 1 + z + conj z = (((den z).re : ℝ) : ℂ) := by
    rw [add_assoc,Complex.add_conj,den_re,Complex.ofReal_add,Complex.ofReal_one]
  have hd := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (den_pos hz))
  have h0 : 0 < Real.Gamma (den z).re := Real.Gamma_pos_of_pos (den_pos hz)
  have hh : (K z (conj z)).re = ‖Complex.Gamma z‖ ^ 2 / Real.Gamma (den z).re := by
    rw [K,Complex.Gamma_conj,Complex.mul_conj',he,Complex.Gamma_ofReal]
    simp only [← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re]
  rw [hh,K,norm_div,norm_mul,show 1+z+z = den z by unfold den; ring]
  field_simp

lemma cross {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 < x) :
    (main z (conj z) x).re = x ^ (2*z.re) *
      (‖K z z‖ * (‖Complex.Gamma (den z)‖ / Real.Gamma (den z).re)) := by
  rw [main,Complex.add_conj,← Complex.ofReal_cpow hx.le,
    Complex.re_ofReal_mul,cross_K hz]

lemma diagonal (z : ℂ) {x : ℝ} (hx : 0 < x) :
    (main z z x).re = x ^ (2*z.re) *
      (‖K z z‖ * Real.cos ((K z z).arg + 2 * z.im * Real.log x)) := by
  rw [main,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,Complex.mul_re,Complex.exp_re,Complex.exp_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.add_re,Complex.add_im,
    ← two_mul,← two_mul,Real.rpow_def_of_pos hx,Real.cos_add,← Complex.norm_mul_cos_arg (K z z),
    ← Complex.norm_mul_sin_arg (K z z),mul_comm (Real.log x) (2 * z.im)]
  ring

def target (z : ℂ) (x : ℝ) :=
  2 * ((main z z x).re + (main z (conj z) x).re)

lemma form {z : ℂ} (hz : 0 < z.re) (r : ℕ) :
    target z (↑(2 ^ r : ℕ)) / ((2 ^ r : ℕ) : ℝ) ^ (2 * z.re) =
      2 * ‖K z z‖ * (‖Complex.Gamma (den z)‖ / Real.Gamma (den z).re +
        Real.cos ((K z z).arg + 2 * z.im * Real.log 2 * r)) := by
  have hx : (0 : ℝ) < (↑(2 ^ r : ℕ) : ℝ) := by positivity
  have hl : Real.log ((2 ^ r : ℕ) : ℝ) = (r : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [target,diagonal z hx,cross hz hx,hl,
    show 2 * z.im * ((r : ℝ) * Real.log 2) = 2 * z.im * Real.log 2 * r by ring]
  field_simp
  ring

lemma discrete_error {z : ℂ} {c D : ℝ} {f : ℕ → ℝ} (h : Close f z c D)
    (hz : 0 < z.re) (hD : 0 ≤ D) (hc : 0 < c) (n : ℕ) :
    |(∑ i ∈ Icc 1 n, f i * cum f (n-i)) + 2 * (weighted z f n).re| ≤
      (∑ i ∈ Icc 1 n, |f i|) * (D * (n:ℝ)^c) := by
  rw [weighted,Complex.re_sum,mul_sum,← sum_add_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [Complex.re_ofReal_mul,mul_left_comm (2 : ℝ) (f i),← mul_add,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.all hz hD hc (Nat.sub_le n i)) (abs_nonneg _)

lemma log_scale {c : ℝ} (hc : 1 / 2 < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n * (Real.log n) ^ 2 ≤ (n : ℝ)^c := by
  have h := (isLittleO_log_rpow_rpow_atTop ↑(2 : ℕ) (sub_pos.mpr hc)).def zero_lt_one
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h,
    eventually_ge_atTop (1 : ℕ)] with n hu hn
  rw [Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by positivity),one_mul] at hu
  rw [Real.sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n : ℝ) ^ (1/2 : ℝ))).trans_eq ?_
  rw [← Real.rpow_add (by positivity),show (1 / 2 : ℝ) + (c - 1 / 2) = c by ring]

lemma combine {m W X V T d A B C : ℝ}
    (hX : X = V + 2 * m)
    (hV : |V + 2 * W| ≤ A)
    (hm : |m| ≤ B)
    (hd : |W + d| ≤ C)
    (hT : T = 2 * d) :
    |X - T| ≤ A + 2 * B + 2 * C := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hV,abs_le.mp hm,abs_le.mp hd,hX,hT]

lemma kernel_error {z : ℂ} {c a D : ℝ} {f : ℕ → ℝ} (h : Close f z c D)
    (hz : 1/2 < z.re) (hz' : z.re ≤ 2/3) (hD : 0 ≤ D) (hc : 0 < c)
    (ha : z.re < a) {n : ℕ} (hn : 1 ≤ n) :
    |(weighted z f n).re + ((main z z n).re + (main z (conj z) n).re)| ≤
      2 * (D + 4) * (n : ℝ)^a * (n : ℝ)^c := by
  have hh := (Complex.abs_re_le_norm _).trans (weighted_bound h hz hz' hD hc hn)
  rw [Complex.add_re,Complex.add_re,add_assoc] at hh
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (n : ℝ)^z.re / z.re ≤ 2 * (n : ℝ)^a := by
    rw [div_le_iff₀ (by linarith : 0 < z.re)]
    calc
      _ ≤ (n : ℝ)^a := Real.rpow_le_rpow_of_exponent_le hn' ha.le
      _ ≤ _ := by
        have hj := mul_le_mul_of_nonneg_left hz.le (by positivity : 0 ≤ (n : ℝ)^a)
        linarith only [hj]
  exact hh.trans ((mul_le_mul_of_nonneg_right hb (by positivity :
    0 ≤ (D+4) * (n:ℝ)^c)).trans_eq (by ring))

lemma vanish {z : ℂ} {D : ℕ → ℝ} {b E : ℝ} (hz : 0 < z.re) (hb : b < 2 * z.re)
    (h : ∀ᶠ n : ℕ in atTop, |D n - target z n| ≤ E * (n:ℝ)^b) :
    Tendsto (fun r : ℕ => D (2 ^ r) / ((2 ^ r : ℕ) : ℝ) ^ (2 * z.re) -
      2 * ‖K z z‖ * (‖Complex.Gamma (den z)‖ / Real.Gamma (den z).re +
        Real.cos ((K z z).arg + 2 * z.im * Real.log 2 * r))) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (D n - target z n) / (n:ℝ)^(2*z.re)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h1 := h0.const_mul E
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [h,eventually_ge_atTop (1 : ℕ)] with n he hn
    change ‖(D n - target z n) / (n:ℝ)^(2*z.re)‖ ≤ E * (n : ℝ) ^ (-(2*z.re-b))
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^(2*z.re)),
      neg_sub,Real.rpow_sub (by positivity),← mul_div_assoc]
    exact div_le_div_of_nonneg_right he (by positivity)
  have hp : Tendsto (fun r : ℕ => 2 ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  refine (hh.comp hp).congr' (Eventually.of_forall ?_)
  intro r
  simp only [Function.comp_apply,sub_div,form hz]

lemma signed_asymptotic {R : ℕ → Bool} {z : ℂ} {a c M D : ℝ}
    (hz : 1 / 2 < z.re) (hz' : z.re ≤ 2 / 3) (hc : 1 / 2 < c)
    (ha : z.re < a) (hM : 1 ≤ M) (hD : 1 ≤ D)
    (hm : ∀ n : ℕ, 1 ≤ n → Swing.mass R n ≤ M * (n : ℝ)^a)
    (h : Close (Swing.move R) z c D) :
    ∃ E : ℝ, ∀ᶠ n : ℕ in atTop, |Swing.change R n - target z n| ≤ E * (n:ℝ)^(a+c) := by
  have hs : 0 < z.re := by linarith
  have hc' : 0 < c := by linarith
  have hd : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨C,hC,ho⟩ := Swing.ordinary
  refine ⟨M*D + 2*M*C + 4*(D+4),?_⟩
  filter_upwards [log_scale hc,eventually_ge_atTop (4 : ℕ)] with n hl hn4
  have hn : 1 ≤ n := by omega
  have h1 : (∑ i ∈ Icc 1 n, |Swing.move R i|) ≤ M * (n : ℝ)^a :=
    (sum_le_sum (fun i _ => Swing.move_abs R i)).trans (hm n hn)
  have hv : |Swing.bil (Swing.move R) (Swing.move R) n + 2 * (weighted z (Swing.move R) n).re| ≤
      M * (n : ℝ)^a * (D * (n : ℝ)^c) :=
    (discrete_error h hs hd hc' n).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have h2 : C * Real.sqrt n * (Real.log n)^2 ≤ C * (n : ℝ)^c := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (zero_le_one.trans hC)
  have h3 : |Swing.bil (Swing.move R) Swing.center n| ≤ M * (n : ℝ)^a * (C * (n : ℝ)^c) :=
    (Swing.bil_cross R (ho n hn4)).trans
      (mul_le_mul (hm n hn) h2 (by positivity) (by positivity))
  have h4 := kernel_error h hz hz' hd hc' ha hn
  refine (combine (Swing.change_eq R n) hv h3 h4 (show target z n = _ from rfl)).trans_eq ?_
  rw [Real.rpow_add (by positivity)]
  ring

end Tri
open Finset Filter
open scoped Topology

theorem triangle {R : ℕ → Bool} {z : ℂ} {a c : ℝ}
    (hs : 1 / 2 < z.re) (hs' : z.re ≤ 2 / 3) (ht : 0 < z.im) (ht' : z.im ≤ 1 / 4)
    (hc : 1 / 2 < c) (ha : z.re < a) (hg : c + a < 2 * z.re)
    (hM : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → Swing.mass R n ≤ C * (n : ℝ) ^ a)
    (hS : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |(∑ m ∈ Icc 1 n, Swing.move R m) + 2 * (((n : ℂ) ^ z / z).re)| ≤ C * (n : ℝ) ^ c) :
    ∀ j : ℕ, ∃ r : ℕ, j + 2 ≤ r ∧
      Swing.change R (2 ^ r) < -((j : ℝ) * (((2 ^ r : ℕ) : ℝ) * Real.log ((2 ^ r : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨M,hM,hm⟩ := hM
  obtain ⟨D,hD,hd⟩ := hS
  have h : Tri.Close (Swing.move R) z c D := by
    intro n hn
    simpa only [Tri.cum,Tri.F,Complex.ofReal_natCast] using hd n hn
  obtain ⟨E,hE⟩ := Tri.signed_asymptotic hs hs' hc ha hM hD hm h
  have hz : 0 < z.re := by linarith
  have hb : a + c < 2 * z.re := by rwa [add_comm]
  exact Ig04Phase.negative_dyadics (D := Swing.change R) (φ := (Tri.K z z).arg)
    hs hs' ht ht' (Tri.den_re z) (Tri.den_im z)
    (mul_pos (by norm_num : (0:ℝ) < 2) (Tri.norm_K_pos hz)) (Tri.vanish hz hb hE)

end Ig04Core
