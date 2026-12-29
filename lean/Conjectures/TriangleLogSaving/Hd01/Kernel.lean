import Conjectures.TriangleLogSaving.Hd01.Factors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.TriangleLogSaving.Hd01.Slabs
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Field.ZMod

-- FreqCore
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq

theorem ofReal_avg (f : ZMod P → ℝ) :
    ((𝔼 x, f x : ℝ) : ℂ) = 𝔼 x, (f x : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem norm_sq_as_mul (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem char_conj (x : ZMod P) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  rfl

theorem sum_wave (t : ZMod P) :
    ∑ i : ZMod P, ZMod.stdAddChar (t * i) = if t = 0 then (P : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar P h)

theorem avg_wave (t : ZMod P) :
    (𝔼 i : ZMod P, ZMod.stdAddChar (t * i)) = if t = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_wave, ZMod.card]
  split_ifs
  · exact div_self (NeZero.ne _)
  · simp

theorem inversion (f : ZMod P → ℝ) (x : ZMod P) :
    (f x : ℂ) = ∑ i : ZMod P, coeff f i * ZMod.stdAddChar (i * x) := by
  have he (y i : ZMod P) :
      (f y : ℂ) * ZMod.stdAddChar (-(y*i)) * ZMod.stdAddChar (i*x) =
      (f y : ℂ) * ZMod.stdAddChar ((x-y)*i) := by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, show -(y*i)+i*x = (x-y)*i by ring]
  simp_rw [coeff, expect_mul, he]
  rw [← expect_sum_comm]
  simp_rw [← Finset.mul_sum, sum_wave, sub_eq_zero, mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp

theorem energy_synthesis {I : Type} [Fintype I] (a : I → ℂ) (v : I → ZMod P)
    (hv : Function.Injective v) :
    (𝔼 x, ‖∑ i : I, a i * ZMod.stdAddChar (v i * x)‖ ^ 2 : ℝ) =
    ∑ i : I, ‖a i‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [ofReal_avg, Complex.ofReal_sum]
  have he (x : ZMod P) (i j : I) :
      a i * ZMod.stdAddChar (v i * x) * (conj (a j) * ZMod.stdAddChar (-(v j * x))) =
      (a i * conj (a j)) * ZMod.stdAddChar ((v i - v j) * x) := by
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
  simp_rw [norm_sq_as_mul, map_sum, map_mul, char_conj, Finset.sum_mul, Finset.mul_sum, he,
    expect_sum_comm, ← mul_expect, avg_wave, sub_eq_zero, hv.eq_iff]
  simp

theorem energy_coeff (f : ZMod P → ℝ) :
    (∑ i : ZMod P, ‖coeff f i‖ ^ 2) = 𝔼 x, (f x)^2 := by
  rw [← energy_synthesis (coeff f) id Function.injective_id]
  refine expect_congr rfl fun x _ => ?_
  simp only [id_eq, ← inversion, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem energy_le_one (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (∑ i : ZMod P, ‖coeff f i‖ ^ 2) ≤ 1 := by
  rw [energy_coeff]
  apply expect_le univ_nonempty
  intro x _
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2

def delta (f : ZMod P → ℝ) (h x : ZMod P) : ℝ := f x * f (x+h)

theorem delta_energy (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1) (h : ZMod P) :
    (∑ i : ZMod P, ‖coeff (delta f h) i‖ ^ 2) ≤ 1 := by
  apply energy_le_one
  intro x
  rw [delta, abs_mul]
  exact (mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end Freq

end HD01
end
end

-- FreqFejer
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq

def Short (Z : ℕ) (i : ZMod P) : Prop :=
  ∃ t : ℤ, |t| ≤ (Z : ℤ) ∧ (t : ZMod P) = i

private theorem kernel_expand (Z : ℕ) (x : ZMod P) :
    (kernel Z x : ℂ) =
      (∑ j ∈ range Z, ∑ l ∈ range Z, ZMod.stdAddChar (((j : ZMod P)-(l : ZMod P))*x)) / (Z : ℂ) := by
  simp only [kernel, Complex.ofReal_div, norm_sq_as_mul, Complex.ofReal_natCast, map_sum,
    char_conj]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]

theorem coeff_kernel (Z : ℕ) (i : ZMod P) :
    coeff (kernel Z) i =
      (∑ j ∈ range Z, ∑ l ∈ range Z, if (j : ZMod P)-l=i then (1 : ℂ) else 0) /
      (Z : ℂ) := by
  have he (x j l : ZMod P) :
      ZMod.stdAddChar ((j-l)*x) * ZMod.stdAddChar (-(x*i)) =
      ZMod.stdAddChar ((j-l-i)*x) := by
    rw [← AddChar.map_add_eq_mul, show (j-l)*x + -(x*i) = (j-l-i)*x by ring]
  simp only [coeff, kernel_expand, div_mul_eq_mul_div, Finset.sum_mul, he]
  rw [← expect_div]
  simp only [expect_sum_comm, avg_wave, sub_eq_zero]

theorem kernel_mean (Z : ℕ) (hZ : 1 ≤ Z) (hP : Z ≤ P) :
    (𝔼 x : ZMod P, kernel Z x) = 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_avg, Complex.ofReal_one]
  have he : (𝔼 x : ZMod P, (kernel Z x : ℂ)) = coeff (kernel Z) (0 : ZMod P) := by
    simp [coeff]
  rw [he, coeff_kernel]
  have hsum (j : ℕ) (hj : j ∈ range Z) :
      (∑ l ∈ range Z, if (j : ZMod P) - l = 0 then (1 : ℂ) else 0) = 1 := by
    rw [sum_eq_single_of_mem j hj]
    · simp
    intro l hl hlj
    apply ite_eq_right
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hP),
      Nat.mod_eq_of_lt ((mem_range.mp hl).trans_le hP)]
    exact Ne.symm hlj
  rw [sum_congr rfl hsum]
  have hz : (Z : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hZ
  simp [hz]

theorem coeff_kernel_le (Z : ℕ) (hZ : 1 ≤ Z) (hP : Z ≤ P) (i : ZMod P) :
    ‖coeff (kernel Z) i‖ ≤ 1 := by
  have hm := kernel_mean Z hZ hP
  refine le_trans ?_ hm.le
  rw [coeff, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast,
    Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun x _ => ?_
  simp [ZMod.stdAddChar_apply, abs_of_nonneg (kernel_nonneg Z x)]

theorem short_of_kernel_ne_zero (Z : ℕ) (i : ZMod P)
    (hi : coeff (kernel Z) (-i) ≠ 0) : Short Z i := by
  by_contra h
  apply hi
  rw [coeff_kernel]
  have he : (∑ j ∈ range Z, ∑ l ∈ range Z,
      if (j : ZMod P)-l = -i then (1 : ℂ) else 0) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun l hl => ite_eq_right fun hi' => ?_
    apply h
    refine ⟨(l : ℤ) - j, ?_, ?_⟩
    · rw [abs_le]
      have hj' := mem_range.mp hj
      have hl' := mem_range.mp hl
      omega
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← neg_sub, hi', neg_neg]
  rw [he, zero_div]

end Freq

end HD01
end
end

-- FreqHit
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

theorem Short.mono {i : ZMod P} {Z W : ℕ} (h : Short Z i) (hle : Z ≤ W) : Short W i := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨u, hu.trans (Int.ofNat_le.mpr hle), he⟩

theorem Short.sub {i j : ZMod P} {Z W : ℕ} (hi : Short Z i) (hj : Short W j) :
    Short (Z + W) (i - j) := by
  obtain ⟨u, hu, heu⟩ := hi
  obtain ⟨v, hv, hev⟩ := hj
  refine ⟨u-v, ?_, ?_⟩
  · rw [Int.natCast_add]
    exact (abs_sub _ _).trans (add_le_add hu hv)
  · rw [Int.cast_sub, heu, hev]

theorem Short.scale {i : ZMod P} {Z : ℕ} (h : Short Z i) (n : ℕ) :
    Short (n * Z) ((n : ZMod P)*i) := by
  obtain ⟨u, hu, he⟩ := h
  refine ⟨(n : ℤ)*u, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg n), Int.natCast_mul]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · rw [Int.cast_mul, Int.cast_natCast, he]

def left (Z z : ℕ) (m i : ZMod P) : Prop :=
  Short (2*Z) ((z : ZMod P)*m - ((z : ZMod P)+2)*i)

def right (Z z : ℕ) (m j : ZMod P) : Prop :=
  Short (3*Z) (((z : ZMod P)-1)*m + ((z : ZMod P)+2)*j)

def hit (Z z : ℕ) (i j : ZMod P) : Finset (ZMod P) :=
  univ.filter fun m => left Z z m i ∧ right Z z m j

theorem left_of_short (Z z : ℕ) (m i j : ZMod P) (hm : 3*i+2*j=m)
    (hb : Short Z (((z : ZMod P)-1)*i+(z : ZMod P)*j)) : left Z z m i := by
  rw [left, ← hm, show (z : ZMod P)*(3*i+2*j) - ((z : ZMod P)+2)*i =
    ((2 : ℕ) : ZMod P)*(((z : ZMod P)-1)*i+(z : ZMod P)*j) by push_cast; ring]
  exact hb.scale 2

theorem right_of_short (Z z : ℕ) (m i j : ZMod P) (hm : 3*i+2*j=m)
    (hb : Short Z (((z : ZMod P)-1)*i+(z : ZMod P)*j)) : right Z z m j := by
  rw [right, ← hm, show ((z : ZMod P)-1)*(3*i+2*j) + ((z : ZMod P)+2)*j =
    ((3 : ℕ) : ZMod P)*(((z : ZMod P)-1)*i+(z : ZMod P)*j) by push_cast; ring]
  exact hb.scale 3

private theorem shrink (Z z : ℕ) (hZ : 1 ≤ Z) (hP : 40*Z^2 < P)
    (hz : Z ≤ z ∧ z ≤ 2*Z) (x : ZMod P) (hx : Short (10*Z) x)
    (hy : Short (4*Z) ((z : ZMod P)*x)) : Short 4 x := by
  obtain ⟨u, hu, heu⟩ := hx
  obtain ⟨v, hv, hev⟩ := hy
  have hcast : (((z : ℤ)*u-v : ℤ) : ZMod P) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, heu, hev, sub_self]
  have hu' : |u| ≤ 10 * (Z : ℤ) := by simpa using hu
  have hv' : |v| ≤ 4 * (Z : ℤ) := by simpa using hv
  have hz' : (z : ℤ) ≤ 2*(Z : ℤ) := by exact_mod_cast hz.2
  have hz0 : (Z : ℤ) ≤ z := by exact_mod_cast hz.1
  have hz1 : (1 : ℤ) ≤ Z := by exact_mod_cast hZ
  have hp : 40*(Z : ℤ)^2 < P := by exact_mod_cast hP
  have habs : |(z : ℤ)*u-v| < (P : ℤ) := by
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul hz' hu' (abs_nonneg _) (by positivity)) hv') ?_
    nlinarith
  have he : (z : ℤ)*u=v := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast)
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg (Int.natCast_nonneg _)]
    exact habs
  refine ⟨u, ?_, heu⟩
  rw [← he, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at hv'
  have hmul := mul_le_mul_of_nonneg_right hz0 (abs_nonneg u)
  norm_num
  nlinarith

theorem small_gap (Z z : ℕ) (hZ : 1 ≤ Z) (hP : 40*Z^2 < P)
    (hz : Z ≤ z ∧ z ≤ 2*Z) (i j m m' : ZMod P)
    (hm : m ∈ hit Z z i j) (hm' : m' ∈ hit Z z i j) :
    Short 4 (m-m') := by
  obtain ⟨hl,hr⟩ := (mem_filter.mp hm).2
  obtain ⟨hl',hr'⟩ := (mem_filter.mp hm').2
  unfold left at hl hl'
  unfold right at hr hr'
  have h1 := hl.sub hl'
  have h2 := hr.sub hr'
  rw [show (z : ZMod P)*m - ((z : ZMod P)+2)*i - ((z : ZMod P)*m' - ((z : ZMod P)+2)*i) =
    (z : ZMod P)*(m-m') by ring, show 2*Z+2*Z=4*Z by omega] at h1
  rw [show ((z : ZMod P)-1)*m + ((z : ZMod P)+2)*j - (((z : ZMod P)-1)*m' + ((z : ZMod P)+2)*j) =
    ((z : ZMod P)-1)*(m-m') by ring, show 3*Z+3*Z=6*Z by omega] at h2
  have h3 := h1.sub h2
  rw [show (z : ZMod P)*(m-m') - ((z : ZMod P)-1)*(m-m') = m-m' by ring,
    show 4*Z+6*Z=10*Z by omega] at h3
  exact shrink Z z hZ hP hz _ h3 h1

theorem card_hit (Z z : ℕ) (hZ : 1 ≤ Z) (hP : 40*Z^2 < P)
    (hz : Z ≤ z ∧ z ≤ 2*Z) (i j : ZMod P) : (hit Z z i j).card ≤ 10 := by
  rcases (hit Z z i j).eq_empty_or_nonempty with h | ⟨m',hm'⟩
  · simp [h]
  have hsub : hit Z z i j ⊆ (Icc (-4 : ℤ) 4).image (fun t : ℤ => (t : ZMod P)+m') := by
    intro m hm
    obtain ⟨t,ht,he⟩ := small_gap Z z hZ hP hz i j m m' hm hm'
    refine mem_image.mpr ⟨t, mem_Icc.mpr ?_, ?_⟩
    · simpa using abs_le.mp ht
    · rw [he, sub_add_cancel]
  refine ((card_le_card hsub).trans card_image_le).trans ?_
  norm_num [Int.card_Icc]

end Freq

end HD01
end
end

-- FreqDelta
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq

theorem coeff_delta (f : ZMod P → ℝ) (a i d : ZMod P) :
    coeff (delta f (a*d)) i =
      ∑ j, (coeff f (i+j) * conj (coeff f j)) *
        ZMod.stdAddChar ((-(a*j))*d) := by
  have hf (x : ZMod P) : (f (x+a*d) : ℂ) =
      ∑ j, conj (coeff f j) * ZMod.stdAddChar (-(j*(x+a*d))) := by
    simpa only [Complex.conj_ofReal, map_sum, map_mul, char_conj] using
      congrArg (fun t : ℂ => conj t) (inversion f (x+a*d))
  have he (x j : ZMod P) :
      (f x : ℂ) * (conj (coeff f j) * ZMod.stdAddChar (-(j*(x+a*d)))) *
        ZMod.stdAddChar (-(x*i)) =
      (f x : ℂ) * ZMod.stdAddChar (-(x*(i+j))) * conj (coeff f j) *
        ZMod.stdAddChar ((-(a*j))*d) := by
    calc
      _ = (f x : ℂ) * conj (coeff f j) *
          (ZMod.stdAddChar (-(j*(x+a*d))) * ZMod.stdAddChar (-(x*i))) := by ring
      _ = _ := by
        rw [← AddChar.map_add_eq_mul, show -(j*(x+a*d)) + -(x*i) =
          -(x*(i+j)) + (-(a*j))*d by ring, AddChar.map_add_eq_mul]
        ring
  conv_lhs =>
    unfold coeff delta
    simp only [Complex.ofReal_mul, hf, Finset.mul_sum, Finset.sum_mul, he]
  rw [expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← expect_mul, ← expect_mul]
  rfl

theorem coeff_delta_mean_sq (f : ZMod P → ℝ) (a i : ZMod P) (ha : a ≠ 0) :
    (𝔼 d, ‖coeff (delta f (a*d)) i‖ ^ 2) =
      ∑ j, ‖coeff f (i+j)‖ ^ 2 * ‖coeff f j‖ ^ 2 := by
  have hv : Function.Injective (fun j : ZMod P => -(a*j)) := by
    intro j j' hj
    exact mul_left_cancel₀ ha (neg_injective hj)
  simp_rw [coeff_delta]
  rw [energy_synthesis (fun j => coeff f (i+j) * conj (coeff f j)) _ hv]
  simp only [norm_mul, RCLike.norm_conj, mul_pow]

theorem coeff_delta_small (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1) (η : ℝ)
    (hη : ∀ i, ‖coeff f i‖ ≤ η) (a i : ZMod P) (ha : a ≠ 0) :
    (𝔼 d, ‖coeff (delta f (a*d)) i‖ ^ 2) ≤ η ^ 2 := by
  rw [coeff_delta_mean_sq f a i ha]
  calc
    _ ≤ ∑ j, η ^ 2 * ‖coeff f j‖ ^ 2 := by
      refine sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hη _) _) (sq_nonneg _)
    _ ≤ η ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (energy_le_one f hf)

end Freq

end HD01
end
end

-- FreqExpand
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

def mix (Z z : ℕ) (f g : ZMod P → ℝ) (x : ZMod P) : ℝ :=
  𝔼 y, kernel Z y * f (3*x + ((z : ZMod P)-1)*y) * g (2*x + (z : ZMod P)*y)

def horiz (u : ZMod P × ZMod P) : ZMod P := 3*u.1 + 2*u.2

def vert (z : ℕ) (u : ZMod P × ZMod P) : ZMod P :=
  ((z : ZMod P)-1)*u.1 + (z : ZMod P)*u.2

def times (Z z : ℕ) (f g : ZMod P → ℝ) (u : ZMod P × ZMod P) : ℂ :=
  coeff f u.1 * coeff g u.2 * coeff (kernel Z) (-(vert z u))

def band (Z z : ℕ) (m : ZMod P) : Finset (ZMod P × ZMod P) :=
  univ.filter fun u => horiz u = m ∧ Short Z (vert z u)

private theorem expand_term (Z z : ℕ) (f g : ZMod P → ℝ) (x i j : ZMod P) :
    (𝔼 y : ZMod P,
      (kernel Z y : ℂ) *
        (coeff f i * ZMod.stdAddChar (i * (3*x+((z : ZMod P)-1)*y))) *
        (coeff g j * ZMod.stdAddChar (j * (2*x+(z : ZMod P)*y)))) =
      times Z z f g (i,j) * ZMod.stdAddChar (horiz (i,j)*x) := by
  have hk (t : ZMod P) : coeff (kernel Z) t = 𝔼 y, (kernel Z y : ℂ) * ZMod.stdAddChar (-(y*t)) := rfl
  rw [times, hk, mul_expect, expect_mul]
  refine expect_congr rfl fun y _ => ?_
  have hc :
      ZMod.stdAddChar (i * (3*x+((z : ZMod P)-1)*y)) *
      ZMod.stdAddChar (j * (2*x+(z : ZMod P)*y)) =
      ZMod.stdAddChar (-(y * -(vert z (i,j)))) *
      ZMod.stdAddChar (horiz (i,j) * x) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [vert, horiz]
    ring
  calc
    _ = (coeff f i * coeff g j) * (kernel Z y : ℂ) *
        (ZMod.stdAddChar (i * (3*x+((z : ZMod P)-1)*y)) *
          ZMod.stdAddChar (j * (2*x+(z : ZMod P)*y))) := by ring
    _ = _ := by rw [hc]; ring

theorem mix_expand (Z z : ℕ) (f g : ZMod P → ℝ) (x : ZMod P) :
    (mix Z z f g x : ℂ) =
      ∑ u : ZMod P × ZMod P, times Z z f g u * ZMod.stdAddChar (horiz u*x) := by
  rw [mix, ofReal_avg, Fintype.sum_prod_type]
  have hv (y : ZMod P) :
      ((kernel Z y * f (3*x+((z : ZMod P)-1)*y) * g (2*x+(z : ZMod P)*y) : ℝ) : ℂ) =
        ∑ i, ∑ j,
          (kernel Z y : ℂ) *
            (coeff f i * ZMod.stdAddChar (i * (3*x+((z : ZMod P)-1)*y))) *
            (coeff g j * ZMod.stdAddChar (j * (2*x+(z : ZMod P)*y))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, inversion f, inversion g,
      Finset.mul_sum, sum_comm]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hv, expect_sum_comm, expand_term]

theorem mix_coeff (Z z : ℕ) (f g : ZMod P → ℝ) (m : ZMod P) :
    coeff (mix Z z f g) m =
      ∑ u ∈ band Z z m, times Z z f g u := by
  have hw (x : ZMod P) (u : ZMod P × ZMod P) :
      times Z z f g u * ZMod.stdAddChar (horiz u*x) * ZMod.stdAddChar (-(x*m)) =
      times Z z f g u * ZMod.stdAddChar ((horiz u-m)*x) := by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, show horiz u*x + -(x*m) = (horiz u-m)*x by ring]
  conv_lhs =>
    unfold coeff
    simp only [mix_expand, Finset.sum_mul, hw, expect_sum_comm, ← mul_expect, avg_wave, sub_eq_zero]
  rw [band, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : horiz u = m
  · by_cases h' : Short Z (vert z u)
    · simp [h,h']
    · have he : coeff (kernel Z) (-(vert z u)) = 0 :=
        Classical.byContradiction fun hh => h' (short_of_kernel_ne_zero Z (vert z u) hh)
      simp [h,h',times,he]
  · simp [h]

theorem box_eq_mix (Z z : ℕ) (H K : ZMod P → ℝ) :
    box (kernel Z) (form H K z) =
    𝔼 d, ∑ m, ‖coeff (mix Z z (delta H (3*d)) (delta K (2*d))) m‖ ^ 2 := by
  simp_rw [energy_coeff]
  rw [box, expect_comm (f := fun d x => (mix Z z (delta H (3*d)) (delta K (2*d)) x)^2)]
  refine expect_congr rfl fun x _ => ?_
  symm
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun d => ?_
  congr 1
  refine expect_congr rfl fun y _ => ?_
  simp only [form, delta, show (Equiv.addLeft x) d = x+d by rfl]
  rw [show 3*(x+d)+((z : ZMod P)-1)*y = 3*x+((z : ZMod P)-1)*y+3*d by ring,
    show 2*(x+d)+(z : ZMod P)*y = 2*x+(z : ZMod P)*y+2*d by ring]
  ring

end Freq

end HD01
end
end

-- FreqProjection
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

private theorem proj_first (Z z : ℕ) (m : ZMod P) (h2 : (2 : ZMod P) ≠ 0)
    (f : ZMod P → ℝ) :
    (∑ u ∈ band Z z m, ‖coeff f u.1‖ ^ 2) ≤
      ∑ i ∈ univ.filter (left Z z m), ‖coeff f i‖ ^ 2 := by
  have hinj : Set.InjOn Prod.fst (↑(band Z z m) : Set (ZMod P × ZMod P)) := by
    rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' hi
    have hm := (mem_filter.mp hij).2.1.trans (mem_filter.mp hij').2.1.symm
    change i=i' at hi
    change 3*i+2*j=3*i'+2*j' at hm
    rw [hi] at hm
    exact Prod.ext hi (mul_left_cancel₀ h2 (add_left_cancel hm))
  have hsub : (band Z z m).image Prod.fst ⊆ univ.filter (left Z z m) := by
    intro i hi
    obtain ⟨⟨i,j⟩,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, left_of_short Z z m i j ha hb⟩
  have hx : (∑ i ∈ (band Z z m).image Prod.fst, ‖coeff f i‖^2) ≤
      ∑ i ∈ univ.filter (left Z z m), ‖coeff f i‖^2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rwa [sum_image hinj] at hx

private theorem proj_second (Z z : ℕ) (m : ZMod P) (h3 : (3 : ZMod P) ≠ 0)
    (g : ZMod P → ℝ) :
    (∑ u ∈ band Z z m, ‖coeff g u.2‖ ^ 2) ≤
      ∑ j ∈ univ.filter (right Z z m), ‖coeff g j‖ ^ 2 := by
  have hinj : Set.InjOn Prod.snd (↑(band Z z m) : Set (ZMod P × ZMod P)) := by
    rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' hj
    have hm := (mem_filter.mp hij).2.1.trans (mem_filter.mp hij').2.1.symm
    change j=j' at hj
    change 3*i+2*j=3*i'+2*j' at hm
    rw [hj] at hm
    exact Prod.ext (mul_left_cancel₀ h3 (add_right_cancel hm)) hj
  have hsub : (band Z z m).image Prod.snd ⊆ univ.filter (right Z z m) := by
    intro j hj
    obtain ⟨⟨i,j⟩,hu,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hb⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, right_of_short Z z m i j ha hb⟩
  have hx : (∑ i ∈ (band Z z m).image Prod.snd, ‖coeff g i‖^2) ≤
      ∑ i ∈ univ.filter (right Z z m), ‖coeff g i‖^2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rwa [sum_image hinj] at hx

theorem cs_coeff (Z z : ℕ) (hZ : 1 ≤ Z) (hP : Z ≤ P)
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0)
    (f g : ZMod P → ℝ) (m : ZMod P) :
    ‖coeff (mix Z z f g) m‖ ^ 2 ≤
    (∑ i ∈ univ.filter (left Z z m), ‖coeff f i‖ ^ 2) *
    (∑ j ∈ univ.filter (right Z z m), ‖coeff g j‖ ^ 2) := by
  have hb : ‖coeff (mix Z z f g) m‖ ≤
      ∑ u ∈ band Z z m, ‖coeff f u.1‖ * ‖coeff g u.2‖ := by
    rw [mix_coeff]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    rw [times, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (coeff_kernel_le Z hZ hP _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq (band Z z m) (fun u => ‖coeff f u.1‖)
    (fun u => ‖coeff g u.2‖)).trans ?_
  exact mul_le_mul (proj_first Z z m h2 f) (proj_second Z z m h3 g)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

private theorem switch_sums (A B : ZMod P → ℝ) (Z z : ℕ) :
    (∑ m, (∑ i ∈ univ.filter (left Z z m), A i) *
      (∑ j ∈ univ.filter (right Z z m), B j)) =
      ∑ i, ∑ j, ((hit Z z i j).card : ℝ) * (A i * B j) := by
  have he (m : ZMod P) :
      (∑ i ∈ univ.filter (left Z z m), A i) * (∑ j ∈ univ.filter (right Z z m), B j) =
      ∑ i, ∑ j, if left Z z m i ∧ right Z z m j then A i*B j else 0 := by
    rw [sum_mul]
    simp_rw [Finset.mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : left Z z m i <;> simp [h]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem proj_energy (Z z : ℕ) (hZ : 1 ≤ Z) (hP : Z ≤ P)
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0)
    (f g : ZMod P → ℝ) :
    (∑ m, ‖coeff (mix Z z f g) m‖^2) ≤
      ∑ i, ∑ j, ((hit Z z i j).card : ℝ) * (‖coeff f i‖^2 * ‖coeff g j‖^2) := by
  refine (sum_le_sum fun m _ => cs_coeff Z z hZ hP h2 h3 f g m).trans_eq ?_
  exact switch_sums (fun i => ‖coeff f i‖ ^ 2) (fun j => ‖coeff g j‖ ^ 2) Z z

end Freq

end HD01
end
end
