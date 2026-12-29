import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqFejer
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Field.ZMod

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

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

end EG02
