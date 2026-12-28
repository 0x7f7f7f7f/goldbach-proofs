import Conjectures.TriangleLogSaving.Rv01.SieveBudget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace TriangleRv01.Sieve
open Finset MeasureTheory Real
open scoped Classical

structure Probe (c : Case) where
  u : ℝ
  v : ℝ
  f : ℝ → ℂ
  B : ℝ
  first : 0 ≤ u
  order : u ≤ v
  last : v ≤ c.H
  pos : 0 ≤ B
  size : ∀ x ∈ Set.Icc u v, ‖f x‖ ≤ B
  lip : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, ‖f x - f y‖ ≤ B * |x-y|

def pt (a : ℝ) (n : ℕ) := a+log n

variable {n m : ℕ} {a x y : ℝ} {c : Case}

lemma pt_mono (a : ℝ) (hn : 0 < n) (hm : n ≤ m) : pt a n ≤ pt a m := add_le_add le_rfl (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hm))

lemma pt_bounds (a : ℝ) (hn : 0 < n) :
    pt a (n+1)-pt a n ≤ (n:ℝ)⁻¹ ∧
    (n:ℝ)⁻¹ - (pt a (n+1)-pt a n) ≤ (n:ℝ)⁻¹*(n:ℝ)⁻¹ := by
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : pt a (n+1)-pt a n = log (1+(n:ℝ)⁻¹) := by
    rw [pt,pt,add_sub_add_left_eq_sub,← log_div (by positivity) h0.ne']
    congr 1
    push_cast
    field_simp
  rw [he]
  have hp : 0 < 1+(n:ℝ)⁻¹ := by positivity
  constructor
  · linarith [log_le_sub_one_of_pos hp]
  apply sub_le_iff_le_add.mpr
  have h := one_sub_inv_le_log_of_pos hp
  have hh : (n:ℝ)⁻¹ ≤ (n:ℝ)⁻¹*(n:ℝ)⁻¹ + (1 - (1+(n:ℝ)⁻¹)⁻¹) := by
    set t := (n:ℝ)⁻¹
    have ht : 0 < t := inv_pos.mpr h0
    field_simp
    linarith [pow_pos ht 3]
  linarith

namespace Probe
variable (d : Probe c)

def term (a : ℝ) (n : ℕ) := d.f (pt a n)/(n:ℂ)
def segment (x y : ℝ) := ∫ t in x..y, d.f t

lemma term_le (hx : pt a n ∈ Set.Icc d.u d.v) :
    ‖d.term a n‖ ≤ d.B*(n:ℝ)⁻¹ := by
  rw [term,norm_div,Complex.norm_natCast,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (d.size _ hx) (by positivity)

lemma integrable (hu : d.u ≤ x) (hxy : x ≤ y) (hv : y ≤ d.v) :
    IntervalIntegrable d.f volume x y := by
  have hl : LipschitzOnWith ⟨d.B,d.pos⟩ d.f (Set.Icc d.u d.v) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    rw [dist_eq_norm,Real.dist_eq]
    exact d.lip v hv w hw
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy]
  exact (hl.continuousOn.mono (Set.Icc_subset_Icc hu hv)).integrableOn_compact isCompact_Icc

lemma short (hu : d.u ≤ x) (hxy : x ≤ y) (hv : y ≤ d.v) :
    ‖d.segment x y‖ ≤ d.B*(y-x) := by
  rw [segment,← abs_of_nonneg (sub_nonneg.mpr hxy)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le hxy] at ht
  exact d.size _ ⟨hu.trans ht.1.le,ht.2.trans hv⟩

lemma oscillation (hu : d.u ≤ x) (hxy : x ≤ y) (hv : y ≤ d.v) :
    ‖(y-x) • d.f x - d.segment x y‖ ≤ (d.B*(y-x))*(y-x) := by
  rw [segment,← intervalIntegral.integral_const,← intervalIntegral.integral_sub
    intervalIntegrable_const (d.integrable hu hxy hv)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := d.B*(y-x)) ?_).trans_eq ?_
  · intro t ht
    rw [Set.uIoc_of_le hxy] at ht
    apply (d.lip x ⟨hu,hxy.trans hv⟩ t ⟨hu.trans ht.1.le,ht.2.trans hv⟩).trans
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) d.pos
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]

lemma cell (hn : 0 < n) (hu : d.u ≤ pt a n) (hv : pt a (n+1) ≤ d.v) :
    ‖d.term a n - d.segment (pt a n) (pt a (n+1))‖ ≤
      2*d.B*(n:ℝ)⁻¹*(n:ℝ)⁻¹ := by
  let t := pt a (n+1)-pt a n
  have hm := pt_mono a hn (Nat.le_succ n)
  have ht : 0 ≤ t := sub_nonneg.mpr hm
  obtain ⟨h₁,h₂⟩ := pt_bounds a hn
  have he : d.term a n = (n:ℝ)⁻¹ • d.f (pt a n) := by
    rw [term,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]
  have hq : ‖d.term a n - t • d.f (pt a n)‖ ≤ ((n:ℝ)⁻¹*(n:ℝ)⁻¹)*d.B := by
    rw [he,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact mul_le_mul h₂ (d.size _ ⟨hu,hm.trans hv⟩) (norm_nonneg _) (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (t • d.f (pt a n)) _).trans
  have hw := (d.oscillation hu hm hv).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ d.pos) h₁ ht
      (mul_nonneg d.pos (by positivity)))
  apply (add_le_add hq hw).trans
  exact le_of_eq (by ring)

end Probe
end TriangleRv01.Sieve
end
