import Conjectures.TriangleLogSaving.Rv01.SieveShift
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace TriangleRv01
open Finset Real MeasureTheory PrimeRows
open scoped Classical

namespace Sieve.Stage
variable {c : Case} (h : Stage c)
include h

lemma uniform (u v : ℝ) (hu : c.Y ≤ u) (huv : u ≤ v) (hv : v ≤ c.H)
    (f : ℝ → ℂ) (B : ℝ) (hb : 0 ≤ B)
    (hs : ∀ x ∈ Set.Icc u v, ‖f x‖ ≤ B)
    (hl : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, ‖f x - f y‖ ≤ B * |x-y|) :
    ‖(∑ r ∈ c.band u v, f (log r) / (r : ℂ)) -
      (c.density : ℂ) * ∫ y in Set.Icc u v, f y‖ ≤ B * exp (-(60*c.Z)) := by
  let d : Probe c := ⟨u,v,f,B,h.Y_pos.le.trans hu,huv,hv,hb,hs,hl⟩
  exact d.approx h hu

lemma K_pos : 0 < c.K := lt_of_lt_of_le (by decide : 0 < 1000) h.time.large

lemma band_high : c.band (c.H-1/2) c.H ⊆ c.high := by
  intro n hn
  obtain ⟨hI,hf,hl,hr⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hI,?_,hf⟩
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hI).1
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat,← log_lt_log_iff (Nat.cast_pos.mpr h.K_pos) (by positivity),
    log_mul (by norm_num : (2:ℝ) ≠ 0) hn.ne']
  change c.H < _
  linarith [Real.log_two_gt_d9]

lemma band_cost :
    ‖∑ n ∈ c.band (c.H-1/2) c.H, (1:ℂ)/(n:ℂ)‖ ≤
      (c.high.card:ℝ) * (2 / (c.K:ℝ)) := by
  have hk : 0 < (c.K:ℝ) := Nat.cast_pos.mpr h.K_pos
  apply (norm_sum_le ..).trans
  have he (n) (hn : n ∈ c.band (c.H-1/2) c.H) :
      ‖(1:ℂ)/(n:ℂ)‖ ≤ 2/(c.K:ℝ) := by
    obtain ⟨hi,ht,hf⟩ := mem_filter.mp (h.band_high hn)
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hi).1
    rw [norm_div,norm_one,Complex.norm_natCast,div_le_div_iff₀ hp hk,one_mul]
    exact_mod_cast ht.le
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h.band_high)) (by positivity)

lemma band_mass : c.density / 2 ≤ exp (-(60*c.Z)) + (c.high.card:ℝ)*(2/(c.K:ℝ)) := by
  have hs := h.uniform (c.H-1/2) c.H (by linarith [h.Y_room]) (by linarith) le_rfl
    (fun _ => (1:ℂ)) 1 zero_le_one (fun _ _ => by simp)
    (fun x _ y _ => by simp)
  have hi : (∫ _ in Set.Icc (c.H-1/2) c.H, (1:ℂ)) = ((1/2:ℝ):ℂ) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith :
      c.H-1/2 ≤ c.H),intervalIntegral.integral_const,Complex.real_smul,mul_one]
    congr 1
    ring
  rw [hi,one_mul] at hs
  have hu := (norm_sub_norm_le ((c.density:ℂ) * (↑(1/2:ℝ):ℂ))
    (∑ n ∈ c.band (c.H-1/2) c.H, (1:ℂ)/(n:ℂ)))
  have hd := (inv_pos.mpr h.x_pos).le.trans h.density_low
  rw [norm_sub_rev] at hs
  have hh := (sub_le_iff_le_add.mp (hu.trans hs)).trans (add_le_add le_rfl h.band_cost)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hh
  linarith

lemma upper : (c.K:ℝ) ≤ 10*c.b.x*(c.high.card:ℝ) := by
  have hl : c.b.x⁻¹ ≤ 4*((c.high.card:ℝ)*(2/(c.K:ℝ))) := by
    linarith [h.band_mass,h.high_price,h.density_low]
  have hk : 0 < (c.K:ℝ) := Nat.cast_pos.mpr h.K_pos
  have hx := h.x_pos
  field_simp at hl
  nlinarith [mul_nonneg hx.le (Nat.cast_nonneg (α := ℝ) c.high.card)]

lemma law : c.SieveLaw :=
  ⟨h.density_low,density_high c,h.upper,h.rankin,h.uniform⟩

end Sieve.Stage

theorem sieve : SieveGoal :=
  Sieve.large_stage.imp (fun _ _ h => h.law)

end TriangleRv01
end
