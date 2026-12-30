import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Trunc
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Dual
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Local
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Expand
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.LBounds

open Finset
namespace Heads

private lemma err_eq (P : ℕ → ℕ) (h : periodic P) (T B n Z : ℕ) :
    ((count P T B n - T * L B * trunc P n Z B : ℝ) : ℂ) =
      synth B (residual P T B Z) n := by
  rw [Complex.ofReal_sub,count_exp]
  unfold synth residual trunc
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_div,
    sub_mul,sum_sub_distrib]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hp := (mem_Icc.mp hq).1
  split_ifs with hd
  · rw [Complex.ofReal_div,Complex.ofReal_mul,ram_exp P h n q hp]
    simp only [mul_sum,sum_div]
    refine sum_congr rfl fun s _ => ?_
    ring
  · simp

noncomputable def misses (a r X H T B : ℕ) :=
  (Icc 1 X).filter fun n => ¬n ≡ poly a r 0 [MOD 3] ∧ count (poly a r) T B n < (T:ℝ)/H

theorem few (a r X H U Z T B : ℕ) (hH : 1 ≤ H) (hu : 1 ≤ U) (hz : Z = U^10)
    (ht : Z^4 ≤ T) (hb : T ≤ B) (hx : B^2 ≤ X)
    (hlow : ∀ n, (¬ n ≡ poly a r 0 [MOD 3]) → 4/(H:ℝ) ≤ trunc (poly a r) n Z B)
    (hres : ∑ q ∈ Icc 1 B, ∑ s ∈ fr q, ‖residual (poly a r) T B Z q s‖^2 ≤
        10000000000000 * (T:ℝ)^2 * H / U) :
    ((misses a r X H T B).card:ℝ) ≤ 20000000000000 * (X:ℝ) * H^3 / U := by
  have ht' : 1 ≤ T := le_trans (by rw [hz]; exact one_le_pow₀ (one_le_pow₀ hu)) ht
  have hb' := ht'.trans hb
  have hx' := (one_le_pow₀ (n:=2) hb').trans hx
  let E := synth B (residual (poly a r) T B Z)
  have hp : 0 < (T:ℝ) := by positivity
  have hHp : 0 < (H:ℝ) := by positivity
  have cv : (B:ℝ)^2 ≤ X := by exact_mod_cast hx
  have out (n : ℕ) (hn : n ∈ misses a r X H T B) : (T:ℝ)/H ≤ ‖E n‖ := by
    obtain ⟨h3,hc⟩ := (mem_filter.mp hn).2
    dsimp only [E]
    rw [←err_eq _ (root_poly a r),Complex.norm_real,Real.norm_eq_abs]
    apply le_trans _ (neg_le_abs _)
    have h1 := (L_bounds hb').1
    have h2 := hlow n h3
    have h3' := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (by positivity) (by linarith)) hp.le
    linarith only [hc,h3',show (T:ℝ)*(1/2*(4/H)) = 2*(T/H) by ring]
  apply le_of_mul_le_mul_right _ (show 0 < ((T:ℝ)/H)^2 by positivity)
  calc
    _ = ∑ _n ∈ misses a r X H T B, ((T:ℝ)/H)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ misses a r X H T B, ‖E n‖^2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (out n hn) 2
    _ ≤ ∑ n ∈ Icc 1 X, ‖E n‖^2 := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := dual X B hx' hb' (residual (poly a r) T B Z)
    _ ≤ (2*X) * (10000000000000 * (T:ℝ)^2 * H / U) :=
      mul_le_mul (by linarith) hres (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    _ = _ := by field_simp; ring
