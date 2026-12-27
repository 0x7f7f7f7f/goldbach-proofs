import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedGevrey

open Finset Filter
open scoped ContDiff Topology

namespace P61.Base.Seed
noncomputable section

variable {f g q : ℝ → ℂ} {H J A C δ x : ℝ}

private theorem tail_term_le (hH : 0 < H) (hJ : H ≤ J) (f : ℝ → ℂ) (x : ℝ) (i : ℕ) :
    gevreyTerm J f x (i+1) ≤ (H/J) * gevreyTerm H f x (i+1) := by
  have hp := hH.trans_le hJ
  have hr : H/J ≤ 1 := (div_le_one hp).mpr hJ
  have hi : (H/J)^(i+1) ≤ H/J :=
    pow_le_of_le_one (div_nonneg hH.le hp.le) hr (Nat.succ_ne_zero i)
  have he : gevreyTerm J f x (i+1) = (H/J)^(i+1) * gevreyTerm H f x (i+1) := by
    have hf : 0 < ((i+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    unfold gevreyTerm gevreyWeight
    rw [div_pow]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right hi (gevreyTerm_nonneg hH f x _)

theorem tail_sum_le (hf : gevrey H f A) (hJ : H ≤ J) (x : ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), gevreyTerm J f x (i+1)) ≤ (H/J) * A := by
  have hs := hf.bound x (n+1)
  rw [sum_range_succ'] at hs
  have ha := (le_add_of_nonneg_right (gevreyTerm_nonneg hf.pos f x 0)).trans hs
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (div_nonneg hf.pos.le (hf.pos.le.trans hJ)))
  rw [mul_sum]
  exact sum_le_sum fun i _ => tail_term_le hf.pos hJ f x i

private theorem isolated_term (hJ : 0 < J) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (he : (fun t => f t * g t) =ᶠ[𝓝 x] q) (k : ℕ) :
    ‖f x‖ * gevreyTerm J g x k ≤ gevreyTerm J q x k +
      ∑ i ∈ range k, gevreyTerm J f x (i+1) * gevreyTerm J g x (k-i.succ) := by
  let a := fun i : ℕ => (k.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (k-i) g x
  have hd := he.iteratedDeriv_eq k
  rw [iteratedDeriv_fun_mul (hf.contDiffAt.of_le (by simp))
    (hg.contDiffAt.of_le (by simp))] at hd
  change (∑ i ∈ range (k+1), a i) = iteratedDeriv k q x at hd
  rw [sum_range_succ'] at hd
  have h0 : a 0 = f x * iteratedDeriv k g x := by simp [a]
  rw [h0] at hd
  have hm : ‖f x‖ * ‖iteratedDeriv k g x‖ ≤ ‖iteratedDeriv k q x‖ + ∑ i ∈ range k, ‖a (i+1)‖ := by
    rw [← norm_mul, show f x * iteratedDeriv k g x =
      iteratedDeriv k q x - ∑ i ∈ range k, a (i+1) from eq_sub_of_add_eq' hd]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (norm_sum_le _ _))
  unfold gevreyTerm
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_right hm (gevreyWeight_pos hJ k).le).trans
  rw [add_div, sum_div]
  apply add_le_add (le_refl _)
  exact sum_le_sum fun i hi => gevrey.leibniz_term hJ f g x (mem_range.mp hi)

theorem ratio_sum_le (hf : gevrey H f A) (hg : ContDiff ℝ ∞ g) (hq : gevrey J q C)
    (hJ : H ≤ J) (hδ : 0 < δ) (hl : δ ≤ ‖f x‖) (hs : (H/J)*A ≤ δ/2)
    (he : (fun t => f t * g t) =ᶠ[𝓝 x] q) (n : ℕ) :
    (∑ i ∈ range (n+1), gevreyTerm J g x i) ≤ 2*C/δ := by
  let u := fun i : ℕ => gevreyTerm J f x (i+1)
  let v := gevreyTerm J g x
  let t := fun k : ℕ => ∑ i ∈ range k, u i * v (k-i.succ)
  have hu (i : ℕ) : 0 ≤ u i := gevreyTerm_nonneg hq.pos f x _
  have hv (i : ℕ) : 0 ≤ v i := gevreyTerm_nonneg hq.pos g x _
  have ht : (∑ k ∈ range (n+1), t k) ≤ (δ/2) * ∑ j ∈ range (n+1), v j := by
    rw [sum_range_succ']
    have hz : t 0 = 0 := by simp [t]
    rw [hz, add_zero]
    have he' (k : ℕ) : t (k+1) = ∑ i ∈ range (k+1), u i * v (k-i) := by
      simp only [t, Nat.succ_sub_succ_eq_sub]
    simp_rw [he']
    apply (gevrey.triangle u v hu hv n).trans
    have hb : (∑ i ∈ range n, u i) ≤ δ/2 := by
      have hu' : (∑ i ∈ range (n+1), u i) ≤ δ/2 := (tail_sum_le hf hJ x n).trans hs
      rw [sum_range_succ] at hu'
      exact (le_add_of_nonneg_right (hu n)).trans hu'
    exact mul_le_mul hb (by rw [sum_range_succ]; exact le_add_of_nonneg_right (hv n))
      (sum_nonneg fun _ _ => hv _) (by positivity)
  have hbound : δ * (∑ k ∈ range (n+1), v k) ≤ C + δ/2 * ∑ k ∈ range (n+1), v k := by
    apply le_trans _ (add_le_add (hq.bound x n) ht)
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => (mul_le_mul_of_nonneg_right hl (hv k)).trans
      (isolated_term hq.pos hf.smooth hg he k)
  rw [le_div_iff₀ hδ]
  change (∑ k ∈ range (n+1), v k) * δ ≤ 2*C
  linarith only [hbound]

end
end P61.Base.Seed
