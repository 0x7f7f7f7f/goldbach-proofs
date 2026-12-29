import Conjectures.TriangleLogSaving.Zn01.Term

/- The cosine transform and moment conventions are from ZK03 by allezgavin. -/
noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real Topology
namespace LogGrid

theorem sizeN {L : ℕ} (hL : 100 ≤ L) (hlog : 1 ≤ Real.log L) :
    0 < limitN L ∧ (limitN L:ℝ) ≤ 513*L^2*Real.log L := by
  have h : (100:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : 1 ≤ (L:ℝ)^2 * Real.log L := one_le_mul_of_one_le_of_one_le (by nlinarith) hlog
  unfold limitN
  refine ⟨Nat.ceil_pos.mpr (by linarith), ?_⟩
  have h' : 0 ≤ 512*(L:ℝ)^2*Real.log L := by linarith
  linarith [Nat.ceil_lt_add_one h']

private lemma budget {L m : ℕ} (hL : 100 ≤ L) (hlog : 1 ≤ Real.log L)
    (hm : 0 < m) (hm' : m ≤ 2*limitN L) :
    (∑ j ∈ range m, (64/(L:ℝ)^2 + 8/(((j+1:ℕ):ℝ)+1))) ≤ 10^5 * Real.log L := by
  have hl : (100:ℝ) ≤ L := by exact_mod_cast hL
  have h0 : 0 < (L:ℝ) := by linarith
  have ha : (m:ℝ) ≤ 1026*(L:ℝ)^2*Real.log L := by
    have h : (m:ℝ) ≤ 2*(limitN L:ℝ) := by exact_mod_cast hm'
    linarith [(sizeN hL hlog).2]
  have hc : (m:ℝ) * (64/(L:ℝ)^2) ≤ 65664*Real.log L := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have he : Real.log m ≤ 5 * Real.log L := by
    have h : (m:ℝ) ≤ (L:ℝ)^5 := calc
      _ ≤ 1026*(L:ℝ)^2*Real.log L := ha
      _ ≤ 1026*(L:ℝ)^2*L := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos h0]) (by positivity)
      _ ≤ (L:ℝ)^2*L^3 := by
        have h : (1026:ℝ) ≤ (L:ℝ)^2 := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg h0.le 3)]
      _ = _ := by ring
    have := Real.log_le_log (show (0:ℝ) < m by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hd : (∑ j ∈ range m, 8/(((j+1:ℕ):ℝ)+1)) ≤ 8*(harmonic m:ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    apply sum_le_sum
    intro i _
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul]
  linarith only [hc,hd,harmonic_le_one_add_log m,he,hlog]

theorem combined {L m : ℕ} (hL : 100 ≤ L) (hlog : 1 ≤ Real.log L)
    (hm : 0 < m) (hm' : m ≤ 2*limitN L) {f : ℝ → ℝ} (hf : prob f)
    (t D : ℝ) (hD : 0 ≤ D) (hh : ∀ i : ℕ, L-4 ≤ i → |cf f (i*t)| ≤ D) :
    Integrable (fun x => polySum L m (t*x) * f x) ∧
    (∫ x, polySum L m (t*x) * f x) ≤
      Real.cos (angle L) - cf f t + 10^5 * Real.log L * D := by
  let g := fun n : ℕ => fun x : ℝ => term L (n+1) (t*x)*f x
  have hi (n : ℕ) (_ : n ∈ range m) : Integrable (g n) :=
    (charge hL (Nat.succ_pos n) hf t D hD hh).1
  have h : (fun x => polySum L m (t*x)*f x) =
      (fun x => Real.cos (angle L)*f x - Real.cos (t*x)*f x + ∑ n ∈ range m, g n x) := by
    funext x
    simp only [polySum,U,add_mul,sub_mul,sum_mul,g]
  have hi₁ := (hf.2.1.const_mul (Real.cos (angle L))).sub (cfInt hf t)
  have hi₂ := integrable_finsetSum _ hi
  rw [h]
  refine ⟨hi₁.add hi₂,?_⟩
  have h' : Integrable (fun x => Real.cos (angle L)*f x - Real.cos (t*x)*f x) := hi₁
  rw [integral_add h' hi₂,integral_sub (hf.2.1.const_mul _) (cfInt hf t),
    integral_const_mul,hf.2.2,mul_one,integral_finsetSum _ hi]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_right (budget hL hlog hm hm') hD))
  rw [sum_mul]
  exact sum_le_sum fun n _ => (le_abs_self _).trans (charge hL (Nat.succ_pos n) hf t D hD hh).2
end LogGrid
