import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.AnalysisRoots

noncomputable section
open scoped Classical
open Filter Topology
namespace ATQ.Series

theorem layer_bound {a b : ℕ → ℕ} {l : ℕ → ℝ} {C D T B q : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hT : 0 < T) (hB : 0 < B) (hq : 0 < q)
    (hBT : B * q ≤ T)
    (ha : ∀ n : ℕ, (a n : ℝ) ≤ C * T ^ n)
    (hb : ∀ n : ℕ, (b n : ℝ) ≤ D * B ^ n)
    (hl : ∀ n, l (n+1) ≤ ∑ j ∈ Finset.range (n+1),
      (a (n-j) : ℝ) * b (j+1) * q ^ (j+1)) (n : ℕ) :
    l (n+1) ≤ ((n+1 : ℕ) : ℝ) * (C * D * T ^ (n+1)) := by
  refine (hl n).trans ?_
  have he : ∑ _j ∈ Finset.range (n+1), C * D * T ^ (n+1) =
      ((n+1 : ℕ) : ℝ) * (C * D * T ^ (n+1)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← he]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  calc
    _ ≤ (C * T ^ (n-j)) * (D * B ^ (j+1)) * q ^ (j+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (ha _) (hb _) (Nat.cast_nonneg _)
        (by positivity)) (pow_pos hq _).le
    _ = C * D * (T ^ (n-j) * (B*q) ^ (j+1)) := by rw [mul_pow]; ring
    _ ≤ C * D * (T ^ (n-j) * T ^ (j+1)) := by gcongr
    _ = _ := by rw [← pow_add, show n-j+(j+1) = n+1 by omega]

theorem absorb_square (w : ℕ → ℝ) {T U A : ℝ} (hT : 0 < T) (hU : T < U)
    (h : ∀ n, w n ≤ A * (((n+1 : ℕ) : ℝ)^2 * T ^ (n+1))) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, w n ≤ D * U ^ (n+1) := by
  have hu := hT.trans hU
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 2 ((one_lt_div hT).mpr hU)).const_mul A
  rw [mul_zero] at hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨D,hD,hf⟩ := finite_bound (fun n => w (n-1)) hu N
  refine ⟨D,zero_lt_one.trans_le hD,fun n => ?_⟩
  rcases lt_or_ge (n+1) N with hn | hn
  · exact hf (n+1) hn
  have hx := hN (n+1) hn
  rw [div_pow, div_div_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (pow_pos hu _), one_mul] at hx
  exact (h n).trans (hx.le.trans (le_mul_of_one_le_left (pow_pos hu _).le hD))

theorem log_bound {a b : ℕ → ℕ} {l w : ℕ → ℝ} {C D T B q U : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hT : 32 ≤ T) (hU : T < U) (hB : 0 < B) (hq : 0 < q)
    (hBT : B * q ≤ T)
    (ha : ∀ n : ℕ, (a n : ℝ) ≤ C * T ^ n)
    (hb : ∀ n : ℕ, (b n : ℝ) ≤ D * B ^ n)
    (hl : ∀ n, l (n+1) ≤ ∑ j ∈ Finset.range (n+1),
      (a (n-j) : ℝ) * b (j+1) * q ^ (j+1))
    (hw : ∀ n, w n ≤ ((n+1 : ℕ) : ℝ) * l (n+1) + ((n+1 : ℕ) : ℝ)^2 * 32^(n+1)) :
    ∃ F : ℝ, 0 < F ∧ ∀ n, w n ≤ F * U ^ (n+1) := by
  have ht : 0 < T := by linarith
  apply absorb_square w ht hU (A := C * D + 1)
  intro n
  refine (hw n).trans ?_
  have hh := layer_bound hC hD ht hB hq hBT ha hb hl n
  have hp := pow_le_pow_left₀ (by norm_num) hT (n+1)
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hp (sq_nonneg _))).trans_eq ?_
  ring

end ATQ.Series
