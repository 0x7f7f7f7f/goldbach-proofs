import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitWindow

open Finset

namespace P61.Base
noncomputable section

variable (B : Base)

def window (u : ℕ → Bool) (x : ℝ) (k : ℤ) (t L : ℕ) : ℂ :=
  e (k * (state B.q u x t + futureN B.α⁻¹ u t L))

def prediction (u : ℕ → Bool) (k : ℤ) (Q L : ℕ) : ℂ :=
  e ((k : ℝ) / 2) * ∑ i ∈ range (Q - L), B.window u 0 k (i + 1) L

theorem window_error (u : ℕ → Bool) (x : ℝ) (k : ℤ) (t L : ℕ) (hx : |x| ≤ 7) :
    ‖B.window u 0 k t L - B.window u x k t L‖ ≤
      2 * Real.pi * |(k : ℝ)| * (7 * B.q ^ t) := by
  refine (e_mul_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_sub_add_right_eq_sub, state_sub, abs_mul, abs_pow, abs_neg, abs_of_pos B.q_pos,
    zero_sub, abs_neg, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (pow_nonneg B.q_pos.le _)

private theorem sum_initial (n : ℕ) :
    (∑ i ∈ range n, 7 * B.q ^ (i + 1)) ≤ 25 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ _ (Nat.succ _), ← mul_assoc, ← Finset.sum_mul]
    have h := mul_le_mul_of_nonneg_right ih B.q_pos.le
    norm_num at *
    linarith [B.hq₂]

theorem sum_window_bound (z : ℕ → ℂ) (Q L : ℕ) (K η : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hz : ∀ i < Q - L, ‖z i‖ ≤ K * (7 * B.q ^ (i + 1) + η)) :
    ‖∑ i ∈ range (Q - L), z i‖ ≤ K * (25 + Q * η) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i hi => hz i (mem_range.mp hi))).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (B.sum_initial _)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le Q L) hη)) hK

theorem block_error (ε u : ℕ → Bool) (a Q L : ℕ) (k : ℤ) (K η : ℝ)
    (hw : ∀ i < Q, ε (a + i) = u i) (hL : L ≤ Q)
    (hK : 2 * Real.pi * |(k : ℝ)| ≤ K) (hη : B.α⁻¹ ^ L ≤ η) :
    ‖(∑ i ∈ range Q, e (k * (point B.α ε * B.α ^ (a + i + 1)))) -
      B.prediction u k Q L‖ ≤ L + K * (25 + Q * η) := by
  let f := fun i : ℕ => e (k * (point B.α ε * B.α ^ (a + i + 1)))
  let g := fun i : ℕ => e ((k : ℝ) / 2) * B.window u 0 k (i + 1) L
  have hK' : 0 ≤ K := le_trans (by positivity) hK
  have hη' : 0 ≤ η := le_trans (pow_nonneg B.r_pos.le _) hη
  have hm : ‖∑ i ∈ range (Q - L), (f i - g i)‖ ≤ K * (25 + Q * η) := by
    refine B.sum_window_bound _ _ _ _ _ hK' hη' ?_
    intro i hi
    have he : g i = e (k * (state B.q u 0 (i + 1) + 1 / 2 +
        futureN B.α⁻¹ u (i + 1) L)) := by
      unfold g window
      rw [← e_add]
      congr 1
      ring
    rw [he]
    unfold f
    rw [Nat.add_assoc a i 1]
    refine (B.phase_error ε u a Q (i + 1) L k 0 7 hw (by omega)
      (by simpa using B.past_bound ε a)).trans ?_
    have hq := B.q_pos
    have hr := B.r_pos
    exact mul_le_mul hK (add_le_add le_rfl hη) (by positivity) hK'
  have he : ‖∑ i ∈ range L, f (Q - L + i)‖ ≤ L := by
    simpa [f, norm_e] using norm_sum_le (range L) (fun i => f (Q - L + i))
  have hs : (∑ i ∈ range Q, f i) =
      (∑ i ∈ range (Q - L), f i) + ∑ i ∈ range L, f (Q - L + i) := by
    rw [← sum_range_add, Nat.sub_add_cancel hL]
  change ‖(∑ i ∈ range Q, f i) - B.prediction u k Q L‖ ≤ _
  have hp : B.prediction u k Q L = ∑ i ∈ range (Q - L), g i := by
    rw [prediction, Finset.mul_sum]
  rw [hs, hp, add_comm, add_sub_assoc, ← sum_sub_distrib]
  exact (norm_add_le _ _).trans (add_le_add he hm)

end
end P61.Base
