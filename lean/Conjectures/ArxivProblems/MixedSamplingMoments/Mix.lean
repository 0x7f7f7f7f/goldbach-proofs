import Mathlib

namespace MixS

theorem mix {W : Type} (ω : Finset W) (p S Q H : W → ℝ) (b : ℝ) (m : ℕ)
    (hp : ∀ i ∈ ω, 0 ≤ p i) (h1 : (∑ i ∈ ω, p i) = 1) (hm : 1 ≤ m) (hb : (m:ℝ) < b)
    (hh : ∀ i ∈ ω, 0 ≤ H i)
    (hi : ∀ i ∈ ω, max 0 ((S i ^ 2-m*Q i)/(b*(b-m))) ^ (m+1) ≤ H i ^ 2) :
    (∀ A B : ℝ, A ≤ ∑ i ∈ ω, p i * S i ^ 2 → (∑ i ∈ ω, p i * Q i) ≤ B →
      max 0 ((A-m*B)/(b*(b-m))) ^ (m+1) ≤ (∑ i ∈ ω, p i * H i)^2) ∧
    (∀ μ v : ℝ, (∑ i ∈ ω, p i * S i) = b*μ →
      (∑ i ∈ ω, p i * Q i) ≤ b*(μ^2+v) →
      max 0 (μ^2 - m*v/(b-m)) ^ (m+1) ≤ (∑ i ∈ ω, p i * H i)^2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < b - m := sub_pos.mpr hb
  have hb' : 0 < b := by linarith
  let d := b * (b - m)
  have hd' : 0 < d := mul_pos hb' hd
  let t := ((m : ℝ) + 1) / 2
  have ht : 1 ≤ t := by unfold t; linarith
  have hs (x : ℝ) (hx : 0 ≤ x) : (x ^ t) ^ 2 = x ^ (m + 1) := by
    rw [← Real.rpow_mul_natCast hx, show t * ((2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) by
      unfold t; push_cast; ring, Real.rpow_natCast]
  let z := fun i => max 0 ((S i ^ 2 - m * Q i) / d)
  have hz (i : W) : 0 ≤ z i := le_max_left _ _
  have hsum : 0 ≤ ∑ i ∈ ω, p i * z i :=
    Finset.sum_nonneg fun i h => mul_nonneg (hp i h) (hz i)
  have hj : (∑ i ∈ ω, p i * z i) ^ t ≤ ∑ i ∈ ω, p i * (z i ^ t) :=
    (convexOn_rpow ht).map_sum_le hp h1 (fun i _ => hz i)
  have hbound : (∑ i ∈ ω, p i * z i) ^ t ≤ ∑ i ∈ ω, p i * H i := by
    refine hj.trans (Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left ?_ (hp i h))
    apply le_of_sq_le_sq _ (hh i h)
    rw [hs _ (hz i)]
    exact hi i h
  have main : ∀ A B : ℝ, A ≤ ∑ i ∈ ω, p i * S i ^ 2 → (∑ i ∈ ω, p i * Q i) ≤ B →
      max 0 ((A-m*B)/(b*(b-m))) ^ (m+1) ≤ (∑ i ∈ ω, p i * H i)^2 := by
    intro A B hA hB
    have hle : max 0 ((A - m * B) / d) ≤ ∑ i ∈ ω, p i * z i := by
      refine max_le hsum ?_
      calc
        _ ≤ ((∑ i ∈ ω, p i * S i ^ 2) - m * (∑ i ∈ ω, p i * Q i)) / d :=
          div_le_div_of_nonneg_right
            (sub_le_sub hA (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg m))) hd'.le
        _ = ∑ i ∈ ω, p i * ((S i ^ 2 - m * Q i) / d) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun i h =>
          mul_le_mul_of_nonneg_left (le_max_right _ _) (hp i h)
    exact (pow_le_pow_left₀ (le_max_left _ _) hle (m + 1)).trans
      ((hs _ hsum).symm.le.trans (pow_le_pow_left₀ (Real.rpow_nonneg hsum t) hbound 2))
  refine ⟨main, ?_⟩
  · intro μ v hμ hv
    have hA := Real.pow_arith_mean_le_arith_mean_pow_of_even ω p S hp h1 even_two
    rw [hμ] at hA
    have he : μ ^ 2 - m * v / (b - m) =
        ((b * μ) ^ 2 - m * (b * (μ ^ 2 + v))) / (b * (b - m)) := by
      field_simp
      ring
    rw [he]
    exact main _ _ hA hv

end MixS
