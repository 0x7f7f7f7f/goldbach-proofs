import Conjectures.ArxivProblems.MixedSamplingMoments.Double
import Conjectures.ArxivProblems.MixedSamplingMoments.Swap
import Conjectures.ArxivProblems.MixedSamplingMoments.Mix
import Conjectures.ArxivProblems.MixedSamplingMoments.Ratios

theorem Conjectures.ArxivProblems.MixedSamplingMoments : (by
  classical
  exact ∀ (W I : Type) (ω : Finset W) (p : W → ℝ) (s : Finset I) (x : W → I → ℝ)
    (m : ℕ), (∀ i ∈ ω, 0 ≤ p i) → (∑ i ∈ ω, p i) = 1 → 1 ≤ m → m < s.card →
    (∀ i ∈ ω, ∀ j ∈ s, 0 ≤ x i j) →
    let b := (s.card : ℝ)
    let H := ∑ i ∈ ω, p i * ((∑ T ∈ s.powersetCard (m+1), ∏ j ∈ T, x i j) /
      (s.card.choose (m+1) : ℝ))
    (∀ A B : ℝ, A ≤ ∑ i ∈ ω, p i * (∑ j ∈ s, x i j)^2 →
      (∑ i ∈ ω, p i * ∑ j ∈ s, (x i j)^2) ≤ B →
      max 0 ((A-m*B)/(b*(b-m))) ^ (m+1) ≤ H^2) ∧
    (∀ μ v : ℝ, (∑ i ∈ ω, p i * ∑ j ∈ s, x i j) = b*μ →
      (∑ i ∈ ω, p i * ∑ j ∈ s, (x i j)^2) ≤ b*(μ^2+v) →
      max 0 (μ^2 - m*v/(b-m)) ^ (m+1) ≤ H^2)) := by
  classical
  intro W I ω p s x m hp h1 hm hsm hx b H
  let Z (i : W) (j : ℕ) := ∑ T ∈ s.powersetCard j, ∏ k ∈ T, x i k
  let A (i : W) (j : ℕ) := Z i j / (s.card.choose j : ℝ)
  have hb : (m:ℝ) < b := by unfold b; exact_mod_cast hsm
  refine MixS.mix ω p (fun i => ∑ k ∈ s, x i k) (fun i => ∑ k ∈ s, (x i k)^2)
    (fun i => A i (m+1)) b m hp h1 hm hb ?_ ?_
  · intro i hi
    exact div_nonneg (Finset.sum_nonneg fun T hT => Finset.prod_nonneg fun k hk =>
      hx i hi k ((Finset.mem_powersetCard.mp hT).1 hk)) (Nat.cast_nonneg _)
  intro i hi
  let S := ∑ k ∈ s, x i k
  let Q := ∑ k ∈ s, (x i k)^2
  have hs : 0 ≤ S := Finset.sum_nonneg (hx i hi)
  have hq : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : S^2 ≤ b * Q := by
    simpa [S, Q, b] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (x i)
  change max 0 ((S^2 - m*Q)/(b*(b-m))) ^ (m+1) ≤ A i (m+1)^2
  have hb' : 0 < b := lt_of_le_of_lt (Nat.cast_nonneg _) hb
  by_cases hg : 0 < S^2 - m*Q
  · rw [max_eq_right (div_nonneg hg.le (by positivity))]
    have hs' : 0 < S := by
      by_contra! h
      rw [le_antisymm h hs] at hg
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hq]
    refine MixS.ratios (A i) (by simp [A, Z]) hs' hq hb hc hg ?_
    intro j hj
    have hstep : (S^2-j*Q)*Z i j ≤ S*((j:ℝ)+1)*Z i (j+1) := by
      have hswap := MixS.swap s (x i) (hx i hi) j
      have hd := MixS.double s (x i) j
      dsimp only [S, Z, Q]
      linear_combination hswap + (∑ k ∈ s, x i k) * hd
    have hk : j < s.card := hj.trans_lt hsm
    have hj1 : 0 < (s.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
    have hj2 : 0 < (s.card.choose (j+1) : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hcj : (s.card.choose (j+1) : ℝ)*((j:ℝ)+1) = (s.card.choose j : ℝ)*(b-j) := by
      have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq s.card j)
      push_cast [Nat.cast_sub hk.le] at he
      exact he
    dsimp only [A]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hj1 hj2]
    refine (mul_le_mul_of_nonneg_right hstep hj2.le).trans ?_
    exact le_of_eq (by linear_combination S * Z i (j+1) * hcj)
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hg) (by positivity)), zero_pow (by omega)]
    exact sq_nonneg _
