import Mathlib

theorem Conjectures.AiFoundations.QuadraticPathScore : (by
  classical
  exact ∀ (V E : Type) (s : Finset E) (u v : E → V) (c : E → ℤ) (x : V → ℤ),
    (∀ i, x i = 0 ∨ x i = 1) →
    let valid := fun (e : E) (p : ℤ × ℤ × ℤ × ℤ) =>
      let (a,b,d,f) := p
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ f ∧ x (u e)+a ≤ 1 ∧ a+b ≤ 1 ∧ b+d ≤ 1 ∧
      d+f ≤ 1 ∧ (if 0 ≤ c e then f = 0 ∧ d+x (v e) ≤ 1 else f+x (v e) ≤ 1)
    let pay := fun (e : E) (p : ℤ × ℤ × ℤ × ℤ) =>
      |c e| * (p.1+p.2.1+p.2.2.1+p.2.2.2) + max 0 (c e)*(x (u e)+x (v e))
    let M := ∑ e ∈ s, (2*|c e|+c e*x (u e)*x (v e))
    (∀ p : E → ℤ × ℤ × ℤ × ℤ, (∀ e ∈ s, valid e (p e)) → (∑ e ∈ s, pay e (p e)) ≤ M) ∧
      ∃ p : E → ℤ × ℤ × ℤ × ℤ, (∀ e ∈ s, valid e (p e)) ∧ (∑ e ∈ s, pay e (p e)) = M) := by
  classical
  intro V E s u v c x hx valid pay M
  have key (e : E) (k : ℤ) (hk : k = if 0 ≤ c e then
      2 + x (u e) * x (v e) - x (u e) - x (v e) else 2 - x (u e) * x (v e)) :
      |c e| * k + max 0 (c e) * (x (u e) + x (v e)) =
        2*|c e| + c e*x (u e)*x (v e) := by
    by_cases h : 0 ≤ c e
    · rw [hk, ite_eq_left h, abs_of_nonneg h, max_eq_right h]
      ring
    · rw [hk, ite_eq_right h, abs_of_neg (lt_of_not_ge h), max_eq_left (le_of_not_ge h)]
      ring
  constructor
  · intro p hp
    apply Finset.sum_le_sum
    intro e he
    have h := hp e he
    unfold pay
    rw [← key e _ rfl]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    generalize p e = z at h ⊢
    obtain ⟨a,b,d,f⟩ := z
    dsimp only [valid] at h
    dsimp only
    rcases hx (u e) with h₁ | h₁ <;> rcases hx (v e) with h₂ | h₂ <;>
      rw [h₁, h₂] at h ⊢ <;> split_ifs at h ⊢ <;> omega
  · have ex (e : E) : ∃ p : ℤ × ℤ × ℤ × ℤ, valid e p ∧
        pay e p = 2*|c e| + c e*x (u e)*x (v e) := by
      by_cases h : 0 ≤ c e
      · rcases hx (u e) with h₁ | h₁ <;> rcases hx (v e) with h₂ | h₂
        · exact ⟨(1,0,1,0), by norm_num [valid,h,h₁,h₂], key e _ (by norm_num [h,h₁,h₂])⟩
        · exact ⟨(0,1,0,0), by norm_num [valid,h,h₁,h₂], key e _ (by norm_num [h,h₁,h₂])⟩
        · exact ⟨(0,1,0,0), by norm_num [valid,h,h₁,h₂], key e _ (by norm_num [h,h₁,h₂])⟩
        · exact ⟨(0,1,0,0), by norm_num [valid,h,h₁,h₂], key e _ (by norm_num [h,h₁,h₂])⟩
      · rcases hx (u e) with h₁ | h₁ <;> rcases hx (v e) with h₂ | h₂
        · exact ⟨(1,0,1,0), by norm_num [valid,h,h₁,h₂], key e _ (by norm_num [h,h₁,h₂])⟩
        · exact ⟨(1,0,1,0), by norm_num [valid,h,h₁,h₂], key e _ (by norm_num [h,h₁,h₂])⟩
        · exact ⟨(0,1,0,1), by norm_num [valid,h,h₁,h₂], key e _ (by norm_num [h,h₁,h₂])⟩
        · exact ⟨(0,1,0,0), by norm_num [valid,h,h₁,h₂], key e _ (by norm_num [h,h₁,h₂])⟩
    choose p hp hq using ex
    exact ⟨p, fun e _ => hp e, Finset.sum_congr rfl (fun e _ => hq e)⟩

