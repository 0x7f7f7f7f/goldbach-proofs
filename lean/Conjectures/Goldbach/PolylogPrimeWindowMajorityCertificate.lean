import Mathlib

theorem Conjectures.Goldbach.PolylogPrimeWindowMajorityCertificate : (∀ (X H t : ℕ), 16 ≤ X → (1 + Nat.log 2 X) ^ 3 ≥ H ^ 2 → (1 + Nat.log 2 X) ^ 3 < (H + 1) ^ 2 → t ∈ ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))) → 3 * X ≤ 4 * ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))).card → 16 ≤ X ∧ X ≤ t ∧ t < 2 * X ∧ t ≤ 2 * X - 1 ∧ X + H ≤ t + H ∧ (1 + Nat.log 2 X) ^ 3 ≥ H ^ 2 ∧ (1 + Nat.log 2 X) ^ 3 < (H + 1) ^ 2 ∧ 1 ≤ H ∧ H ^ 2 ≤ (1 + Nat.log 2 X) ^ 3 ∧ Nat.log 2 X ≤ X ∧ (H : ℝ) ≤ 2 * (∑ p ∈ ((Finset.Ioc t (t + H)).filter Nat.Prime), Real.log (p : ℝ)) ∧ (H : ℝ) / 2 ≤ (∑ p ∈ ((Finset.Ioc t (t + H)).filter Nat.Prime), Real.log (p : ℝ)) ∧ 0 ≤ (∑ p ∈ ((Finset.Ioc t (t + H)).filter Nat.Prime), Real.log (p : ℝ)) ∧ 0 < (∑ p ∈ ((Finset.Ioc t (t + H)).filter Nat.Prime), Real.log (p : ℝ)) ∧ ((Finset.Ioc t (t + H)).filter Nat.Prime).Nonempty ∧ 1 ≤ ((Finset.Ioc t (t + H)).filter Nat.Prime).card ∧ ((Finset.Ioc t (t + H)).filter Nat.Prime).card ≤ H ∧ ((Finset.Ioc t (t + H)).filter Nat.Prime) ⊆ Finset.Ioc t (t + H) ∧ (∀ p ∈ ((Finset.Ioc t (t + H)).filter Nat.Prime), Nat.Prime p ∧ t < p ∧ p ≤ t + H ∧ 2 ≤ p) ∧ (∑ p ∈ ((Finset.Ioc t (t + H)).filter Nat.Prime), Real.log (p : ℝ)) ≤ (((Finset.Ioc t (t + H)).filter Nat.Prime).card : ℝ) * Real.log ((t + H : ℕ) : ℝ) ∧ ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))).Nonempty ∧ 1 ≤ ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))).card ∧ ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))).card ≤ X ∧ ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))) ⊆ Finset.Ico X (2 * X) ∧ 3 * X ≤ 4 * ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))).card ∧ X ≤ ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))).card + ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))).card / 3 ∧ 12 ≤ ((Finset.Ico X (2 * X)).filter (fun t => (H : ℝ) ≤ 2 * (∑ p ∈ (Finset.Ioc t (t + H)).filter Nat.Prime, Real.log (p : ℝ)))).card ∧ t + 1 ≤ 2 * X ∧ X ≤ 2 * X ∧ (H : ℝ) ≤ 2 * (((Finset.Ioc t (t + H)).filter Nat.Prime).card : ℝ) * Real.log ((t + H : ℕ) : ℝ) ∧ (∃ p : ℕ, Nat.Prime p ∧ t < p ∧ p ≤ t + H)) := by
  intro X H t hx h1 h2 ht hw
  obtain ⟨htr, hs⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp htr
  have hH : 1 ≤ H := by
    by_contra! h
    have hz : H = 0 := by omega
    rw [hz, zero_add, one_pow] at h2
    exact (not_lt_of_ge (show 1 ≤ (1 + Nat.log 2 X)^3 by
      exact Nat.one_le_iff_ne_zero.mpr (by positivity))) h2
  have hHr : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  let P := (Finset.Ioc t (t + H)).filter Nat.Prime
  have hs' : 0 < ∑ p ∈ P, Real.log (p : ℝ) := by
    unfold P
    linarith only [hs, hHr]
  have hp : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hs'
    exact lt_irrefl _ hs'
  have hp' : P ⊆ Finset.Ioc t (t + H) := Finset.filter_subset _ _
  have hcnt : P.card ≤ H := by
    simpa [Nat.card_Ioc] using Finset.card_le_card hp'
  have hm : ∀ p ∈ P, Nat.Prime p ∧ t < p ∧ p ≤ t + H ∧ 2 ≤ p := by
    intro p h
    obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp h
    exact ⟨hpr,(Finset.mem_Ioc.mp hi).1,(Finset.mem_Ioc.mp hi).2,hpr.two_le⟩
  have hu : (∑ p ∈ P, Real.log (p : ℝ)) ≤ (P.card : ℝ) * Real.log ((t+H : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ P, Real.log ((t+H : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun p h => Real.log_le_log ?_ ?_
        · exact_mod_cast (hm p h).1.pos
        · exact_mod_cast (hm p h).2.2.1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hx,ht1,ht2,by omega,by omega,h1,h2,hH,h1,Nat.log_le_self _ _,hs,by linarith only [hs],
    hs'.le,hs',hp,Finset.card_pos.mpr hp,hcnt,hp',hm,hu,⟨t,ht⟩,Finset.card_pos.mpr ⟨t,ht⟩,
    (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_,Finset.filter_subset _ _,hw,
    by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.card_Ico]; omega
  · rw [mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  · obtain ⟨p, h⟩ := hp
    exact ⟨p, (hm p h).1, (hm p h).2.1, (hm p h).2.2.1⟩
