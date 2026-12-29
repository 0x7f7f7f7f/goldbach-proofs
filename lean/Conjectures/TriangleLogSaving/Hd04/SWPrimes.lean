import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter

namespace HD04.SW

private theorem between {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ y := by
  by_contra! h
  have eq : (Ioc 0 ⌊x⌋₊).filter Nat.Prime = (Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hp,hq⟩,hr⟩
      exact ⟨⟨hp, hq.trans (Nat.floor_mono hxy)⟩,hr⟩
    · rintro ⟨⟨hp,hq⟩,hr⟩
      refine ⟨⟨hp, (Nat.le_floor_iff hx).mpr ?_⟩, hr⟩
      by_contra! lt
      exact (h p hr lt).not_ge ((Nat.le_floor_iff (hx.trans hxy)).mp hq)
  rw [Chebyshev.theta, Chebyshev.theta, eq] at ht
  exact lt_irrefl _ ht

theorem prime_window (δ : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ x : ℝ, N ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p:ℝ) ≤ (1+δ)*x := by
  have hp : 0 < 1+δ := by linarith
  have hl : (1+δ/2)/(1+δ) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hu : 1 < 1+δ/2 := by linarith
  obtain ⟨r,hr⟩ := (Chebyshev.tendsto_theta_div_atTop.eventually
    ((eventually_gt_nhds hl).and (eventually_lt_nhds hu))).exists_forall_of_atTop
  obtain ⟨N,hN⟩ := exists_nat_gt (max r 0)
  refine ⟨N,fun x hx => ?_⟩
  have rx : r ≤ x := (le_max_left _ _).trans (hN.le.trans hx)
  have px : 0 < x := (le_max_right _ _).trans_lt (hN.trans_le hx)
  have xy : x ≤ (1+δ)*x := by nlinarith
  refine between px.le xy ?_
  have h₁ := (div_lt_iff₀ px).mp (hr x rx).2
  have h₂ := (lt_div_iff₀ (mul_pos hp px)).mp (hr _ (rx.trans xy)).1
  rw [← mul_assoc, div_mul_cancel₀ _ hp.ne'] at h₂
  exact h₁.trans h₂

theorem two_primes (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℝ, N ≤ x → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      x < p ∧ p < q ∧ (q:ℝ) ≤ (1+ε)*x := by
  let δ := min (ε/3) 1
  have hd : 0 < δ := lt_min (by positivity) one_pos
  have hδ : (1+δ)*(1+δ) ≤ 1+ε := by
    have h1 : δ ≤ ε/3 := min_le_left _ _
    have h2 : δ ≤ 1 := min_le_right _ _
    nlinarith
  obtain ⟨N,hN⟩ := prime_window δ hd
  refine ⟨N,fun x hx => ?_⟩
  have h0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have h1 : x ≤ (1+δ)*x := by nlinarith
  obtain ⟨p,hp,lp,up⟩ := hN x hx
  obtain ⟨q,hq,lq,uq⟩ := hN _ (hx.trans h1)
  refine ⟨p,q,hp,hq,lp,by exact_mod_cast up.trans_lt lq, uq.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hδ h0

end HD04.SW
