import Conjectures.TriangleLogSaving.Zd04.Collision.Density
import Conjectures.TriangleLogSaving.Zd04.Collision.Moments

open MeasureTheory ZetaWindow

namespace HalfLog

/-- Normalize the top sample, then eliminate lower samples in decreasing order.
At step l the new summand vanishes at every node above l. -/
theorem cardinal_kernel
    (htri : ∀ k : ℕ, 1 ≤ k → ∃ f : ℝ → ℝ, ker f ∧ f (node k) ≠ 0 ∧
      ∀ n : ℕ, k < n → f (node n) = 0)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : ℝ → ℝ, ker f ∧ f (node k) = 1 ∧
      ∀ n : ℕ, 1 ≤ n → n ≠ k → f (node n) = 0 := by
  let Good (l : ℕ) := ∃ f : ℝ → ℝ, ker f ∧ f (node k) = 1 ∧
    ∀ n : ℕ, l ≤ n → n ≠ k → f (node n) = 0
  refine Nat.decreasingInduction' (motive := Good) ?_ hk ?_
  · rintro l hl hpos ⟨f, hf, hfk, htail⟩
    obtain ⟨g, hg, hgl, hgt⟩ := htri l hpos
    let a := -f (node l) / g (node l)
    refine ⟨fun x ↦ f x + a * g x, Collision.add hf (Collision.scale hg a), ?_, ?_⟩
    · simp only [hfk, hgt k hl, mul_zero, add_zero]
    · intro n hn hnk
      rcases hn.eq_or_lt with rfl | hlt
      · simp only [a, div_mul_cancel₀ _ hgl, add_neg_cancel]
      · simp only [htail n hlt hnk, hgt n hlt, mul_zero, add_zero]
  · obtain ⟨f, hf, hfk, htail⟩ := htri k hk
    refine ⟨fun x ↦ (f (node k))⁻¹ * f x, Collision.scale hf _, inv_mul_cancel₀ hfk, ?_⟩
    intro n hn hne
    simp only [htail n (lt_of_le_of_ne hn hne.symm), mul_zero]

theorem collision
    (hbase : ∃ f : ℝ → ℝ, ker f ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x : ℝ, c * Real.exp (-|x|) ≤ f x)
    (htri : ∀ k : ℕ, 1 ≤ k → ∃ f : ℝ → ℝ, ker f ∧ f (node k) ≠ 0 ∧
      ∀ n : ℕ, k < n → f (node n) = 0) :
    ∀ r : ℕ, ∀ M : Finset ℕ, M.card = r+2 → (∀ n ∈ M, 1 ≤ n) →
     ∃ f g : ℝ → ℝ, ker f ∧ ker g ∧ prob f ∧ prob g ∧
       (∀ x, 0 < f x ∧ 0 < g x) ∧
       (∀ j : ℕ, j ≤ r →
         (∫ x : ℝ, x^(2*j) * f x) = ∫ x : ℝ, x^(2*j) * g x) ∧
       (∀ n : ℕ, 1 ≤ n → n ∉ M → f (node n) = g (node n)) ∧
       (∃ k ∈ M, f (node k) ≠ g (node k)) := by
  intro r M hcard hpos
  choose F hF hdiag hoff using fun i : M ↦ cardinal_kernel htri i.val (hpos _ i.property)
  obtain ⟨w, hw, hm, hout, k, hk, hwk⟩ :=
    Collision.perturbation hcard hpos F hF hdiag hoff
  obtain ⟨f, hf, hp, a, ha, hfg⟩ := Collision.positive_shift hbase hw
  let g (x : ℝ) := f x + a * w x
  have hg : ker g := Collision.add hf (Collision.scale hw a)
  have heq (j : ℕ) (hj : j ≤ r) : Collision.moment j f = Collision.moment j g := by
    unfold g
    rw [Collision.moment_add hf (Collision.scale hw a), Collision.moment_scale,
      hm j hj, mul_zero, add_zero]
  have hmass := heq 0 (Nat.zero_le r)
  rw [Collision.moment_zero, Collision.moment_zero] at hmass
  have hp' : prob g :=
    ⟨fun x ↦ (hfg x).2.le, Collision.integrable hg, hmass.symm.trans hp.2.2⟩
  refine ⟨f, g, hf, hg, hp, hp', hfg, heq, ?_, k, hk, ?_⟩
  · intro n hn hmem
    unfold g
    rw [hout n hn hmem, mul_zero, add_zero]
  · intro h
    apply mul_ne_zero ha.ne' hwk
    unfold g at h
    linarith

end HalfLog
