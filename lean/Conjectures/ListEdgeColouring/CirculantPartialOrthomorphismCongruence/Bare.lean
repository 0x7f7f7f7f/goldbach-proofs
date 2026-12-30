import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Defs

noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]

private theorem two_slots (σ : Perm (ZMod p))
    (h : ∀ i, i ≠ 0 → i ≠ 1 → σ i = i) : σ = 1 ∨ σ = swap 0 1 := by
  have hmem (i : ZMod p) (hi : i = 0 ∨ i = 1) : σ i = 0 ∨ σ i = 1 := by
    by_contra! hc
    have hfix := σ.injective (h (σ i) hc.1 hc.2)
    exact hi.elim (fun e => hc.1 (hfix.trans e)) (fun e => hc.2 (hfix.trans e))
  have hn : σ 0 ≠ σ 1 := σ.injective.ne zero_ne_one
  rcases hmem 0 (.inl rfl) with h0 | h0
  · have h1 : σ 1 = 1 := (hmem 1 (.inr rfl)).resolve_left fun e => hn (h0.trans e.symm)
    left
    ext i
    by_cases hi : i = 0
    · subst i
      exact h0
    by_cases hj : i = 1
    · subst i
      exact h1
    exact h i hi hj
  · have h1 : σ 1 = 0 := (hmem 1 (.inr rfl)).resolve_right fun e => hn (h0.trans e.symm)
    right
    ext i
    by_cases hi : i = 0
    · simp [hi, h0]
    by_cases hj : i = 1
    · simp [hj, h1]
    rw [swap_apply_of_ne_of_ne hi hj, h i hi hj]

private theorem col_prod (a b : ZMod p → ℂ) (σ : Perm (ZMod p))
    (h : ∀ i, i ≠ 0 → i ≠ 1 → σ i = i) :
    (∏ i, mat a b 0 (σ i) i) = a (σ 0) * b (σ 1) := by
  rw [← Finset.prod_subset (subset_univ ({0, 1} : Finset (ZMod p))) ?_,
    prod_pair (show (0 : ZMod p) ≠ 1 from zero_ne_one)]
  · simp [mat]
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [mat, atom, hi.1, hi.2, h i hi.1 hi.2]

theorem bare (a b : ZMod p → ℂ) :
    (mat a b 0).det = a 0 * b 1 - a 1 * b 0 := by
  have hd : (1 : Perm (ZMod p)) ≠ swap 0 1 := by
    intro e
    have he := DFunLike.congr_fun e 0
    simp at he
  rw [Matrix.det_apply', ← Finset.sum_subset
    (subset_univ ({1, swap 0 1} : Finset (Perm (ZMod p)))) ?_, sum_pair hd]
  · rw [col_prod a b 1 (fun _ _ _ => rfl),
      col_prod a b (swap 0 1) (fun _ hi hj => swap_apply_of_ne_of_ne hi hj),
      Perm.sign_swap zero_ne_one]
    simp [sub_eq_add_neg]
  · intro σ _ hs
    have hm : ¬ ∀ i, i ≠ 0 → i ≠ 1 → σ i = i := by
      intro h
      exact hs (by simpa only [mem_insert, mem_singleton] using two_slots σ h)
    push Not at hm
    obtain ⟨i, hi, hj, hσ⟩ := hm
    rw [prod_eq_zero (mem_univ i) (by simp [mat, atom, hi, hj, hσ]), mul_zero]

end OrthoP
