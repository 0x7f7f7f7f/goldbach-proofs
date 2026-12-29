import Conjectures.TriangleLogSaving.Dg03.VdC.Induction

/-!
The weight on the two auxiliary variables is invariant in the first
coordinate. Each linear factor has a direction determined by its slope
and by which auxiliary variable it uses.
-/

namespace Dg03
noncomputable section
open Finset

namespace VdC
variable {N : ℕ} {ι : Type}

def factors (h : ι → ℤ) (pick : ι → Bool) (f : ι → ℤ → ℝ) (w : ℤ → ℤ → ℝ) :
    Option ι → Point → ℝ
  | none, z => w z.2.1 z.2.2
  | some i, z => f i (z.1 + h i * (if pick i then z.2.1 else z.2.2))

lemma factors_ok (hn : Large N) (h : ι → ℤ) (pick : ι → Bool) (f : ι → ℤ → ℝ)
    (w : ℤ → ℤ → ℝ) (hh : ∀ i, h i ≠ 0 ∧ |h i| ≤ (L N : ℤ)^3)
    (hf : ∀ i x, |f i x| ≤ 1) (hw : ∀ d e, |w d e| ≤ 1) :
    ∀ i, Admissible N (factors h pick f w i) := by
  have h1 : 1 ≤ (L N : ℤ)^3 := one_le_pow₀ (by exact_mod_cast hn.lp)
  have h0 : 0 ≤ (L N : ℤ)^3 := by positivity
  intro i
  cases i with
  | none =>
      refine ⟨fun z => hw _ _, (1,0,0), ?_, ?_⟩
      · simpa only [Direction, abs_zero, abs_one] using
          And.intro (by decide : (1 : ℤ) ≠ 0) ⟨h1, h0, h0⟩
      · intro z k
        simp [factors, move]
  | some i =>
      refine ⟨fun z => hf i _,
        (h i, if pick i then -1 else 0, if pick i then 0 else -1), ?_, ?_⟩
      · refine ⟨(hh i).1, (hh i).2, ?_, ?_⟩ <;>
          cases hpi : pick i <;> simp [h1, h0]
      · intro z k
        cases hpi : pick i <;> simp [factors, move, hpi] <;> congr 1 <;> ring

end VdC

open VdC in
theorem mix :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ ν : ℤ → ℝ, Flat N ν →
    ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 2 * K N →
    ∀ (h : ι → ℤ) (pick : ι → Bool) (f : ι → ℤ → ℝ) (w : ℤ → ℤ → ℝ),
      (∀ i, h i ≠ 0 ∧ |h i| ≤ (L N : ℤ)^3) →
      (∀ i x, |f i x| ≤ 1) → (∀ d e, |w d e| ≤ 1) →
      |∑ x ∈ I N, (ν x - 1) *
        ∑ d ∈ I N, ∑ e ∈ I N, w d e *
          ∏ i, f i (x + h i * (if pick i then d else e))| ≤
        (N : ℝ)^3 / (L N : ℝ) ^ R N := by
  classical
  obtain ⟨N₀,hN₀⟩ := eventually_large
  refine ⟨N₀, ?_⟩
  intro N hN ν hν ι inst hi h pick f w hh hf hw
  have hn := hN₀ N hN
  have hr : ({0} : Finset ℤ).card * 2 ^ (univ : Finset (Option ι)).card ≤ R N ^ 3 := by
    rw [card_singleton, one_mul, card_univ, Fintype.card_option]
    exact (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hi 1)).trans hn.depth
  have hsmall : Small N {0} := by
    intro x hx
    rw [mem_singleton.mp hx, abs_zero]
    positivity
  have hm := differencing hn hν univ (factors h pick f w)
    (fun i _ => factors_ok hn h pick f w hh hf hw i) _ (full_box N) _
    (singleton_nonempty 0) hsmall hr
  rw [card_singleton, hn.at_one] at hm
  simpa only [sum_product, body, centered, prod_singleton, add_zero, Fintype.prod_option,
    factors, mul_sum] using hm

end
end Dg03
