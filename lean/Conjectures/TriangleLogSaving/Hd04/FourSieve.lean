import Conjectures.TriangleLogSaving.Hd04.FSLower
import Conjectures.TriangleLogSaving.Hd04.FSMoment
import Conjectures.TriangleLogSaving.Hd04.FSWeight

/-!
A four-residue upper-bound sieve. The omitted residues can depend on p,
and all primes dividing N may be omitted from the sieve.
-/

open Finset

namespace HD04.FourSieve

theorem sieve_card (Y N M : ℕ) (hY : 2 ≤ Y) (hN : 0 < N)
    (S : Finset ℕ) (hS : S ⊆ range M)
    (hs : ∀ p : ℕ, 9 ≤ p → p ≤ Y → p.Prime → ¬ p ∣ N →
      ∃ F : Finset ℕ, F ⊆ range p ∧ F.card = 4 ∧ ∀ x ∈ S, x % p ∉ F) :
    (S.card : ℝ) ≤ C * W N * M / (Real.log Y)^4 + C * (Y : ℝ)^16 := by
  let P := primes Y N
  have hP : ∀ p ∈ P, p.Prime ∧ 9 ≤ p := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1, Lower.primes_large hp⟩
  have hex (p : ℕ) : ∃ F : Finset ℕ, p ∈ P →
      F ⊆ range p ∧ F.card = 4 ∧ ∀ x ∈ S, x % p ∉ F := by
    by_cases hp : p ∈ P
    · obtain ⟨hi,hpr,hnd⟩ := mem_filter.mp hp
      obtain ⟨F,hF⟩ := hs p (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 hpr hnd
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => (hp h).elim⟩
  let F := fun p => Classical.choose (hex p)
  have hF (p : ℕ) (hp : p ∈ P) : Sieve.Valid F p ∧ ∀ x ∈ S, x % p ∉ F p := by
    have h := Classical.choose_spec (hex p) hp
    exact ⟨⟨h.1, h.2.1⟩,h.2.2⟩
  let Q := H 4 P (Y^4)
  have hm : (S.card : ℝ) * Q^2 ≤ (M : ℝ) * Q + (Y : ℝ)^16 := by
    rw [show (Y : ℝ)^16 = (↑(Y^4) : ℝ)^4 by rw [Nat.cast_pow, ← pow_mul]]
    refine Sieve.sieve_sharp (Y^4) P hP 1 F 0 (fun p hp => ?_) M S hS ?_
    · exact ⟨(hP p hp).1.not_dvd_one, (hF p hp).1⟩
    · intro i hi p hp
      simpa only [one_mul, zero_add] using (hF p hp).2 i hi
  have hq : 1 ≤ Q := H_one_le (fun p hp => (hP p hp).2)
    (Nat.one_le_pow _ _ (by omega))
  have hq₀ : 0 < Q := zero_lt_one.trans_le hq
  have hy : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have hl : 0 < (Real.log Y)^4 := pow_pos (Real.log_pos hy) _
  calc
    _ ≤ (M : ℝ) / Q + (Y : ℝ)^16 := by
      apply (mul_le_mul_iff_left₀ (pow_pos hq₀ 2)).mp
      rw [add_mul, show (M : ℝ) / Q * Q^2 = (M : ℝ) * Q by
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ hq₀.ne']]
      exact hm.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hq)))
    _ ≤ _ := by
      refine add_le_add ((div_le_div_iff₀ hq₀ hl).mpr ?_) (le_mul_of_one_le_left
        (by positivity) one_le_C)
      calc
        _ ≤ (M : ℝ) * (C * W N * Q) :=
          mul_le_mul_of_nonneg_left (lower_H Y N hY hN) (Nat.cast_nonneg _)
        _ = _ := by ring

end HD04.FourSieve
