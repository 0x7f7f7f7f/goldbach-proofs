import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.ColumnData

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
namespace ArrayProof

lemma mod_fourteen (n : ℕ) :
    n % 14 = if n % 7 % 2 = n % 2 then n % 7 else n % 7 + 7 := by
  have hs : ∀ m : Fin 14, m.val =
      if m.val % 7 % 2 = m.val % 2 then m.val % 7 else m.val % 7 + 7 := by decide +kernel
  have h := hs ⟨n % 14,Nat.mod_lt n (by decide)⟩
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 14),
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 14)] using h

lemma left_seven (p : PairId) (e : C) : posX false (p,e) % 7 = p.2.val := by
  have h : rep (col false p) % 7 = p.2.val := by rw [rep_seven]; simp [col]
  change (rep (col false p) + 11025 * digit false e + extra false (p,e)) % 7 = _
  rw [extra_zero (by simp)]
  omega

lemma left_two (p : PairId) (e : C) : posX false (p,e) % 2 = e.val := by
  have h := rep_four (col false p)
  have he := digit_parity e
  change (rep (col false p) + 11025 * digit false e + extra false (p,e)) % 2 = _
  rw [extra_zero (by simp)]
  omega

lemma pair_sum (p : PairId) (g : ℕ → ℤ) :
    ∑ e : C, g (posX false (p,e) % 14) = g p.2.val + g (p.2.val + 7) := by
  simp only [mod_fourteen,left_seven,left_two]
  change (∑ e : Fin 2, g (if p.2.val % 2 = e.val then p.2.val else p.2.val + 7)) = _
  rw [Fin.sum_univ_two]
  rcases (show p.2.val % 2 = 0 ∨ p.2.val % 2 = 1 by omega) with h|h
  · simp [h]
  · simp [h,add_comm]

lemma block_sum (a : A) (g : ℕ → ℤ) :
    ∑ b : B, ∑ e : C, g (posX false ((a,b),e) % 14) = ∑ j ∈ Finset.range 14, g j := by
  simp only [pair_sum]
  rw [show 14 = 7 + 7 from rfl,Finset.sum_range_add,Finset.sum_add_distrib,
    Finset.sum_range,Finset.sum_range]
  simp only [add_comm 7]
  rfl

theorem count_uniform (g : ℕ → ℤ) :
    ∑ i : ColumnId, g (posX false i % 14) = 15 * ∑ j ∈ Finset.range 14, g j := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [block_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [show Fintype.card A = 15 by simp [A,Fintype.card_prod,ZMod.card]]
  norm_num


end ArrayProof
end TilingPlane
