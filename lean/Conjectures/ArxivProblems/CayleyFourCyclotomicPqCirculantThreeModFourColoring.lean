import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantThreeModFourColoring : (∀ p q : ℕ, q < p → p % 4 = 3 → q % 4 = 3 → ∃ col : ZMod p → Fin 4, ∀ t : ZMod p, col (t + 1) ≠ col t ∧ col (t - 1) ≠ col t ∧ col (t + (1 - (q : ZMod p))) ≠ col t ∧ col (t - (1 - (q : ZMod p))) ≠ col t) := by
  intro p q h hp hq
  haveI : NeZero p := ⟨by omega⟩
  let c := fun t : ZMod p => (⟨t.val % 4, by omega⟩ : Fin 4)
  have step (n : ℕ) (hn : n < p) (hr : n % 4 = 1 ∨ n % 4 = 2) (t : ZMod p) :
      c (t + n) ≠ c t := by
    intro e
    have he : (t + (n : ZMod p)).val % 4 = t.val % 4 := congrArg Fin.val e
    rcases lt_or_ge (t.val + (n : ZMod p).val) p with hu | hu
    · rw [ZMod.val_add_of_lt hu, ZMod.val_natCast_of_lt hn] at he
      omega
    · rw [ZMod.val_add_of_le hu, ZMod.val_natCast_of_lt hn] at he
      rw [ZMod.val_natCast_of_lt hn] at hu
      omega
  have a : ∀ t, c (t + 1) ≠ c t := by simpa using step 1 (by omega) (by decide)
  have d : ∀ t, c (t - (1 - (q : ZMod p))) ≠ c t := by
    intro t
    rw [show t - (1 - (q : ZMod p)) = t + ((q-1 : ℕ) : ZMod p) by rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]; abel]
    exact step (q-1) (by omega) (by omega) t
  refine ⟨c,fun t => ⟨a t,?_,?_,d t⟩⟩
  · simpa using (a (t-1)).symm
  · simpa using (d (t+(1-(q : ZMod p)))).symm
