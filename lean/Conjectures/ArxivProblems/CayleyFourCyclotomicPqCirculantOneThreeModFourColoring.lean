import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourCyclotomicPqCirculantOneThreeModFourColoring : (∀ p q : ℕ, q < p → 5 < p → p % 4 = 1 → q % 4 = 3 → ∃ col : ZMod p → Fin 4, ∀ t : ZMod p, col (t + 1) ≠ col t ∧ col (t - 1) ≠ col t ∧ col (t + (1 - (q : ZMod p))) ≠ col t ∧ col (t - (1 - (q : ZMod p))) ≠ col t) := by
  intro p q h h5 hp hq
  haveI : NeZero p := ⟨by omega⟩
  let c := fun t : ZMod p => (⟨t.val % 4, by omega⟩ : Fin 4)
  have step (n : ℕ) (hn : n < p) (hr : n % 4 = 3 ∨ n % 4 = 2) (t : ZMod p) :
      c (t + n) ≠ c t := by
    intro e
    have he : (t + (n : ZMod p)).val % 4 = t.val % 4 := congrArg Fin.val e
    rcases lt_or_ge (t.val + (n : ZMod p).val) p with hu | hu
    · rw [ZMod.val_add_of_lt hu, ZMod.val_natCast_of_lt hn] at he
      omega
    · rw [ZMod.val_add_of_le hu, ZMod.val_natCast_of_lt hn] at he
      rw [ZMod.val_natCast_of_lt hn] at hu
      omega
  have aux (u n k : ℕ) (hu : u < p) (ru : u % 4 = 3 ∨ u % 4 = 2)
      (hn : n < p) (rn : n % 4 = 3 ∨ n % 4 = 2) (e : u * (q-1) = n + k*p) :
      ∃ col : ZMod p → Fin 4, ∀ t, col (t+1) ≠ col t ∧ col (t-1) ≠ col t ∧
        col (t+(1-(q : ZMod p))) ≠ col t ∧ col (t-(1-(q : ZMod p))) ≠ col t := by
    let C := fun t : ZMod p => c (u*t)
    have eq : (u : ZMod p) * ((q : ZMod p)-1) = n := by
      have z := congrArg (fun m : ℕ => (m : ZMod p)) e
      simpa [Nat.cast_sub (by omega : 1 ≤ q)] using z
    have a (t : ZMod p) : C (t+1) ≠ C t := by
      unfold C
      rw [mul_add,mul_one]
      exact step u hu ru _
    have d (t : ZMod p) : C (t-(1-(q : ZMod p))) ≠ C t := by
      unfold C
      rw [show t-(1-(q : ZMod p)) = t+((q : ZMod p)-1) by abel, mul_add,eq]
      exact step n hn rn _
    refine ⟨C,fun t => ⟨a t,?_,?_,d t⟩⟩
    · simpa using (a (t-1)).symm
    · simpa using (d (t+(1-(q : ZMod p)))).symm
  by_cases h2 : p < 2*(q-1)
  · exact aux 2 (2*(q-1)-p) 1 (by omega) (by decide) (by omega) (by omega) (by omega)
  by_cases h3 : 3*(q-1) < p
  · exact aux 3 (3*(q-1)) 0 (by omega) (by decide) h3 (by omega) (by omega)
  exact aux 6 (6*(q-1)-2*p) 2 (by omega) (by decide) (by omega) (by omega) (by omega)
