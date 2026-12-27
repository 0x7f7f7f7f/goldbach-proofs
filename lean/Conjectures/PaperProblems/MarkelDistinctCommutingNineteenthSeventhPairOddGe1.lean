import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctCommutingNineteenthSeventhPairOddGe1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G // p.1 ^ 19 = 1 ∧ p.2 ^ 7 = 1 ∧ p.1 * p.2 = p.2 * p.1}) ∧ 1 ≤ Nat.card {p : G × G // p.1 ^ 19 = 1 ∧ p.2 ^ 7 = 1 ∧ p.1 * p.2 = p.2 * p.1}) := by
  classical
  intro G _ _ _ _
  let R := {p : G × G // p.1 ^ 19 = 1 ∧ p.2 ^ 7 = 1 ∧ p.1 * p.2 = p.2 * p.1}
  let e : R := ⟨(1,1),by simp⟩
  let f : R → R := fun p => ⟨(p.val.1⁻¹,p.val.2⁻¹), by simp [inv_pow,p.property.1],
    by simp [inv_pow,p.property.2.1],
    (show Commute p.val.1 p.val.2 from p.property.2.2).inv_left.inv_right.eq⟩
  have ff : Function.Involutive f := fun p => Subtype.ext (Prod.ext (inv_inv _) (inv_inv _))
  have fe : f e = e := by apply Subtype.ext; simp [f,e]
  have fix (p : R) (h : f p = p) : p = e := by
    have aux (x : G) (n : ℕ) (hi : x⁻¹ = x) (hn : x ^ (2*n+1) = 1) : x = 1 := by
      have h2 : x^2 = 1 := by rw [sq, ← inv_eq_iff_mul_eq_one]; exact hi
      rw [pow_succ,pow_mul,h2,one_pow,one_mul] at hn
      exact hn
    exact Subtype.ext (Prod.ext (aux _ 9 (congrArg (fun q : R => q.val.1) h) p.property.1)
      (aux _ 3 (congrArg (fun q : R => q.val.2) h) p.property.2.1))
  let S := Finset.univ.erase e
  have z : ∑ _i ∈ S, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun p _ => f p) ?_ ?_ ?_ ?_
    · intros; decide
    · exact fun p hp _ h => (Finset.mem_erase.mp hp).1 (fix p h)
    · intro p hp
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hp).1
        (ff.injective (h.trans fe.symm)),Finset.mem_univ _⟩
    · exact fun p _ => ff p
  have ev : Even S.card := by
    rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    simpa using z
  have hs : Nat.card R = S.card + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_erase_add_one (Finset.mem_univ e)).symm
  rw [hs]
  obtain ⟨k,hk⟩ := ev
  exact ⟨⟨k,by omega⟩, by omega⟩
