import Mathlib

private theorem odd_roots (G : Type) [Group G] [Fintype G] (k : ℕ) (hk : Odd k) :
    Odd (Nat.card {x : G // x^k = 1}) := by
  classical
  let R := {x : G // x^k = 1}
  let e : R := ⟨1, one_pow k⟩
  let f : R → R := fun p => ⟨p.val⁻¹, by simp [inv_pow,p.property]⟩
  have ff : Function.Involutive f := fun p => Subtype.ext (inv_inv _)
  have fe : f e = e := Subtype.ext inv_one
  have fix (p : R) (h : f p = p) : p = e := by
    obtain ⟨m,hm⟩ := hk
    have h2 : p.val^2 = 1 := by
      rw [sq, ← inv_eq_iff_mul_eq_one]
      exact congrArg (fun q : R => q.val) h
    have z (x : G) (h2 : x^2 = 1) (a : x^k = 1) : x = 1 := by
      rw [hm, pow_succ, pow_mul, h2, one_pow, one_mul] at a
      exact a
    exact Subtype.ext (z _ h2 p.property)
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
  exact ⟨k, by omega⟩

theorem Conjectures.PaperProblems.MarkelDistinctSeventhEleventhThirteenthQuintupleOdd1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G × G × G × G // p.1 ^ 7 = 1 ∧ p.2.1 ^ 11 = 1 ∧ p.2.2.1 ^ 13 = 1 ∧ p.2.2.2.1 ^ 9 = 1 ∧ p.2.2.2.2 = p.1 * p.2.1 * p.2.2.1 * p.2.2.2.1}) ∧ 1 ≤ Nat.card {p : G × G × G × G × G // p.1 ^ 7 = 1 ∧ p.2.1 ^ 11 = 1 ∧ p.2.2.1 ^ 13 = 1 ∧ p.2.2.2.1 ^ 9 = 1 ∧ p.2.2.2.2 = p.1 * p.2.1 * p.2.2.1 * p.2.2.2.1}) := by
  intro G _ _ _ _
  let e : {p : G × G × G × G × G // p.1 ^ 7 = 1 ∧ p.2.1 ^ 11 = 1 ∧ p.2.2.1 ^ 13 = 1 ∧ p.2.2.2.1 ^ 9 = 1 ∧
      p.2.2.2.2 = p.1 * p.2.1 * p.2.2.1 * p.2.2.2.1} ≃
      {x : G // x ^ 7 = 1} × {x : G // x ^ 11 = 1} × {x : G // x ^ 13 = 1} × {x : G // x ^ 9 = 1} :=
    { toFun := fun p => (⟨p.val.1,p.property.1⟩,⟨p.val.2.1,p.property.2.1⟩,⟨p.val.2.2.1,p.property.2.2.1⟩,⟨p.val.2.2.2.1,p.property.2.2.2.1⟩)
      invFun := fun p => ⟨(p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.val,p.1.val * p.2.1.val * p.2.2.1.val * p.2.2.2.val),
        p.1.property,p.2.1.property,p.2.2.1.property,p.2.2.2.property,rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl p.property.2.2.2.2.symm))))
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod]
  have odd := (odd_roots G 7 (by decide)).mul ((odd_roots G 11 (by decide)).mul ((odd_roots G 13 (by decide)).mul ((odd_roots G 9 (by decide)))))
  refine ⟨odd, ?_⟩
  obtain ⟨k,hk⟩ := odd
  omega
