import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctProductOneNinthEleventhPairOdd1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 11 = 1 ∧ p.1 * p.2 = 1}) ∧ 1 ≤ Nat.card {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 11 = 1 ∧ p.1 * p.2 = 1}) := by
  intro G _ _ _ _
  classical
  let A := {p : G × G // p.1 ^ 9 = 1 ∧ p.2 ^ 11 = 1 ∧ p.1 * p.2 = 1}
  have ha : Nat.card A = 1 := by
    let e : A := ⟨(1,1),one_pow _,one_pow _,one_mul _⟩
    have he (p : A) : p = e := by
      have hi : p.val.1⁻¹ = p.val.2 := inv_eq_iff_mul_eq_one.mpr p.property.2.2
      have hq := p.property.2.1
      rw [← hi, inv_pow, inv_eq_one] at hq
      have hd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr p.property.1) (orderOf_dvd_iff_pow_eq_one.mpr hq)
      rw [show Nat.gcd 9 11 = 1 by decide] at hd
      have ho := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
      exact Subtype.ext (Prod.ext ho (by rw [← hi, ho, inv_one]))
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (he x).trans (he y).symm⟩,⟨e⟩⟩
  change Odd (Nat.card A) ∧ 1 ≤ Nat.card A
  rw [ha]
  decide
