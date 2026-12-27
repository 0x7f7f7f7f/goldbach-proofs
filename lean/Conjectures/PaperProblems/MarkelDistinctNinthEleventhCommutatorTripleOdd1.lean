import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctNinthEleventhCommutatorTripleOdd1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 11 = 1 ∧ p.2.2 = p.1 * p.2.1 * p.1⁻¹ * p.2.1⁻¹}) ∧ 1 ≤ Nat.card {p : G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 11 = 1 ∧ p.2.2 = p.1 * p.2.1 * p.1⁻¹ * p.2.1⁻¹}) := by
  intro G _ _ _ h
  classical
  have parity (A : Type) [Finite A] (f : A → A) (hf : ∀ x, f (f x) = x) :
      Nat.card A % 2 = Nat.card {x : A // f x = x} % 2 := by
    let := Fintype.ofFinite A
    have hi : f^[2^1] = id := funext hf
    have hx := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hi
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hx
    exact hx
  have hsq (x : G) : x⁻¹ = x ↔ x ^ 2 = 1 := by rw [inv_eq_iff_mul_eq_one, sq]
  have invpar (P : G → Prop) (hp : ∀ x, P x → P x⁻¹) :
      Nat.card {x // P x} % 2 = Nat.card {x : G // P x ∧ x^2 = 1} % 2 := by
    let f : {x // P x} → {x // P x} := fun x => ⟨x.val⁻¹, hp x x.property⟩
    rw [parity _ f (fun x => Subtype.ext (inv_inv _))]
    apply congrArg (fun n : ℕ => n % 2)
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter P fun x => x ^ 2 = 1)
    exact fun x => Subtype.ext_iff.trans (hsq x)
  have roots (d : ℕ) (hd : Odd d) :
      Nat.card {x : G // x ^ d = 1} % 2 = 1 ∧ 1 ≤ Nat.card {x : G // x ^ d = 1} := by
    have hp := invpar (fun x => x ^ d = 1) (fun x hx => by simp only [inv_pow, hx, inv_one])
    have ee : {x : G // x ^ d = 1 ∧ x ^ 2 = 1} ≃ {x : G // x = 1} := by
      apply Equiv.subtypeEquivRight
      intro x
      constructor
      · rintro ⟨h1,h2⟩
        obtain ⟨k,rfl⟩ := hd
        rw [pow_succ, pow_mul, h2, one_pow, one_mul] at h1
        exact h1
      · intro he
        simp [he]
    have hc : Nat.card {x : G // x = 1} = 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype_eq]
    rw [Nat.card_congr ee, hc] at hp
    exact ⟨hp,by omega⟩
  let U11 := {x : G // x ^ 11 = 1}
  obtain ⟨parU11,lowU11⟩ := roots 11 (by decide)
  let U9 := {x : G // x ^ 9 = 1}
  obtain ⟨parU9,lowU9⟩ := roots 9 (by decide)
  have ea : {p : G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 11 = 1 ∧ p.2.2 = p.1 * p.2.1 * p.1⁻¹ * p.2.1⁻¹} ≃ U9 × U11 := {
    toFun := fun p => (⟨p.val.1,p.property.1⟩,⟨p.val.2.1,p.property.2.1⟩)
    invFun := fun q => ⟨(q.1.val,q.2.val,q.1.val * q.2.val * q.1.val⁻¹ * q.2.val⁻¹),q.1.property,q.2.property,rfl⟩
    left_inv := fun p => Subtype.ext (Prod.ext rfl (Prod.ext rfl p.property.2.2.symm))
    right_inv := fun _ => rfl }
  rw [Nat.card_congr ea, Nat.card_prod]
  exact ⟨Odd.mul (Nat.odd_iff.mpr parU9) (Nat.odd_iff.mpr parU11), Nat.mul_le_mul lowU9 lowU11⟩
