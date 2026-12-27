import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctNonSelfNinthEleventhCommutingPairEven : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G // p.1 ^ 9 = 1 ∧ p.1⁻¹ ≠ p.1 ∧ p.2 ^ 11 = 1 ∧ p.1 * p.2 = p.2 * p.1})) := by
  intro G _ _ _ h
  classical
  have parity (A : Type) [Finite A] (f : A → A) (hf : ∀ x, f (f x) = x) :
      Nat.card A % 2 = Nat.card {x : A // f x = x} % 2 := by
    let := Fintype.ofFinite A
    have hi : f^[2^1] = id := funext hf
    have hx := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hi
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hx
    exact hx
  let A := {p : G × G // p.1 ^ 9 = 1 ∧ p.1⁻¹ ≠ p.1 ∧ p.2 ^ 11 = 1 ∧ p.1 * p.2 = p.2 * p.1}
  let f : A → A := fun p => ⟨(p.val.1⁻¹,p.val.2),
    by simpa only [inv_pow, inv_one] using congrArg Inv.inv p.property.1,
    by rw [inv_inv]; exact Ne.symm p.property.2.1,
    p.property.2.2.1,
    (show Commute p.val.1 p.val.2 from p.property.2.2.2).inv_left.eq⟩
  have hf (p : A) : f p ≠ p := fun he => p.property.2.1 (congrArg (fun q : A => q.val.1) he)
  have hem : IsEmpty {p : A // f p = p} := ⟨fun z => hf z z.property⟩
  have hz : Nat.card {p : A // f p = p} = 0 := by simp
  change Even (Nat.card A)
  rw [Nat.even_iff, parity A f (fun _ => Subtype.ext (Prod.ext (inv_inv _) rfl)), hz]
