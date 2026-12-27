import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctNinthThirteenthCubeFirstTripleOdd1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2 = p.1 ^ 3 * p.2.1}) ∧ 1 ≤ Nat.card {p : G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2 = p.1 ^ 3 * p.2.1}) := by
  classical
  intro G _ _ _ _
  let A := {p : G × G × G // p.1 ^ 9 = 1 ∧ p.2.1 ^ 13 = 1 ∧ p.2.2 = p.1 ^ 3 * p.2.1}
  let f : A → A := fun x => ⟨(x.val.1⁻¹,x.val.2.1⁻¹,(x.val.1⁻¹)^3*x.val.2.1⁻¹),
    by dsimp only; exact ⟨by rw [inv_pow,x.property.1,inv_one],
        by rw [inv_pow,x.property.2.1,inv_one], rfl⟩⟩
  have hf : f^[2 ^ 1] = id := by
    funext x
    change f (f x) = x
    apply Subtype.ext
    exact Prod.ext (inv_inv _) (Prod.ext (inv_inv _) (by dsimp [f]; rw [inv_inv,inv_inv,x.property.2.2]))
  let e : A := ⟨(1,1,1),by simp⟩
  have he : f e = e := by apply Subtype.ext; simp [f,e]
  have fix1 (g : G) (n : ℕ) (h : g^(2*n+1)=1) (hi : g⁻¹=g) : g=1 := by
    have h2 : g ^ 2 = 1 := by
      rw [sq]
      exact (congrArg (fun x => x*g) hi).symm.trans (inv_mul_cancel g)
    simpa [pow_succ,pow_mul,h2] using h
  have eq (x : A) (hx : f x = x) : x=e := by
    apply Subtype.ext
    have h1 := fix1 x.val.1 4 x.property.1 (congrArg (fun z : A => z.val.1) hx)
    have h2 := fix1 x.val.2.1 6 x.property.2.1 (congrArg (fun z : A => z.val.2.1) hx)
    exact Prod.ext h1 (Prod.ext h2 (by dsimp [e]; rw [x.property.2.2,h1,h2]; simp))
  let _ : Unique (Function.fixedPoints f) :=
    ⟨⟨⟨e,he⟩⟩, fun x => Subtype.ext (eq x.val x.property)⟩
  have h := Equiv.Perm.card_fixedPoints_modEq (p:=2) (n:=1) hf
  have hcard : Fintype.card (Function.fixedPoints f) = 1 := Fintype.card_unique
  rw [hcard, Nat.ModEq] at h
  change Odd (Nat.card A) ∧ 1 ≤ Nat.card A
  rw [Nat.card_eq_fintype_card,Nat.odd_iff]
  omega