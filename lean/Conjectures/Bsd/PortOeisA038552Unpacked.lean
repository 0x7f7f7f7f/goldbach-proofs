import Mathlib

theorem Conjectures.Bsd.PortOeisA038552Unpacked : (by
  classical
  exact
    (let HasClassNumber (k n : ℕ) : Prop :=
      ∃ (h : Irreducible (Polynomial.X ^ 2 + Polynomial.C (k : ℚ))),
      haveI := Fact.mk h
      NumberField.classNumber (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (k : ℚ))) = n
    let IsA038552 (n k : ℕ) : Prop :=
      MaximalFor (fun m => Squarefree m ∧ HasClassNumber m n) id k
    let IsFundamentalDiscr := fun D : ℤ => (4 ∣ D ∧ ¬ D / 4 ≡ 1 [ZMOD 4] ∧ Squarefree (D / 4)) ∨ (D ≠ 1 ∧ D ≡ 1 [ZMOD 4] ∧ Squarefree D)
    let classNumberOfDiscriminant (d : ℤ) : ℕ :=
  
      if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
        haveI := Fact.mk h
        NumberField.classNumber (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
      else 0
    let IsLargestNegFundDiscrForClassNumber {n : ℕ} (absD : ℕ) : Prop :=
      IsGreatest {m : ℕ | IsFundamentalDiscr (-m : ℤ) ∧ classNumberOfDiscriminant (-m : ℤ) = n}
        absD
    ∀ (n k : ℕ) (h : IsA038552 n k), IsLargestNegFundDiscrForClassNumber (n := n) k) →
    (let HasClassNumber (k n : ℕ) : Prop :=
      ∃ (h : Irreducible (Polynomial.X ^ 2 + Polynomial.C (k : ℚ))),
      haveI := Fact.mk h
      NumberField.classNumber (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (k : ℚ))) = n
    let IsA038552 (n k : ℕ) : Prop :=
      MaximalFor (fun m => Squarefree m ∧ HasClassNumber m n) id k
    let IsFundamentalDiscr := fun D : ℤ => (4 ∣ D ∧ ¬ D / 4 ≡ 1 [ZMOD 4] ∧ Squarefree (D / 4)) ∨ (D ≠ 1 ∧ D ≡ 1 [ZMOD 4] ∧ Squarefree D)
    let classNumberOfDiscriminant (d : ℤ) : ℕ :=
  
      if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
        haveI := Fact.mk h
        NumberField.classNumber (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
      else 0
    let IsLargestNegFundDiscrForClassNumber {n : ℕ} (absD : ℕ) : Prop :=
      IsGreatest {m : ℕ | IsFundamentalDiscr (-m : ℤ) ∧ classNumberOfDiscriminant (-m : ℤ) = n}
        absD
    ∀ (n k : ℕ) (h : IsA038552 n k),
      Squarefree k ∧ HasClassNumber k n ∧
      IsLargestNegFundDiscrForClassNumber (n := n) k)) := by
  intro h
  refine fun n k hk => ?_
  exact ⟨hk.1.1, hk.1.2, h n k hk⟩
