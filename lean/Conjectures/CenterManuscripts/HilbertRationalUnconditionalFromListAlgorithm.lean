import Mathlib

theorem Conjectures.CenterManuscripts.HilbertRationalUnconditionalFromListAlgorithm : (∃ a : List (ℤ × ℕ × ℕ) → Option (List (ℚ × ℚ)), Computable a ∧ ∀ l, (a l = none ↔ {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] ((l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum) = 0}.Infinite) ∧ (∀ v, a l = some v → v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] ((l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum) = 0}))) → ((∃ a : List (ℤ × ℕ × ℕ) → Option (List (ℚ × ℚ)), Computable a ∧ ∀ l, (a l = none ↔ {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] ((l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum) = 0}.Infinite) ∧ (∀ v, a l = some v → v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] ((l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum) = 0}))) ∧ (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, (b l = true ↔ {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] ((l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum) = 0}.Nonempty))) := by
  rintro ⟨a, ha, h⟩
  refine ⟨⟨a, ha, h⟩, fun l => decide (1 ≤ ((a l).map List.length).getD 1), ?_, ?_⟩
  · have hmap : Computable (fun l => (a l).map List.length) :=
      Computable.option_map ha (Computable.list_length.comp Computable.snd)
    have hget : Computable (fun l => ((a l).map List.length).getD 1) :=
      Computable.option_getD hmap (Computable.const 1)
    exact ((Primrec.nat_le.comp (Primrec.const 1) Primrec.id).decide.to_comp).comp hget
  · intro l
    cases hal : a l with
    | none =>
      simp only [hal, Option.map_none, Option.getD_none]
      simp only [le_refl, decide_true, true_iff]
      exact ((h l).1.mp hal).nonempty
    | some v =>
      obtain ⟨-, hv⟩ := (h l).2 v hal
      cases v with
      | nil =>
        simp only [hal, Option.map_some, Option.getD_some, List.length_nil]
        constructor
        · intro hcon
          exact absurd hcon (by decide)
        · intro hne
          obtain ⟨u, hu⟩ := hne
          exact absurd ((hv u).mpr hu) (by simp)
      | cons u v' =>
        simp only [hal, Option.map_some, Option.getD_some, List.length_cons,
          Nat.succ_le_succ_iff, Nat.zero_le, decide_true, true_iff]
        exact ⟨u, (hv u).mp (by simp)⟩
