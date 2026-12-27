import Mathlib

theorem Conjectures.Bsd.RankZeroRegulatorDenominatorApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], Module.finrank ℤ E.Point = 0 → let h := fun P : E.Point => Filter.atTop.limUnder fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n; let B := Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point); let reg := |(Matrix.of fun i j => (h (B i + B j) - h (B i) - h (B j)) / 2).det|; reg = 1 ∧ 0 < Real.sqrt |(NumberField.discr K : ℝ)| ∧ Finite (AddCommGroup.torsion E.Point) ∧ 0 < (Nat.card (AddCommGroup.torsion E.Point) : ℝ) := by
  intro K _ _ _ E _ _ hrank
  have hq : Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = 0 := by
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ E.Point)
    omega
  haveI : IsEmpty (Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))) := by
    rw [hq]
    exact ⟨fun i => (Nat.not_lt_zero _ i.2).elim⟩
  have hfin : Finite (AddCommGroup.torsion E.Point) := by
    haveI : Module.Finite ℤ (AddCommGroup.torsion E.Point) :=
      Module.Finite.iff_fg.mpr
        (IsNoetherian.noetherian (AddCommGroup.torsion E.Point).toIntSubmodule)
    apply Module.finite_of_fg_torsion
    intro x
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hn.ne')⟩, ?_⟩
    apply Subtype.ext
    show ((n : ℤ) • x : E.Point) = 0
    simp [hnx]
  refine ⟨?_, ?_, hfin, ?_⟩
  · show |(Matrix.of fun i j => (((fun P : E.Point => Filter.atTop.limUnder
        fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n)
        ((Quotient.out ∘ Module.finBasis ℤ
          (E.Point ⧸ Submodule.torsion ℤ E.Point)) i +
        (Quotient.out ∘ Module.finBasis ℤ
          (E.Point ⧸ Submodule.torsion ℤ E.Point)) j) -
        (fun P : E.Point => Filter.atTop.limUnder
        fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n)
        ((Quotient.out ∘ Module.finBasis ℤ
          (E.Point ⧸ Submodule.torsion ℤ E.Point)) i) -
        (fun P : E.Point => Filter.atTop.limUnder
        fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n)
        ((Quotient.out ∘ Module.finBasis ℤ
          (E.Point ⧸ Submodule.torsion ℤ E.Point)) j)) / 2)).det| = 1
    rw [Matrix.det_isEmpty, abs_one]
  · exact Real.sqrt_pos.mpr (abs_pos.mpr (by
      exact_mod_cast NumberField.discr_ne_zero K))
  · haveI := hfin
    exact_mod_cast Nat.card_pos
