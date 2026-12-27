import Mathlib

theorem Conjectures.Bsd.RankOneRegulatorPosApi : ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) = 1 → let h := fun P : E.Point => Filter.atTop.limUnder fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n; let B := Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point); let reg := |(Matrix.of fun i j => (h (B i + B j) - h (B i) - h (B j)) / 2).det|; (∀ P : E.Point, h (2 • P) = 4 * h P) → (∀ P : E.Point, 0 ≤ h P) → (∀ P : E.Point, h P = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ n • P = 0) → ∃ i, reg = h (B i) ∧ 0 < reg ∧ B i ∉ Submodule.torsion ℤ E.Point := by
  intro K _ _ _ E _ _ hr h B reg hdouble hnn hzero
  haveI : Unique (Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))) :=
    hr.symm ▸ (inferInstance : Unique (Fin 1))
  have hnottors : B default ∉ Submodule.torsion ℤ E.Point := by
    intro hi
    have hne : Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) default ≠ 0 :=
      LinearIndependent.ne_zero default
        (Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)).linearIndependent
    have hout : Submodule.Quotient.mk (B default) =
        Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) default :=
      Submodule.Quotient.mk_out _
    have hmk : Submodule.Quotient.mk (B default) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hi
    exact hne (hout.symm.trans hmk)
  have hreg : reg = h (B default) := by
    show |(Matrix.of fun i j => (h (B i + B j) - h (B i) - h (B j)) / 2).det| =
      h (B default)
    rw [Matrix.det_unique]
    simp only [Matrix.of_apply]
    rw [← two_nsmul (B default), hdouble]
    have hentry : (4 * h (B default) - h (B default) - h (B default)) / 2 =
        h (B default) := by ring
    rw [hentry, abs_of_nonneg (hnn _)]
  refine ⟨default, hreg, ?_, hnottors⟩
  rw [hreg]
  refine (hnn _).lt_of_ne (fun h0 => hnottors ?_)
  obtain ⟨n, hn, hnx⟩ := (hzero _).mp h0.symm
  exact ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, hnx⟩
