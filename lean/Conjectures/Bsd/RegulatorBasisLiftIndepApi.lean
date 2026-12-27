import Mathlib
open scoped Classical

/-- Torsion-independence of the lifted regulator basis, for the BSD
entrances.  The entrance regulator is `|det (neronTateMatrix
(Quotient.out ∘ Module.finBasis ℤ (W.Point ⧸ torsion)))|`, so its
Gram family is the `Quotient.out` lift of `finBasis` of the torsion
quotient.  This lemma proves that family is independent modulo
torsion: if a nonzero integer multiple of an integral combination of
the lifts vanishes, every coefficient vanishes.  The proof pushes the
relation through the quotient map `Submodule.mkQ`, where the lifts
become the basis vectors themselves, and reads off the coefficients
from linear independence of the basis.  Combined with the Gram
determinant nonvanishing for torsion-independent families, this gives
the entrance regulator nonzero; BSD itself is not claimed.
Self-proved; no analytic input. -/
theorem Conjectures.Bsd.RegulatorBasisLiftIndepApi : ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve.Affine K) [W.IsElliptic] [Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)], ∀ n : Fin (Module.finrank ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)) → ℤ, (∃ t : ℤ, t ≠ 0 ∧ t • ∑ i, n i • Quotient.out ((Module.finBasis ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)) i) = 0) → ∀ i, n i = 0 := by
  intro K _ _ _ W _ _ n hn
  obtain ⟨t, ht, hsum⟩ := hn
  set b := Module.finBasis ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point) with hb
  set φ := Submodule.mkQ (Submodule.torsion ℤ W.Point) with hφdef
  have hφ : ∀ i, φ (Quotient.out (b i)) = b i := by
    intro i
    simp [hφdef, Submodule.mkQ_apply]
  have hzero : ∑ i, (t * n i) • b i = 0 := by
    have h1 := congrArg φ hsum
    rw [map_zero, map_smul, map_sum, Finset.smul_sum] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hφ i, smul_smul]
  have hli := linearIndependent_iff'.mp b.linearIndependent
  intro i
  have hi := hli Finset.univ (fun i => t * n i) hzero i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hi).resolve_left ht
