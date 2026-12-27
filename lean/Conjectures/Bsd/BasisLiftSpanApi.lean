import Mathlib
open scoped Classical

theorem Conjectures.Bsd.BasisLiftSpanApi : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point], let B := Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point); (∀ P : E.Point, ∃ c : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → ℤ, P - ∑ i, c i • B i ∈ Submodule.torsion ℤ E.Point) ∧ (∀ c : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → ℤ, ∑ i, c i • B i ∈ Submodule.torsion ℤ E.Point → c = 0) ∧ (∀ (P : E.Point) (c d : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → ℤ), P - ∑ i, c i • B i ∈ Submodule.torsion ℤ E.Point → P - ∑ i, d i • B i ∈ Submodule.torsion ℤ E.Point → c = d) := by
  intro K _ _ _ E _ _
  intro B
  set b := Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point) with hb
  have hmk : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (B i) = b i := by
    intro i
    simp [Submodule.mkQ_apply, B, b]
  have hindep : ∀ c : Fin (Module.finrank ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) → ℤ,
      ∑ i, c i • B i ∈ Submodule.torsion ℤ E.Point → c = 0 := by
    intro c hc
    have h0 : (Submodule.torsion ℤ E.Point).mkQ (∑ i, c i • B i) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hc
    rw [map_sum] at h0
    have hquot : (∑ i, c i • b i) = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, hmk i]
    funext j
    have hcoord := congrArg (b.coord j) hquot
    simp [map_sum] at hcoord
    simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hcoord
    simpa [Finset.sum_ite_eq'] using hcoord
  refine ⟨?_, hindep, ?_⟩
  · intro P
    refine ⟨fun i => b.repr ((Submodule.torsion ℤ E.Point).mkQ P) i, ?_⟩
    have hsum : (∑ i, b.repr ((Submodule.torsion ℤ E.Point).mkQ P) i • b i)
        = (Submodule.torsion ℤ E.Point).mkQ P := b.sum_repr _
    have h0 : (Submodule.torsion ℤ E.Point).mkQ
        (P - ∑ i, b.repr ((Submodule.torsion ℤ E.Point).mkQ P) i • B i) = 0 := by
      have hmkP : (Submodule.torsion ℤ E.Point).mkQ
          (∑ i, b.repr ((Submodule.torsion ℤ E.Point).mkQ P) i • B i)
          = (Submodule.torsion ℤ E.Point).mkQ P := by
        calc (Submodule.torsion ℤ E.Point).mkQ
              (∑ i, b.repr ((Submodule.torsion ℤ E.Point).mkQ P) i • B i)
            = ∑ i, b.repr ((Submodule.torsion ℤ E.Point).mkQ P) i • b i := by
              rw [map_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [map_smul, hmk i]
          _ = (Submodule.torsion ℤ E.Point).mkQ P := hsum
      rw [map_sub, hmkP, sub_self]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  · intro P c d hc hd
    have hmem : (∑ i, (c i - d i) • B i) ∈ Submodule.torsion ℤ E.Point := by
      have heq : (∑ i, (c i - d i) • B i)
          = (P - ∑ i, d i • B i) - (P - ∑ i, c i • B i) := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        abel
      rw [heq]
      exact sub_mem hd hc
    have hcd := hindep (fun i => c i - d i) hmem
    funext j
    have hj := congrFun hcd j
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hj
    exact hj
