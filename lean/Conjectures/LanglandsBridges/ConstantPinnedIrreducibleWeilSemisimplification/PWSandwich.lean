import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWLinear
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormRad

noncomputable section
namespace PW
open Module Module.End
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- With no nonzero eigenvalues the only generalized weight is zero. -/
theorem nil_of_eigen [IsAlgClosed k] [FiniteDimensional k V] (D : End k V)
    (h : ∀ b : k, ∀ v : V, v ≠ 0 → D v = b • v → b = 0) : IsNilpotent D := by
  suffices D.maxGenEigenspace 0 = ⊤ by
    rw [D.maxGenEigenspace_eq_genEigenspace_finrank, D.genEigenspace_zero_nat,
      LinearMap.ker_eq_top] at this
    exact ⟨_, this⟩
  apply top_unique
  rw [← D.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun b => ?_
  by_cases hb : D.maxGenEigenspace b = ⊥
  · exact hb.le.trans bot_le
  rw [D.maxGenEigenspace_eq_genEigenspace_finrank] at hb
  have he : D.HasEigenvalue b := hasEigenvalue_of_hasGenEigenvalue hb
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  rw [h b v hv.2 hv.apply_eq_smul]

/-- On the last nonzero vector of an x-string the operator xy acts, up to a
multiplicity, by the commutator. This rules out every nonzero eigenvalue. -/
theorem nil_product [IsAlgClosed k] [FiniteDimensional k V] (x y : End k V)
    (hn : IsNilpotent x) (hc : IsNilpotent (x*y-y*x))
    (he : Commute x (x*y-y*x)) : IsNilpotent (x*y) := by
  let c := x*y-y*x
  have he' : x*c = c*x := he.eq
  have hp (i : ℕ) : x^i * (x*y) = (x*y + i • c) * x^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hx : x*(x*y) = (x*y+c)*x := by
        calc
          _ = x*c + x*y*x := by dsimp [c]; noncomm_ring
          _ = _ := by rw [he', add_mul, add_comm]
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, mul_add, hx, mul_smul_comm, he',
        ← smul_mul_assoc, ← add_mul, succ_nsmul, add_assoc, add_comm c, mul_assoc (_ + _)]
  apply nil_of_eigen
  intro b v hv h
  obtain ⟨m, hm⟩ := hn
  have hlast : ∃ i : ℕ, (x^i) v ≠ 0 ∧ (x^(i+1)) v = 0 := by
    have hm' : (x^m) v = 0 := by rw [hm, LinearMap.zero_apply]
    clear hm
    induction m with
    | zero => exact (hv (by simpa using hm')).elim
    | succ m ih =>
      by_cases h' : (x^m) v = 0
      · exact ih h'
      · exact ⟨m, h', hm'⟩
  obtain ⟨i, hi, hi'⟩ := hlast
  have hz : x ((x^i) v) = 0 := by rwa [pow_succ', mul_apply_eq_comp] at hi'
  have hxy : (x*y) ((x^i) v) = c ((x^i) v) := by
    rw [show c = x*y-y*x from rfl, LinearMap.sub_apply, mul_apply_eq_comp y x, hz, map_zero,
      sub_zero]
  have hb : ((i+1) • c) ((x^i) v) = b • (x^i) v := by
    have hx := congrArg (fun a : End k V => a v) (hp i)
    rw [mul_apply_eq_comp, h, map_smul, mul_apply_eq_comp, LinearMap.add_apply, hxy] at hx
    rw [succ_nsmul, LinearMap.add_apply, add_comm, hx]
  have hc' : IsNilpotent ((i+1) • c) := by
    rw [← Nat.cast_smul_eq_nsmul k]
    exact hc.smul _
  have hval : ((i+1) • c).HasEigenvalue b :=
    hasEigenvalue_of_hasEigenvector (show ((i+1) • c).HasEigenvector b ((x^i) v) from
      ⟨mem_eigenspace_iff.mpr hb, hi⟩)
  exact (hval.isNilpotent_of_isNilpotent hc').eq_zero

end PW
