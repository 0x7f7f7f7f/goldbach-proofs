import Mathlib

theorem Conjectures.LanglandsBridges.DanusNegligibleShiftInvertible : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I]
      (A : Matrix I I k),
      (∀ n : ℕ, 0 < n → Matrix.trace (A^n) = 0) →
      A^(Fintype.card I) = 0 ∧
      (∀ c : k, c ≠ 0 → IsUnit (c • (1 : Matrix I I k) + A))) := by
  classical
  intro k I _ _ _ _ A traces
  let V := I → k
  let D : Module.End k V := Matrix.toLinAlgEquiv' A
  have h (j : ℕ) : LinearMap.trace k V (D^(j+1)) = 0 := by
    dsimp only [D]
    rw [← map_pow]
    change LinearMap.trace k (I → k) ((A^(j+1)).toLin') = 0
    rw [Matrix.trace_toLin'_eq]
    exact traces _ (Nat.succ_pos j)
  let P := fun n : ℕ => Submodule.span k {X : Module.End k V | ∃ j : ℕ, n ≤ j ∧ X = D^j}
  have mem (n j : ℕ) (hj : n ≤ j) : D^j ∈ P n :=
    Submodule.subset_span ⟨j,hj,rfl⟩
  have anti : Antitone P := by
    intro i j hij
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    exact mem i l (le_trans hij hl)
  have attain : ∃ r : ℕ, ∃ n : ℕ, 1 ≤ n ∧ Module.finrank k (P n) = r :=
    ⟨_,1,le_rfl,rfl⟩
  obtain ⟨n,hn,hh⟩ := Nat.find_spec attain
  have eq : P (n+n) = P n := by
    apply Submodule.eq_of_le_of_finrank_le (anti (Nat.le_add_right n n))
    rw [hh]
    exact Nat.find_min' attain ⟨n+n,by omega,rfl⟩
  let F := LinearMap.mulRight k (D^n)
  have sub : P (n+n) ≤ (P n).map F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    refine ⟨D^(j-n),mem _ _ (by omega),?_⟩
    change D^(j-n) * D^n = D^j
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have ha : D^n ∈ P (n+n) := by rw [eq];exact mem n n le_rfl
  obtain ⟨E,he,heq⟩ := sub ha
  change E * D^n = D^n at heq
  have flat : P n ≤ LinearMap.ker (LinearMap.mulLeft k E - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change E * D^j - D^j = 0
    rw [show D^j = D^n * D^(j-n) by rw [← pow_add,Nat.add_sub_of_le hj],← mul_assoc,heq,sub_self]
  have idem : IsIdempotentElem E := sub_eq_zero.mp (flat he)
  have zero : P n ≤ LinearMap.ker (LinearMap.trace k V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change LinearMap.trace k V (D^j) = 0
    cases j with
    | zero => omega
    | succ j => exact h j
  have ez : E = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff idem).mp (zero he)
  rw [ez,zero_mul] at heq
  have nil : IsNilpotent D := ⟨n,heq.symm⟩
  have dnil : D^(Fintype.card I) = 0 := by
    have fd : Module.finrank k V = Fintype.card I := by simp [V]
    rw [← fd, ← @Polynomial.aeval_X_pow k, ← nil.charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]
  have zeroA : A^(Fintype.card I) = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_pow,map_zero]
    exact dnil
  refine ⟨zeroA,?_⟩
  intro c hc
  have small : IsNilpotent (c⁻¹ • A) := by
    exact ⟨Fintype.card I,by rw [smul_pow,zeroA,smul_zero]⟩
  have unit : IsUnit (c • (1 : Matrix I I k)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr hc).map _
  have prod := unit.mul small.isUnit_one_add
  rw [smul_mul_assoc,one_mul,smul_add,smul_inv_smul₀ hc] at prod
  exact prod
