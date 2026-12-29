import Mathlib

theorem Conjectures.Liuxiv.HopfGeneratorMatrix : (∀ (K A I : Type) [Field K] [CommRing A] [HopfAlgebra K A]
  [Fintype I] [DecidableEq I] (v : I → A) (C : Matrix I I A),
  LinearIndependent K v → Algebra.adjoin K (Set.range v) = ⊤ →
  (∀ j, (Coalgebra.comul (R := K) (v j)) =
    ∑ i, TensorProduct.tmul K (v i) (C i j)) →
  Algebra.adjoin K (Set.range (fun p : I × I => C p.1 p.2)) = ⊤ ∧
  ∀ (R : Type) [CommRing R] [Algebra K R],
    Function.Injective (fun f : A →ₐ[K] R => C.map f) ∧
    ∀ f : A →ₐ[K] R,
      let B := C.map (fun a => f (HopfAlgebra.antipode K a))
      C.map f * B = 1 ∧ B * C.map f = 1) := by
  intro K A I _ _ _ _ _ v C hli hv hΔ
  let rep (j : I) : Coalgebra.Repr K (v j) I :=
    ⟨Finset.univ, v, fun i => C i j, (hΔ j).symm⟩

  -- The left counit recovers the generators from the matrix entries.
  have gen : Algebra.adjoin K (Set.range (fun p : I × I => C p.1 p.2)) = ⊤ := by
    apply top_unique
    rw [← hv]
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    have recover : ∑ i, Coalgebra.counit (R := K) (v i) • C i j = v j :=
      Coalgebra.sum_counit_smul (rep j)
    rw [← recover]
    apply Subalgebra.sum_mem
    intro i _
    apply Subalgebra.smul_mem
    apply Algebra.subset_adjoin
    exact ⟨(i, j), rfl⟩
  refine ⟨gen, ?_⟩
  intro R _ _
  constructor
  · intro f g h
    apply AlgHom.ext_of_adjoin_eq_top gen
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact congrArg (fun M : Matrix I I R => M i j) h

  -- Extend the coordinate functionals to A by splitting the injective linear combination map.
  let L := Finsupp.linearCombination K v
  have inj : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hli
  let d (i : I) : A →ₗ[K] K := (Finsupp.lapply i).comp L.leftInverse
  have dual (i j : I) : d i (v j) = if i = j then 1 else 0 := by
    have hj : L.leftInverse (v j) = Finsupp.single j 1 := by
      simpa only [L, Finsupp.linearCombination_single, one_smul] using
        LinearMap.leftInverse_apply_of_inj inj (Finsupp.single j 1)
    change L.leftInverse (v j) i = _
    simp only [hj, Finsupp.single_apply, @eq_comm I j i]
  have extract {M : Type} [AddCommGroup M] [Module K M] (i : I) (w : I → M) :
      TensorProduct.lid K M ((d i).rTensor M (∑ k, TensorProduct.tmul K (v k) (w k))) = w i := by
    simp [map_sum, dual, ite_smul]

  -- The right counit and coassociativity give the two matrix coalgebra identities.
  have eps (i j : I) : Coalgebra.counit (R := K) (C i j) = if i = j then 1 else 0 := by
    have right : (∑ k, TensorProduct.tmul K (v k) (Coalgebra.counit (R := K) (C k j))) =
        TensorProduct.tmul K (v j) (1 : K) := Coalgebra.sum_tmul_counit_eq (rep j)
    have h := extract i (fun k => Coalgebra.counit (R := K) (C k j))
    rw [right] at h
    simpa [dual] using h.symm
  have delta (i j : I) : Coalgebra.comul (R := K) (C i j) =
      ∑ k, TensorProduct.tmul K (C i k) (C k j) := by
    have h := Coalgebra.coassoc_apply (R := K) (v j)
    simp only [hΔ, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.sum_tmul, TensorProduct.assoc_tmul] at h
    have e := extract i (fun k => Coalgebra.comul (R := K) (C k j))
    rw [← h, Finset.sum_comm] at e
    have g := extract i (fun k => ∑ l, TensorProduct.tmul K (C k l) (C l j))
    simp only [TensorProduct.tmul_sum] at g
    exact e.symm.trans g

  -- Apply the two antipode axioms entrywise, then evaluate in the target algebra.
  let coeff (i j : I) : Coalgebra.Repr K (C i j) I :=
    ⟨Finset.univ, C i, fun k => C k j, (delta i j).symm⟩
  intro f B
  have scalar (i j : I) :
      f (algebraMap K A (Coalgebra.counit (C i j))) = (1 : Matrix I I R) i j := by
    rw [eps, Matrix.one_apply]
    split <;> simp
  constructor
  · ext i j
    have h : ∑ k, C i k * HopfAlgebra.antipode K (C k j) =
        algebraMap K A (Coalgebra.counit (C i j)) :=
      HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (coeff i j)
    rw [Matrix.mul_apply, ← scalar, ← h, map_sum]
    simp only [B, Matrix.map_apply, map_mul]
  · ext i j
    have h : ∑ k, HopfAlgebra.antipode K (C i k) * C k j =
        algebraMap K A (Coalgebra.counit (C i j)) :=
      HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (coeff i j)
    rw [Matrix.mul_apply, ← scalar, ← h, map_sum]
    simp only [B, Matrix.map_apply, map_mul]
