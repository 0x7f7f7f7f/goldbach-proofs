import Mathlib

theorem Conjectures.Liuxiv.LowerFiniteTriangular : (∀ (P R : Type) [PartialOrder P] [CommRing R]
  (T : (P →₀ R) →ₗ[R] (P →₀ R)) (c : P → Rˣ),
  (∀ x : P, (Set.Iic x).Finite) →
  (∀ x, T (Finsupp.single x 1) x = (c x : R)) →
  (∀ x y, ¬ y ≤ x → T (Finsupp.single x 1) y = 0) →
  ∃ e : (P →₀ R) ≃ₗ[R] (P →₀ R), e.toLinearMap = T ∧
    ∀ x, e.symm (Finsupp.single x 1) x = (↑(c x)⁻¹ : R) ∧
      ∀ y, ¬ y ≤ x → e.symm (Finsupp.single x 1) y = 0) := by
  intro P R _ _ T c hfin hd ht
  have expand (u : P →₀ R) :
      (∑ i ∈ u.support, u i • Finsupp.single i (1 : R)) = u := by
    simp only [Finsupp.smul_single_one]
    exact Finsupp.sum_single u

  -- At a coordinate with no support strictly above it, only the diagonal contributes.
  have diagonal (u : P →₀ R) (j : P)
      (top : ∀ ⦃i⦄, i ∈ u.support → j ≤ i → i ≤ j) :
      T u j = u j * (c j : R) := by
    calc
      T u j = T (∑ i ∈ u.support, u i • Finsupp.single i 1) j :=
        congrArg (fun w => T w j) (expand u).symm
      _ = ∑ i ∈ u.support, u i * T (Finsupp.single i 1) j := by
        rw [map_sum, Finsupp.finsetSum_apply]
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      _ = u j * (c j : R) := by
        rw [Finset.sum_eq_single j, hd]
        · intro i hi hne
          rw [ht i j (fun h => hne (le_antisymm (top hi h) h)), mul_zero]
        · intro h
          rw [Finsupp.notMem_support_iff.mp h, zero_mul]
  have detect (u : P →₀ R) (i : P) (hi : i ∈ u.support) :
      ∃ j, i ≤ j ∧ T u j ≠ 0 := by
    obtain ⟨j, hij, hj⟩ := u.support.exists_le_maximal hi
    refine ⟨j, hij, ?_⟩
    rw [diagonal u j hj.2, ne_eq, Units.mul_left_eq_zero]
    exact Finsupp.mem_support_iff.mp hj.1
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    ext i
    apply Finsupp.notMem_support_iff.mp
    intro hi
    obtain ⟨j, _, hj⟩ := detect u i hi
    exact hj (by rw [hu]; rfl)

  -- Lower finiteness gives well-founded induction by the size of the principal ideal.
  have rank : StrictMono (fun x : P => (Set.Iic x).ncard) :=
    fun _ y h => Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.mpr h) (hfin y)
  let _ : WellFoundedLT P := rank.wellFoundedLT
  have assemble (u : P →₀ R)
      (h : ∀ i ∈ u.support, Finsupp.single i 1 ∈ LinearMap.range T) :
      u ∈ LinearMap.range T := by
    rw [← expand u]
    exact T.range.sum_mem fun i hi => T.range.smul_mem _ (h i hi)
  have basis (x : P) : Finsupp.single x 1 ∈ LinearMap.range T := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      let v := (↑(c x)⁻¹ : R) • T (Finsupp.single x 1)
      have hv : v ∈ LinearMap.range T := T.range.smul_mem _ (T.mem_range_self _)
      have lower : Finsupp.single x (1 : R) - v ∈ LinearMap.range T := by
        apply assemble
        intro y hy
        apply ih y
        by_contra h
        apply Finsupp.mem_support_iff.mp hy
        by_cases he : y = x
        · subst y
          simp [v, hd]
        · have hn : ¬ y ≤ x := fun hle => h (lt_of_le_of_ne hle he)
          simp [v, ht x y hn, Finsupp.single_eq_of_ne he]
      simpa only [sub_add_cancel] using T.range.add_mem lower hv
  have surj : Function.Surjective T := fun u => assemble u (fun i _ => basis i)

  -- Detection bounds every preimage of a basis vector by its index.
  let e := LinearEquiv.ofBijective T ⟨inj, surj⟩
  refine ⟨e, rfl, ?_⟩
  intro x
  let u := e.symm (Finsupp.single x 1)
  have hu : T u = Finsupp.single x 1 := e.apply_symm_apply _
  have below : ∀ ⦃y⦄, y ∈ u.support → y ≤ x := by
    intro y hy
    obtain ⟨j, hj, hn⟩ := detect u y hy
    rw [hu] at hn
    have he : j = x := by_contra fun h => hn (Finsupp.single_eq_of_ne h)
    exact he ▸ hj
  constructor
  · apply Units.eq_inv_of_mul_eq_one_right
    rw [← diagonal u x (fun {_} hi _ => below hi), hu, Finsupp.single_eq_same]
  · intro y hy
    exact Finsupp.notMem_support_iff.mp (fun h => hy (below h))
