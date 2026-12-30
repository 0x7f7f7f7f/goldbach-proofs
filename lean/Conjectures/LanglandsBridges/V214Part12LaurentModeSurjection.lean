import Mathlib

theorem Conjectures.LanglandsBridges.V214Part12LaurentModeSurjection : (by
  classical
  exact
    ∀ (n : ℕ) (I : Type) (c : I → LaurentSeries ℂ)
      (u : Fin n → I → LaurentSeries ℂ)
      (A : Type) [CommRing A] [Algebra ℂ A]
      (π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A),
      Function.Surjective π →
      (∀ x : Fin n → ℂ, (∀ i, ∑ j, x j • u j i = 0) → x = 0) →
      let mode := fun p : I × ℤ =>
        π (MvPolynomial.C ((c p.1).coeff p.2) +
          ∑ j, MvPolynomial.C ((u j p.1).coeff p.2) * MvPolynomial.X j)
      ∃ S : Finset (I × ℤ), S.card = n ∧
        Algebra.adjoin ℂ (mode '' (S : Set (I × ℤ))) = ⊤ ∧
        ∀ (Z : Type) [Ring Z] [Algebra ℂ Z] (f g : A →ₐ[ℂ] Z),
          (∀ p ∈ S, f (mode p) = g (mode p)) → f = g) := by
  classical
  intro n I c u A _ _ π hπ hx mode
  let r : I × ℤ → (Fin n → ℂ) := fun p j => (u j p.1).coeff p.2
  have hspan : Submodule.span ℂ (Set.range r) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hfx : ∀ w : Fin n → ℂ, f w = ∑ j, f (Pi.single j 1) * w j := by
      intro w
      conv_lhs => rw [pi_eq_sum_univ' w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have h0 := hx (fun j => f (Pi.single j 1)) (fun i => by
      refine HahnSeries.ext (funext fun m => ?_)
      rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero]
      have h1 : f (r (i, m)) = 0 := hf (Submodule.subset_span ⟨(i, m), rfl⟩)
      rw [hfx] at h1
      exact h1)
    refine hf0 (LinearMap.ext fun w => ?_)
    rw [hfx, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [show f (Pi.single j 1) = 0 from congrFun h0 j, zero_mul]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ r
  rw [hspan] at hsp
  haveI : Finite κ := hli.finite
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)
    rw [← this, Module.finrank_fin_fun]
  let S : Finset (I × ℤ) := Finset.univ.image a
  have hadj : Algebra.adjoin ℂ (mode '' (S : Set (I × ℤ))) = ⊤ := by
    set T := Algebra.adjoin ℂ (mode '' (S : Set (I × ℤ))) with hT
    let Λ : (Fin n → ℂ) →ₗ[ℂ] A := ∑ j, (LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ).smulRight (π (MvPolynomial.X j))
    have hΛ : ∀ w, Λ w = ∑ j, w j • π (MvPolynomial.X j) := fun w => by
      rw [LinearMap.sum_apply]
      rfl
    have hmode : ∀ p, mode p = algebraMap ℂ A ((c p.1).coeff p.2) + Λ (r p) := by
      intro p
      change π _ = _
      rw [map_add, map_sum, hΛ]
      congr 1
      · exact π.commutes _
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, Algebra.smul_def]
        congr 1
        exact π.commutes _
    have hle : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ (Subalgebra.toSubmodule T).comap Λ := by
      rw [← hsp, Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      change Λ (r (a q)) ∈ T
      have h1 : mode (a q) ∈ T := Algebra.subset_adjoin ⟨a q, Finset.mem_coe.2 (Finset.mem_image_of_mem a (Finset.mem_univ q)), rfl⟩
      have h2 : Λ (r (a q)) = mode (a q) - algebraMap ℂ A ((c (a q).1).coeff (a q).2) := by
        rw [hmode, add_sub_cancel_left]
      rw [h2]
      exact T.sub_mem h1 (T.algebraMap_mem _)
    have hX : ∀ j, π (MvPolynomial.X j) ∈ T := by
      intro j
      have h1 : Λ (Pi.single j 1) ∈ T := hle (x := Pi.single j 1) Submodule.mem_top
      rw [hΛ, Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (fun h => absurd (Finset.mem_univ j) h),
        Pi.single_eq_same, one_smul] at h1
      exact h1
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨q, rfl⟩ := hπ z
    induction q using MvPolynomial.induction_on with
    | C b => exact (π.commutes b).symm ▸ T.algebraMap_mem b
    | add p q hp hq => rw [map_add]; exact T.toSubmodule.add_mem (hp trivial) (hq trivial)
    | mul_X p j hp => rw [map_mul]; exact T.mul_mem (hp trivial) (hX j)
  refine ⟨S, ?_, hadj, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hcard]
  · intro Z _ _ f g hfg
    refine AlgHom.ext_of_adjoin_eq_top hadj ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hfg p (Finset.mem_coe.1 hp)
