import Mathlib

namespace CartanLeviAux

open Finset

private lemma det_eq_sum_row {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin n, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

private lemma det_submatrix_perm_left {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (τ : Equiv.Perm (Fin n)) :
    (M.submatrix τ id).det = ((Equiv.Perm.sign τ : ℤ) : R) * M.det := by
  rw [det_eq_sum_row, det_eq_sum_row, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
  simp only [Matrix.submatrix_apply, id_eq]
  change ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin n, M (τ i) (σ i) =
    ((Equiv.Perm.sign τ : ℤ) : R) * (((Equiv.Perm.sign (σ * τ⁻¹) : ℤ) : R) *
      ∏ i : Fin n, M i ((σ * τ⁻¹) i))
  have hprod : ∏ i : Fin n, M (τ i) (σ i) = ∏ j : Fin n, M j ((σ * τ⁻¹) j) := by
    refine Fintype.prod_equiv τ _ _ fun i => ?_
    simp [Equiv.Perm.mul_apply]
  rw [hprod, ← mul_assoc]
  congr 1
  have hsign : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign (σ * τ⁻¹) : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
    rw [map_mul, map_inv, Units.val_mul]
    have hinv : (Equiv.Perm.sign τ⁻¹ : ℤ) = (Equiv.Perm.sign τ : ℤ) := by
      simp [Equiv.Perm.sign_inv]
    have hsq : ((Equiv.Perm.sign τ : ℤ)) * ((Equiv.Perm.sign τ : ℤ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [map_inv] at hinv
    calc (Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign σ : ℤ) * ((Equiv.Perm.sign τ)⁻¹ : ℤˣ))
        = (Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) := by
            rw [hinv]
      _ = ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) * (Equiv.Perm.sign σ : ℤ) := by ring
      _ = (Equiv.Perm.sign σ : ℤ) := by rw [hsq, one_mul]
  rw [← Int.cast_mul, hsign]

private lemma cauchy_binet {R : Type*} [CommRing R] (n m : ℕ)
    (U : Matrix (Fin n) (Fin m) R) (V : Matrix (Fin m) (Fin n) R) :
    (U * V).det =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
        if hs : s.card = n then
          (U.submatrix id (s.orderEmbOfFin hs)).det *
            (V.submatrix (s.orderEmbOfFin hs) id).det
        else 0 := by
  classical
  have hexpand : (U * V).det =
      ∑ f : Fin n → Fin m, (∏ i : Fin n, U i (f i)) * (V.submatrix f id).det := by
    rw [det_eq_sum_row]
    have hprod : ∀ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n, (U * V) i (σ i) =
          ∑ f : Fin n → Fin m, (∏ i : Fin n, U i (f i)) * (∏ i : Fin n, V (f i) (σ i)) := fun σ => by
      simp only [Matrix.mul_apply]
      rw [Fintype.prod_sum (fun i k => U i k * V k (σ i))]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [det_eq_sum_row, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.submatrix_apply, id_eq]
    ring
  rw [hexpand]
  let S_inj : Finset (Fin n → Fin m) := Finset.univ.filter Function.Injective
  have hfilt : ∑ f : Fin n → Fin m, (∏ i : Fin n, U i (f i)) * (V.submatrix f id).det =
      ∑ f ∈ S_inj, (∏ i : Fin n, U i (f i)) * (V.submatrix f id).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnot => ?_
    have hni : ¬ Function.Injective f := by
      simpa [S_inj] using hnot
    unfold Function.Injective at hni
    push_neg at hni
    obtain ⟨i, j, hfij, hne⟩ := hni
    have hdet0 : (V.submatrix f id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext c; simp [hfij])
    rw [hdet0, mul_zero]
  rw [hfilt]
  have hmaps : ∀ f ∈ S_inj,
      (Finset.univ.image f) ∈ (Finset.univ : Finset (Fin m)).powersetCard n := fun f hf => by
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs_mem => ?_
  have hs : s.card = n := (Finset.mem_powersetCard.mp hs_mem).2
  rw [dif_pos hs]
  let e : Fin n ↪o Fin m := s.orderEmbOfFin hs
  have hbij : ∑ f ∈ S_inj.filter (fun f => Finset.univ.image f = s),
        (∏ i : Fin n, U i (f i)) * (V.submatrix f id).det =
      ∑ τ : Equiv.Perm (Fin n),
        (∏ i : Fin n, U i (e (τ i))) * (V.submatrix (fun i => e (τ i)) id).det := by
    symm
    refine Finset.sum_bij (fun τ _ => fun i => e (τ i)) ?_ ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.comp τ.injective⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact s.orderEmbOfFin_mem hs (τ i)
      · intro hx
        have hrange : Set.range e = (s : Set (Fin m)) := s.range_orderEmbOfFin hs
        have hx' : x ∈ Set.range e := hrange.symm ▸ hx
        obtain ⟨j, rfl⟩ := hx'
        exact ⟨τ⁻¹ j, by simp⟩
    · intro τ₁ _ τ₂ _ h
      exact Equiv.ext fun i => e.injective (congr_fun h i)
    · intro f hf
      have hf_inj : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hf_img : Finset.univ.image f = s := (Finset.mem_filter.mp hf).2
      have hrange : Set.range e = (s : Set (Fin m)) := s.range_orderEmbOfFin hs
      have hpre : ∀ i : Fin n, ∃ j : Fin n, e j = f i := fun i => by
        have hmem : f i ∈ (s : Set (Fin m)) := by
          rw [← hf_img]
          exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        have hmem' : f i ∈ Set.range e := hrange.symm ▸ hmem
        exact hmem'
      choose g hg using hpre
      have hg_inj : Function.Injective g := fun i₁ i₂ h => by
        apply hf_inj
        rw [← hg i₁, ← hg i₂, h]
      let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      funext i
      exact hg i
    · intro _ _; rfl
  rw [hbij]
  have hsub_perm : ∀ τ : Equiv.Perm (Fin n),
      (V.submatrix (fun i => e (τ i)) id).det =
        ((Equiv.Perm.sign τ : ℤ) : R) * (V.submatrix e id).det := fun τ => by
    have hcomp : V.submatrix (fun i => e (τ i)) id = (V.submatrix e id).submatrix τ id := rfl
    rw [hcomp, det_submatrix_perm_left]
  simp_rw [hsub_perm]
  rw [det_eq_sum_row (U.submatrix id e), Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.submatrix_apply, id_eq]
  ring

end CartanLeviAux

theorem Conjectures.LanglandsBridges.CartanLeviRadical : (by
  classical
  exact
    ∀ (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
      (n m : ℕ) (U : Matrix (Fin n) (Fin m) ℤ)
      (V : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) K)
      (c : Fin n → K),
      (p : ℤ) ∣ (U * V).det →
      ¬ ((p : ℤ) ^ 2 ∣ (U * V).det) →
      (∀ i, c i ≠ 0) →
      let u := U.map (fun z => (z : K))
      let v := V.map (fun z => (z : K))
      Matrix.transpose v * B = Matrix.diagonal c * u →
        Function.Injective v.mulVec ∧
        ∃ x : Fin n → K,
          let z := v.mulVec x
          z ≠ 0 ∧ u.mulVec z = 0 ∧
          ∀ h : Fin m → K, u.mulVec h = 0 →
            (∑ j : Fin m, z j * (B.mulVec h) j) = 0) := by
  classical
  intro K _ p _ _ n m U V B c hp_dvd hp2_ndvd hc u v hvB
  have hcast_zero : ∀ z : ℤ, (z : K) = 0 → (p : ℤ) ∣ z := fun z hz => by
    rwa [CharP.intCast_eq_zero_iff K p z] at hz
  have hv_inj : Function.Injective v.mulVec := by
    by_contra hnot
    have hker : ∃ x : Fin n → K, x ≠ 0 ∧ v.mulVec x = 0 := by
      unfold Function.Injective at hnot
      push_neg at hnot
      obtain ⟨x₁, x₂, hxeq, hne⟩ := hnot
      refine ⟨x₁ - x₂, sub_ne_zero.mpr hne, ?_⟩
      rw [Matrix.mulVec_sub, hxeq, sub_self]
    obtain ⟨x, hx_ne, hvx⟩ := hker
    have hxvT : Matrix.vecMul x v.transpose = 0 := by
      rw [Matrix.vecMul_transpose, hvx]
    have hxu : Matrix.vecMul (fun i => x i * c i) u = 0 := by
      have h1 : Matrix.vecMul x (v.transpose * B) = 0 := by
        rw [← Matrix.vecMul_vecMul, hxvT, Matrix.zero_vecMul]
      rw [hvB, ← Matrix.vecMul_vecMul] at h1
      have hdiag : Matrix.vecMul x (Matrix.diagonal c) = fun i => x i * c i := by
        ext i
        simp [Matrix.vecMul_diagonal]
      rwa [hdiag] at h1
    let w : Fin n → K := fun i => x i * c i
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hx_ne
      ext i
      have hwi := congr_fun hw0 i
      exact (mul_eq_zero.mp hwi).resolve_right (hc i)
    have hp2_dvd : (p : ℤ) ^ 2 ∣ (U * V).det := by
      rw [CartanLeviAux.cauchy_binet n m U V]
      refine Finset.dvd_sum fun s hs_mem => ?_
      have hs : s.card = n := (Finset.mem_powersetCard.mp hs_mem).2
      rw [dif_pos hs]
      let e : Fin n ↪o Fin m := s.orderEmbOfFin hs
      have hUdvd : (p : ℤ) ∣ (U.submatrix id e).det := by
        apply hcast_zero
        have hmap : ((U.submatrix id e).det : K) = (u.submatrix id e).det := by
          have hsub : (Int.castRingHom K).mapMatrix (U.submatrix id e) = u.submatrix id e := rfl
          rw [← hsub]
          exact RingHom.map_det (Int.castRingHom K) (U.submatrix id e)
        rw [hmap, ← Matrix.det_transpose]
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        refine ⟨w, hw_ne, ?_⟩
        ext j
        have hj := congr_fun hxu (e j)
        simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
          Matrix.submatrix_apply, mul_comm, w] using hj
      have hVdvd : (p : ℤ) ∣ (V.submatrix e id).det := by
        apply hcast_zero
        have hmap : ((V.submatrix e id).det : K) = (v.submatrix e id).det := by
          have hsub : (Int.castRingHom K).mapMatrix (V.submatrix e id) = v.submatrix e id := rfl
          rw [← hsub]
          exact RingHom.map_det (Int.castRingHom K) (V.submatrix e id)
        rw [hmap]
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        refine ⟨x, hx_ne, ?_⟩
        ext i
        have hi := congr_fun hvx (e i)
        simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hi
      rw [sq]
      exact mul_dvd_mul hUdvd hVdvd
    exact hp2_ndvd hp2_dvd
  refine ⟨hv_inj, ?_⟩
  have huv_det : (u * v).det = 0 := by
    have hmap : ((U * V).det : K) = (u * v).det := by
      have h := RingHom.map_det (Int.castRingHom K) (U * V)
      have hmul : (Int.castRingHom K).mapMatrix (U * V) = u * v := by
        ext i j
        simp [u, v, Matrix.mul_apply, map_sum]
      rw [hmul] at h
      exact h
    rw [← hmap, CharP.intCast_eq_zero_iff K p]
    exact hp_dvd
  obtain ⟨x, hx_ne, huvx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr huv_det
  refine ⟨x, ?_, ?_, ?_⟩
  · intro hvx0
    apply hx_ne
    apply hv_inj
    rw [hvx0, Matrix.mulVec_zero]
  · rw [Matrix.mulVec_mulVec]
    exact huvx
  · intro h huh
    change dotProduct (v.mulVec x) (B.mulVec h) = 0
    have hstep : dotProduct (v.mulVec x) (B.mulVec h) =
        dotProduct x ((v.transpose * B).mulVec h) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
    rw [hstep, hvB, ← Matrix.mulVec_mulVec, huh, Matrix.mulVec_zero, dotProduct_zero]
