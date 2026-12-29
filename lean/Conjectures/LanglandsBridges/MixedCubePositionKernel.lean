import Mathlib

namespace MixedCubeKernelAux

theorem unit_minor_surj {k R L N : Type} [Field k] [CommRing R] [Algebra k R]
    [Fintype L] [DecidableEq L] [Fintype N]
    (ε : R →ₐ[k] k) (hunit : ∀ x, IsUnit x ↔ ε x ≠ 0) (M : Matrix L N R)
    (hs : Function.Surjective (M.map ε).mulVec)
    {K : Type} [Field K] [Algebra k K] (φ : R →ₐ[k] K) :
    Function.Surjective (M.map φ).mulVec := by
  choose P hP using fun l : L => hs (Pi.single l 1)
  let P1 : Matrix N L R := Matrix.of fun n l => algebraMap k R (P l n)
  let G : Matrix L L R := M * P1
  have hG : G.map ε = 1 := by
    ext a b
    have h := congrFun (hP b) a
    rw [Matrix.one_apply]
    rw [Pi.single_apply] at h
    rw [← h]
    simp only [G, P1, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, Matrix.mulVec, dotProduct]
  have hdet : IsUnit G.det := by
    rw [hunit, AlgHom.map_det, AlgHom.mapMatrix_apply, hG, Matrix.det_one]
    exact one_ne_zero
  let Q : Matrix N L R := P1 * G⁻¹
  have hMQ : M * Q = 1 := by
    simp only [Q]
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv G hdet
  have hMQφ : M.map φ * Q.map φ = 1 := by
    have h1 : (M * Q).map φ = 1 := by
      rw [hMQ]; exact Matrix.map_one _ (map_zero φ) (map_one φ)
    rw [← h1]
    ext a b
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  intro v
  exact ⟨(Q.map φ).mulVec v, by rw [Matrix.mulVec_mulVec, hMQφ, Matrix.one_mulVec]⟩

end MixedCubeKernelAux

theorem Conjectures.LanglandsBridges.MixedCubePositionKernel : (by
  classical
  exact
    ∀ (k R : Type) [Field k] [IsAlgClosed k] [CharP k 2] [CommRing R] [Algebra k R]
      (ε : R →ₐ[k] k) (g : ℕ), 2 ≤ g → (∀ x, (IsUnit x ↔ ε x ≠ 0)) →
      let I := Fin (16*(g-1))
      let C := Fin g
      let D := Fin (7*(g-1))
      ∀ J S : Finset I, J.card ≤ g →
        ((J ∪ S).card < 6*(g-1) ∨ S.card = 2) →
        let A := J ∪ S
        let B := S \ J
        let L := ↥J ⊕ ↥A
        let N := C ⊕ D
        ∀ (X : (C → k) →ₗ[k] (↥J → k))
          (Y : (D → k) →ₗ[k] (↥A → k))
          (Z : (C → k) →ₗ[k] (↥A → k))
          (M : Matrix L N R),
          Function.Surjective X → Function.Surjective Y →
          (∀ x : C → k, ∀ y : D → k,
            (M.map ε).mulVec (Sum.elim x y) = Sum.elim (X x) (Y y + Z x)) →
          A.card < 6*(g-1) ∧
          ∀ (K : Type) [Field K] [Algebra k K] (φ : R →ₐ[k] K),
            Function.Surjective (M.map φ).mulVec ∧
            ∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
              (one : W) (ev : W →ₗ[K] (↥B → K)) (ord : W → I → ℤ),
              Module.finrank K W + (M.map φ).rank = 1 + J.card + A.card →
              one ≠ 0 → (∀ i, ev one i = 1) →
              (∀ x i, 0 ≤ ord x i + (if i ∈ J then (if i ∈ S then 1 else 2) else 0)) →
              (∀ x (i : ↥B), (1 ≤ ord x i.val ↔ ev x i = 0)) →
              let test := fun x : W => ∀ i : I,
                (if i ∈ J then (1 : ℤ) else 3) ≤ ord x i + (if i ∈ S then 2 else 3)
              Module.finrank K W = 1 ∧
              (∀ x, (test x ↔ x ∈ LinearMap.ker ev)) ∧
              Module.finrank K ↥(LinearMap.ker ev) = (if S ⊆ J then 1 else 0) ∧
              (S.card = 2 → ((∃ x, x ≠ 0 ∧ test x) ↔ S ⊆ J))) := by
  intro k R _ _ _ _ _ ε g hg hunit
  dsimp only
  intro J S hJ hJS X Y Z M hX hY hM
  refine ⟨?_, ?_⟩
  · rcases hJS with h | h
    · exact h
    · have := Finset.card_union_le J S
      omega
  · intro K _ _ φ
    have hs : Function.Surjective (M.map ε).mulVec := by
      intro v
      obtain ⟨x, hx⟩ := hX (fun j => v (Sum.inl j))
      obtain ⟨y, hy⟩ := hY (fun a => v (Sum.inr a) - Z x a)
      refine ⟨Sum.elim x y, ?_⟩
      rw [hM]
      funext l
      cases l with
      | inl j => simp only [Sum.elim_inl]; exact congrFun hx j
      | inr a => simp only [Sum.elim_inr, Pi.add_apply]; rw [hy]; simp
    have hsurj : Function.Surjective (M.map φ).mulVec :=
      MixedCubeKernelAux.unit_minor_surj ε hunit M hs φ
    refine ⟨hsurj, ?_⟩
    intro W _ _ _ one ev ord hrank hone hev hord hord2
    have hrk : (M.map φ).rank = J.card + (J ∪ S).card := by
      have hsl : Function.Surjective (M.map φ).mulVecLin := hsurj
      rw [Matrix.rank, LinearMap.range_eq_top.mpr hsl, finrank_top,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have hW1 : Module.finrank K W = 1 := by omega
    have htest : ∀ x, ((∀ i, (if i ∈ J then (1 : ℤ) else 3) ≤ ord x i + (if i ∈ S then 2 else 3))
        ↔ x ∈ LinearMap.ker ev) := by
      intro x
      rw [LinearMap.mem_ker]
      constructor
      · intro h
        funext i
        have hi := i.2
        rw [Finset.mem_sdiff] at hi
        have h1 := h i.val
        simp only [hi.1, hi.2, ↓reduceIte] at h1
        exact (hord2 x i).mp (by omega)
      · intro h i
        have h0 := hord x i
        by_cases hJ' : i ∈ J
        · by_cases hS' : i ∈ S
          · simp only [hJ', hS', ↓reduceIte] at h0 ⊢; omega
          · simp only [hJ', hS', ↓reduceIte] at h0 ⊢; omega
        · by_cases hS' : i ∈ S
          · have hB : 1 ≤ ord x i :=
              (hord2 x ⟨i, Finset.mem_sdiff.mpr ⟨hS', hJ'⟩⟩).mpr (by rw [h]; rfl)
            simp only [hJ', hS', ↓reduceIte] at h0 ⊢; omega
          · simp only [hJ', hS', ↓reduceIte] at h0 ⊢; omega
    have hspan : ∀ x : W, ∃ c : K, c • one = x := (finrank_eq_one_iff_of_nonzero' one hone).mp hW1
    by_cases hSJ : S ⊆ J
    · have hBe : S \ J = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hSJ
      have hev0 : ∀ x, ev x = 0 := fun x => funext fun i =>
        absurd (hSJ (Finset.mem_sdiff.mp i.2).1) (Finset.mem_sdiff.mp i.2).2
      have hk : LinearMap.ker ev = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.ext hev0)
      refine ⟨hW1, htest, ?_, ?_⟩
      · rw [if_pos hSJ, hk, finrank_top, hW1]
      · intro _
        exact ⟨fun _ => hSJ, fun _ => ⟨one, hone, (htest one).mpr (by rw [hk]; exact Submodule.mem_top)⟩⟩
    · obtain ⟨i, hiS, hiJ⟩ := Finset.not_subset.mp hSJ
      have hk : LinearMap.ker ev = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro x hx
        obtain ⟨c, rfl⟩ := hspan x
        have h1 := congrFun hx ⟨i, Finset.mem_sdiff.mpr ⟨hiS, hiJ⟩⟩
        rw [map_smul, Pi.smul_apply, hev, smul_eq_mul, mul_one] at h1
        rw [h1, Pi.zero_apply, zero_smul]
      refine ⟨hW1, htest, ?_, ?_⟩
      · rw [if_neg hSJ, hk, finrank_bot]
      · intro _
        constructor
        · rintro ⟨x, hx0, hx⟩
          have hx' := (htest x).mp hx
          rw [hk, Submodule.mem_bot] at hx'
          exact absurd hx' hx0
        · intro h
          exact absurd h hSJ
