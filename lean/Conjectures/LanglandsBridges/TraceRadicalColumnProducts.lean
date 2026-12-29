import Mathlib

namespace TraceRadicalColumnProductsProof

open Polynomial in
theorem trace_radical_nilpotent {K : Type} [Field K] [CharZero K] {n : ℕ}
    (R : Subalgebra K (Matrix (Fin n) (Fin n) K)) (A : Matrix (Fin n) (Fin n) K)
    (hA : A ∈ R) (hI : ∀ B ∈ R, Matrix.trace (B * A) = 0) : IsNilpotent A := by
  have hχ0 : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  obtain ⟨g, hg, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly hχ0 0
  obtain ⟨m, hm⟩ : ∃ m, m = A.charpoly.rootMultiplicity 0 := ⟨_, rfl⟩
  rw [← hm] at hg
  simp only [map_zero, sub_zero] at hg hndvd
  have hcop : IsCoprime ((X : K[X]) ^ (m + 1)) g :=
    ((Polynomial.irreducible_X).coprime_iff_not_dvd.mpr hndvd).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have hpoly : (u * X ^ (m + 1)) * (u * X ^ (m + 1)) =
      u * X ^ (m + 1) - (u * v * X) * (X ^ m * g) := by
    linear_combination (u * X ^ (m + 1)) * huv
  have hE2 : aeval A (u * X ^ (m + 1)) * aeval A (u * X ^ (m + 1)) =
      aeval A (u * X ^ (m + 1)) := by
    rw [← map_mul (aeval A), hpoly, map_sub, map_mul (aeval A) (u * v * X) (X ^ m * g), ← hg,
      Matrix.aeval_self_charpoly, mul_zero, sub_zero]
  have hEBA : aeval A (u * X ^ (m + 1)) = aeval A (u * X ^ m) * A := by
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
  have hBR : aeval A (u * X ^ m) ∈ R := by
    have h := (aeval (⟨A, hA⟩ : R) (u * X ^ m)).2
    rwa [Polynomial.aeval_subalgebra_coe] at h
  have htr : Matrix.trace (aeval A (u * X ^ (m + 1))) = 0 := by
    rw [hEBA]
    exact hI _ hBR
  have hE0 : aeval A (u * X ^ (m + 1)) = 0 := by
    have hid : IsIdempotentElem (Matrix.toLin' (aeval A (u * X ^ (m + 1)))) := by
      show Matrix.toLin' (aeval A (u * X ^ (m + 1))) * Matrix.toLin' (aeval A (u * X ^ (m + 1)))
        = Matrix.toLin' (aeval A (u * X ^ (m + 1)))
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hE2]
    have htr' : LinearMap.trace K (Fin n → K) (Matrix.toLin' (aeval A (u * X ^ (m + 1)))) = 0 := by
      rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)),
        LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
      exact htr
    have h0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hid).mp htr'
    exact (LinearEquiv.map_eq_zero_iff Matrix.toLin').mp h0
  refine ⟨m + 1, ?_⟩
  have hpoly2 : (X : K[X]) ^ (m + 1) =
      X ^ (m + 1) * (u * X ^ (m + 1)) + (v * X) * (X ^ m * g) := by
    linear_combination (-(X ^ (m + 1) : K[X])) * huv
  have h3 : aeval A ((X : K[X]) ^ (m + 1)) =
      aeval A (X ^ (m + 1) * (u * X ^ (m + 1)) + (v * X) * (X ^ m * g)) := by
    rw [← hpoly2]
  rw [map_add, map_mul (aeval A) (X ^ (m + 1)) (u * X ^ (m + 1)),
    map_mul (aeval A) (v * X) (X ^ m * g), ← hg, Matrix.aeval_self_charpoly,
    mul_zero, add_zero, hE0, mul_zero, map_pow, aeval_X] at h3
  exact h3

end TraceRadicalColumnProductsProof

open TraceRadicalColumnProductsProof in
theorem Conjectures.LanglandsBridges.TraceRadicalColumnProducts : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ)
      (R : Subalgebra K (Matrix (Fin n) (Fin n) K)) (J : Type)
      (F : ℕ → Module.End K (J →₀ (Fin n → K))),
      (∀ t : ℕ, t < n → ∀ i j : J, ∃ A : R,
        (∀ B : R, Matrix.trace (B.val * A.val) = 0) ∧
        (∀ v : Fin n → K, F t (Finsupp.single j v) i = A.val.mulVec v)) →
      ((List.range n).map F).prod = 0) := by
  intro K _ _ n R J F hF
  have hPmul : ∀ A A' : Matrix (Fin n) (Fin n) K,
      (A ∈ R ∧ ∀ B ∈ R, Matrix.trace (B * A) = 0) →
      (A' ∈ R ∧ ∀ B ∈ R, Matrix.trace (B * A') = 0) →
      (A * A' ∈ R ∧ ∀ B ∈ R, Matrix.trace (B * (A * A')) = 0) := by
    intro A A' hA hA'
    refine ⟨R.mul_mem hA.1 hA'.1, fun B hB => ?_⟩
    rw [← mul_assoc]
    exact hA'.2 _ (R.mul_mem hB hA.1)
  letI : LieRing (Module.End K (Fin n → K)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (Module.End K (Fin n → K)) := LieAlgebra.ofAssociativeAlgebra
  let L : LieSubalgebra K (Module.End K (Fin n → K)) :=
    { carrier := {f | ∃ A : Matrix (Fin n) (Fin n) K,
        (A ∈ R ∧ ∀ B ∈ R, Matrix.trace (B * A) = 0) ∧ Matrix.toLin' A = f}
      zero_mem' := ⟨0, ⟨R.zero_mem, fun B _ => by simp⟩, map_zero _⟩, add_mem' := by
        rintro f g ⟨A, hA, rfl⟩ ⟨A', hA', rfl⟩
        refine ⟨A + A', ⟨R.add_mem hA.1 hA'.1, fun B hB => ?_⟩, map_add _ _ _⟩
        rw [mul_add, Matrix.trace_add, hA.2 B hB, hA'.2 B hB, add_zero]
      smul_mem' := by
        rintro c f ⟨A, hA, rfl⟩
        refine ⟨c • A, ⟨R.smul_mem hA.1 c, fun B hB => ?_⟩, map_smul _ _ _⟩
        rw [Matrix.mul_smul, Matrix.trace_smul, hA.2 B hB, smul_zero]
      lie_mem' := by
        rintro f g ⟨A, hA, rfl⟩ ⟨A', hA', rfl⟩
        have h1 := hPmul A A' hA hA'
        have h2 := hPmul A' A hA' hA
        refine ⟨A * A' - A' * A, ⟨R.sub_mem h1.1 h2.1, fun B hB => ?_⟩, ?_⟩
        · rw [mul_sub, Matrix.trace_sub, h1.2 B hB, h2.2 B hB, sub_zero]
        · rw [LieRing.of_associative_ring_bracket, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul,
            Module.End.mul_eq_comp, Module.End.mul_eq_comp] }
  have hnil : ∀ x : L, IsNilpotent (LieModule.toEnd K L (Fin n → K) x) := by
    rintro ⟨f, A, hA, rfl⟩
    obtain ⟨k, hk⟩ := trace_radical_nilpotent R A hA.1 hA.2
    refine ⟨k, ?_⟩
    have e : LieModule.toEnd K L (Fin n → K) ⟨Matrix.toLin' A, A, hA, rfl⟩ =
        Matrix.toLin' A := by
      ext v
      rfl
    have hpow : (Matrix.toLin' A) ^ k = Matrix.toLin' (A ^ k) :=
      (map_pow (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)) A k).symm
    rw [e, hpow, hk, map_zero]
  have hLnil : LieModule.IsNilpotent L (Fin n → K) :=
    (LieModule.isNilpotent_iff_forall' (R := K)).mpr hnil
  obtain ⟨N, hN⟩ := (LieModule.isNilpotent_iff (R := K) (L := L) (M := Fin n → K)).mp hLnil
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → Submodule K (Fin n → K),
      W = fun k => (LieModule.lowerCentralSeries K L (Fin n → K) k).toSubmodule := ⟨_, rfl⟩
  have hWk : ∀ k, W k = (LieModule.lowerCentralSeries K L (Fin n → K) k).toSubmodule := by
    intro k
    rw [hWdef]
  have hW0 : W 0 = ⊤ := by
    rw [hWk]
    simp
  have hWanti' : Antitone W := by
    intro i j hij x hx
    rw [hWk] at hx ⊢
    exact LieModule.antitone_lowerCentralSeries K L (Fin n → K) hij hx
  have hWanti : ∀ k, W (k + 1) ≤ W k := fun k => hWanti' (Nat.le_succ k)
  have hWN : W N = ⊥ := by
    rw [hWk, hN]
    simp
  have hWstep : ∀ k, W (k + 1) = W k → W (k + 1 + 1) = W (k + 1) := by
    intro k h
    rw [hWk, hWk] at h
    rw [hWk, hWk]
    have h' := (LieSubmodule.toSubmodule_inj _ _).mp h
    have h'' : LieModule.lowerCentralSeries K L (Fin n → K) (k + 1 + 1) =
        LieModule.lowerCentralSeries K L (Fin n → K) (k + 1) := by
      calc LieModule.lowerCentralSeries K L (Fin n → K) (k + 1 + 1)
          = ⁅(⊤ : LieIdeal K L), LieModule.lowerCentralSeries K L (Fin n → K) (k + 1)⁆ :=
            LieModule.lowerCentralSeries_succ K L (Fin n → K) (k + 1)
        _ = ⁅(⊤ : LieIdeal K L), LieModule.lowerCentralSeries K L (Fin n → K) k⁆ := by
            rw [h']
        _ = LieModule.lowerCentralSeries K L (Fin n → K) (k + 1) :=
            (LieModule.lowerCentralSeries_succ K L (Fin n → K) k).symm
    rw [h'']
  have hstep : ∀ k (A : Matrix (Fin n) (Fin n) K),
      (A ∈ R ∧ ∀ B ∈ R, Matrix.trace (B * A) = 0) →
      ∀ v, v ∈ W k → A.mulVec v ∈ W (k + 1) := by
    intro k A hA v hv
    rw [hWk] at hv ⊢
    have hv' : v ∈ LieModule.lowerCentralSeries K L (Fin n → K) k := hv
    have key : ⁅(⟨Matrix.toLin' A, A, hA, rfl⟩ : L), v⁆ ∈
        LieModule.lowerCentralSeries K L (Fin n → K) (k + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hv'
    exact key
  have hbound : ∀ k, W k = ⊥ ∨ k + Module.finrank K (W k) ≤ n := by
    intro k
    induction k with
    | zero =>
      right
      rw [hW0, finrank_top, Module.finrank_fin_fun]
      omega
    | succ k ih =>
      rcases ih with h | h
      · left
        have h1 := hWanti k
        rw [h] at h1
        exact le_bot_iff.mp h1
      · by_cases heq : W (k + 1) = W k
        · left
          have hall : ∀ j, W (k + j + 1) = W (k + j) ∧ W (k + j) = W k := by
            intro j
            induction j with
            | zero => exact ⟨heq, rfl⟩
            | succ j ihj =>
              have h5 := hWstep (k + j) ihj.1
              refine ⟨?_, ?_⟩
              · rw [show k + (j + 1) + 1 = k + j + 1 + 1 by omega,
                  show k + (j + 1) = k + j + 1 by omega]
                exact h5
              · rw [show k + (j + 1) = k + j + 1 by omega, ihj.1, ihj.2]
          have hkN : W k = ⊥ := by
            rw [← (hall N).2]
            have h1 : W (k + N) ≤ W N := hWanti' (by omega)
            rw [hWN] at h1
            exact le_bot_iff.mp h1
          rw [heq, hkN]
        · right
          have hlt : W (k + 1) < W k := lt_of_le_of_ne (hWanti k) heq
          have h6 := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  have hWn : W n = ⊥ := by
    rcases hbound n with h | h
    · exact h
    · have h1 : Module.finrank K (W n) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp h1
  have hop : ∀ (Ls : List ℕ), (∀ t ∈ Ls, t < n) →
      ∀ (x : J →₀ (Fin n → K)) (i : J), ((Ls.map F).prod x) i ∈ W Ls.length := by
    intro Ls
    induction Ls with
    | nil =>
      intro _ x i
      rw [List.map_nil, List.prod_nil, List.length_nil, hW0]
      exact Submodule.mem_top
    | cons t Ls ih =>
      intro hLs x i
      have ht : t < n := hLs t List.mem_cons_self
      have hy := ih (fun t' ht' => hLs t' (List.mem_cons_of_mem _ ht')) x
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons]
      rw [← Finsupp.sum_single ((Ls.map F).prod x), map_finsuppSum, Finsupp.sum_apply]
      unfold Finsupp.sum
      apply Submodule.sum_mem
      intro j _
      obtain ⟨A, hA1, hA2⟩ := hF t ht i j
      dsimp only
      rw [hA2]
      exact hstep _ A.val ⟨A.2, fun B hB => hA1 ⟨B, hB⟩⟩ _ (hy j)
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  intro i
  have h := hop (List.range n) (fun t ht => List.mem_range.mp ht) x i
  rw [List.length_range, hWn, Submodule.mem_bot] at h
  rw [h]
  rfl
