import Mathlib

theorem Conjectures.LanglandsBridges.V215Part10SpecializationCommutatorRank : (by
  classical
  exact
    ∀ (R K k : Type) [CommRing R] [Field K] [Field k]
      (ι : R →+* K) (σ : R →+* k) (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
      (P : (Matrix (Fin n) (Fin n) K)ˣ) (c : K),
      Function.Injective ι → c ≠ 0 →
      let ad := fun {F : Type} [Field F] (X : Matrix (Fin n) (Fin n) F) =>
        Matrix.of (fun i j : Fin n × Fin n =>
          (if i.2 = j.2 then X i.1 j.1 else 0) - (if i.1 = j.1 then X j.2 i.2 else 0))
      (ad (A.map σ)).rank ≤ (ad (c • (P.val * A.map ι * P.inv))).rank) := by
  classical
  intro R K k _ _ _ ι σ n A P c hι hc ad
  have L1 : ∀ {F a b : Type} [Field F] [Fintype a] [Fintype b] (M : Matrix a b F) (r : ℕ), M.rank = r →
      ∃ g : Fin r → b, LinearIndependent F (M.submatrix id g).col := by
    intro F a b _ _ _ M r hr
    rw [Matrix.rank_eq_finrank_span_cols] at hr
    subst hr
    obtain ⟨f, hf, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.col)
    choose g hg using hf
    refine ⟨g, ?_⟩
    have : (M.submatrix id g).col = f := funext fun i => (hg i)
    rw [this]; exact hli
  have L2 : ∀ {F a b : Type} [Field F] [Fintype a] [Fintype b] (M : Matrix a b F),
      ∃ (f : Fin M.rank → a) (g : Fin M.rank → b), (M.submatrix f g).det ≠ 0 := by
    intro F a b _ _ _ M
    obtain ⟨g, hg⟩ := L1 M _ rfl
    have h1 : (M.submatrix id g).transpose.rank = M.rank := by
      rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hg, Fintype.card_fin]
    obtain ⟨f, hf⟩ := L1 (M.submatrix id g).transpose _ h1
    refine ⟨f, g, ?_⟩
    have h2 := Matrix.linearIndependent_cols_iff_isUnit.mp hf
    rw [← Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h2).ne_zero
  let adR : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
    Matrix.of fun i j => (if i.2 = j.2 then A i.1 j.1 else 0) - (if i.1 = j.1 then A j.2 i.2 else 0)
  have hmap : ∀ {F : Type} [Field F] (τ : R →+* F), ad (A.map τ) = adR.map τ := by
    intro F _ τ
    ext i j
    simp only [ad, adR, Matrix.of_apply, Matrix.map_apply, map_sub]
    congr 1 <;> split_ifs <;> simp
  have hspec : (ad (A.map σ)).rank ≤ (ad (A.map ι)).rank := by
    obtain ⟨f, g, hfg⟩ := L2 (ad (A.map σ))
    have h1 : (adR.submatrix f g).det ≠ 0 := by
      intro h
      apply hfg
      have h0 : (ad (A.map σ)).submatrix f g = (adR.map σ).submatrix f g :=
        congrArg (fun X : Matrix (Fin n × Fin n) (Fin n × Fin n) k => X.submatrix f g) (hmap σ)
      rw [h0]
      have h2 := congrArg σ h
      rw [RingHom.map_det, map_zero] at h2
      exact h2
    have h2 : ((ad (A.map ι)).submatrix f g).det ≠ 0 := by
      rw [hmap ι]
      intro h
      have h3 : ι (adR.submatrix f g).det = 0 := by rw [RingHom.map_det]; exact h
      exact h1 (hι (h3.trans (map_zero ι).symm))
    have h3 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h2))
    rw [Fintype.card_fin] at h3
    rw [← h3]
    exact Matrix.rank_submatrix_le _ _ _
  refine hspec.trans ?_
  have had : ∀ X : Matrix (Fin n) (Fin n) K, ad X = Matrix.kronecker X 1 - Matrix.kronecker 1 X.transpose := by
    intro X
    ext i j
    simp only [ad, Matrix.of_apply, Matrix.sub_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  let Y : Matrix (Fin n) (Fin n) K := c • (P.val * A.map ι * P.inv)
  have hP : P.inv * P.val = 1 := P.inv_val
  have e1 : c⁻¹ • P.inv * Y * P.val = A.map ι := by
    simp only [Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      show P.inv * (P.val * A.map ι * P.inv) * P.val = (P.inv * P.val) * A.map ι * (P.inv * P.val) by noncomm_ring,
      hP, Matrix.one_mul, Matrix.mul_one]
  have e2 : c⁻¹ • P.inv * 1 * P.val = c⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := by
    rw [Matrix.mul_one, Matrix.smul_mul, hP]
  have e3 : P.val.transpose * 1 * P.inv.transpose = 1 := by
    rw [Matrix.mul_one, ← Matrix.transpose_mul, hP, Matrix.transpose_one]
  have e4 : c⁻¹ • (P.val.transpose * Y.transpose * P.inv.transpose) = (A.map ι).transpose := by
    rw [← e1]
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have key : ad (A.map ι) = Matrix.kronecker (c⁻¹ • P.inv) P.val.transpose * ad Y * Matrix.kronecker P.val P.inv.transpose := by
    rw [had, had, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      e1, e2, e3, Matrix.smul_kronecker, ← Matrix.kronecker_smul, e4]
  rw [key]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
