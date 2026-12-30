import Mathlib

theorem Conjectures.LanglandsBridges.V25Part7SiegelTensorInvariantLines : (by
  classical
  exact
    ∀ (k G I J : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G]
      [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
      (r : G →* (Matrix I I k)ˣ) (s : G →* (Matrix J J k)ˣ)
      (B : Matrix I I k) (C : Matrix J J k) (ε : k) (χ : G →* kˣ),
      IsUnit B → IsUnit C → B.transpose = ε • B → C.transpose = ε • C →
      (∀ g, (r g).val.transpose * B * (r g).val = (χ g).val • B ∧
        (s g).val.transpose * C * (s g).val = (χ g).val • C) →
      (∀ U : Submodule k (I → k), (∀ g x, x ∈ U → (r g).val.mulVec x ∈ U) → U = ⊥ ∨ U = ⊤) →
      (∀ U : Submodule k (J → k), (∀ g x, x ∈ U → (s g).val.mulVec x ∈ U) → U = ⊥ ∨ U = ⊤) →
      (¬ ∃ e : (J → k) ≃ₗ[k] (I → k), ∀ g x,
        e ((s g).val.mulVec x) = (r g).val.mulVec (e x)) →
      {M : Matrix I I k | ∀ g, (r g).val * M * (r g).val.transpose = (χ g).val • M} =
        Set.range (fun a : k => a • B⁻¹) ∧ (B⁻¹).transpose = ε • B⁻¹ ∧
      ∀ M : Matrix I J k, (∀ g, (r g).val * M * (s g).val.transpose = (χ g).val • M) →
        M = 0) := by
  classical
  intro k G I J _ _ _ _ _ _ _ _ _ _ r s B C ε χ hB hC hBt hCt hinv hirr hirs hno
  have hχ : ∀ g, (χ g).val ≠ 0 := fun g => (χ g).ne_zero
  have hBi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).1 hB)
  have hBi' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).1 hB)
  have hCi : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).1 hC)
  have hschur : ∀ N : Matrix I I k, (∀ g, (r g).val * N = N * (r g).val) → ∃ a : k, N = a • 1 := by
    intro N hN
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' N)
    refine ⟨a, ?_⟩
    have h1 := hirr (Module.End.eigenspace (Matrix.toLin' N) a) (fun g x hx => by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx ⊢
      rw [Matrix.mulVec_mulVec, ← hN, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul])
    have h2 := h1.resolve_left ha
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    have h3 : x ∈ Module.End.eigenspace (Matrix.toLin' N) a := by rw [h2]; exact Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at h3
    rw [h3, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · ext M
    constructor
    · intro hM
      obtain ⟨a, ha⟩ := hschur (M * B) (fun g => by
        have h1 : (r g).val * M * (r g).val.transpose * B * (r g).val = (χ g).val • (M * B * (r g).val) := by
          rw [show (r g).val * M * (r g).val.transpose = (χ g).val • M from hM g, Matrix.smul_mul, Matrix.smul_mul]
        have h2 : (r g).val * M * (r g).val.transpose * B * (r g).val = (χ g).val • ((r g).val * (M * B)) := by
          have h3 := (hinv g).1
          rw [Matrix.mul_assoc _ _ B, Matrix.mul_assoc, h3, Matrix.mul_smul, Matrix.mul_assoc]
        exact smul_right_injective _ (hχ g) (h2.symm.trans h1))
      refine ⟨a, ?_⟩
      change a • B⁻¹ = M
      have h4 : M * B * B⁻¹ = M := by rw [Matrix.mul_assoc, hBi, Matrix.mul_one]
      rw [← h4, ha, Matrix.smul_mul, Matrix.one_mul]
    · rintro ⟨a, rfl⟩ g
      change (r g).val * (a • B⁻¹) * (r g).val.transpose = (χ g).val • (a • B⁻¹)
      have hu : IsUnit (B * (r g).val) := hB.mul (r g).isUnit
      refine hu.mul_right_cancel ?_
      have h3 := (hinv g).1
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ B, Matrix.mul_assoc _ _ (r g).val, h3, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, hBi', Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, hBi', Matrix.one_mul]
  · have hε : ε * ε = 1 := by
      have h1 : (ε * ε) • B = B := by
        conv_rhs => rw [← Matrix.transpose_transpose B, hBt, Matrix.transpose_smul, hBt, smul_smul]
      have h2 : B ≠ 0 := hB.ne_zero
      have h3 : (ε * ε - 1) • B = 0 := by rw [sub_smul, h1, one_smul, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h2)
    have h1 : ε • (B⁻¹).transpose = B⁻¹ := by
      have h2 : (ε • (B⁻¹).transpose) * B = 1 := by
        rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hBt, ← Matrix.transpose_mul, hBi, Matrix.transpose_one]
      exact (Matrix.inv_eq_left_inv h2).symm
    conv_rhs => rw [← h1, smul_smul, hε, one_smul]
  · intro M hM
    let N : Matrix I J k := M * C
    have hN : ∀ g, (r g).val * N = N * (s g).val := by
      intro g
      have h1 : (r g).val * M * (s g).val.transpose * C * (s g).val = (χ g).val • (N * (s g).val) := by
        rw [hM g, Matrix.smul_mul, Matrix.smul_mul]
      have h2 : (r g).val * M * (s g).val.transpose * C * (s g).val = (χ g).val • ((r g).val * N) := by
        have h3 := (hinv g).2
        rw [Matrix.mul_assoc _ _ C, Matrix.mul_assoc _ _ (s g).val, h3, Matrix.mul_smul, Matrix.mul_assoc]
      exact smul_right_injective _ (hχ g) (h2.symm.trans h1)
    have hN0 : N = 0 := by
      by_contra hne
      have hL : Matrix.toLin' N ≠ 0 := fun h => hne (Matrix.toLin'.injective (h.trans (map_zero _).symm))
      have hk := (hirs (LinearMap.ker (Matrix.toLin' N)) (fun g x hx => by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
        rw [Matrix.mulVec_mulVec, ← hN, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero])).resolve_right
          (fun h => hL (LinearMap.ker_eq_top.1 h))
      have hr := (hirr (LinearMap.range (Matrix.toLin' N)) (fun g x hx => by
        obtain ⟨y, rfl⟩ := hx
        refine ⟨(s g).val.mulVec y, ?_⟩
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN])).resolve_left
          (fun h => hL (LinearMap.range_eq_bot.1 h))
      refine hno ⟨LinearEquiv.ofBijective (Matrix.toLin' N) ⟨LinearMap.ker_eq_bot.1 hk, LinearMap.range_eq_top.1 hr⟩, fun g x => ?_⟩
      change N.mulVec ((s g).val.mulVec x) = (r g).val.mulVec (N.mulVec x)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN]
    have h4 : N * C⁻¹ = M := by
      change M * C * C⁻¹ = M
      rw [Matrix.mul_assoc, hCi, Matrix.mul_one]
    rw [← h4, hN0, Matrix.zero_mul]
