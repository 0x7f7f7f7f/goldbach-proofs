import Mathlib

private theorem unitary_norm_factor {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {σ : E ≃ₐ[F] E} (hd : Module.finrank F E = 2)
    (hs : σ ≠ 1) (x : E) : algebraMap F E (Algebra.norm F x) = σ x * x := by
  classical
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact le_antisymm (AlgEquiv.card_le.trans_eq hd)
      (Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨σ, 1, hs⟩⟩)
  have hg : IsGalois F E :=
    IsGalois.of_card_aut_eq_finrank (F := F) (E := E) (hcard.trans hd.symm)
  have unique := (Nat.card_eq_two_iff' (1 : E ≃ₐ[F] E)).mp hcard
  have all : (Finset.univ : Finset (E ≃ₐ[F] E)) = {σ, 1} := by
    ext τ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : τ = 1
    · exact Or.inr h
    · exact Or.inl (unique.unique h hs)
  rw [Algebra.norm_eq_prod_automorphisms, all, Finset.prod_insert (by simpa using hs),
    Finset.prod_singleton]
  rfl

theorem Conjectures.Liuxiv.UnitaryNormSubgroup : (∀ (F E I : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [Fintype I] [DecidableEq I] (σ : E ≃ₐ[F] E),
  Module.finrank F E = 2 → σ ≠ 1 →
  ∀ H : Matrix I I E, H.det ≠ 0 → (H.map σ).transpose = H →
    ∃ U : Subgroup (Matrix.GeneralLinearGroup I E),
      (∀ A, A ∈ U ↔ (A.val.map σ).transpose * H * A.val = H) ∧
      ∀ A ∈ U, Algebra.norm F A.val.det = 1) := by
  intro F E I _ _ _ _ _ _ σ hd hs H hdet _
  -- Congruence is a right action on all matrices of forms.
  let act (A : Matrix.GeneralLinearGroup I E) (K : Matrix I I E) :=
    (A.val.map σ).transpose * K * A.val
  have act_one (K : Matrix I I E) : act 1 K = K := by
    change ((1 : Matrix I I E).map σ).transpose * K * 1 = K
    simp
  have act_mul (A B : Matrix.GeneralLinearGroup I E) (K : Matrix I I E) :
      act (A * B) K = act B (act A K) := by
    change ((A.val * B.val).map σ).transpose * K * (A.val * B.val) = _
    simp only [act, Matrix.map_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  let U : Subgroup (Matrix.GeneralLinearGroup I E) :=
    { carrier := {A | act A H = H}
      one_mem' := act_one H
      mul_mem' := by
        intro A B ha hb
        change act A H = H at ha
        change act (A * B) H = H
        rw [act_mul, ha]
        exact hb
      inv_mem' := by
        intro A ha
        change act A H = H at ha
        have eq := act_mul A A⁻¹ H
        rw [mul_inv_cancel, act_one, ha] at eq
        exact eq.symm }
  refine ⟨U, fun _ => Iff.rfl, ?_⟩
  intro A ha
  change (A.val.map σ).transpose * H * A.val = H at ha
  have det := congrArg Matrix.det ha
  have mapdet : (A.val.map σ).det = σ A.val.det := (σ.map_det A.val).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mapdet] at det
  apply (algebraMap F E).injective
  rw [unitary_norm_factor hd hs, map_one]
  apply mul_left_cancel₀ hdet
  calc
    _ = σ A.val.det * H.det * A.val.det := by ac_rfl
    _ = H.det * 1 := by rw [det, mul_one]
