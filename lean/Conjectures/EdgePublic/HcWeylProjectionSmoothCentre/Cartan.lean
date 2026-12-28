import Mathlib

noncomputable section
open Finset Matrix
open scoped Classical
namespace Weyl

private theorem right_det {r : ℕ} {F : Type} [Field F]
    (C : Matrix (Fin r) (Fin r) ℤ) (n : ℕ) (hn : (n : F) ≠ 0)
    (h : ∀ y : Fin r → ℤ, ∃ q, C *ᵥ q = (n : ℤ) • y) :
    (C.det : F) ≠ 0 := by
  choose q hq using h
  let D : Matrix (Fin r) (Fin r) ℤ := fun i j => q ((1 : Matrix (Fin r) (Fin r) ℤ).col j) i
  have he : C * D = (n : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    ext i j
    exact congrFun (hq ((1 : Matrix (Fin r) (Fin r) ℤ).col j)) i
  have hd := congrArg Matrix.det he
  rw [det_mul, det_smul, det_one, mul_one] at hd
  have hc : (C.det : F) * D.det = (n : F) ^ Fintype.card (Fin r) := by
    rw [← Int.cast_mul, hd, Int.cast_pow, Int.cast_natCast]
  intro hz
  rw [hz, zero_mul] at hc
  exact pow_ne_zero _ hn hc.symm

theorem cartan :
  ∀ (F W:Type) [Field F] [Group W] [Fintype W]
  (t r:ℕ) (a v:Fin r → Fin t → ℤ)
  (ρ:W →* ((Fin t → ℤ) ≃ₗ[ℤ] (Fin t → ℤ))) (s:Fin r → W),
  (Fintype.card W:F)≠0 → (r≠0 → (2:F)≠0) →
  Subgroup.closure (Set.range s)=⊤ →
  let C:Matrix (Fin r) (Fin r) ℤ:=fun i j => ∑ k,a i k*v j k
  (∀ i,C i i=2) → C.det≠0 →
  (∀ i x,ρ (s i) x=x-(∑ k,a i k*x k) • v i) →
  (C.det:F)≠0 := by
  intro F W _ _ _ t r a v ρ s hW _ hgen C hdiag hd hs
  let A : Matrix (Fin r) (Fin t) ℤ := a
  let V : Matrix (Fin t) (Fin r) ℤ := fun k i => v i k
  have hav : A * V = C := rfl
  have hv (i : Fin r) : A *ᵥ v i = C.col i := rfl
  have ha (i : Fin r) (x : Fin t → ℤ) :
      A *ᵥ ρ (s i) x = A *ᵥ x - (A *ᵥ x) i • C.col i := by
    rw [hs, mulVec_sub, mulVec_smul, hv]
    rfl
  have hi (i : Fin r) (x : Fin t → ℤ) :
      A *ᵥ ρ (s i)⁻¹ x = A *ᵥ ρ (s i) x := by
    let z := ρ (s i)⁻¹ x
    have he : ρ (s i) z = x := by
      dsimp [z]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    change A *ᵥ z = _
    conv_rhs => rw [← he, ha, ha]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hdiag]
    ring
  apply right_det C (Fintype.card W) hW
  intro y
  let x := V *ᵥ C.adjugate *ᵥ y
  have hx : A *ᵥ x = C.det • y := by
    dsimp only [x]
    rw [mulVec_mulVec, hav, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  let P := fun z : Fin r → ℤ => ∃ q, z = C.det • (y - C *ᵥ q)
  have step (i : Fin r) (z : Fin t → ℤ) (h : P (A *ᵥ z)) : P (A *ᵥ ρ (s i) z) := by
    obtain ⟨q, hq⟩ := h
    let b := y - C *ᵥ q
    refine ⟨q + b i • Pi.single i (1 : ℤ), ?_⟩
    have he : C *ᵥ Pi.single i (1 : ℤ) = C.col i := by
      rw [mulVec_single]
      exact one_smul ℤᵐᵒᵖ _
    rw [ha, hq, mulVec_add, mulVec_smul, he, ← sub_sub, smul_sub C.det _ (b i • C.col i),
      smul_smul, Pi.smul_apply, smul_eq_mul]
  have orbit (w : W) : P (A *ᵥ ρ w x) := by
    have hw : w ∈ Subgroup.closure (Set.range s) := by rw [hgen]; trivial
    induction hw using Subgroup.closure_induction_left with
    | one =>
      refine ⟨0, ?_⟩
      rw [map_one, mulVec_zero, sub_zero]
      exact hx
    | mul_left g hg w _ ih =>
      obtain ⟨i, rfl⟩ := hg
      rw [map_mul, mul_apply_eq_comp]
      exact step i _ ih
    | inv_mul_cancel g hg w _ ih =>
      obtain ⟨i, rfl⟩ := hg
      rw [map_mul, mul_apply_eq_comp, hi]
      exact step i _ ih
  let S := ∑ w : W, ρ w x
  have hS (i : Fin r) : ρ (s i) S = S := by
    dsimp only [S]
    rw [map_sum]
    simpa only [Equiv.coe_mulLeft, map_mul, mul_apply_eq_comp] using
      Equiv.sum_comp (Equiv.mulLeft (s i)) (fun w => ρ w x)
  have hz : A *ᵥ S = 0 := by
    ext i
    have he := ha i S
    rw [hS] at he
    have hi' := congrFun he i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hdiag] at hi'
    change (A *ᵥ S) i = (0 : ℤ)
    linarith
  choose q hq using orbit
  refine ⟨∑ w, q w, ?_⟩
  dsimp only [S] at hz
  rw [mulVec_sum] at hz
  simp_rw [hq] at hz
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← mulVec_sum, Finset.sum_const,
    Finset.card_univ, ← natCast_zsmul] at hz
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hd)).symm

end Weyl
