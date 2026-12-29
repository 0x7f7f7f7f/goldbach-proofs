import Conjectures.LanglandsBridges.TenParameterContactChart.WeightedBind
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC

variable {I A : Type*} [Fintype I] [CommRing A] [DecidableEq I]

-- The projectors onto the weight spaces commute with the linear part.
-- Hence they commute with its inverse as well, over any coefficient ring.
theorem inv_preserves_weight {wt : I → ℕ} {L : Matrix I I A}
    (h : ∀ i j, wt i ≠ wt j → L i j = 0) (hunit : IsUnit L.det)
    (i j : I) (hne : wt i ≠ wt j) : L⁻¹ i j = 0 := by
  let D : Matrix I I A := Matrix.diagonal (fun k => if wt k = wt i then 1 else 0)
  have hc : D * L = L * D := by
    ext a b
    dsimp only [D]
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases he : wt a = wt b
    · rw [he,mul_comm]
    · rw [h a b he,mul_zero,zero_mul]
  have hd : D * L⁻¹ = L⁻¹ * D := by
    calc
      D * L⁻¹ = L⁻¹ * (L * D) * L⁻¹ := by rw [L.nonsing_inv_mul_cancel_left D hunit]
      _ = L⁻¹ * D := by
        rw [← hc,Matrix.mul_assoc,Matrix.mul_assoc,L.mul_nonsing_inv hunit,Matrix.mul_one]
  have he := congrArg (fun M => M i j) hd
  dsimp only [D] at he
  rwa [Matrix.diagonal_mul,Matrix.mul_diagonal,ite_eq_left rfl,
    ite_eq_right (Ne.symm hne),one_mul,mul_zero] at he

omit [DecidableEq I] in
private def mix (L : Matrix I I A) (F : I → MvPolynomial I A) (j : I) :=
  ∑ i, C (L j i) * F i

omit [DecidableEq I] in
private theorem bind_mix (L : Matrix I I A) (F G : I → MvPolynomial I A) (j : I) :
    bind₁ G (mix L F j) = mix L (fun i => bind₁ G (F i)) j := by
  simp only [mix,map_sum,map_mul,bind₁_C_right]

private theorem mix_cancel {L M : Matrix I I A} (h : L * M = 1)
    (F : I → MvPolynomial I A) (j : I) : mix L (mix M F) j = F j := by
  have he : mix L (mix M F) j = mix (L * M) F j := by
    simp only [mix,Matrix.mul_apply,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [he,h]
  simp [mix,Matrix.one_apply,ite_mul]

theorem weighted_inverse (wt : I → ℕ) (F : I → MvPolynomial I A) (L : Matrix I I A)
    (hpos : ∀ j, 0 < wt j) (hh : ∀ j, Hom wt (F j) 0 (wt j))
    (hL : ∀ j i, L j i = (F j).coeff (Finsupp.single i 1)) (hunit : IsUnit L.det) :
    ∃ G : I → MvPolynomial I A, ∀ j,
      bind₁ F (G j) = X j ∧ bind₁ G (F j) = X j ∧ Hom wt (G j) 0 (wt j) := by
  have hblock (j i : I) (hne : wt j ≠ wt i) : L j i = 0 := by
    rw [hL]
    exact (hh j).coeff_zero _ (Ne.symm hne)
  have hmix (j : I) : Hom wt (mix L⁻¹ F j) 0 (wt j) := by
    apply Hom.sum
    intro i _
    by_cases he : wt j = wt i
    · rw [he]
      exact (Hom.C wt _ 0).trans (hh i)
    · rw [inv_preserves_weight hblock hunit j i he,map_zero,zero_mul]
      exact Hom.zero _ _ _
  have hlin (j i : I) :
      (mix L⁻¹ F j).coeff (Finsupp.single i 1) = (1 : Matrix I I A) j i := by
    simp only [mix,coeff_sum,coeff_C_mul,← hL,← Matrix.mul_apply,L.nonsing_inv_mul hunit]
  obtain ⟨H,hH⟩ := triangular_inverse_of_hom wt Set.univ (mix L⁻¹ F) hpos
    (by simp) (fun j _ => hmix j) (by intros; simp [hlin])
    (fun j _ i _ h _ => by rw [hlin,Matrix.one_apply,ite_eq_right (Ne.symm h)])
  let U := mix L⁻¹ X
  let G := fun i => bind₁ U (H i)
  have hU (i : I) : bind₁ F (U i) = mix L⁻¹ F i := by
    simp only [U,bind_mix,bind₁_X_right]
  have hleft (i : I) : bind₁ F (G i) = X i := by
    simp only [G,bind₁_bind₁,hU,(hH i).1]
  have hstep : (fun i => bind₁ G (mix L⁻¹ F i)) = U := by
    funext i
    change bind₁ (fun t => bind₁ U (H t)) _ = _
    rw [← bind₁_bind₁,(hH i).2,bind₁_X_right]
  have hright (i : I) : bind₁ G (F i) = X i := by
    rw [← mix_cancel (L.mul_nonsing_inv hunit) F i,bind_mix,hstep]
    exact mix_cancel (L.mul_nonsing_inv hunit) X i
  exact ⟨G,fun i => ⟨hleft i,hright i,
    inverse_hom hh (fun j => ⟨hleft j,hright j⟩) i⟩⟩

end TC
