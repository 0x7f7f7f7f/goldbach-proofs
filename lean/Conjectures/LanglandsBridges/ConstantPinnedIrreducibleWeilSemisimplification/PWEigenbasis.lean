import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWTorus
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormDefs
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Replica

/-! A basis of eigenvectors and integral weights. The tangent element with
rescaled eigenvalues uses `UPEC.Tangent.replica_apply` from
`UnitaryParameterExtensionClassification.Replica`. -/

noncomputable section
namespace PW.Fil
open UPEC (Vec Mat matRep)
open Module (Basis)
variable {k G : Type} [Field k] [Group G] {n : ℕ}

theorem basis_exists (D : Module.End k (Vec k n))
    (hdiag : (⨆ μ : k, D.eigenspace μ) = ⊤) :
    ∃ (b : Basis (Fin n) k (Vec k n)) (μ : Fin n → k),
      ∀ i, D (b i) = μ i • b i := by
  classical
  let S := {x | ∃ a : k, D x = a • x}
  have hs : ⊤ ≤ Submodule.span k S := by
    rw [← hdiag]
    exact iSup_le fun a x hx => Submodule.subset_span ⟨a, Module.End.mem_eigenspace_iff.mp hx⟩
  let b := Basis.ofSpan hs
  let _ := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card ((linearIndepOn_empty k id).extend (Set.empty_subset S)) = n := by
    rw [← Module.finrank_eq_card_basis b]
    simp [Vec]
  let e := Fintype.equivFinOfCardEq hc
  have he (i : Fin n) : ∃ a : k, D (b.reindex e i) = a • b.reindex e i := by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hs (Set.mem_range_self _)
  choose μ hm using he
  exact ⟨b.reindex e, μ, hm⟩

theorem diag_eq (b : Basis (Fin n) k (Vec k n)) (D : Module.End k (Vec k n))
    (μ : Fin n → k) (he : ∀ i, D (b i) = μ i • b i) :
    LinearMap.toMatrix b b D = Matrix.diagonal μ := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [LinearMap.toMatrix_apply, he]
  · simp [LinearMap.toMatrix_apply, he, h]

def cols (b : Basis (Fin n) k (Vec k n)) : Mat k n := (Pi.basisFun k (Fin n)).toMatrix b

theorem cols_unit (b : Basis (Fin n) k (Vec k n)) : IsUnit (cols b) :=
  Matrix.isUnit_iff_isUnit_det _ |>.mpr
    (Matrix.isUnit_det_of_left_inverse (b.toMatrix_mul_toMatrix_flip (Pi.basisFun k (Fin n))))

theorem cols_inv (b : Basis (Fin n) k (Vec k n)) :
    (cols b)⁻¹ = b.toMatrix (Pi.basisFun k (Fin n)) :=
  Matrix.inv_eq_left_inv (b.toMatrix_mul_toMatrix_flip _)

theorem change (b : Basis (Fin n) k (Vec k n)) (T : Mat k n) :
    (cols b)⁻¹ * T * cols b = LinearMap.toMatrix b b T.mulVecLin := by
  rw [cols_inv]
  have h : T = LinearMap.toMatrix (Pi.basisFun k (Fin n)) (Pi.basisFun k (Fin n)) T.mulVecLin := by
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact (LinearMap.toMatrix'_toLin' _).symm
  unfold cols
  conv_lhs => rw [h]
  exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _

theorem unchange (b : Basis (Fin n) k (Vec k n)) (T : Module.End k (Vec k n)) :
    (cols b * LinearMap.toMatrix b b T * (cols b)⁻¹).mulVecLin = T := by
  rw [cols_inv]
  unfold cols
  rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, LinearMap.toMatrix_eq_toMatrix']
  exact Matrix.toLin'_toMatrix' _

theorem integral (r : Fin n → ℚ) :
    ∃ (d : ℕ) (w : Fin n → ℤ), 0 < d ∧ ∀ i, (d : ℚ) * r i = w i := by
  let d := ∏ i, (r i).den
  have hd : 0 < d := Finset.prod_pos (fun i _ => (r i).pos)
  have he (i : Fin n) : ∃ z : ℤ, (d : ℚ) * r i = z := by
    obtain ⟨m, hm⟩ : (r i).den ∣ d :=
      Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ i)
    have hr : ((r i).den : ℚ) * r i = (r i).num := by
      rw [mul_comm]
      exact (eq_div_iff (by exact_mod_cast (r i).den_ne_zero)).mp (r i).num_div_den.symm
    refine ⟨(r i).num * m, ?_⟩
    rw [hm, Nat.cast_mul, mul_right_comm, hr, Int.cast_mul, Int.cast_natCast]
  choose w hw using he
  exact ⟨d, w, hd, hw⟩

variable [CharZero k] [IsAlgClosed k]

theorem co_weights (A : G →* Mat k n) (K : Subgroup G)
    (hK : ∀ x : Mat k n, (∀ p, van A (K : Set G) p → ev p x = 0) → ∃ g ∈ K, A g = x)
    (D : Module.End k (Vec k n)) (hD : D ∈ tangent (matRep A) K)
    (b : Basis (Fin n) k (Vec k n)) (μ : Fin n → k)
    (he : ∀ i, D (b i) = μ i • b i) (f : k →ₗ[ℚ] ℚ) :
    ∃ w : Fin n → ℤ, co A K (cols b) w ∧ ∀ i j, w i < w j ↔ f (μ i) < f (μ j) := by
  obtain ⟨d, w, hd, hw⟩ := integral (fun i => f (μ i))
  refine ⟨w, ?_, ?_⟩
  · apply torus_co A K hK _ _ (cols_unit b)
    let ρ := matRep (A.comp K.subtype)
    obtain ⟨X, hx⟩ := UPEC.mem_tangSpace.mp (show D ∈ UPEC.tangSpace ρ from hD)
    let Y := (X.replica f).smul (d : k)
    have hy (i) : Y.act ρ (b i) = (w i : k) • b i := by
      have hmem : b i ∈ (X.act ρ).maxGenEigenspace (μ i) := by
        rw [hx]
        exact Module.End.eigenspace_le_maxGenEigenspace
          (Module.End.mem_eigenspace_iff.mpr (he i))
      change (d : k) • (X.replica f).act ρ (b i) = _
      rw [X.replica_apply f ρ hmem, smul_smul]
      have hcast := congrArg (Rat.cast : ℚ → k) (hw i)
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at hcast
      rw [hcast]
    rw [← diag_eq b (Y.act ρ) (fun i => (w i : k)) hy, unchange]
    exact UPEC.mem_tangSpace.mpr ⟨Y, rfl⟩
  · intro i j
    have hpos : 0 < (d : ℚ) := by exact_mod_cast hd
    rw [← Int.cast_lt (R := ℚ), ← hw i, ← hw j, mul_lt_mul_iff_right₀ hpos]

end PW.Fil
