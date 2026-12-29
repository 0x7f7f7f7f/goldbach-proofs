import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWWeights
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWDefs

/-! Integrating an integral semisimple element of the tangent space.
The realization of polynomial functions as representation coefficients and
the orbit-span argument are adapted from `UPEC.Tangent.poly_exp_coeff` and
`UPEC.Tangent.exp_mem_closure` in `UnitaryParameterExtensionClassification.Exponential`.
Here the second coefficient is obtained by interpolating integer weights. -/

noncomputable section
open scoped TensorProduct Matrix
namespace PW
open UPEC

variable {k G H : Type} [Field k] [Group G] [Group H] {n : ℕ}

theorem diag_scaled (a : kˣ) (w : Fin n → ℤ) (v : Vec k n) :
    Scaled (Matrix.diagonal (fun j => (w j : k))).mulVecLin a v
      ((Matrix.diagonal (fun j => ((a ^ w j : kˣ) : k))) *ᵥ v) := by
  let y := (Matrix.diagonal (fun j => ((a ^ w j : kˣ) : k))) *ᵥ v
  have he (j) : Scaled (Matrix.diagonal (fun j => (w j : k))).mulVecLin a
      (Pi.single j (v j)) (Pi.single j (y j)) := by
    have hj : Pi.single j (y j) = ((a ^ w j : kˣ) : k) • Pi.single j (v j) := by
      rw [show y j = _ from Matrix.mulVec_diagonal _ _ _]
      exact Pi.single_smul' j ((a ^ w j : kˣ) : k) (v j)
    rw [hj]
    apply Scaled.eigen (w j)
    rw [Matrix.mulVecLin_apply, Matrix.diagonal_mulVec_single]
    exact Pi.single_smul' j (w j : k) (v j)
  simpa only [Finset.univ_sum_single] using Scaled.sum Finset.univ
    (fun j => Pi.single j (v j)) (fun j => Pi.single j (y j)) he

theorem conj_scaled (a : kˣ) (P : Mat k n) (hP : IsUnit P) (w : Fin n → ℤ) (v : Vec k n) :
    Scaled (P * Matrix.diagonal (fun j => (w j : k)) * P⁻¹).mulVecLin a v
      ((P * Matrix.diagonal (fun j => ((a ^ w j : kˣ) : k)) * P⁻¹) *ᵥ v) := by
  have hu := P.isUnit_iff_isUnit_det.mp hP
  have he : ∀ x, (P * Matrix.diagonal (fun j => (w j : k)) * P⁻¹).mulVecLin
      (P.mulVecLin x) = P.mulVecLin ((Matrix.diagonal (fun j => (w j : k))).mulVecLin x) := by
    intro x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, P.nonsing_inv_mul_cancel_right _ hu]
  have hd := (diag_scaled a w (P⁻¹ *ᵥ v)).map P.mulVecLin he
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, P.mul_nonsing_inv hu,
    Matrix.one_mulVec, mul_assoc] using hd

def CoeffPair (X : Tangent k H) (a : kˣ) (f : H → k) (b : k) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
    (ρ : Representation k H V) (v u : V) (l : V →ₗ[k] k),
    Scaled (X.act ρ) a v u ∧ (∀ h, l (ρ h v) = f h) ∧ l u = b

theorem poly_pair (X : Tangent k H) (a : kˣ) (r : H →* Mat k n) (B : Mat k n)
    (hb : ∀ v : Vec k n, Scaled (X.act (matRep r)) a v (B *ᵥ v))
    (p : MvPolynomial (Fin n × Fin n) k) :
    CoeffPair X a (fun h => ev p (r h)) (ev p B) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C c =>
    let τ := Representation.trivial k H k
    have hz : X.act τ c = 0 := by
      have he : X.act τ 1 = X.act τ 1 + X.act τ 1 := by
        simpa using X.leib τ τ τ (LinearMap.mul k k) (fun _ _ _ => rfl) 1 1
      have h1 : X.act τ 1 = 0 := (add_left_cancel ((add_zero _).trans he)).symm
      simpa [h1] using (X.act τ).map_smul c (1 : k)
    refine ⟨k, inferInstance, inferInstance, inferInstance, τ, c, c, LinearMap.id, ?_, ?_, ?_⟩
    · simpa using Scaled.eigen (a := a) (D := X.act τ) 0 c (by simp [hz])
    · exact fun h => (MvPolynomial.eval_C c).symm
    · exact (MvPolynomial.eval_C c).symm
  | add p q hp hq =>
    obtain ⟨V, _, _, _, ρ, v, u, l, hv, he, hu⟩ := hp
    obtain ⟨W, _, _, _, σ, w, t, m, hw, hd, ht⟩ := hq
    refine ⟨V × W, inferInstance, inferInstance, inferInstance, ρ.prod σ,
      (v, w), (u, t), l.coprod m, Scaled.prod X ρ σ hv hw, ?_, ?_⟩
    · intro g
      simp only [Representation.prod_apply_apply, LinearMap.coprod_apply, he, hd, map_add]
    · rw [LinearMap.coprod_apply, hu, ht, map_add]
  | mul_X p i hp =>
    obtain ⟨V, _, _, _, ρ, v, u, l, hv, he, hu⟩ := hp
    let e : Vec k n := Pi.single i.2 1
    let L := (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map l (LinearMap.proj i.1 : Vec k n →ₗ[k] k)
    have hL (x : V) (y : Vec k n) : L (x ⊗ₜ[k] y) = l x * y i.1 := by
      simp [L]
    refine ⟨V ⊗[k] Vec k n, inferInstance, inferInstance, inferInstance,
      ρ.tprod (matRep r), v ⊗ₜ[k] e, u ⊗ₜ[k] (B *ᵥ e), L,
      Scaled.tprod X ρ (matRep r) hv (hb e), ?_, ?_⟩
    · intro g
      have hc : matRep r g e = (r g).col i.2 := Matrix.mulVec_single_one (r g) i.2
      dsimp only
      rw [Representation.tprod_apply, TensorProduct.map_tmul, hL, he, hc,
        map_mul, MvPolynomial.eval_X]
      rfl
    · rw [hL, hu, map_mul, MvPolynomial.eval_X, show B *ᵥ e = _ from Matrix.mulVec_single_one B i.2]
      rfl

theorem CoeffPair.vanish [CharZero k] {X : Tangent k H} {a : kˣ} {f : H → k} {b : k}
    (h : CoeffPair X a f b) (hf : ∀ g, f g = 0) : b = 0 := by
  obtain ⟨V, _, _, _, ρ, v, u, l, hv, he, rfl⟩ := h
  let S := Submodule.span k (Set.range fun g => ρ g v)
  have hs (g : H) (x : V) (hx : x ∈ S) : ρ g x ∈ S := by
    suffices S ≤ S.comap (ρ g) from this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    change ρ g (ρ t v) ∈ S
    exact Submodule.subset_span ⟨g * t, by simp⟩
  have hk : S ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact (he g).trans (hf g)
  have hmem : v ∈ S := Submodule.subset_span ⟨1, by simp⟩
  exact LinearMap.mem_ker.mp (hk (hv.stable S (fun _ hx => X.stable ρ S hs hx) hmem))

theorem torus_co [CharZero k] (A : G →* Mat k n) (K : Subgroup G)
    (hK : ∀ x : Mat k n, (∀ f, van A (K : Set G) f → ev f x = 0) → ∃ g ∈ K, A g = x)
    (P : Mat k n) (w : Fin n → ℤ) (hP : IsUnit P)
    (ht : (P * Matrix.diagonal (fun i => (w i : k)) * P⁻¹).mulVecLin ∈
      tangSpace (matRep (A.comp K.subtype))) : co A K P w := by
  obtain ⟨X, hx⟩ := mem_tangSpace.mp ht
  refine ⟨hP, fun a => ?_⟩
  let B := P * Matrix.diagonal (fun i => ((a ^ w i : kˣ) : k)) * P⁻¹
  have hb (v : Vec k n) : Scaled (X.act (matRep (A.comp K.subtype))) a v (B *ᵥ v) := by
    rw [hx]
    exact conj_scaled a P hP w v
  obtain ⟨g, hg, he⟩ := hK B (fun f hf =>
    (poly_pair X a (A.comp K.subtype) B hb f).vanish fun y => hf y y.property)
  refine ⟨g, hg, ?_⟩
  rw [he]
  exact P.nonsing_inv_mul_cancel_right _ (P.isUnit_iff_isUnit_det.mp hP)

end PW
