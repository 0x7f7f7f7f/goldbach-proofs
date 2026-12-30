import Mathlib

theorem Conjectures.LanglandsBridges.V2PinnedAdjointSatakeInversion : (by
  classical
  exact
    ∀ (k L I T H : Type) [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
      [CommGroup T] (e f : I → L) (σ : Equiv.Perm I) (θ F : LieEquiv k L L)
      (D : T → LieEquiv k L L) (χ : I → T →* kˣ)
      (sat : H → T → k) (rev : H → H) (a : ℕ → H),
      LieSubalgebra.lieSpan k L (Set.range e ∪ Set.range f) = ⊤ →
      (∀ i, θ (e i) = -f i ∧ θ (f i) = -e i) →
      (∀ i, F (e i) = e (σ i) ∧ F (f i) = f (σ i)) →
      (∀ t i, D t (e i) = (χ i t : k) • e i ∧ D t (f i) = (χ i t⁻¹ : k) • f i) →
      Function.Injective sat → (∀ h t, sat (rev h) t = sat h t⁻¹) →
      let R := fun t => (D t).toLinearEquiv.toLinearMap.comp F.toLinearEquiv.toLinearMap
      (∀ j t, sat (a j) t = (R t).charpoly.coeff j) →
      (∀ t v, θ (R t v) = R t⁻¹ (θ v)) ∧ ∀ j, rev (a j) = a j) := by
  classical
  intro k L I T H _ _ _ _ _ e f σ θ F D χ sat rev a gen hθ hF hD inj hrev R hsat
  have inter (t : T) (v : L) : θ (R t v) = R t⁻¹ (θ v) := by
    change θ (D t (F v)) = D t⁻¹ (F (θ v))
    have hv : v ∈ LieSubalgebra.lieSpan k L (Set.range e ∪ Set.range f) := by rw [gen]; trivial
    induction hv using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rw [(hF i).1,(hD t (σ i)).1,map_smul,(hθ (σ i)).1,(hθ i).1,
          map_neg,(hF i).2,map_neg,(hD t⁻¹ (σ i)).2,inv_inv,smul_neg]
      · rw [(hF i).2,(hD t (σ i)).2,map_smul,(hθ (σ i)).2,(hθ i).2,
          map_neg,(hF i).1,map_neg,(hD t⁻¹ (σ i)).1,smul_neg]
    | zero => simp
    | add x y _ _ h g => simp only [map_add,h,g]
    | smul r x _ h => simp only [map_smul,h]
    | lie x y _ _ h g => simp only [LieEquiv.map_lie,h,g]
  refine ⟨inter,?_⟩
  intro j
  apply inj
  funext t
  have he : R t⁻¹ = θ.toLinearEquiv.conj (R t) := by
    apply LinearMap.ext
    intro v
    change R t⁻¹ v = θ (R t (θ.symm v))
    rw [inter,θ.apply_symm_apply]
  rw [hrev,hsat,hsat,he,LinearEquiv.charpoly_conj]
