import Conjectures.GeneralizedRamanujan.InertiaCompatibleTriple.EigenDoubleLift
import Conjectures.GeneralizedRamanujan.LoweringRigidity
import Conjectures.GeneralizedRamanujan.KillingDoubleImage

namespace ResearchSupport.Defs.Ramanujan
noncomputable section

/-- Average the linear lifting equation before correcting the lowering element.
The finite inertia action may be nonabelian and of arbitrary order. -/
theorem compatibleTriple (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    (I : Type) [Group I] [Fintype I]
    (ι : I → L ≃ₗ⁅ℂ⁆ L) (σ : L ≃ₗ⁅ℂ⁆ L) (τ : Equiv.Perm I) (z : ℂˣ) (e : L)
    (hi : ∀ i j v, ι i (ι j v) = ι (i*j) v)
    (ht : ∀ i v, σ (ι i v) = ι (τ i) (σ v))
    (hs : Module.End.IsSemisimple σ.toLinearEquiv.toLinearMap)
    (hz : σ e = (z : ℂ) • e) (hie : ∀ i, ι i e = e)
    (hd : ∃ a : L, ⁅e, ⁅e,a⁆⁆ = (-2 : ℂ) • e)
    (he : e ≠ 0) (hn : IsNilpotent (LieAlgebra.ad ℂ L e)) :
    ∃ h f, IsSl2Triple h e f ∧ σ h = h ∧ σ f = (↑z⁻¹ : ℂ) • f ∧
      ∀ i, ι i h = h ∧ ι i f = f := by
  obtain ⟨x,hx,hzx⟩ := eigenDoubleLift e σ z hs hz hd
  let c : ℂ := (Fintype.card I : ℂ)⁻¹
  let y := c • ∑ i, ι i x
  have iy (j : I) : ι j y = y := by
    unfold y
    rw [map_smul, map_sum]
    simp_rw [hi]
    exact congrArg (c • ·) (Equiv.sum_comp (Equiv.mulLeft j) (fun i => ι i x))
  have sy : (z : ℂ) • σ y = y := by
    unfold y
    rw [map_smul, map_sum, smul_comm, Finset.smul_sum]
    have eqi (i : I) : (z : ℂ) • σ (ι i x) = ι (τ i) x := by
      rw [ht, ← map_smul, hzx]
    simp_rw [eqi]
    exact congrArg (c • ·) (Equiv.sum_comp τ (fun i => ι i x))
  let D := (LieAlgebra.ad ℂ L e) ^ 2
  have eq (i : I) : D (ι i x) = (-2 : ℂ) • e := by
    have hu := congrArg (ι i) hx
    rw [LieEquiv.map_lie, LieEquiv.map_lie, map_smul, hie] at hu
    exact hu
  have hy : D y = (-2 : ℂ) • e := by
    unfold y
    rw [map_smul, map_sum]
    simp_rw [eq]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card I : ℂ) ≠ 0) _
  obtain ⟨f,hf⟩ := liftDoubleBracket e y he hn hy
  have sh : σ ⁅e,y⁆ = ⁅e,y⁆ := by rw [LieEquiv.map_lie, hz, smul_lie, ← lie_smul, sy]
  have rigid := (Conjectures.GeneralizedRamanujan.LoweringRigidity L _ e f hf).2
  refine ⟨_,f,hf,sh,rigid σ z sh hz,fun i => ?_⟩
  have ih : ι i ⁅e,y⁆ = ⁅e,y⁆ := by rw [LieEquiv.map_lie, hie, iy]
  exact ⟨ih,by simpa using rigid (ι i) 1 ih (by simp [hie])⟩


/-- The subalgebra need not be invariant under either of the acting groups.
It is used only to solve the initial linear equation. -/
theorem tripleInAmbient (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    (S : LieSubalgebra ℂ L) [LieAlgebra.IsKilling ℂ S]
    (I : Type) [Group I] [Fintype I] (ι : I → L ≃ₗ⁅ℂ⁆ L)
    (σ : L ≃ₗ⁅ℂ⁆ L) (τ : Equiv.Perm I) (z : ℂˣ) (e : L)
    (hi : ∀ i j v, ι i (ι j v) = ι (i*j) v)
    (ht : ∀ i v, σ (ι i v) = ι (τ i) (σ v))
    (hs : Module.End.IsSemisimple σ.toLinearEquiv.toLinearMap)
    (hz : σ e = (z : ℂ) • e) (hie : ∀ i, ι i e = e)
    (he : e ∈ S) (hn : IsNilpotent (LieAlgebra.ad ℂ L e)) :
    ∃ h f, (IsSl2Triple h e f ∨ (e = 0 ∧ h = 0 ∧ f = 0)) ∧
      σ h = h ∧ σ f = (↑z⁻¹ : ℂ) • f ∧ ∀ i, ι i h = h ∧ ι i f = f := by
  by_cases h0 : e = 0
  · exact ⟨0,0,Or.inr ⟨h0,rfl,rfl⟩,by simp⟩
  let a : S := ⟨e,he⟩
  have hn' : IsNilpotent (LieAlgebra.ad ℂ S a) := by
    obtain ⟨k,hk⟩ := hn
    refine ⟨k,?_⟩
    ext x
    have hu (m : ℕ) :
        (↑(((LieAlgebra.ad ℂ S a) ^ m) x) : L) = ((LieAlgebra.ad ℂ L e) ^ m) (x : L) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ' (LieAlgebra.ad ℂ L e), mul_apply_eq_comp, mul_apply_eq_comp]
        exact congrArg (fun y : L => ⁅e,y⁆) ih
    simpa [hk] using hu k
  obtain ⟨x,hx⟩ := Conjectures.GeneralizedRamanujan.KillingDoubleImage S a hn'
  obtain ⟨h,f,hf,rest⟩ := compatibleTriple L I ι σ τ z e hi ht hs hz hie
    ⟨(x : L),congrArg Subtype.val hx⟩ h0 hn
  exact ⟨h,f,Or.inl hf,rest⟩

end
end ResearchSupport.Defs.Ramanujan
