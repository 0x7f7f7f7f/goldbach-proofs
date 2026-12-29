import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Schur

noncomputable section
open scoped Classical Matrix
namespace UPEC

variable {k H : Type} [Field k] [Group H] {n m : ℕ}

section Embeddings

variable {r : H →* Mat k n} {U : Submodule k (Vec k n)}

theorem stable_embedding (hU : Stable r U) (hne : U ≠ ⊥) :
    ∃ m : ℕ, 0 < m ∧ ∃ (a : H →* Mat k m) (X : RecMat k n m),
      X ∈ HomSpace r a ∧ Function.Injective X.mulVec ∧ LinearMap.range X.mulVecLin = U := by
  let d := Module.finrank k U
  let e : Vec k d ≃ₗ[k] U := (Module.finBasis k U).equivFun.symm
  let X : RecMat k n d := LinearMap.toMatrix' (U.subtype.comp e.toLinearMap)
  have hX (x : Vec k d) : X *ᵥ x = e x := LinearMap.toMatrix'_mulVec _ _
  have hinj : Function.Injective X.mulVec := by
    intro x y h
    rw [hX, hX] at h
    exact e.injective (Subtype.ext h)
  have hrng : LinearMap.range X.mulVecLin = U := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, hX]
      exact (e x).property
    · intro hv
      refine ⟨e.symm ⟨v, hv⟩, ?_⟩
      rw [Matrix.mulVecLin_apply, hX, e.apply_symm_apply]
  let f (h : H) : U →ₗ[k] U := (r h).mulVecLin.restrict (hU h)
  let A (h : H) : Mat k d :=
    LinearMap.toMatrix' (e.symm.toLinearMap.comp ((f h).comp e.toLinearMap))
  have hact (h : H) (x : Vec k d) : X *ᵥ A h *ᵥ x = r h *ᵥ X *ᵥ x := by
    rw [hX, hX, show A h *ᵥ x = e.symm (f h (e x)) from LinearMap.toMatrix'_mulVec _ _,
      e.apply_symm_apply]
    rfl
  let a : H →* Mat k d :=
    { toFun := A
      map_one' := by
        apply Matrix.mulVec_injective
        funext x
        apply hinj
        rw [hact, map_one, Matrix.one_mulVec, Matrix.one_mulVec]
      map_mul' := by
        intro h g
        apply Matrix.mulVec_injective
        funext x
        apply hinj
        rw [hact, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hact, hact] }
  refine ⟨d, Nat.pos_of_ne_zero (fun h => hne (Submodule.finrank_eq_zero.mp h)), a,
    X, ?_, hinj, hrng⟩
  intro h
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (hact h x).symm

theorem stable_simple (hU : Stable r U) (hne : U ≠ ⊥) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : H →* Mat k m, Irr a ∧
      ∃ X : RecMat k n m, X ∈ HomSpace r a ∧ X ≠ 0 ∧ LinearMap.range X.mulVecLin ≤ U := by
  let S := {W : Submodule k (Vec k n) | W ≤ U ∧ Stable r W ∧ W ≠ ⊥}
  obtain ⟨W, ⟨hWU, hW, hneW⟩, hmin⟩ :=
    (measure fun W : Submodule k (Vec k n) => Module.finrank k W).wf.has_min S
      ⟨U, le_rfl, hU, hne⟩
  obtain ⟨d, hd, a, X, hX, hinj, hrng⟩ := stable_embedding hW hneW
  refine ⟨d, hd, a, ?_, X, hX, ?_, hrng.le.trans hWU⟩
  · intro W' hW'
    by_cases hbot : W' = ⊥
    · exact Or.inl hbot
    right
    have hmap : Function.Injective (Submodule.map X.mulVecLin) :=
      Submodule.map_injective_of_injective hinj
    have htop : Submodule.map X.mulVecLin ⊤ = W := (Submodule.map_top _).trans hrng
    have hle : Submodule.map X.mulVecLin W' ≤ W := (Submodule.map_mono le_top).trans htop.le
    apply hmap
    rw [htop]
    by_contra hne'
    apply hmin (Submodule.map X.mulVecLin W') ⟨hle.trans hWU, ?_, ?_⟩
    · exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne')
    · intro h v hv
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
      refine Submodule.mem_map.mpr ⟨a h *ᵥ x, hW' h x hx, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, (mem_homSpace.mp hX) h]
    · exact fun he => hbot (hmap (he.trans (Submodule.map_bot _).symm))
  · intro hzero
    apply hneW
    rw [← hrng, hzero, Matrix.mulVecLin_zero, LinearMap.range_zero]

end Embeddings

section Splittings

variable {r : H → Mat k n} {a : H → Mat k m}
  {X : RecMat k n m} {Y : RecMat k m n}

omit [Group H] in
theorem ss_retraction_of_injective (hr : SS r) (hX : X ∈ HomSpace r a)
    (hinj : Function.Injective X.mulVec) :
    ∃ Y : RecMat k m n, Y ∈ HomSpace a r ∧ Y * X = 1 := by
  obtain ⟨W, hW, hc⟩ := hr _ (hom_stable_range hX)
  let p := LinearMap.linearProjOfIsCompl W X.mulVecLin hinj hc
  have hleft (v : Vec k m) : p (X *ᵥ v) = v :=
    LinearMap.linearProjOfIsCompl_apply_left W X.mulVecLin hinj hc v
  have hright (w : Vec k n) (hw : w ∈ W) : p w = 0 :=
    LinearMap.linearProjOfIsCompl_apply_right' W X.mulVecLin hinj hc w hw
  refine ⟨LinearMap.toMatrix' p, ?_, ?_⟩
  · intro h
    apply Matrix.mulVec_injective
    funext v
    have hv : v ∈ LinearMap.range X.mulVecLin ⊔ W := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec, Matrix.mulVecLin_apply, Matrix.mulVec_add, map_add,
      map_add, hleft, hright w hw, hright _ (hW h w hw), add_zero, add_zero,
      Matrix.mulVec_mulVec, hX h, ← Matrix.mulVec_mulVec, hleft]
  · apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, hleft, Matrix.one_mulVec]

omit [Group H] in
theorem ss_section_of_surjective (hr : SS r) (hY : Y ∈ HomSpace a r)
    (hsurj : Function.Surjective Y.mulVec) :
    ∃ X : RecMat k n m, X ∈ HomSpace r a ∧ Y * X = 1 := by
  obtain ⟨W, hW, hc⟩ := hr _ (hom_stable_ker hY)
  let e := LinearEquiv.ofBijective (Y.mulVecLin.domRestrict W)
    ⟨LinearMap.injective_domRestrict_iff.mpr hc.symm.disjoint,
      (LinearMap.surjective_domRestrict_iff (f := Y.mulVecLin) hsurj).mpr hc.symm.codisjoint⟩
  let i := W.subtype.comp e.symm.toLinearMap
  have hi (x : Vec k m) : Y *ᵥ i x = x := e.apply_symm_apply x
  have himem (x : Vec k m) : i x ∈ W := (e.symm x).property
  refine ⟨LinearMap.toMatrix' i, ?_, ?_⟩
  · intro h
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    apply LinearMap.injOn_of_disjoint_ker (Set.Subset.refl _) hc.symm.disjoint
      (hW h _ (himem x)) (himem _)
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hi, Matrix.mulVec_mulVec, ← hY h,
      ← Matrix.mulVec_mulVec, hi]
  · apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, hi, Matrix.one_mulVec]

omit [Group H] in
theorem simple_retraction (hr : SS r) (ha : Irr a) (hX : X ∈ HomSpace r a) (hx : X ≠ 0) :
    ∃ Y : RecMat k m n, Y ∈ HomSpace a r ∧ Y * X = 1 :=
  ss_retraction_of_injective hr hX (hom_injective ha hX hx)

omit [Group H] in
theorem simple_section (hr : SS r) (ha : Irr a) (hY : Y ∈ HomSpace a r) (hy : Y ≠ 0) :
    ∃ X : RecMat k n m, X ∈ HomSpace r a ∧ Y * X = 1 :=
  ss_section_of_surjective hr hY (hom_surjective ha hY hy)

end Splittings

end UPEC
