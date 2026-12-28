import Mathlib

theorem Conjectures.Liuxiv.Oai157GradedPoint : (∀ (R : Type) [CommRing R] [IsLocalRing R]
    (M : ℤ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
  (∀ i, IsFiniteLength R (M i)) →
  (((∃ i, Nontrivial (M i)) ∧
    (∀ i j : ℤ, i < j → Subsingleton (M j →ₗ[R] M i)) ∧
    (∀ i (f : Module.End R (M i)), f * f = 0 → f = 0)) ↔
   ∃ r : ℤ, Nonempty (M r ≃ₗ[R] IsLocalRing.ResidueField R) ∧
     ∀ i, i ≠ r → Subsingleton (M i))) := by
  intro R _ _ M _ _ hfin
  have eqk (V : Type) [AddCommGroup V] [Module R V] (h : IsSimpleModule R V) :
      Nonempty (V ≃ₗ[R] IsLocalRing.ResidueField R) := by
    obtain ⟨I,hI,e⟩ := isSimpleModule_iff_quot_maximal.mp h
    rw [IsLocalRing.eq_maximalIdeal hI] at e
    exact e
  constructor
  · rintro ⟨⟨r,hr⟩,hl,hs⟩
    have one (i : ℤ) (hi : Nontrivial (M i)) :
        Nonempty (M i ≃ₗ[R] IsLocalRing.ResidueField R) := by
      obtain ⟨hn,ha⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (hfin i)
      have hw : WellFoundedGT (Submodule R (M i)) := isNoetherian_iff.mp hn
      obtain ⟨U,hU⟩ := IsCoatomic.exists_coatom (Submodule R (M i))
      obtain ⟨e⟩ := eqk _ (isSimpleModule_iff_isCoatom.mpr hU)
      rcases eq_bot_or_exists_atom_le U with h|⟨V,hV,hVU⟩
      · exact ⟨(U.quotEquivOfEqBot h).symm.trans e⟩
      obtain ⟨g⟩ := eqk _ (isSimpleModule_iff_isAtom.mpr hV)
      let t := e.trans g.symm
      let f : Module.End R (M i) := V.subtype.comp (t.toLinearMap.comp U.mkQ)
      have hf : f * f = 0 := by
        apply LinearMap.ext
        intro x
        have hx : U.mkQ (f x) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr
          (hVU (t (U.mkQ x)).property)
        change (t (U.mkQ (f x)) : M i) = 0
        rw [hx,map_zero]
        rfl
      have h0 := hs i f hf
      obtain ⟨z,hz⟩ := exists_ne (0 : IsLocalRing.ResidueField R)
      obtain ⟨x,hx⟩ := U.mkQ_surjective (e.symm z)
      have ee : t (U.mkQ x) = 0 := by
        apply Subtype.ext
        exact DFunLike.congr_fun h0 x
      apply False.elim
      apply hz
      apply e.symm.injective
      rw [map_zero,← hx]
      exact t.injective (ee.trans (map_zero t).symm)
    have contra (i j : ℤ) (hij : i < j) (hi : Nontrivial (M i)) (hj : Nontrivial (M j)) : False := by
      obtain ⟨e⟩ := one i hi
      obtain ⟨g⟩ := one j hj
      let u := g.trans e.symm
      have h : u.toLinearMap = 0 := (hl i j hij).elim _ _
      obtain ⟨x,hx⟩ := exists_ne (0 : M j)
      exact hx (u.injective (by simpa using DFunLike.congr_fun h x))
    refine ⟨r,one r hr,fun i h => ?_⟩
    rcases subsingleton_or_nontrivial (M i) with h'|h'
    · exact h'
    rcases lt_or_gt_of_ne h with hlt|hgt
    · exact (contra i r hlt h' hr).elim
    · exact (contra r i hgt hr h').elim
  · rintro ⟨r,⟨e⟩,h⟩
    have hsimple : IsSimpleModule R (M r) := isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal R,IsLocalRing.maximalIdeal.isMaximal R,⟨e⟩⟩
    refine ⟨⟨r,IsSimpleModule.nontrivial R (M r)⟩,?_,?_⟩
    · intro i j hij
      by_cases hi : i = r
      · have hj := h j (by omega)
        exact ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero,map_zero]⟩
      · have hh := h i hi
        exact ⟨fun f g => LinearMap.ext fun x => Subsingleton.elim _ _⟩
    · intro i f hf
      by_cases hi : i = r
      · subst i
        rcases f.injective_or_eq_zero with hin|hz
        · apply LinearMap.ext
          intro x
          apply hin
          change f (f x) = f 0
          rw [map_zero]
          exact DFunLike.congr_fun hf x
        · exact hz
      · have hh := h i hi
        exact LinearMap.ext fun x => Subsingleton.elim _ _
