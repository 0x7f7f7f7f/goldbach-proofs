import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Adeles

theorem Conjectures.GeneralizedRamanujan.RationalAdelicIntersection : (by
  classical
  exact ∀ (F : Type) [Field F] (n : ℕ),
    let R := MvPolynomial (Bool × Fin n × Fin n) F
    let val := fun (K : Type) [Field K] (x : Matrix.GeneralLinearGroup (Fin n) K)
      (i : Bool × Fin n × Fin n) => if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2
    let B := AlgebraicClosure F
    let P := ∀ (K : Type) [Field K] [Algebra F K], Subgroup (Matrix.GeneralLinearGroup (Fin n) K)
    let cut := fun (S : Set R) (H : P) =>
      (∀ (K : Type) [Field K] [Algebra F K] (x : Matrix.GeneralLinearGroup (Fin n) K),
        x ∈ H K ↔ ∀ p ∈ S, MvPolynomial.eval₂ (algebraMap F K) (val K x) p = 0) ∧
      ∀ p : MvPolynomial (Bool × Fin n × Fin n) B,
        (∀ x ∈ H B, MvPolynomial.eval (val B x) p = 0) →
        p ∈ Ideal.span (MvPolynomial.map (algebraMap F B) '' S)
    ∀ (S T : Set R) (H G : P), cut S H → cut T G → H B ≤ G B →
      ∀ (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
        (v : ResearchSupport.Defs.Ramanujan.Place F) (x : G F),
        let emb := fun (w : ResearchSupport.Defs.Ramanujan.Place F) =>
          ResearchSupport.Defs.Ramanujan.embedLocal w
        let image := fun (w : ResearchSupport.Defs.Ramanujan.Place F) =>
          Matrix.GeneralLinearGroup.map (emb w) x.val
        let loc := fun (w : ResearchSupport.Defs.Ramanujan.Place F) =>
          letI := (emb w).toAlgebra
          H (ResearchSupport.Defs.Ramanujan.LocalField w)
        (image v ∈ loc v ↔ x.val ∈ H F) ∧
        (x.val ∈ H F ↔ (∀ w, image w ∈ loc w) ∧
          ∀ᶠ w in Filter.cofinite, ∀ i j, (image w).val i j ∈ ResearchSupport.Defs.Ramanujan.LocalIntegers w ∧
            ((image w)⁻¹).val i j ∈ ResearchSupport.Defs.Ramanujan.LocalIntegers w) ∧
        (∀ w : ResearchSupport.Defs.Ramanujan.Place F,
          letI := (emb w).toAlgebra
          loc w ≤ G (ResearchSupport.Defs.Ramanujan.LocalField w))) := by
  classical
  intro F _ n R val B P cut S T H G hH hG incl k _ _ _ _ v x emb image loc
  have descend (K : Type) [Field K] [Algebra F K] : H K ≤ G K := by
    intro y hy
    apply (hG.1 K y).mpr
    intro p hp
    have mem : MvPolynomial.map (algebraMap F B) p ∈
        Ideal.span (MvPolynomial.map (algebraMap F B) '' S) := by
      apply hH.2
      intro u hu
      rw [MvPolynomial.eval_map]
      exact (hG.1 B u).mp (incl hu) p hp
    let L := AlgebraicClosure K
    let a : K →+* L := algebraMap K L
    let b : B →ₐ[F] L := IsAlgClosed.lift
    let e := MvPolynomial.eval₂Hom b.toRingHom (a ∘ val K y)
    have ev (q : R) : e (MvPolynomial.map (algebraMap F B) q) =
        a (MvPolynomial.eval₂ (algebraMap F K) (val K y) q) := by
      induction q using MvPolynomial.induction_on with
      | C c =>
        dsimp only [e]
        rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂_C]
        exact (b.commutes c).trans (IsScalarTower.algebraMap_apply F K L c)
      | add u z hu hz => rw [map_add, map_add, hu, hz, MvPolynomial.eval₂_add, map_add]
      | mul_X u i hu =>
        rw [map_mul, map_mul, hu, MvPolynomial.map_X, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_X, map_mul]
        apply congrArg (a (MvPolynomial.eval₂ (algebraMap F K) (val K y) u) * ·)
        change MvPolynomial.eval₂ b.toRingHom (a ∘ val K y) (MvPolynomial.X i) = _
        rw [MvPolynomial.eval₂_X]
        rfl
    have le : Ideal.span (MvPolynomial.map (algebraMap F B) '' S) ≤ RingHom.ker e := by
      apply Ideal.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, ev, (hH.1 K y).mp hy q hq, map_zero]
    apply a.injective
    rw [map_zero, ← ev]
    exact le mem
  have test (w : ResearchSupport.Defs.Ramanujan.Place F) : image w ∈ loc w ↔ x.val ∈ H F := by
    let _ := (emb w).toAlgebra
    let K := ResearchSupport.Defs.Ramanujan.LocalField w
    have entry (i : Bool × Fin n × Fin n) : val K (image w) i = emb w (val F x.val i) := by
      dsimp only [val, image]
      rw [← map_inv]
      split <;> exact Matrix.GeneralLinearGroup.map_apply ..
    have ev (p : R) : MvPolynomial.eval₂ (algebraMap F K) (val K (image w)) p =
        emb w (MvPolynomial.eval₂ (algebraMap F F) (val F x.val) p) := by
      induction p using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]; rfl
      | add u z hu hz => rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add, hu, hz]
      | mul_X u i hu =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, map_mul, MvPolynomial.eval₂_X,
          MvPolynomial.eval₂_X, hu, entry]
    rw [show image w ∈ loc w ↔ _ from (hH.1 K (image w)), hH.1 F x.val]
    constructor
    · intro h p hp
      apply (emb w).injective
      rw [map_zero, ← ev]
      exact h p hp
    · intro h p hp
      rw [ev, h p hp, map_zero]
  refine ⟨test v, ⟨fun h => ⟨fun w => (test w).mpr h, ?_⟩, fun h => (test v).mp (h.1 v)⟩, ?_⟩
  · apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    simp only [image, ← map_inv, Matrix.GeneralLinearGroup.map_apply]
    exact (ResearchSupport.Defs.Ramanujan.integralAlmostEverywhere k (x.val.val i j)).and
      (ResearchSupport.Defs.Ramanujan.integralAlmostEverywhere k ((x.val⁻¹).val i j))
  · intro w
    let _ := (emb w).toAlgebra
    exact descend _
