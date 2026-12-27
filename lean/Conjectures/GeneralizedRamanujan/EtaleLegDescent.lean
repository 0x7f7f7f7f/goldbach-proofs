import Conjectures.GeneralizedRamanujan.FrobeniusGraphSupport
/- EDGE II line 198. Descent of the ordered legs from affine overlap tests. -/
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj LegGeometry
variable {X : Scheme.{0}} {J : Type} {Y : Over X} {W : J → Over X}

theorem relative_effective (p : ∀ i, W i ⟶ Y)
    (h : EffectiveEpiFamily (fun i => (W i).left) (fun i => (p i).left)) :
    EffectiveEpiFamily W p := by
  let q := fun i => (p i).left
  have ex {T : Over X} (e : ∀ i, W i ⟶ T)
      (c : ∀ {D : Over X} (i j : J) (u : D ⟶ W i) (v : D ⟶ W j), u ≫ p i = v ≫ p j → u ≫ e i = v ≫ e j) :
      ∃! m : Y ⟶ T, ∀ i, p i ≫ m = e i := by
    let d := fun i => (e i).left
    have hc {Z : Scheme.{0}} (i j : J) (u : Z ⟶ (W i).left) (v : Z ⟶ (W j).left)
        (a : u ≫ q i = v ≫ q j) : u ≫ d i = v ≫ d j := by
      let D := Over.mk (u ≫ (W i).hom)
      let u' : D ⟶ W i := Over.homMk u rfl
      have b : v ≫ (W j).hom = u ≫ (W i).hom := by
        change u ≫ (p i).left = v ≫ (p j).left at a
        rw [← Over.w (p j),← Category.assoc,← a,Category.assoc,Over.w]
      let v' : D ⟶ W j := Over.homMk v b
      exact congrArg (fun m : D ⟶ T => m.left) (c i j u' v' (Over.OverMorphism.ext a))
    let l := EffectiveEpiFamily.desc _ q d hc
    have hl (i : J) : q i ≫ l = d i := EffectiveEpiFamily.fac _ q d hc i
    have hw : l ≫ T.hom = Y.hom := by
      apply EffectiveEpiFamily.hom_ext _ q
      intro i
      rw [← Category.assoc,hl]
      exact (Over.w (e i)).trans (Over.w (p i)).symm
    refine ⟨Over.homMk l hw,fun i => Over.OverMorphism.ext (hl i),?_⟩
    intro m hm
    apply Over.OverMorphism.ext
    apply EffectiveEpiFamily.hom_ext _ q
    intro i
    exact (congrArg (fun t : W i ⟶ T => t.left) (hm i)).trans (hl i).symm
  exact ⟨⟨{
    desc := fun e c => (ex e c).choose
    fac := fun e c i => (ex e c).choose_spec.1 i
    uniq := fun e c m hm => (ex e c).choose_spec.2 m hm }⟩⟩


end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj LegGeometry Opposite
variable {k : Type} [Field k] {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] {Y : Scheme.{0}}

def ringMap (q : Y ⟶ Spec (CommRingCat.of B)) : B →+* Γ(Y, ⊤) :=
  ((ΓSpec.adjunction.homEquiv Y (op (CommRingCat.of B))).symm q).unop.hom

theorem ringMap_comp (q : Y ⟶ Spec (CommRingCat.of B)) (f : A →+* B) :
    ringMap (q ≫ Spec.map (CommRingCat.ofHom f)) = (ringMap q).comp f := by
  exact congrArg (fun t : op Γ(Y, ⊤) ⟶ op (CommRingCat.of A) => t.unop.hom)
    (ΓSpec.adjunction.homEquiv_naturality_right_symm q (CommRingCat.ofHom f).op)

theorem ringMap_factor (q : Y ⟶ Spec (CommRingCat.of B)) :
    Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (ringMap q)) = q := by
  exact (ΓSpec.adjunction.homEquiv Y (op (CommRingCat.of B))).apply_symm_apply q

theorem affine_pair (f : A →ₐ[k] B) (g : A →ₐ[k] C)
    (r : Y ⟶ (affine k B).left) (s : Y ⟶ (affine k C).left)
    (e : r ≫ (specOver f).left = s ≫ (specOver g).left) :
    ∃ (D : CommAlgCat.{0} k) (u : B →ₐ[k] D) (v : C →ₐ[k] D) (l : Y ⟶ (affine k D).left),
      u.comp f = v.comp g ∧ l ≫ (specOver u).left = r ∧ l ≫ (specOver v).left = s := by
  have t : (ringMap r).comp f.toRingHom = (ringMap s).comp g.toRingHom :=
    (ringMap_comp r f.toRingHom).symm.trans ((congrArg ringMap e).trans (ringMap_comp s g.toRingHom))
  let a := (ringMap r).comp (algebraMap k B)
  let : Algebra k Γ(Y, ⊤) := a.toAlgebra
  let u : B →ₐ[k] Γ(Y, ⊤) := { ringMap r with commutes' := fun _ => rfl }
  have hv (x : k) : ringMap s (algebraMap k C x) = a x := by
    have h := DFunLike.congr_fun t (algebraMap k A x)
    change ringMap r (f (algebraMap k A x)) = ringMap s (g (algebraMap k A x)) at h
    rw [f.commutes,g.commutes] at h
    exact h.symm
  let v : C →ₐ[k] Γ(Y, ⊤) := { ringMap s with commutes' := hv }
  refine ⟨CommAlgCat.of k Γ(Y, ⊤), u,v,Y.toSpecΓ,?_,ringMap_factor r,ringMap_factor s⟩
  ext x
  exact DFunLike.congr_fun t x


end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
noncomputable section
open CategoryTheory AlgebraicGeometry LegGeometry
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]
    {J : Type} {B : J → CommAlgCat.{0} k} (f : ∀ i, A →ₐ[k] B i)
    {X : Over (base k)} {n : ℕ}

theorem effective_legs
    (hp : Presieve.ofArrows (fun i => (affine k (B i)).left) (fun i => (specOver (f i)).left)
      ∈ Scheme.precoverage @Etale (affine k A).left) :
    EffectiveEpiFamily (fun i => affine k (B i)) (fun i => specOver (f i)) := by
  apply relative_effective
  have he : Presieve.ofArrows (fun i => (affine k (B i)).left) (fun i => (specOver (f i)).left)
      ∈ Scheme.fppfPrecoverage (affine k A).left :=
    Scheme.precoverage_mono (P := @Etale) (Q := @Flat ⊓ @LocallyOfFinitePresentation)
      (fun _ _ _ _ => ⟨inferInstance,inferInstance⟩) _ hp
  rw [← Sieve.effectiveEpimorphic_family,Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Z
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
    (yoneda.obj Z)).isSheafFor _ (Precoverage.generate_mem_toGrothendieck he)

theorem glue_legs
    (hp : Presieve.ofArrows (fun i => (affine k (B i)).left) (fun i => (specOver (f i)).left)
      ∈ Scheme.precoverage @Etale (affine k A).left)
    (t : ∀ i, Positions X (B i) n)
    (h : ∀ i j (D : CommAlgCat.{0} k) (u : B i →ₐ[k] D) (v : B j →ₐ[k] D),
      u.comp (f i) = v.comp (f j) → ∀ a, specOver u ≫ t i a = specOver v ≫ t j a) :
    ∃! x : Positions X A n, ∀ i a, specOver (f i) ≫ x a = t i a := by
  have := effective_legs f hp
  let p := fun i => specOver (f i)
  have e (a : Fin n) {Y : Over (base k)} (i j : J) (r : Y ⟶ affine k (B i))
      (s : Y ⟶ affine k (B j)) (d : r ≫ p i = s ≫ p j) : r ≫ t i a = s ≫ t j a := by
    obtain ⟨D,u,v,l,huv,hr,hs⟩ := affine_pair (f i) (f j) r.left s.left
      (congrArg (fun z : Y ⟶ affine k A => z.left) d)
    apply Over.OverMorphism.ext
    have q := congrArg (fun z : affine k D ⟶ X => l ≫ z.left) (h i j D u v huv a)
    simp only [Over.comp_left,← Category.assoc,hr,hs] at q
    exact q
  refine ⟨fun a => EffectiveEpiFamily.desc _ p (fun i => t i a) (e a),?_,?_⟩
  · exact fun i a => EffectiveEpiFamily.fac _ p (fun j => t j a) (e a) i
  · intro z hz
    funext a
    exact EffectiveEpiFamily.uniq _ p (fun i => t i a) (e a) (z a) (fun i => hz i a)


end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka
theorem Conjectures.GeneralizedRamanujan.EtaleLegDescent :
  (by
  classical
  exact ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] (J : Type) (B : J → CommAlgCat.{0} k) (f : ∀ i, A →ₐ[k] B i) (X : CategoryTheory.Over (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.base k)) (n : ℕ), CategoryTheory.Presieve.ofArrows (fun i => (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.affine k (B i)).left) (fun i => (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.specOver (f i)).left) ∈ AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.affine k A).left → ∀ t : ∀ i, ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Positions X (B i) n, (∀ i j (D : CommAlgCat.{0} k) (u : B i →ₐ[k] D) (v : B j →ₐ[k] D), u.comp (f i) = v.comp (f j) → ∀ a, CategoryTheory.CategoryStruct.comp (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.specOver u) (t i a) = CategoryTheory.CategoryStruct.comp (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.specOver v) (t j a)) → ∃! x : ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Positions X A n, ∀ i a, CategoryTheory.CategoryStruct.comp (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.specOver (f i)) (x a) = t i a) := by
  classical
  intro k _ A _ _ J B f X n hp t h
  exact ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.glue_legs f hp t h
