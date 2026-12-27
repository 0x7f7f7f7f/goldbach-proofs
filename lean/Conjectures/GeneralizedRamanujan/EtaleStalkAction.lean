import Mathlib
/- EDGE II Appendix A, geometric fibers, and IV C3. -/
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe w v u v' u'
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (Φ : GrothendieckTopology.Point.{w} J)
  {D : Type u'} [Category.{v'} D] [HasColimitsOfSize.{w,w} D]

def onStalk (P : Cᵒᵖ ⥤ D) (a : Φ.fiber ⟶ Φ.fiber) :
    Φ.presheafFiber.obj P ⟶ Φ.presheafFiber.obj P :=
  Φ.presheafFiberDesc (fun X x => Φ.toPresheafFiber X (a.app X x) P) (by
    intro X Y f x
    rw [Φ.toPresheafFiber_w]
    exact congrArg (fun y => Φ.toPresheafFiber Y y P) (ConcreteCategory.congr_hom (a.naturality f) x).symm)

theorem germ_action (P : Cᵒᵖ ⥤ D) (a : Φ.fiber ⟶ Φ.fiber) (X : C) (x : Φ.fiber.obj X) :
    Φ.toPresheafFiber X x P ≫ onStalk Φ P a = Φ.toPresheafFiber X (a.app X x) P := by
  unfold onStalk
  apply Φ.toPresheafFiber_presheafFiberDesc _ _

theorem stalk_comp (P : Cᵒᵖ ⥤ D) (a b : Φ.fiber ⟶ Φ.fiber) :
    onStalk Φ P (a ≫ b) = onStalk Φ P a ≫ onStalk Φ P b := by
  apply Φ.presheafFiber_hom_ext
  intro X x
  rw [germ_action,← Category.assoc,germ_action,germ_action]
  rfl

theorem stalk_id (P : Cᵒᵖ ⥤ D) : onStalk Φ P (𝟙 _) = 𝟙 _ := by
  apply Φ.presheafFiber_hom_ext
  intro X x
  rw [germ_action,Category.comp_id]
  rfl

theorem stalk_natural {P Q : Cᵒᵖ ⥤ D} (f : P ⟶ Q) (a : Φ.fiber ⟶ Φ.fiber) :
    onStalk Φ P a ≫ Φ.presheafFiber.map f = Φ.presheafFiber.map f ≫ onStalk Φ Q a := by
  apply Φ.presheafFiber_hom_ext
  intro X x
  rw [← Category.assoc,germ_action,Φ.toPresheafFiber_naturality,
    ← Category.assoc,Φ.toPresheafFiber_naturality,Category.assoc,germ_action]


end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
universe u v w
variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ S)

def movePoint (a : Aut (Over.mk s)) :
    (Scheme.pointSmallEtale s).fiber ⟶ (Scheme.pointSmallEtale s).fiber :=
  Functor.whiskerLeft (Scheme.Etale.forget S) (coyoneda.map a.asIso.inv.op)

theorem move_one : movePoint s 1 = 𝟙 _ := by
  unfold movePoint
  simp
  rfl

theorem move_mul (a b : Aut (Over.mk s)) : movePoint s (a*b) = movePoint s b ≫ movePoint s a := by
  unfold movePoint
  change Functor.whiskerLeft _ (coyoneda.map (a.asIso.inv ≫ b.asIso.inv).op) = _
  rw [op_comp,coyoneda.map_comp,Functor.whiskerLeft_comp]
  rfl

variable {D : Type w} [Category.{v} D] [HasColimitsOfSize.{u,u} D]
def etaleAction (P : S.Etaleᵒᵖ ⥤ D) :
    Aut (Over.mk s) →* End ((Scheme.pointSmallEtale s).presheafFiber.obj P) where
  toFun a := End.of <| onStalk (Scheme.pointSmallEtale s) P (movePoint s a)
  map_one' := by rw [move_one,stalk_id];rfl
  map_mul' a b := by rw [move_mul,stalk_comp];rfl

theorem etale_natural {P Q : S.Etaleᵒᵖ ⥤ D} (f : P ⟶ Q) (a : Aut (Over.mk s)) :
    (etaleAction s P a).asHom ≫ (Scheme.pointSmallEtale s).presheafFiber.map f =
      (Scheme.pointSmallEtale s).presheafFiber.map f ≫ (etaleAction s Q a).asHom :=
  stalk_natural _ f (movePoint s a)



end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field
universe u v w
variable {S : Scheme.{u}} {F : Type u} [Field F] (s : Spec (.of F) ⟶ S)

def geometric : Spec (.of (AlgebraicClosure F)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F))) ≫ s

def galoisMap (a : absoluteGaloisGroup F) : Over.mk (geometric s) ⟶ Over.mk (geometric s) :=
  Over.homMk (Spec.map (CommRingCat.ofHom a.toAlgHom.toRingHom)) (by
    change _ ≫ (_ ≫ s) = _ ≫ s
    rw [← Category.assoc,← Spec.map_comp]
    congr 2
    ext x
    exact a.commutes x)

theorem gal_one : galoisMap s 1 = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of (AlgebraicClosure F))) = 𝟙 _
  rw [Spec.map_id]

theorem gal_mul (a b : absoluteGaloisGroup F) :
    galoisMap s (a*b) = galoisMap s a ≫ galoisMap s b := by
  apply Over.OverMorphism.ext
  exact Spec.map_comp (CommRingCat.ofHom b.toAlgHom.toRingHom) (CommRingCat.ofHom a.toAlgHom.toRingHom)

def galoisPoint : absoluteGaloisGroup F →* Aut (Over.mk (geometric s)) where
  toFun a := Aut.of {
    hom := galoisMap s a⁻¹
    inv := galoisMap s a
    hom_inv_id := by rw [← gal_mul,inv_mul_cancel,gal_one]
    inv_hom_id := by rw [← gal_mul,mul_inv_cancel,gal_one] }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    change galoisMap s (1 : absoluteGaloisGroup F)⁻¹ = 𝟙 _
    rw [inv_one,gal_one]
  map_mul' a b := by
    apply Aut.ext
    apply Iso.ext
    change galoisMap s (a*b)⁻¹ = galoisMap s b⁻¹ ≫ galoisMap s a⁻¹
    rw [mul_inv_rev,gal_mul]

variable {D : Type w} [Category.{v} D] [HasColimitsOfSize.{u,u} D]
def galoisStalk (P : S.Etaleᵒᵖ ⥤ D) :
    absoluteGaloisGroup F →* End ((Scheme.pointSmallEtale (geometric s)).presheafFiber.obj P) :=
  (etaleAction (geometric s) P).comp (galoisPoint s)


end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R]

abbrev moduleFiber (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) :=
  (Scheme.pointSmallEtale (geometric s)).presheafFiber.obj P

def stalkRepresentation (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) :
    Representation R (absoluteGaloisGroup F) (moduleFiber s P) :=
  (ModuleCat.endRingEquiv (moduleFiber s P)).toMonoidHom.comp (galoisStalk s P)

def stalkMap {P Q : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R} (f : P ⟶ Q) :
    moduleFiber s P →ₗ[R] moduleFiber s Q :=
  ((Scheme.pointSmallEtale (geometric s)).presheafFiber.map f).hom

theorem intertwine {P Q : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R} (f : P ⟶ Q)
    (a : absoluteGaloisGroup F) (x : moduleFiber s P) :
    stalkMap s f (stalkRepresentation s P a x) = stalkRepresentation s Q a (stalkMap s f x) :=
  ConcreteCategory.congr_hom (etale_natural (geometric s) f (galoisPoint s a)) x


end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R]

def germ (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) (X : S.Etale)
    (x : Over.mk (geometric s) ⟶ (Scheme.Etale.forget S).obj X) :
    P.obj (op X) →ₗ[R] moduleFiber s P :=
  ((Scheme.pointSmallEtale (geometric s)).toPresheafFiber X x P).hom

theorem galois_germ (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) (a : absoluteGaloisGroup F)
    (X : S.Etale) (x : Over.mk (geometric s) ⟶ (Scheme.Etale.forget S).obj X)
    (v : P.obj (op X)) :
    stalkRepresentation s P a (germ s P X x v) = germ s P X (galoisMap s a ≫ x) v :=
  ConcreteCategory.congr_hom (germ_action (Scheme.pointSmallEtale (geometric s)) P
    (movePoint (geometric s) (galoisPoint s a)) X x) v

theorem every_germ (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) (v : moduleFiber s P) :
    ∃ (X : S.Etale) (x : Over.mk (geometric s) ⟶ (Scheme.Etale.forget S).obj X)
      (w : P.obj (op X)), germ s P X x w = v :=
  (Scheme.pointSmallEtale (geometric s)).toPresheafFiber_jointly_surjective v



end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open Field CategoryTheory AlgebraicGeometry
variable {F B E : Type} [Field F] [CommRing B] [CommRing E]

theorem essential_stabilizer {f : B →+* E} (hf : f.EssFiniteType) (b : E →+* AlgebraicClosure F)
    (hb : ∀ g : absoluteGaloisGroup F, (g.toAlgHom.toRingHom.comp b).comp f = b.comp f) :
    ∃ H : Subgroup (absoluteGaloisGroup F), IsOpen (H : Set (absoluteGaloisGroup F)) ∧
      ∀ g ∈ H, g.toAlgHom.toRingHom.comp b = b := by
  let H : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    ⨅ i : hf.finset, MulAction.stabilizer _ (b i.val)
  have ho : IsOpen (H : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := by
    simp only [H,Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (b i.val)
  refine ⟨H,ho,?_⟩
  intro g hg
  apply hf.ext (hb g)
  intro x hx
  exact Subgroup.mem_iInf.mp hg ⟨x,hx⟩

variable {S X : Scheme.{0}} (s : Spec (.of F) ⟶ S)

theorem fixed_base (a : absoluteGaloisGroup F) :
    Spec.map (CommRingCat.ofHom a.toAlgHom.toRingHom) ≫ geometric s = geometric s :=
  Over.w (galoisMap s a)

theorem lift_open (f : X ⟶ S) [LocallyOfFiniteType f]
    (t : Spec (.of (AlgebraicClosure F)) ⟶ X) (ht : t ≫ f = geometric s) :
    ∃ H : Subgroup (absoluteGaloisGroup F), IsOpen (H : Set (absoluteGaloisGroup F)) ∧
      ∀ g ∈ H, Spec.map (CommRingCat.ofHom g.toAlgHom.toRingHom) ≫ t = t := by
  obtain ⟨⟨x,b⟩,rfl⟩ := (Scheme.SpecToEquivOfField (AlgebraicClosure F) X).symm.surjective t
  change (Spec.map b ≫ X.fromSpecResidueField x) ≫ f = _ at ht
  rw [Category.assoc,← f.SpecMap_residueFieldMap_fromSpecResidueField] at ht
  have hf : (f.residueFieldMap x).hom.EssFiniteType :=
    (LocallyOfFiniteType.stalkMap f x).residueFieldMap
  have hb (g : absoluteGaloisGroup F) :
      (g.toAlgHom.toRingHom.comp b.hom).comp (f.residueFieldMap x).hom =
        b.hom.comp (f.residueFieldMap x).hom := by
    have e := fixed_base s g
    rw [← ht,← Category.assoc,← Category.assoc,← Category.assoc,
      cancel_mono,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp] at e
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  obtain ⟨H,ho,h⟩ := essential_stabilizer hf b.hom hb
  refine ⟨H,ho,?_⟩
  intro g hg
  change Spec.map _ ≫ (Spec.map b ≫ X.fromSpecResidueField x) = Spec.map b ≫ _
  rw [← Category.assoc,← Spec.map_comp]
  have e : b ≫ CommRingCat.ofHom g.toAlgHom.toRingHom = b := by
    ext y
    exact DFunLike.congr_fun (h g hg) y
  rw [e]


end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R]

theorem open_subgroup_fixed (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) (v : moduleFiber s P) :
    ∃ H : Subgroup (absoluteGaloisGroup F), IsOpen (H : Set (absoluteGaloisGroup F)) ∧
      ∀ g ∈ H, stalkRepresentation s P g v = v := by
  obtain ⟨X,x,w,rfl⟩ := every_germ s P v
  obtain ⟨H,ho,h⟩ := lift_open s X.hom x.left (Over.w x)
  refine ⟨H,ho,?_⟩
  intro g hg
  have e : galoisMap s g ≫ x = x := Over.OverMorphism.ext (h g hg)
  rw [galois_germ,e]

theorem locally_constant_orbit (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) (v : moduleFiber s P) :
    IsLocallyConstant (fun g => stalkRepresentation s P g v) := by
  obtain ⟨H,ho,h⟩ := open_subgroup_fixed s P v
  intro t
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have op : IsOpen {x | g⁻¹*x ∈ H} := ho.preimage (continuous_const.mul continuous_id)
  apply Filter.mem_of_superset (op.mem_nhds (show g ∈ {x | g⁻¹*x ∈ H} by simp))
  intro x hx
  change stalkRepresentation s P x v ∈ t
  rw [← mul_inv_cancel_left g x,map_mul,mul_apply_eq_comp,h _ hx]
  exact hg


end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R]

theorem open_kernel (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) [Finite (moduleFiber s P)] :
    IsOpen ((stalkRepresentation s P).ker : Set (absoluteGaloisGroup F)) := by
  let ρ := stalkRepresentation s P
  have e : (ρ.ker : Set (absoluteGaloisGroup F)) = ⋂ v : moduleFiber s P, {g | ρ g v = v} := by
    ext g
    simp only [SetLike.mem_coe,MonoidHom.mem_ker,Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h v => by rw [h,one_apply_eq_self],fun h => LinearMap.ext h⟩
  rw [e]
  exact isOpen_iInter_of_finite fun v => locally_constant_orbit s P v {v}

def finiteAction (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) :
    (absoluteGaloisGroup F ⧸ (stalkRepresentation s P).ker) →* Module.End R (moduleFiber s P) :=
  QuotientGroup.lift _ (stalkRepresentation s P) le_rfl

theorem finiteAction_spec (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) (a : absoluteGaloisGroup F) :
    finiteAction s P (QuotientGroup.mk a) = stalkRepresentation s P a := rfl

theorem finite_quotient (P : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R) [Finite (moduleFiber s P)] :
    Finite (absoluteGaloisGroup F ⧸ (stalkRepresentation s P).ker) := by
  have fin : Finite (Module.End R (moduleFiber s P)) :=
    Finite.of_injective (fun f => (f : moduleFiber s P → moduleFiber s P))
      (fun _ _ h => LinearMap.ext (congrFun h))
  apply Finite.of_injective (finiteAction s P)
  intro x y
  induction x using QuotientGroup.induction_on with
  | _ a =>
    induction y using QuotientGroup.induction_on with
    | _ b =>
      intro e
      apply QuotientGroup.eq.mpr
      rw [MonoidHom.mem_ker,map_mul]
      change stalkRepresentation s P a = stalkRepresentation s P b at e
      rw [← e,← map_mul,inv_mul_cancel,map_one]



end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
open ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
theorem Conjectures.GeneralizedRamanujan.EtaleStalkAction :
  (by
  classical
  exact ∀ (S : AlgebraicGeometry.Scheme.{0}) (F : Type) [Field F] (s : Quiver.Hom (AlgebraicGeometry.Spec (CommRingCat.of F)) S) (R : Type) [CommRing R] (P : CategoryTheory.Functor (Opposite S.Etale) (ModuleCat.{0} R)), let t := CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))) s; let Φ := AlgebraicGeometry.Scheme.pointSmallEtale t; let M := Φ.presheafFiber.obj P; ∃ ρ : Representation R (Field.absoluteGaloisGroup F) M, (∀ (a : Field.absoluteGaloisGroup F) (X : S.Etale) (x : Quiver.Hom (CategoryTheory.Over.mk t) ((AlgebraicGeometry.Scheme.Etale.forget S).obj X)), ∃ y : Quiver.Hom (CategoryTheory.Over.mk t) ((AlgebraicGeometry.Scheme.Etale.forget S).obj X), y.left = CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Spec.map (CommRingCat.ofHom a.toAlgHom.toRingHom)) x.left ∧ ∀ v : P.obj (Opposite.op X), ρ a ((Φ.toPresheafFiber X x P).hom v) = (Φ.toPresheafFiber X y P).hom v) ∧ (∀ v : M, IsLocallyConstant (fun a => ρ a v)) ∧ (Finite M → IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup F)) ∧ Finite (Field.absoluteGaloisGroup F ⧸ ρ.ker))) := by
  intro S F _ s R _ P t Φ M
  refine ⟨stalkRepresentation s P,?_,locally_constant_orbit s P,?_⟩
  · intro a X x
    exact ⟨CategoryTheory.CategoryStruct.comp (galoisMap s a) x,rfl,galois_germ s P a X x⟩
  · intro hf
    have fin : Finite (moduleFiber s P) := hf
    exact ⟨open_kernel s P,finite_quotient s P⟩
