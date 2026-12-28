import Conjectures.GeneralizedRamanujan.IndependentEtaleLegs

/- EDGE volume II, Appendix A line 142. Independent lifts at residue levels and continuous integral action. -/
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
variable {ℓ : ℕ} [Fact ℓ.Prime] {m n : ℕ} {A B C : AddCommGrpCat.{2}}

def Killed (ℓ m : ℕ) (A : AddCommGrpCat.{2}) : Prop := ∀ x : A, ℓ ^ m • x = 0

def integralAt (h : Killed ℓ m A) : ModuleCat.{2} ℤ_[ℓ] :=
  letI : Module (ZMod (ℓ ^ m)) A := AddCommGroup.zmodModule h
  letI := Module.compHom A (PadicInt.toZModPow m (p := ℓ))
  ModuleCat.of ℤ_[ℓ] A

theorem smul_at (h : Killed ℓ m A) (z : ℤ_[ℓ]) (x : integralAt h)
    (k : ℕ) (hk : (k : ZMod (ℓ ^ m)) = PadicInt.toZModPow m z) :
    z • x = k • x := by
  let _ : Module (ZMod (ℓ ^ m)) A := AddCommGroup.zmodModule h
  let y : A := x
  change PadicInt.toZModPow m z • y = k • y
  rw [← hk, Nat.cast_smul_eq_nsmul]

def linearAt (h : Killed ℓ m A) (g : Killed ℓ n B) (e : n ≤ m) (f : A ⟶ B) :
    integralAt h ⟶ integralAt g :=
  let t : integralAt h →+ integralAt g := f.hom
  ModuleCat.ofHom (X := integralAt h) (Y := integralAt g) {
    toFun := t
    map_add' := map_add t
    map_smul' := by
      intro z x
      let k := (PadicInt.toZModPow m z).val
      have hm : (k : ZMod (ℓ ^ m)) = PadicInt.toZModPow m z := ZMod.natCast_zmod_val _
      have hn : (k : ZMod (ℓ ^ n)) = PadicInt.toZModPow n z := by
        have t := congrArg (ZMod.castHom (pow_dvd_pow ℓ e) (ZMod (ℓ ^ n))) hm
        rw [map_natCast] at t
        exact t.trans (DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n m e) z)
      exact (congrArg t (smul_at h z x k hm)).trans
        ((map_nsmul t k x).trans (smul_at g z (t x) k hn).symm)
  }


end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
variable {ℓ : ℕ} [Fact ℓ.Prime] {m n : ℕ} {A B C : AddCommGrpCat.{2}}

theorem linearAt_comp {d : ℕ} (h : Killed ℓ m A) (g : Killed ℓ n B) (k : Killed ℓ d C)
    (e : n ≤ m) (t : d ≤ n) (f : A ⟶ B) (u : B ⟶ C) :
    linearAt h k (t.trans e) (f ≫ u) = linearAt h g e f ≫ linearAt g k t u := by
  apply ModuleCat.hom_ext
  rfl

structure ResidueGroups (ℓ : ℕ) where
  tower : ℕᵒᵖ ⥤ AddCommGrpCat.{2}
  torsion : ∀ m, Killed ℓ m.unop (tower.obj m)

namespace ResidueGroups
variable (D E : ResidueGroups ℓ)

def integral : ℕᵒᵖ ⥤ ModuleCat.{2} ℤ_[ℓ] where
  obj m := integralAt (D.torsion m)
  map {m n} f := linearAt (D.torsion m) (D.torsion n) (leOfHom f.unop) (D.tower.map f)
  map_id m := by
    rw [D.tower.map_id]
    apply ModuleCat.hom_ext
    rfl
  map_comp f g := by
    rw [D.tower.map_comp]
    exact linearAt_comp _ _ _ (leOfHom f.unop) (leOfHom g.unop) _ _

def liftMap (a : D.tower ⟶ E.tower) : D.integral ⟶ E.integral where
  app m := linearAt (D.torsion m) (E.torsion m) le_rfl (a.app m)
  naturality m n f := by
    dsimp only [integral]
    rw [← linearAt_comp, ← linearAt_comp, a.naturality]

def scalars (ι : PadicAlgCl ℓ ≃+* ℂ) : ℤ_[ℓ] →+* ℂ :=
  ι.toRingHom.comp ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ]))

def realization (ι : PadicAlgCl ℓ ≃+* ℂ) : ModuleCat.{2} ℂ :=
  (ModuleCat.extendScalars (scalars ι)).obj (limit D.integral)

def realizeMap (ι : PadicAlgCl ℓ ≃+* ℂ) (a : D.tower ⟶ E.tower) :
    D.realization ι ⟶ E.realization ι :=
  (ModuleCat.extendScalars (scalars ι)).map (limMap (D.liftMap E a))



end ResidueGroups
end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
variable {ℓ : ℕ} [Fact ℓ.Prime] {m n : ℕ} {A B C : AddCommGrpCat.{2}}

namespace ResidueGroups
variable (D E F : ResidueGroups ℓ) (ι : PadicAlgCl ℓ ≃+* ℂ)

theorem realize_id : D.realizeMap D ι (𝟙 D.tower) = 𝟙 (D.realization ι) := by
  have e : D.liftMap D (𝟙 D.tower) = 𝟙 D.integral := by
    apply NatTrans.ext
    funext j
    apply ModuleCat.hom_ext
    rfl
  unfold realizeMap realization
  have u : limMap (𝟙 D.integral) = 𝟙 (limit D.integral) := by
    apply limit.hom_ext
    intro j
    simp
  rw [e,u,CategoryTheory.Functor.map_id]

theorem realize_comp (a : D.tower ⟶ E.tower) (b : E.tower ⟶ F.tower) :
    D.realizeMap F ι (a ≫ b) = D.realizeMap E ι a ≫ E.realizeMap F ι b := by
  have e : D.liftMap F (a ≫ b) = D.liftMap E a ≫ E.liftMap F b := by
    apply NatTrans.ext
    funext j
    apply ModuleCat.hom_ext
    rfl
  unfold realizeMap
  have u : limMap (D.liftMap E a ≫ E.liftMap F b) =
      limMap (D.liftMap E a) ≫ limMap (E.liftMap F b) := by
    apply limit.hom_ext
    intro j
    simp
  rw [e,u,CategoryTheory.Functor.map_comp]
  rfl



end ResidueGroups
end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport LegGeometry
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
    (n : ℕ)
abbrev Sections (S : Scheme.{0}) (n : ℕ) := (Fin n → S.Etale)ᵒᵖ ⥤ AddCommGrpCat.{2}

def fiber : Sections S n ⥤ AddCommGrpCat.{2} :=
  (Functor.whiskeringLeft _ _ _).obj (forgetLifts (point s) n).op ⋙ colim

variable (P : Sections S n)
abbrev atGerm (x : Lifts (point s) n) :
    P.obj (op ((forgetLifts (point s) n).obj x)) ⟶ (fiber s n).obj P :=
  colimit.ι ((forgetLifts (point s) n).op ⋙ P) (op x)

def moveBy (a : Fin n → ((point s).fiber ⟶ (point s).fiber)) :
    (fiber s n).obj P ⟶ (fiber s n).obj P :=
  colimit.pre ((forgetLifts (point s) n).op ⋙ P) (changeLifts (point s) n a).op

theorem moveBy_germ (a : Fin n → ((point s).fiber ⟶ (point s).fiber)) (x : Lifts (point s) n) :
    atGerm s n P x ≫ moveBy s n P a = atGerm s n P ((changeLifts (point s) n a).obj x) :=
  colimit.ι_pre ((forgetLifts (point s) n).op ⋙ P) (changeLifts (point s) n a).op (op x)

def motion (g : Fin n → absoluteGaloisGroup F) :
    (fiber s n).obj P ⟶ (fiber s n).obj P :=
  moveBy s n P (moves s n g)

theorem motion_germ (g : Fin n → absoluteGaloisGroup F) (x : Lifts (point s) n) :
    atGerm s n P x ≫ motion s n P g =
      atGerm s n P ((changeLifts (point s) n (moves s n g)).obj x) :=
  moveBy_germ s n P (moves s n g) x

theorem germ_ext {M : AddCommGrpCat.{2}} {f g : (fiber s n).obj P ⟶ M}
    (h : ∀ x, atGerm s n P x ≫ f = atGerm s n P x ≫ g) : f = g :=
  colimit.hom_ext fun x => h x.unop

theorem germ_map {Q : Sections S n} (t : P ⟶ Q) (x : Lifts (point s) n) :
    atGerm s n P x ≫ (fiber s n).map t =
    t.app (op ((forgetLifts (point s) n).obj x)) ≫ atGerm s n Q x :=
  ι_colimMap (Functor.whiskerLeft (forgetLifts (point s) n).op t) (op x)

theorem motion_natural {Q : Sections S n} (t : P ⟶ Q) (g : Fin n → absoluteGaloisGroup F) :
    motion s n P g ≫ (fiber s n).map t = (fiber s n).map t ≫ motion s n Q g := by
  apply germ_ext
  intro x
  rw [← Category.assoc,← Category.assoc,germ_map s n P t x,Category.assoc (t.app _),motion_germ s n Q g x]
  exact (congrArg (fun a => a ≫ (fiber s n).map t) (motion_germ s n P g x)).trans
    (germ_map s n P t ((changeLifts (point s) n (moves s n g)).obj x))




end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport LegGeometry
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
    (n : ℕ)

variable (P : Sections S n)

theorem motion_one : motion s n P 1 = 𝟙 _ := by
  have h : moves s n 1 = fun _ => 𝟙 _ := by
    funext i
    simp [moves,move_one]
  apply germ_ext
  intro x
  rw [motion_germ,Category.comp_id,h]
  rfl

theorem moveBy_comp (a b : Fin n → ((point s).fiber ⟶ (point s).fiber)) :
    moveBy s n P (fun i => a i ≫ b i) = moveBy s n P a ≫ moveBy s n P b := by
  apply germ_ext
  intro x
  rw [moveBy_germ,← Category.assoc,moveBy_germ]
  exact (moveBy_germ s n P b ((changeLifts (point s) n a).obj x)).symm

theorem motion_mul (g h : Fin n → absoluteGaloisGroup F) :
    motion s n P (g*h) = motion s n P h ≫ motion s n P g := by
  have he : moves s n (g*h) = fun i => moves s n h i ≫ moves s n g i := by
    funext i
    simp [moves,move_mul]
  unfold motion
  rw [he,moveBy_comp]

theorem killed_fiber {ℓ m : ℕ} (h : ∀ j, Killed ℓ m (P.obj j)) :
    Killed ℓ m ((fiber s n).obj P) := by
  have he : ℓ^m • 𝟙 ((fiber s n).obj P) = 0 := by
    apply germ_ext
    intro x
    rw [Preadditive.comp_nsmul,Category.comp_id,Limits.comp_zero]
    have hz : ℓ^m • 𝟙 (P.obj (op ((forgetLifts (point s) n).obj x))) = 0 := by
      ext y
      exact h _ y
    have eq := congrArg (fun f => f ≫ atGerm s n P x) hz
    rw [Preadditive.nsmul_comp,Category.id_comp,Limits.zero_comp] at eq
    exact eq
  intro y
  exact ConcreteCategory.congr_hom he y



end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport LegGeometry
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
    (n : ℕ)

structure Tower (ℓ : ℕ) (S : Scheme.{0}) (n : ℕ) where
  levels : ℕᵒᵖ ⥤ Sections S n
  killed : ∀ m j, Killed ℓ m.unop ((levels.obj m).obj j)

namespace Tower
variable {ℓ : ℕ} (P : Tower ℓ S n)

def groups : ResidueGroups ℓ where
  tower := P.levels ⋙ fiber s n
  torsion m := killed_fiber s n _ (P.killed m)

def move (g : Fin n → absoluteGaloisGroup F) :
    (groups s n P).tower ⟶ (groups s n P).tower where
  app m := motion s n (P.levels.obj m) g
  naturality _ _ a := (motion_natural s n _ (P.levels.map a) g).symm

theorem move_unit : move s n P 1 = 𝟙 (groups s n P).tower := by
  apply NatTrans.ext
  funext m
  exact motion_one s n _

theorem move_product (g h : Fin n → absoluteGaloisGroup F) :
    move s n P (g*h) = move s n P h ≫ move s n P g := by
  apply NatTrans.ext
  funext m
  exact motion_mul s n _ g h

variable [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)

def galois : (Fin n → absoluteGaloisGroup F) →*
    Module.End ℂ ((groups s n P).realization ι) where
  toFun g := ((groups s n P).realizeMap (groups s n P) ι (move s n P g)).hom
  map_one' := by rw [move_unit,ResidueGroups.realize_id]; rfl
  map_mul' g h := by rw [move_product,ResidueGroups.realize_comp]; rfl


end Tower
end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport LegGeometry
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
    (n : ℕ)

namespace Tower
variable {ℓ : ℕ} {P Q R : Tower ℓ S n}

def map (a : P.levels ⟶ Q.levels) : (groups s n P).tower ⟶ (groups s n Q).tower :=
  Functor.whiskerRight a (fiber s n)

theorem map_natural (a : P.levels ⟶ Q.levels) (g : Fin n → absoluteGaloisGroup F) :
    move s n P g ≫ map s n a = map s n a ≫ move s n Q g := by
  apply NatTrans.ext
  funext m
  exact motion_natural s n _ (a.app m) g

variable [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
def push (a : P.levels ⟶ Q.levels) :
    (groups s n P).realization ι ⟶ (groups s n Q).realization ι :=
  (groups s n P).realizeMap (groups s n Q) ι (map s n a)

theorem push_equivariant (a : P.levels ⟶ Q.levels) (g : Fin n → absoluteGaloisGroup F)
    (x : (groups s n P).realization ι) :
    (push s n ι a).hom (galois s n P ι g x) =
      galois s n Q ι g ((push s n ι a).hom x) := by
  have he := congrArg ((groups s n P).realizeMap (groups s n Q) ι) (map_natural s n a g)
  rw [ResidueGroups.realize_comp,ResidueGroups.realize_comp] at he
  exact congrArg (fun b => b.hom x) he

theorem push_id (P : Tower ℓ S n) : push s n ι (𝟙 P.levels) = 𝟙 _ := by
  unfold push map
  rw [Functor.whiskerRight_id']
  exact ResidueGroups.realize_id _ _

theorem push_comp (a : P.levels ⟶ Q.levels) (b : Q.levels ⟶ R.levels) :
    push s n ι (a ≫ b) = push s n ι a ≫ push s n ι b := by
  unfold push
  rw [← ResidueGroups.realize_comp]
  apply congrArg ((groups s n P).realizeMap (groups s n R) ι)
  apply NatTrans.ext
  funext m
  exact (fiber s n).map_comp (a.app m) (b.app m)


end Tower
end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport LegGeometry
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
    (n : ℕ)

variable (P : Sections S n)

theorem germ_smooth (x : Lifts (point s) n)
    (y : P.obj (op ((forgetLifts (point s) n).obj x))) :
    IsLocallyConstant (fun g => motion s n P g (atGerm s n P x y)) := by
  choose H ho h using (fun i => lift_open s (x i).1.hom (x i).2.left (Over.w (x i).2))
  intro t
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have o : IsOpen (⋂ i, {z : Fin n → absoluteGaloisGroup F | (g⁻¹*z) i ∈ H i}) :=
    isOpen_iInter_of_finite fun i => (ho i).preimage ((continuous_apply i).comp
      (continuous_const.mul continuous_id))
  apply Filter.mem_of_superset (o.mem_nhds (x := g) (by simp))
  intro z hz
  have e : (fun i => galoisMap s ((g⁻¹*z) i) ≫ (x i).2) = fun i => (x i).2 :=
    funext fun i => Over.OverMorphism.ext (h i _ (Set.mem_iInter.mp hz i))
  let f : (∀ i, (point s).fiber.obj (x i).1) → (fiber s n).obj P :=
    fun u => atGerm s n P (fun i => (point s).fiber.elementsMk (x i).1 (u i)) y
  have fix : motion s n P (g⁻¹*z) (atGerm s n P x y) = atGerm s n P x y :=
    (ConcreteCategory.congr_hom (motion_germ s n P (g⁻¹*z) x) y).trans (congrArg f e)
  change motion s n P z (atGerm s n P x y) ∈ t
  rw [← mul_inv_cancel_left g z,motion_mul,ConcreteCategory.comp_apply,fix]
  exact hg


end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport LegGeometry
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
    (n : ℕ)

variable (P : Sections S n)

theorem fiber_smooth (x : (fiber s n).obj P) :
    IsLocallyConstant (fun g => motion s n P g x) := by
  let H : AddSubgroup ((fiber s n).obj P) := by
    refine ⟨⟨⟨{z | IsLocallyConstant (fun g => motion s n P g z)}, ?_⟩, ?_⟩, ?_⟩
    · intro a b ha hb
      simp only [Set.mem_ofPred_eq,map_add] at *
      exact ha.add hb
    · simp only [Set.mem_ofPred_eq,map_zero]
      exact IsLocallyConstant.const _
    · intro a ha
      simp only [Set.mem_ofPred_eq,map_neg] at *
      exact ha.neg
  let q : (fiber s n).obj P ⟶ AddCommGrpCat.of (((fiber s n).obj P) ⧸ H) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  have hz : q = 0 := by
    apply germ_ext
    intro j
    rw [Limits.comp_zero]
    ext y
    exact (QuotientAddGroup.eq_zero_iff _).mpr (germ_smooth s n P j y)
  exact (QuotientAddGroup.eq_zero_iff _).mp (ConcreteCategory.congr_hom hz x)


end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport LegGeometry
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
    (n : ℕ)

namespace Tower
variable {ℓ : ℕ} [Fact ℓ.Prime] (P : Tower ℓ S n)

abbrev Integral := limit (groups s n P).integral

def translate (g : Fin n → absoluteGaloisGroup F) : Integral s n P ⟶ Integral s n P :=
  limMap ((groups s n P).liftMap (groups s n P) (move s n P g))

def residue (m : ℕᵒᵖ) (x : Integral s n P) : (fiber s n).obj (P.levels.obj m) :=
  (limit.π (groups s n P).integral m).hom x

theorem residue_translate (m : ℕᵒᵖ) (g : Fin n → absoluteGaloisGroup F)
    (x : Integral s n P) :
    residue s n P m ((translate s n P g).hom x) =
      motion s n (P.levels.obj m) g (residue s n P m x) :=
  ConcreteCategory.congr_hom (limMap_π
    ((groups s n P).liftMap (groups s n P) (move s n P g)) m) x

theorem residue_orbit (m : ℕᵒᵖ) (x : Integral s n P) :
    IsLocallyConstant (fun g => residue s n P m ((translate s n P g).hom x)) := by
  simp only [residue_translate]
  exact fiber_smooth s n _ _


end Tower
end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport LegGeometry
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
    (n : ℕ)

namespace Tower
variable {ℓ : ℕ} [Fact ℓ.Prime] (P : Tower ℓ S n)

abbrev residueTopology : TopologicalSpace (Integral s n P) :=
  ⨅ m, TopologicalSpace.induced (residue s n P m) ⊥

local instance : TopologicalSpace (Integral s n P) := residueTopology s n P

theorem residue_local (m : ℕᵒᵖ) : IsLocallyConstant (residue s n P m) := by
  let _ : TopologicalSpace ((fiber s n).obj (P.levels.obj m)) := ⊥
  have h : @Continuous _ _ (residueTopology s n P) ⊥ (residue s n P m) :=
    continuous_iInf_dom (i := m) continuous_induced_dom
  exact fun t => h.isOpen_preimage t trivial

theorem joint_local (m : ℕᵒᵖ) :
    IsLocallyConstant (fun z : (Fin n → absoluteGaloisGroup F) × (Integral s n P) =>
      residue s n P m ((translate s n P z.1).hom z.2)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  rintro ⟨g,x⟩
  obtain ⟨U,hu,hg,ha⟩ := (residue_orbit s n P m x).exists_open g
  obtain ⟨V,hv,hx,hb⟩ := (residue_local s n P m).exists_open x
  refine ⟨U ×ˢ V,hu.prod hv,⟨hg,hx⟩,?_⟩
  rintro ⟨k,y⟩ ⟨hk,hy⟩
  refine Eq.trans ?_ (ha k hk)
  exact (residue_translate s n P m k y).trans
    ((congrArg (motion s n (P.levels.obj m) k) (hb y hy)).trans
      (residue_translate s n P m k x).symm)

theorem joint_continuous :
    Continuous (fun z : (Fin n → absoluteGaloisGroup F) × (Integral s n P) =>
      (translate s n P z.1).hom z.2) := by
  apply continuous_iInf_rng.mpr
  intro m
  apply continuous_induced_rng.mpr
  let _ : TopologicalSpace ((fiber s n).obj (P.levels.obj m)) := ⊥
  exact (joint_local s n P m).continuous


end Tower
end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
namespace ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Field EtaleTransport LegGeometry
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
    (n : ℕ)

namespace Tower
variable {ℓ : ℕ} [Fact ℓ.Prime] (P : Tower ℓ S n)

def integralAction : Representation ℤ_[ℓ] (Fin n → absoluteGaloisGroup F) (Integral s n P) where
  toFun g := (translate s n P g).hom
  map_one' := by
    have h : translate s n P 1 = 𝟙 _ := by
      apply limit.hom_ext
      intro m
      unfold translate
      rw [limMap_π,move_unit,Category.id_comp]
      exact Category.comp_id _
    rw [h]
    rfl
  map_mul' g h := by
    have e : translate s n P (g*h) = translate s n P h ≫ translate s n P g := by
      apply limit.hom_ext
      intro m
      unfold translate
      rw [Category.assoc,limMap_π,limMap_π,← Category.assoc,limMap_π,move_product,Category.assoc]
      rfl
    rw [e]
    rfl

theorem realize_integral (ι : PadicAlgCl ℓ ≃+* ℂ) (g : Fin n → absoluteGaloisGroup F) :
    galois s n P ι g =
      ((ModuleCat.extendScalars (ResidueGroups.scalars ι)).map
        (ModuleCat.ofHom (X := Integral s n P) (Y := Integral s n P)
          (integralAction s n P g))).hom := rfl



end Tower
end
end ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue

open ResearchSupport.Defs.Ramanujan.C3.GlobalShtuka.Compact.LegResidue

theorem Conjectures.GeneralizedRamanujan.ResidueTowerContinuity :
  (by
  classical
  exact ∀ (S : AlgebraicGeometry.Scheme.{0}) (F : Type) [Field F] (s : Quiver.Hom (AlgebraicGeometry.Spec (CommRingCat.of F)) S) (n ℓ : ℕ) [Fact ℓ.Prime] (P : CategoryTheory.Functor (Opposite ℕ) (CategoryTheory.Functor (Opposite (Fin n → S.Etale)) AddCommGrpCat.{2})), (∀ m j (x : (P.obj m).obj j), ℓ ^ m.unop • x = 0) → let Φ := ResearchSupport.Defs.Ramanujan.C3.LegGeometry.point s; let B := fun m => (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.forgetLifts Φ n).op.comp (P.obj m); let A := fun m => (CategoryTheory.Limits.colimit (B m) : AddCommGrpCat.{2}); ∃ (D : CategoryTheory.Functor (Opposite ℕ) (ModuleCat.{2} ℤ_[ℓ])) (e : ∀ m, (D.obj m) ≃+ (A m)), (∀ (m k : Opposite ℕ) (a : Quiver.Hom m k) (x : D.obj m), e k ((D.map a).hom x) = (CategoryTheory.Limits.colimMap (CategoryTheory.Functor.whiskerLeft (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.forgetLifts Φ n).op (P.map a))) (e m x)) ∧ let M := (CategoryTheory.Limits.limit D : ModuleCat.{2} ℤ_[ℓ]); let p := fun m (x : M) => e m ((CategoryTheory.Limits.limit.π D m).hom x); letI : TopologicalSpace M := ⨅ m, TopologicalSpace.induced (p m) ⊥; ∃ ρ : Representation ℤ_[ℓ] (Fin n → Field.absoluteGaloisGroup F) M, Continuous (fun z : (Fin n → Field.absoluteGaloisGroup F) × M => ρ z.1 z.2) ∧ ∀ g m (x : M), p m (ρ g x) = (CategoryTheory.Limits.colimit.pre (B m) (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.changeLifts Φ n (ResearchSupport.Defs.Ramanujan.C3.LegGeometry.moves s n g)).op) (p m x)) := by
  classical
  intro S F _ s n ℓ _ P h
  let T : Tower ℓ S n := ⟨P,h⟩
  exact ⟨(Tower.groups s n T).integral,fun m => AddEquiv.refl _,
    fun _ _ _ _ => rfl,Tower.integralAction s n T,Tower.joint_continuous s n T,
    fun g m x => Tower.residue_translate s n T m g x⟩
