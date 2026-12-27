import Conjectures.GeneralizedRamanujan.EtaleStalkAction
/- EDGE II line 142, geometric fibers, and IV C3. -/
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Field
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R]
  (P : ℕ → S.Etaleᵒᵖ ⥤ ModuleCat.{0} R)
  (p : ∀ n, P (n+1) ⟶ P n)

def towerFiber : Submodule R (∀ n, moduleFiber s (P n)) := by
  refine ⟨⟨⟨{v | ∀ n, stalkMap s (p n) (v (n+1)) = v n}, ?_⟩, ?_⟩, ?_⟩
  · intro x y hx hy n
    rw [Pi.add_apply,Pi.add_apply,map_add,hx n,hy n]
  · intro n
    exact map_zero _
  · intro r x hx n
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,hx n]

def towerRepresentation : Representation R (absoluteGaloisGroup F) (towerFiber s P p) where
  toFun g :=
    { toFun := fun v => ⟨fun n => stalkRepresentation s (P n) g (v.val n),fun n => by
        rw [intertwine,v.property n]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        exact map_add (stalkRepresentation s (P n) g) _ _
      map_smul' := by
        intro r x
        apply Subtype.ext
        funext n
        exact map_smul (stalkRepresentation s (P n) g) _ _ }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact DFunLike.congr_fun (map_one (stalkRepresentation s (P n))) (x.val n)
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact DFunLike.congr_fun (map_mul (stalkRepresentation s (P n)) g h) (x.val n)

theorem tower_coordinate (v : towerFiber s P p) (n : ℕ) :
    IsLocallyConstant fun g => (towerRepresentation s P p g v).val n :=
  locally_constant_orbit s (P n) (v.val n)

theorem tower_eval (g : absoluteGaloisGroup F) (v : towerFiber s P p) (n : ℕ) :
    (towerRepresentation s P p g v).val n = stalkRepresentation s (P n) g (v.val n) := rfl

variable [∀ n, TopologicalSpace (moduleFiber s (P n))]
  [∀ n, DiscreteTopology (moduleFiber s (P n))]

theorem coord_continuity {G Y Z : Type} [TopologicalSpace G] [TopologicalSpace Y] [TopologicalSpace Z]
    [DiscreteTopology Y] (f : G → Y → Y) (h : ∀ y, IsLocallyConstant fun g => f g y)
    (e : Z → Y) (he : Continuous e) : Continuous (fun x : G × Z => f x.1 (e x.2)) := by
  have hh : Continuous (fun p : G × Y => f p.1 p.2) :=
    continuous_prod_of_discrete_right.mpr fun y => (h y).continuous
  exact hh.comp (continuous_fst.prodMk (he.comp continuous_snd))

theorem continuous_tower_action :
    Continuous (fun z : absoluteGaloisGroup F × towerFiber s P p =>
      towerRepresentation s P p z.1 z.2) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  apply continuous_pi
  intro n
  simp only [Function.comp_def,tower_eval]
  have e : Continuous (fun v : towerFiber s P p => v.val n) :=
    (continuous_apply n).comp continuous_subtype_val
  exact coord_continuity (fun g v => stalkRepresentation s (P n) g v)
    (locally_constant_orbit s (P n)) _ e


end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Field
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R]

theorem stalkMap_comp_apply {A B C : S.Etaleᵒᵖ ⥤ ModuleCat.{0} R} (f : A ⟶ B) (g : B ⟶ C)
    (v : moduleFiber s A) : stalkMap s (f ≫ g) v = stalkMap s g (stalkMap s f v) :=
  ConcreteCategory.congr_hom ((Scheme.pointSmallEtale (geometric s)).presheafFiber.map_comp f g) v

variable {P Q T : ℕ → S.Etaleᵒᵖ ⥤ ModuleCat.{0} R}
  {p : ∀ n, P (n+1) ⟶ P n} {q : ∀ n, Q (n+1) ⟶ Q n} {t : ∀ n, T (n+1) ⟶ T n}

structure TowerHom (p : ∀ n, P (n+1) ⟶ P n) (q : ∀ n, Q (n+1) ⟶ Q n) where
  app : ∀ n, P n ⟶ Q n
  comm : ∀ n, app (n+1) ≫ q n = p n ≫ app n

def towerMap (f : TowerHom p q) : towerFiber s P p →ₗ[R] towerFiber s Q q where
  toFun v := ⟨fun n => stalkMap s (f.app n) (v.val n), fun n => by
    dsimp only
    rw [← stalkMap_comp_apply,f.comm,stalkMap_comp_apply,v.property]⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (stalkMap s (f.app n)) (x.val n) (y.val n))
  map_smul' r x := Subtype.ext (funext fun n => map_smul (stalkMap s (f.app n)) r (x.val n))

theorem tower_intertwine (f : TowerHom p q) (g : absoluteGaloisGroup F) (v : towerFiber s P p) :
    towerMap s f (towerRepresentation s P p g v) =
      towerRepresentation s Q q g (towerMap s f v) :=
  Subtype.ext (funext fun n => intertwine s (f.app n) g (v.val n))

def TowerHom.comp (f : TowerHom p q) (g : TowerHom q t) : TowerHom p t where
  app n := f.app n ≫ g.app n
  comm n := by rw [Category.assoc,g.comm,← Category.assoc,f.comm,Category.assoc]

theorem tower_comp (f : TowerHom p q) (g : TowerHom q t) :
    towerMap s (f.comp g) = (towerMap s g).comp (towerMap s f) :=
  LinearMap.ext fun v => Subtype.ext (funext fun n => stalkMap_comp_apply s (f.app n) (g.app n) (v.val n))

def TowerHom.identity (p : ∀ n, P (n+1) ⟶ P n) : TowerHom p p where
  app n := 𝟙 (P n)
  comm n := by simp

theorem tower_identity (p : ∀ n, P (n+1) ⟶ P n) :
    towerMap s (TowerHom.identity p) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext n
  exact ConcreteCategory.congr_hom ((Scheme.pointSmallEtale (geometric s)).presheafFiber.map_id
    (P n)) (v.val n)

theorem continuous_tower_map [∀ n, TopologicalSpace (moduleFiber s (P n))]
    [∀ n, DiscreteTopology (moduleFiber s (P n))]
    [∀ n, TopologicalSpace (moduleFiber s (Q n))] (f : TowerHom p q) :
    Continuous (towerMap s f) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  apply continuous_pi
  intro n
  have e : Continuous (fun v : towerFiber s P p => v.val n) :=
    (continuous_apply n).comp continuous_subtype_val
  exact (continuous_of_discreteTopology (f := stalkMap s (f.app n))).comp e





end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Field TensorProduct
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
  {P Q T : ℕ → S.Etaleᵒᵖ ⥤ ModuleCat.{0} R}
  {p : ∀ n, P (n+1) ⟶ P n} {q : ∀ n, Q (n+1) ⟶ Q n} {t : ∀ n, T (n+1) ⟶ T n}

abbrev rationalFiber (p : ∀ n, P (n+1) ⟶ P n) := K ⊗[R] (towerFiber s P p)

def rationalAction (p : ∀ n, P (n+1) ⟶ P n) :
    Representation K (absoluteGaloisGroup F) (rationalFiber s K p) where
  toFun g := (towerRepresentation s P p g).baseChange K
  map_one' := by rw [map_one,LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul,LinearMap.baseChange_mul]

def rationalMap (f : TowerHom p q) : rationalFiber s K p →ₗ[K] rationalFiber s K q :=
  (towerMap s f).baseChange K

theorem rational_comp (f : TowerHom p q) (g : TowerHom q t) :
    rationalMap s K (f.comp g) = (rationalMap s K g).comp (rationalMap s K f) := by
  unfold rationalMap
  rw [tower_comp,LinearMap.baseChange_comp]

theorem rational_identity (p : ∀ n, P (n+1) ⟶ P n) :
    rationalMap s K (TowerHom.identity p) = LinearMap.id := by
  unfold rationalMap
  rw [tower_identity,LinearMap.baseChange_id]

theorem rational_intertwine (f : TowerHom p q) (g : absoluteGaloisGroup F)
    (x : rationalFiber s K p) :
    rationalMap s K f (rationalAction s K p g x) =
      rationalAction s K q g (rationalMap s K f x) := by
  have h : (towerMap s f).comp (towerRepresentation s P p g) =
      (towerRepresentation s Q q g).comp (towerMap s f) :=
    LinearMap.ext (tower_intertwine s f g)
  have e := congrArg (fun u => LinearMap.baseChange K u) h
  simp only [LinearMap.baseChange_comp] at e
  exact DFunLike.congr_fun e x

variable {ℓ : ℕ} [Fact ℓ.Prime]

def coeffRing (ι : AlgebraicClosure ℚ_[ℓ] ≃+* ℂ) : ℤ_[ℓ] →+* ℂ :=
  ι.toRingHom.comp ((algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ]))

section
variable (ι : AlgebraicClosure ℚ_[ℓ] ≃+* ℂ)
variable {A B : ℕ → S.Etaleᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ]}
  {a : ∀ n, A (n+1) ⟶ A n} {b : ∀ n, B (n+1) ⟶ B n}

abbrev complexFiber (a : ∀ n, A (n+1) ⟶ A n) := letI := (coeffRing ι).toAlgebra; rationalFiber s ℂ a
abbrev complexAction (a : ∀ n, A (n+1) ⟶ A n) := letI := (coeffRing ι).toAlgebra; rationalAction s ℂ a
abbrev complexMap (f : TowerHom a b) := letI := (coeffRing ι).toAlgebra; rationalMap s ℂ f

theorem complex_intertwine (f : TowerHom a b) (g : absoluteGaloisGroup F)
    (x : complexFiber s ι a) :
    complexMap s ι f (complexAction s ι a g x) =
      complexAction s ι b g (complexMap s ι f x) :=
  letI := (coeffRing ι).toAlgebra
  rational_intertwine s ℂ f g x
end



end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Field Module.DirectLimit
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]

structure Truncations (S : Scheme.{0}) (R : Type) [CommRing R] where
  layers : ℕ → ℕ → S.Etaleᵒᵖ ⥤ ModuleCat.{0} R
  reduce : ∀ i n, layers i (n+1) ⟶ layers i n
  raiseLevel : ∀ i j, i ≤ j → TowerHom (reduce i) (reduce j)
  refl : ∀ i, raiseLevel i i le_rfl = TowerHom.identity (reduce i)
  trans : ∀ i j k (h : i ≤ j) (l : j ≤ k),
    (raiseLevel i j h).comp (raiseLevel j k l) = raiseLevel i k (h.trans l)

variable (D : Truncations S R)
abbrev stage (i : ℕ) := rationalFiber s K (D.reduce i)
def transition (i j : ℕ) (h : i ≤ j) : stage s K D i →ₗ[K] stage s K D j :=
  rationalMap s K (D.raiseLevel i j h)

abbrev fullFiber := Module.DirectLimit (stage s K D) (transition s K D)
abbrev insertStage (i : ℕ) := of K ℕ (stage s K D) (transition s K D) i

theorem insert_transition {i j : ℕ} (h : i ≤ j) (x : stage s K D i) :
    insertStage s K D j (transition s K D i j h x) = insertStage s K D i x :=
  of_f (R := K) (G := stage s K D) (f := transition s K D)

def fullAction : Representation K (absoluteGaloisGroup F) (fullFiber s K D) where
  toFun g := lift K ℕ (stage s K D) (transition s K D)
    (fun i => (insertStage s K D i).comp (rationalAction s K (D.reduce i) g)) (by
      intro i j h x
      simp only [LinearMap.comp_apply,transition,← rational_intertwine]
      exact insert_transition s K D h _)
  map_one' := by
    apply Module.DirectLimit.hom_ext
    intro i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,lift_of,map_one,one_apply_eq_self]
  map_mul' g u := by
    apply Module.DirectLimit.hom_ext
    intro i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,mul_apply_eq_comp,insertStage,lift_of,map_mul]

theorem fullAction_insert (g : absoluteGaloisGroup F) (i : ℕ) (x : stage s K D i) :
    fullAction s K D g (insertStage s K D i x) =
      insertStage s K D i (rationalAction s K (D.reduce i) g x) := by
  simp only [fullAction, MonoidHom.coe_mk, OneHom.coe_mk, insertStage,lift_of,LinearMap.comp_apply]


end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Field Module.DirectLimit
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
  (D : Truncations S R)

structure Shift where
  bound : ℕ →o ℕ
  move : ∀ i, stage s K D i →ₗ[K] stage s K D (bound i)
  compat : ∀ i j (h : i ≤ j) x, move j (transition s K D i j h x) =
    transition s K D (bound i) (bound j) (bound.monotone h) (move i x)

variable {s K D}
def Shift.act (u : Shift s K D) : Module.End K (fullFiber s K D) :=
  lift K ℕ (stage s K D) (transition s K D)
    (fun i => (insertStage s K D (u.bound i)).comp (u.move i)) (by
      intro i j h x
      simp only [LinearMap.comp_apply,u.compat,insert_transition])

theorem Shift.act_insert (u : Shift s K D) (i : ℕ) (x : stage s K D i) :
    u.act (insertStage s K D i x) = insertStage s K D (u.bound i) (u.move i x) := by
  simp only [Shift.act,insertStage,lift_of,LinearMap.comp_apply]

def Shift.Returns (u v : Shift s K D) : Prop :=
  ∀ i, ∃ h : i ≤ v.bound (u.bound i), ∀ x,
    v.move (u.bound i) (u.move i x) = transition s K D i _ h x

theorem Shift.left_inverse {u v : Shift s K D} (h : u.Returns v) :
    Function.LeftInverse v.act u.act := by
  intro x
  obtain ⟨i,y,rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨e,r⟩ := h i
  change v.act (u.act (insertStage s K D i y)) = insertStage s K D i y
  rw [act_insert,act_insert,r,insert_transition]

def Shift.equiv {u v : Shift s K D} (h : u.Returns v) (k : v.Returns u) :
    fullFiber s K D ≃ₗ[K] fullFiber s K D where
  __ := u.act
  invFun := v.act
  left_inv := left_inverse h
  right_inv := left_inverse k

theorem Shift.commute_of_eventual (u v : Shift s K D)
    (h : ∀ i, ∃ (m : ℕ) (a : u.bound (v.bound i) ≤ m) (b : v.bound (u.bound i) ≤ m), ∀ x,
      transition s K D _ m a (u.move _ (v.move i x)) =
        transition s K D _ m b (v.move _ (u.move i x))) :
    Commute u.act v.act := by
  change u.act * v.act = v.act * u.act
  apply Module.DirectLimit.hom_ext
  intro i
  obtain ⟨m,a,b,e⟩ := h i
  apply LinearMap.ext
  intro x
  change u.act (v.act (insertStage s K D i x)) = v.act (u.act (insertStage s K D i x))
  rw [act_insert,act_insert,act_insert,act_insert,← insert_transition s K D a,e,insert_transition]



end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
namespace ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Field Module.DirectLimit
variable {S : Scheme.{0}} {F : Type} [Field F] (s : Spec (.of F) ⟶ S)
  {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
  (D : Truncations S R)


structure Rotations (n : ℕ) where
  forward : Fin n → Shift s K D
  backward : Fin n → Shift s K D
  left : ∀ i, (forward i).Returns (backward i)
  right : ∀ i, (backward i).Returns (forward i)
  square : ∀ i j : Fin n, i ≠ j →
    ∀ k, ∃ (m : ℕ) (a : (forward i).bound ((forward j).bound k) ≤ m)
        (b : (forward j).bound ((forward i).bound k) ≤ m), ∀ x,
      transition s K D _ m a ((forward i).move _ ((forward j).move k x)) =
        transition s K D _ m b ((forward j).move _ ((forward i).move k x))

namespace Rotations
variable {s K D} {n : ℕ} (r : Rotations s K D n)

def rotation (i : Fin n) : (Module.End K (fullFiber s K D))ˣ where
  val := (r.forward i).act
  inv := (r.backward i).act
  val_inv := LinearMap.ext (Shift.left_inverse (r.right i))
  inv_val := LinearMap.ext (Shift.left_inverse (r.left i))

def powers (i : Fin n) : Multiplicative ℤ →* (Module.End K (fullFiber s K D))ˣ where
  toFun z := r.rotation i ^ z.toAdd
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add _ _ _

theorem pairwise : Pairwise fun i j => ∀ x y, Commute (r.powers i x) (r.powers j y) := by
  intro i j hij x y
  have c : Commute (r.rotation i) (r.rotation j) :=
    Units.ext (Shift.commute_of_eventual _ _ (r.square i j hij))
  exact (c.zpow_left x.toAdd).zpow_right y.toAdd

def degrees : Representation K (Fin n → Multiplicative ℤ) (fullFiber s K D) :=
  (Units.coeHom _ : (Module.End K (fullFiber s K D))ˣ →* Module.End K (fullFiber s K D)).comp
    (MonoidHom.noncommPiCoprod r.powers r.pairwise)

theorem degrees_insert (i : Fin n) (k : ℕ) (x : stage s K D k) :
    r.degrees (Pi.mulSingle i (Multiplicative.ofAdd 1)) (insertStage s K D k x) =
      insertStage s K D ((r.forward i).bound k) ((r.forward i).move k x) := by
  unfold degrees
  rw [MonoidHom.comp_apply,MonoidHom.noncommPiCoprod_mulSingle]
  change ((r.rotation i ^ (1 : ℤ)).val) _ = _
  rw [zpow_one]
  exact Shift.act_insert _ _ _


end Rotations
end
end ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
open ResearchSupport.Defs.Ramanujan.C3.EtaleTransport
theorem Conjectures.GeneralizedRamanujan.EtaleTowerAction : (by
  classical
  exact ∀ (S : AlgebraicGeometry.Scheme.{0}) (F : Type) [Field F] (s : Quiver.Hom (AlgebraicGeometry.Spec (CommRingCat.of F)) S) (R : Type) [CommRing R] (P : ℕ → CategoryTheory.Functor (Opposite S.Etale) (ModuleCat.{0} R)) (p : ∀ n, Quiver.Hom (P (n+1)) (P n)) [∀ n, TopologicalSpace (ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.moduleFiber s (P n))] [∀ n, DiscreteTopology (ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.moduleFiber s (P n))], ∃ L : Submodule R (∀ n, ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.moduleFiber s (P n)), (∀ x, (x ∈ L ↔ ∀ n, ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.stalkMap s (p n) (x (n+1)) = x n)) ∧ (∃! ρ : Representation R (Field.absoluteGaloisGroup F) L, (∀ g x n, (ρ g x).val n = ResearchSupport.Defs.Ramanujan.C3.EtaleTransport.stalkRepresentation s (P n) g (x.val n)) ∧ Continuous (fun z : Field.absoluteGaloisGroup F × L => ρ z.1 z.2))) := by
  intro S F _ s R _ P p _ _
  refine ⟨towerFiber s P p,fun _ => Iff.rfl,towerRepresentation s P p,
    ⟨tower_eval s P p,continuous_tower_action s P p⟩,?_⟩
  intro ρ h
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  exact Subtype.ext (funext (h.1 g x))
