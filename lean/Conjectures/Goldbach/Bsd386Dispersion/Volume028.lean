import Conjectures.Goldbach.Bsd386Dispersion.Volume008
import Conjectures.Goldbach.Bsd386Dispersion.Volume023
import Conjectures.Goldbach.Bsd386Dispersion.Volume025
import Mathlib.Topology.Separation.Connected
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
section
noncomputable section
namespace BSD.Common.CRep
open CategoryTheory CategoryTheory Function Topology
variable {R G:Type} [CommRing R] [Group G] [TopologicalSpace G]
  {D E:Type} [Group D] [TopologicalSpace D] [DiscreteTopology D]
  [Group E] [TopologicalSpace E] [DiscreteTopology E]
  (M:CRep R G) {N:CRep R G} (χ:G →ₜ* D) (ψ:G →ₜ* E)
abbrev table:CRep R G:=
 of (W:=D → M) {
  toFun:=fun g => {
   toFun:=fun f d => M.ρ g (f (d*χ g))
   map_add':=by intros; ext; simp
   map_smul':=by intros; ext; simp
  }
  map_one':=by ext; simp
  map_mul':=by intros; ext; simp [mul_assoc]
 } (continuous_pi fun d => continuous_ρ continuous_fst
  (((show Continuous (fun x:(D → M)×D => x.1 x.2) from
    continuous_prod_of_discrete_right.mpr (fun _ => continuous_apply _)).comp (continuous_snd.prodMk
   ((continuous_of_discreteTopology (f:=(d * ·))).comp
    (χ.continuous.comp continuous_fst))))))
def tableUnit:M ⟶ M.table χ where
 hom:={ toFun:=fun x _ => x,map_add':=by intros; rfl,map_smul':=by intros; rfl }
 comm _ _:=rfl
 cont:=continuous_pi fun _ => continuous_id
abbrev pointedTable:Submodule R (M.table χ):=
 LinearMap.ker (LinearMap.proj 1)
lemma pointedTable_one (x:M.pointedTable χ):x.1 1=0:=x.2
def toPointedTable:M.table χ →ₗ[R] M.pointedTable χ:=
 (LinearMap.id-(M.tableUnit χ).hom.comp (LinearMap.proj 1)).codRestrict _ (fun x => sub_self (x 1))
lemma continuous_toPointedTable:Continuous (M.toPointedTable χ):=
 continuous_induced_rng.mpr (continuous_pi fun _ => (continuous_apply _).sub (continuous_apply _))
lemma toPointedTable_val (x:M.pointedTable χ):M.toPointedTable χ x.1=x:=by
 exact Subtype.ext (funext fun d => show x.1 d-x.1 1=x.1 d by rw [pointedTable_one,sub_zero])
lemma toPointedTable_ρ (g:G) (x:M.table χ):
  M.toPointedTable χ ((M.table χ).ρ g (M.toPointedTable χ x).1) =
   M.toPointedTable χ ((M.table χ).ρ g x):=by
 apply Subtype.ext
 funext d
 change M.ρ g (x _-x 1)-M.ρ g (x _-x 1)=M.ρ g (x _)-M.ρ g (x _)
 simp
abbrev tableQ:CRep R G:=
 letI:ContinuousConstSMul R (M.pointedTable χ):=
  ⟨fun r => continuous_induced_rng.mpr (continuous_subtype_val.const_smul r)⟩
 of (W:=M.pointedTable χ) {
  toFun:=fun g => (M.toPointedTable χ).comp
   (((M.table χ).ρ g).comp (M.pointedTable χ).subtype)
  map_one':=by
   apply LinearMap.ext
   intro x
   rw [map_one]
   exact M.toPointedTable_val χ x
  map_mul':=fun g h => LinearMap.ext fun x => by
   rw [map_mul]
   exact (M.toPointedTable_ρ χ g ((M.table χ).ρ h x.1)).symm
 } ((M.continuous_toPointedTable χ).comp
  (continuous_ρ continuous_fst (continuous_subtype_val.comp continuous_snd)))
def tableπ:M.table χ ⟶ M.tableQ χ:=
 ⟨M.toPointedTable χ,fun g x => (M.toPointedTable_ρ χ g x).symm,M.continuous_toPointedTable χ⟩
lemma tableSES:StrictSES (M.tableUnit χ) (M.tableπ χ) where
 injective _ _ h:=congrFun h 1
 exact x:=by
  constructor
  · intro h; exact ⟨x 1,funext fun d => (sub_eq_zero.mp (congrFun (congrArg Subtype.val h) d)).symm⟩
  · rintro ⟨y,rfl⟩; exact Subtype.ext (funext fun _ => sub_self y)
 inducing := .of_comp (M.tableUnit χ).cont (continuous_apply 1) .id
 split:=⟨⟨_,continuous_subtype_val⟩,M.toPointedTable_val χ⟩
section
variable {M} (u:M ⟶ N)
include u
def Hom.tableMap (α:E →* D) (hα : ∀ g,α (ψ g)=χ g):M.table χ ⟶ N.table ψ where
 hom:=LinearMap.pi fun e => u.hom.comp (LinearMap.proj (α e))
 comm g x:=funext fun e => by
  change u (M.ρ g (x (α e*χ g)))=N.ρ g (u (x (α (e*ψ g))))
  rw [map_mul,hα,u.comm]
 cont:=continuous_pi fun _ => u.cont.comp (continuous_apply _)
variable (α:E →* D) (hα : ∀ g,α (ψ g)=χ g)
def Hom.tableQMap:M.tableQ χ ⟶ N.tableQ ψ where
 hom:=((u.tableMap χ ψ α hα).hom.comp (M.pointedTable χ).subtype).codRestrict _ fun x => by
  change u (x.1 (α 1))=0
  rw [map_one,pointedTable_one,map_zero]
 comm g x:=Subtype.ext (funext fun e => by
  change u (M.ρ g (x.1 _)-M.ρ g (x.1 _)) =
   N.ρ g (u (x.1 (α (e*ψ g))))-N.ρ g (u (x.1 (α (1*ψ g))))
  simp [hα,u.comm])
 cont:=continuous_induced_rng.mpr ((u.tableMap χ ψ α hα).cont.comp continuous_subtype_val)
abbrev Hom.table:M.table χ ⟶ N.table χ:=
 u.tableMap χ χ (.id _) (fun _ => rfl)
abbrev Hom.tableQ:M.tableQ χ ⟶ N.tableQ χ:=
 u.tableQMap χ χ (.id _) (fun _ => rfl)
end
variable {n:ℕ} {S:Finset Nat.Primes}
example [Finite D] [Finite M]:Finite (M.tableQ χ):=inferInstance
example [Finite D] [DiscreteTopology M]:DiscreteTopology (M.tableQ χ):=inferInstance
structure Double {D:Type} [Group D] (a:D):Prop where
 ne:a≠1
 cases (d:D):d=1∨d=a
variable {a:D} (h:Double a)
variable {M}
end BSD.Common.CRep
end
end
section
namespace BSD.Common.CRep
open CategoryTheory CategoryTheory Simplex Filter Function Topology
private lemma anchor {G D:Type} [Group G] [Group D] (χ:G →* D):
  ∃ s:D → G, ∀ d g,χ (s (d*χ g))=χ (s d*g):=by
 have (d:D) : ∃ g,χ g=(Quotient.out (d:D ⧸ χ.range))⁻¹*d:=
  QuotientGroup.eq.mp (Quotient.out_eq (d:D ⧸ χ.range))
 choose s hs using this
 refine ⟨s,fun d g => ?_⟩
 have h:(↑(d*χ g):D ⧸ χ.range)=d:=
  (QuotientGroup.eq.mpr (show d⁻¹*(d*χ g)∈χ.range from ⟨g,by simp⟩)).symm
 rw [hs,h,map_mul,hs,mul_assoc]
variable {R G D:Type} [CommRing R] [Group G] [TopologicalSpace G]
 [Group D] [TopologicalSpace D] [DiscreteTopology D]
 (M:CRep R G) {i:ℤ}
private lemma table_boundary (χ:G →ₜ* D) {n:ℕ} (f:M.Amb (.id G) (n+1))
  (df:M.ambD _ _ f=0) (hf : ∀ x y,(∀ i,χ (x i)=χ (y i)) → f.1 x=f.1 y):
  ∃ b:(M.table χ).Amb (.id G) n, ∀ x d,((M.table χ).ambD _ _ b).1 x d=f.1 x:=by
 obtain ⟨s,hs⟩:=anchor χ.toMonoidHom
 let b:(M.table χ).Amb (.id G) n:=⟨⟨fun x d => f.1 (Fin.cons (s d) x),by
  refine continuous_pi fun d => f.1.continuous.comp (continuous_pi fun i => ?_)
  cases i using Fin.cases <;> simp <;> fun_prop⟩,by
  intro x g
  funext d
  change f.1 (Fin.cons (s d) _)=M.ρ g⁻¹ (f.1 (Fin.cons (s (d*χ g⁻¹)) x))
  rw [← f.equivariance]
  apply hf; intro i
  cases i using Fin.cases
  · have h:χ (s ((d*χ g⁻¹)*χ g))=χ (s (d*χ g⁻¹)*g):=hs ..
    simpa using h
  · simp⟩
 refine ⟨b,fun x d => ?_⟩
 have h:δ f.1 (Fin.cons (s d) x)=0:=by rw [← ambD_apply,df]; rfl
 rw [δ_cons] at h
 rw [ambD_apply,sub_eq_zero.mp h]
 exact (δ_map (LinearMap.proj d:(D → M) →ₗ[R] M) b.1 x).symm
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
lemma eventually_efface [DiscreteTopology M] (hi : 0 < i) (x : M.H i) :
    ∀ᶠ (N : OpenNormalSubgroup G) in Filter.atBot,
   ∀ {D:Type} [Group D] [TopologicalSpace D] [DiscreteTopology D] (χ:G →ₜ* D),
    χ.toMonoidHom.ker≤N.toSubgroup → (M.tableUnit χ).H i x=0:=by
 obtain ⟨n,rfl⟩ : ∃ n:ℕ,i = ↑(n+1):=⟨(i-1).toNat,by omega⟩
 obtain ⟨f,df,rfl⟩:=M.cochains.exists_cls _ x
 have df₁:M.cochains.d ↑(n+1) ↑(n+1+1) f=0:=df
 rw [cochains_d] at df₁
 have df₂:M.ambD _ _ (M.homogenize (n+1) f)=0:=by
  rw [← homogenize_d,show M.d (n+1) f=0 from df₁,map_zero]
 filter_upwards [OpenNormalSubgroup.eventually_tuple
  (M.homogenize (n+1) f).1.continuous] with N hN
 intro D _ _ _ χ hχ
 obtain ⟨b,hb⟩:=table_boundary M χ _ df₂ fun x y hxy => hN x y fun j =>
  N.quotient_eq.mpr (hχ (show χ ((x j)⁻¹*y j)=1 by simp [hxy]))
 unfold Hom.H
 rw [CochainComplex.homologyMap_cls,CochainComplex.cls_eq_zero_iff' _ _ (n:ℤ) (by omega)]
 refine ⟨((M.table χ).homogenize n).symm b,?_⟩
 rw [cochains_d]
 change (M.table χ).d n _=mapCochain (.id G) (M:=M) (M.tableUnit χ) _ f
 apply ((M.table χ).homogenize (n+1)).injective
 erw [homogenize_d,LinearEquiv.apply_symm_apply,homogenize_map]
 ext x d
 exact hb x d
variable [DiscreteTopology M]
lemma eventually_efface_quotient (hi : 0 < i) (x : M.H i) :
    ∀ᶠ (N : OpenNormalSubgroup G) in Filter.atBot, (M.tableUnit N.quotient).H i x = 0 := by
 filter_upwards [M.eventually_efface hi x] with N hN
 exact hN N.quotient (fun g hg => (QuotientGroup.eq_one_iff g).mp hg)
lemma eventually_restH_zero (hi : 0 < i) (x : M.H i) :
    ∀ᶠ (N : OpenNormalSubgroup G) in Filter.atBot,
   ∀ {L:Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] (φ:L →ₜ* G),
    φ.range≤N.toSubgroup → M.restH φ i x=0:=by
 filter_upwards [M.eventually_efface_quotient hi x] with N hN
 intro L _ _ _ φ hφ
 have h₁ (g):N.quotient (φ g)=1:=
  (QuotientGroup.eq_one_iff _).mpr (hφ ⟨_,rfl⟩)
 let p:(M.table N.quotient).res φ ⟶ M.res φ:={
  hom:=LinearMap.proj 1
  comm:=fun g f => by
   change M.ρ _ (f (1*N.quotient (φ g)))=M.ρ _ (f 1)
   rw [h₁,mul_one]
  cont:=continuous_apply _
 }
 have h:(M.tableUnit N.quotient).res φ ≫ p=𝟙 _:=rfl
 rw [← Category.comp_id (M.restH φ i),← Hom.H_id,← h,Hom.H_comp,
  ← Category.assoc,restH_naturality,Category.assoc,ConcreteCategory.comp_apply,hN,map_zero]
lemma subsingleton_H_of_subsingleton [Subsingleton G] (hi : 0 < i) :
  Subsingleton (M.H i):=by
 suffices ∀ x:M.H i,x=0 from ⟨fun x y => (this x).trans (this y).symm⟩
 intro x
 obtain ⟨N,hN⟩:=(M.eventually_restH_zero hi x).exists
 rw [← ConcreteCategory.id_apply x, ← Hom.H_id]
 exact hN (.id G) (fun g _ => Subsingleton.elim 1 g ▸ N.one_mem)
end BSD.Common.CRep
end
end CurveBSD
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
structure Test (R:Type) [CommRing R] where
 ring:Type
 [commRing:CommRing ring]
 ι:R →+* ring
noncomputable instance projection351L19p1:BsdAux.TypeOf (@Test.commRing) := @Test.commRing
variable {R:Type} [CommRing R]
instance:CoeSort (Test R) Type:=⟨Test.ring⟩
namespace Test
abbrev of {S:Type} [CommRing S] (f:R →+* S):Test R:=⟨S,f⟩
structure Hom (S T:Test R) where
 φ:S →+* T
 w:φ.comp S.ι=T.ι
lemma Hom.ext {S T:Test R} {a₁ a₂:Hom S T}
  (h1:a₁.φ=a₂.φ):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Hom.mk.injEq]
 exact h1
instance:Category (Test R) where
 Hom:=Hom
 id S:=⟨.id S,rfl⟩
 comp i j:=⟨j.φ.comp i.φ,ringHom_triangle i.w j.w⟩
variable {S T U:Test R}
lemma hom_ext {i j:S ⟶ T} (h:i.φ=j.φ):i=j:=Hom.ext h
@[simp] theorem id_φ (S:Test R):(𝟙 S:S ⟶ S).φ = .id S:=rfl
@[simp] theorem comp_φ (i:S ⟶ T) (j:T ⟶ U):(i ≫ j).φ=j.φ.comp i.φ:=rfl
abbrev under (S:Test R) (T:Test S):Test R:=of (T.ι.comp S.ι)
def underHom (S:Test R) (T:Test S):S ⟶ S.under T:=⟨T.ι,rfl⟩
def underMap (S:Test R) {A B:Test S} (i:A ⟶ B):S.under A ⟶ S.under B:=
 ⟨i.φ,right_whisker _ i.w⟩
@[simp] lemma to_underMap (S:Test R) {A B:Test S} (i:A ⟶ B):
  S.underHom A ≫ S.underMap i=S.underHom B:=hom_ext i.w
abbrev self (R:Type) [CommRing R]:Test R:=of (.id _)
def fromBase (S:Test R):self R ⟶ S:=⟨S.ι,rfl⟩
instance (S:Test R):Unique (self R ⟶ S) where
 default:=S.fromBase
 uniq i:=hom_ext i.w
lemma under_induction {S:Test R} {P : ∀ {T:Test R},(S ⟶ T) → Prop}
  (h : ∀ A:Test S,P (S.underHom A)) {T} (i:S ⟶ T):P i:=by
 rcases T with @⟨T,_,g⟩
 rcases i with ⟨i,e⟩
 change S →+* T at i
 change i.comp S.ι=g at e
 subst g
 exact h (of i)
end Test
structure TestFun (R:Type) [CommRing R] where
 pt:Test R → Type
 map {S T:Test R} (i:S ⟶ T):pt S → pt T
 map_id {S:Test R} (x:pt S):map (𝟙 S) x=x
 map_map {S T U:Test R} (i:S ⟶ T) (j:T ⟶ U) (x:pt S):map j (map i x)=map (i ≫ j) x
@[simp] theorem rewrite351L86p1:BsdAux.TypeOf (@TestFun.map_id) := @TestFun.map_id
@[simp] theorem rewrite351L86p2:BsdAux.TypeOf (@TestFun.map_map) := @TestFun.map_map
variable {S T U:Test R}
namespace Sch
variable (X:Sch R)
abbrev mapT (i:S ⟶ T):X.pt S.ι → X.pt T.ι:=X.map i.φ i.w
@[simp] lemma mapT_id (x:X.pt S.ι):X.mapT (𝟙 S) x=x:=X.map_id _
@[simp] lemma mapT_mapT (i:S ⟶ T) (j:T ⟶ U) (x:X.pt S.ι):
  X.mapT j (X.mapT i x)=X.mapT (i ≫ j) x:=X.map_map i.φ i.w j.φ j.w _
lemma NatHom.naturalityT {X Y:Sch R} (f:X ⟶ Y) (i:S ⟶ T) (x:X.pt S.ι):
  f.app _ (X.mapT i x)=Y.mapT i (f.app _ x):=f.naturality i.φ i.w _
abbrev testFun:TestFun R where
 pt S:=X.pt S.ι
 map:=X.mapT
 map_id:=X.mapT_id
 map_map:=X.mapT_mapT
end Sch
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
variable {R:Type} [CommRing R] {S T U:Test R}
namespace Test
abbrev sp (S:Test R):=Spec (CommRingCat.of S)
abbrev Hom.sp (i:S ⟶ T):T.sp ⟶ S.sp:=spMap i.φ
def Hom.Around (i:S ⟶ T) (p:S.sp):Prop:=
 IsOpenImmersion i.sp∧p∈Set.range i.sp
end Test
namespace TestFun
variable (X:TestFun R)
structure Family (S:Test R) where
 rel {T:Test R}:(S ⟶ T) → X.pt T → Prop
 unique {T:Test R} {i:S ⟶ T} {x y}:rel i x → rel i y → x=y
 map {T U:Test R} {i:S ⟶ T} {x}:rel i x → ∀ j:T ⟶ U,rel (i ≫ j) (X.map j x)
 cover (p:S.sp) : ∃ (T:Test R) (i:S ⟶ T),i.Around p ∧ ∃ x,rel i x
def Family.Glues {X:TestFun R} (F:X.Family S) (x:X.pt S):Prop:=
 ∀ {T:Test R} {i:S ⟶ T} {y},F.rel i y → X.map i x=y
structure IsSheaf:Prop where
 sep {S:Test R} {x y:X.pt S}:
  (∀ p:S.sp, ∃ (T:Test R) (i:S ⟶ T),i.Around p∧X.map i x=X.map i y) → x=y
 glue {S:Test R} (F:X.Family S) : ∃ x,F.Glues x
structure LocalEquiv (Y:TestFun R) where
 rel {S:Test R}:X.pt S → Y.pt S → Prop
 map {S T:Test R} {x y}:rel x y → ∀ i:S ⟶ T,rel (X.map i x) (Y.map i y)
 unique {S:Test R} {x:X.pt S} {y z}:rel x y → rel x z → y=z
 unique' {S:Test R} {x z:X.pt S} {y}:rel x y → rel z y → x=z
 cover {S:Test R} (x:X.pt S) (p:S.sp):
  ∃ (T:Test R) (i:S ⟶ T),i.Around p ∧ ∃ y,rel (X.map i x) y
 cover' {S:Test R} (y:Y.pt S) (p:S.sp):
  ∃ (T:Test R) (i:S ⟶ T),i.Around p ∧ ∃ x,rel x (Y.map i y)
namespace LocalEquiv
variable {X Y:TestFun R} (e:X.LocalEquiv Y)
def symm:Y.LocalEquiv X where
 rel x y:=e.rel y x
 map:=e.map
 unique:=e.unique'
 unique':=e.unique
 cover:=e.cover'
 cover':=e.cover
def family (x:X.pt S):Y.Family S where
 rel i y:=e.rel (X.map i x) y
 unique:=e.unique
 map h j:=X.map_map _ _ _ ▸ e.map h j
 cover:=e.cover x
variable (h:Y.IsSheaf)
def val (x:X.pt S):Y.pt S:=(h.glue (e.family x)).choose
lemma map_val {x:X.pt S} {i:S ⟶ T} {y} (hr:e.rel (X.map i x) y):
  Y.map i (e.val h x)=y:=(h.glue (e.family x)).choose_spec hr
lemma val_rel {x:X.pt S} {y} (hr:e.rel x y):e.val h x=y:=by
 rw [← Y.map_id (e.val h x)]
 exact e.map_val h (by simpa)
lemma naturality (x:X.pt S) (i:S ⟶ T):
  e.val h (X.map i x)=Y.map i (e.val h x):=by
 refine h.sep fun p => ?_
 obtain ⟨_,j,hj,y,r⟩:=e.cover (X.map i x) p
 refine ⟨_,j,hj,?_⟩
 rw [e.map_val h r,Y.map_map]
 rw [X.map_map] at r
 exact (e.map_val h r).symm
lemma left_inv (hx:X.IsSheaf) (x:X.pt S):
  e.symm.val hx (e.val h x)=x:=by
 refine hx.sep fun p => ?_
 obtain ⟨_,i,hi,y,r⟩:=e.cover x p
 refine ⟨_,i,hi,?_⟩
 rw [← naturality,e.map_val h r]
 exact e.symm.val_rel hx r
def equiv (hx:X.IsSheaf) (S:Test R):X.pt S ≃ Y.pt S where
 toFun:=e.val h
 invFun:=e.symm.val hx
 left_inv:=e.left_inv h hx
 right_inv:=e.symm.left_inv hx h
end LocalEquiv
end TestFun
open Limits Test
namespace Test
lemma sp_over (i:S ⟶ T):i.sp ≫ spMap S.ι=spMap T.ι:=by
 rw [Hom.sp, ← spMap_comp,i.w]
lemma fork {A:Type} [CommRing A] (i:S ⟶ T) (j:S ⟶ U)
  (a:Spec (.of A) ⟶ T.sp) (b:Spec (.of A) ⟶ U.sp)
  (w:a ≫ i.sp=b ≫ j.sp):
  ∃ (f:R →+* A) (k:T ⟶ of f) (l:U ⟶ of f),
   k.sp=a∧l.sp=b∧i ≫ k=j ≫ l:=by
 obtain ⟨a,rfl⟩ : ∃ k,spMap k=a:=⟨_,spMap_spPreimage _⟩
 obtain ⟨b,rfl⟩ : ∃ l,spMap l=b:=⟨_,spMap_spPreimage _⟩
 have e:a.comp i.φ=b.comp j.φ:=spMap_injective (by rw [spMap_comp,spMap_comp]; exact w)
 refine ⟨a.comp T.ι,⟨a,rfl⟩,⟨b,?_⟩,rfl,rfl,hom_ext e⟩
 change b.comp _=a.comp _
 rw [← i.w, ← j.w]
 exact congrArg (·.comp S.ι) e.symm
def aroundCover {T:S.sp → Test R} (i : ∀ p,S ⟶ T p) (h : ∀ p,(i p).Around p):
  S.sp.OpenCover:=
 Scheme.Cover.mkOfCovers S.sp (fun p => (T p).sp) (fun p => (i p).sp)
  (fun p => ⟨p,(h p).2⟩) (fun p => (h p).1)
end Test
namespace Sch
variable {X:Sch R}
lemma probe_mapT (i:S ⟶ T) (x:X.pt S.ι):
  X.probe (X.mapT i x)=i.sp ≫ X.probe x:=probe_map i.φ i.w x
lemma family_overlap (F:X.testFun.Family S)
  {i:S ⟶ T} {j:S ⟶ U} {x y}
  (hx:F.rel i x) (hy:F.rel j y):
  pullback.fst i.sp j.sp ≫ X.probe x=pullback.snd i.sp j.sp ≫ X.probe y:=by
 refine AffineDensity.ext fun z => ?_
 obtain ⟨f,k,l,hk,hl,w⟩:=Test.fork i j (z ≫ pullback.fst _ _) (z ≫ pullback.snd _ _)
  (by rw [Category.assoc,Category.assoc,pullback.condition])
 rw [← Category.assoc, ← Category.assoc, ← hk, ← hl, ← probe_mapT, ← probe_mapT]
 have h:=F.map hx k
 rw [w] at h
 exact congrArg X.probe (F.unique h (F.map hy l))
lemma testFun_isSheaf (X:Sch R):X.testFun.IsSheaf where
 sep:=by
  intro S x y h
  choose T i hi e using h
  apply X.probe_injective
  refine (aroundCover i hi).hom_ext _ _ fun p => ?_
  change (i p).sp ≫ _=(i p).sp ≫ _
  rw [← probe_mapT, ← probe_mapT]
  exact congrArg X.probe (e p)
 glue:=by
  intro S F
  choose T i hi h using F.cover
  choose x hx using h
  let C:=aroundCover i hi
  let g:=C.glueMorphisms (fun p => X.probe (x p)) (fun p q => family_overlap F (hx p) (hx q))
  have hg (p):(i p).sp ≫ g=X.probe (x p):=C.ι_glueMorphisms _ _ p
  have over:g ≫ X.scheme.hom=spMap S.ι:=by
   refine C.hom_ext _ _ fun p => ?_
   change (i p).sp ≫ _=(i p).sp ≫ _
   erw [← Category.assoc,hg p,probe_over,sp_over]
  obtain ⟨y,e⟩:=X.exists_probe_of_over g over
  refine ⟨y,?_⟩
  intro U j z hz
  apply X.probe_injective
  change X.probe (X.mapT j y)=_
  rw [probe_mapT,e]
  refine Scheme.Cover.hom_ext (C.pullback₁ j.sp) _ _ fun p => ?_
  change pullback.fst j.sp (i p).sp ≫ _=pullback.fst j.sp (i p).sp ≫ _
  erw [← Category.assoc,pullback.condition,Category.assoc,hg p]
  exact (family_overlap F hz (hx p)).symm
end Sch
namespace Test
lemma exists_around {p:S.sp} {V:S.sp.Opens} (h:p∈V):
  ∃ (T:Test R) (i:S ⟶ T),i.Around p∧Set.range i.sp⊆V:=by
 obtain ⟨W,hW,hp,h⟩:=exists_isAffineOpen_mem_and_subset h
 let A:=of (spPreimage (S := ↥Γ(S.sp,W)) hW.fromSpec)
 have e:(S.underHom A).sp=hW.fromSpec:=spMap_spPreimage _
 have r:Set.range (S.underHom A).sp=W:=by rw [e]; exact hW.range_fromSpec
 refine ⟨_,S.underHom A,⟨?_,r.symm ▸ hp⟩, ?_⟩
 · rw [e]; exact inferInstanceAs (IsOpenImmersion hW.fromSpec)
 · rwa [r]
end Test
lemma Sch.probe_around {X:Sch R} {x:X.pt S.ι}
  {p:S.sp} {V:X.scheme.left.Opens} (h:X.probe x p∈V):
  ∃ (T:Test R) (i:S ⟶ T),i.Around p∧Set.range (X.probe (X.mapT i x))⊆V:=by
 obtain ⟨_,i,hi,e⟩:=exists_around (V:=X.probe x ⁻¹ᵁ V) (p:=p) h
 refine ⟨_,i,hi,?_⟩
 rw [probe_mapT]
 rintro _ ⟨q,rfl⟩
 exact e ⟨q,rfl⟩
end CurveBSD.BSD.Common
end
namespace CurveBSD.BSD.Common
namespace Sch
variable {R:Type} [CommRing R]
structure RelFun (X:Sch R) where
 pt {S:Type} [CommRing S]:(R →+* S) → Type
 map {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T}:
  (i:S →+* T) → i.comp f=g → pt f → pt g
 proj {S:Type} [CommRing S] {f:R →+* S}:pt f → X.pt f
 naturality {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (h:i.comp f=g) (x:pt f):
  proj (map i h x)=X.map i h (proj x)
namespace RelFun
variable {X:Sch R} (F:X.RelFun)
variable {S T U:Type} [CommRing S] [CommRing T] [CommRing U]
 {f:R →+* S} {a:S →+* T} {b:S →+* U}
abbrev fiberPt (x:X.pt f) (a:S →+* T):=
 { y:F.pt (a.comp f) // F.proj y=X.map a rfl x }
def fiberMap (x:X.pt f) (i:T →+* U) (h:i.comp a=b) (y:F.fiberPt x a):
  F.fiberPt x b:=
 ⟨F.map i (right_whisker f h) y,by
  subst b; rw [F.naturality,y.2,X.map_map]⟩
def Representable:Prop:=
 ∀ {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f),
  Nonempty (SchemeModel (fun a => F.fiberPt x a) (fun i h => F.fiberMap x i h))
def overSelf (y:F.pt f):F.fiberPt (F.proj y) (.id S):=
 ⟨y,(X.map_id _).symm⟩
namespace Representable
variable {F} (h:F.Representable)
abbrev fiber (x:X.pt f):Sch S where
 pt:=F.fiberPt x
 map:=F.fiberMap x
 representable:=h x
include h
lemma map_id (y:F.pt f):F.map (.id S) (g:=f) rfl y=y:=
 congrArg Subtype.val ((h.fiber _).map_id (F.overSelf y))
lemma map_map {g:R →+* T} {k:R →+* U}
  (i:S →+* T) (hi:i.comp f=g) (j:T →+* U) (hj:j.comp g=k) (y:F.pt f):
  F.map j hj (F.map i hi y)=F.map (j.comp i) (ringHom_triangle hi hj) y:=by
 subst g k
 exact congrArg Subtype.val ((h.fiber _).map_map i (g:=i) rfl j rfl (F.overSelf y))
end Representable
end RelFun
end Sch
namespace SchemeModel
variable {R:Type} [CommRing R]
 {pt : ∀ {S:Type} [CommRing S],(R →+* S) → Type}
 {map : ∀ {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T},(i:S →+* T) → i.comp f=g → pt f → pt g}
lemma of_equiv (X:Sch R)
    (e : ∀ {S:Type} [CommRing S] (f:R →+* S),pt f ≃ X.pt f)
    (he : ∀ {S T:Type} [CommRing S] [CommRing T]
      {f:R →+* S} {g:R →+* T} (i:S →+* T) (h:i.comp f=g) (x:pt f),
      e g (map i h x)=X.map i h (e f x)):
    Nonempty (SchemeModel (@pt) (@map)):=
  ⟨{ obj:=X.scheme
     equiv:=fun f => (e f).trans (X.model.equiv f)
     naturality:=by intros; rw [Equiv.trans_apply,Equiv.trans_apply,he,X.model.naturality] }⟩
lemma of_bijective (X:Sch R)
  (e : ∀ {S:Type} [CommRing S] (f:R →+* S),pt f → X.pt f)
  (he : ∀ {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (h:i.comp f=g) (x:pt f),
   e g (map i h x)=X.map i h (e f x))
  (bij : ∀ {S:Type} [CommRing S] (f:R →+* S),Function.Bijective (e f)):
  Nonempty (SchemeModel (@pt) (@map)):=
 of_equiv X (fun f => Equiv.ofBijective _ (bij f)) he
end SchemeModel
end CurveBSD.BSD.Common
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace GS
variable {G H J:GS R}
structure SmoothExact (i:G ⟶ H) (p:H ⟶ J):Prop where
 injective {S:Type} [CommRing S] (a:R →+* S):Function.Injective (i.app a)
 exact {S:Type} [CommRing S] (a:R →+* S):Function.Exact (i.app a) (p.app a)
 smooth:Smooth p.scheme.left
 surjective:Surjective p.scheme.left
lemma SmoothExact.bc {i:G ⟶ H} {p:H ⟶ J} (h:SmoothExact i p)
  (a:R →+* S):SmoothExact (i.bc a) (p.bc a) where
 injective b:=h.injective (b.comp a)
 exact b:=h.exact (b.comp a)
 smooth:=prop_bc _ _ h.smooth a
 surjective:=prop_bc _ _ h.surjective a
lemma SmoothExact.right (G:GS R):SmoothExact (0:trivial R ⟶ G) (𝟙 G) where
 injective _:=fun _ _ _ => rfl
 exact _ _:=⟨fun h => ⟨0,h.symm⟩,fun ⟨_,h⟩ => h.symm⟩
 smooth:=by rw [scheme_id,Over.id_left]; infer_instance
 surjective:=by rw [scheme_id,Over.id_left]; infer_instance
lemma prop_to_trivial (P:MorphismProperty Scheme.{0}) [P.RespectsIso]
  (p:G ⟶ trivial R):P p.scheme.left ↔ P G.scheme.hom:=by
 rw [← Sch.prop_modelHom_iff P G.model (Sch.trivialModel R) p.space]
 rw [← Over.w (Sch.modelHom G.model (Sch.trivialModel R) p.space)]
 apply iff_of_eq; congr 1
local instance:MorphismProperty.RespectsIso (@Smooth:MorphismProperty Scheme.{0}):=MorphismProperty.IsStableUnderBaseChange.respectsIso
lemma SmoothExact.left (G:GS R) [G.IsSmooth]:
  SmoothExact (𝟙 G) (0:G ⟶ trivial R) where
 injective _:=fun _ _ h => h
 exact _ x:=⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩
 smooth:=(prop_to_trivial _ _).mpr (by infer_instance)
 surjective:=by
  have e:(0:trivial R ⟶ G) ≫ (0:G ⟶ trivial R)=𝟙 _:=
   hom_ext (fun _ _ => rfl)
  have:(0:trivial R ⟶ G).scheme.left ≫ (0:G ⟶ trivial R).scheme.left=𝟙 _:=by
   rw [← Over.comp_left, ← scheme_comp,e,scheme_id,Over.id_left]
  constructor
  intro y
  exact ⟨_,congrArg (fun u:(_:Scheme.{0}) ⟶ _ => u y) this⟩
abbrev splitTorus (R:Type) [CommRing R] (ι:Type) [Finite ι]:GS R:=
 pi (fun _:ι => Gm R)
def Split (G:GS R):Prop:=
 ∃ n:ℕ,Nonempty (G ≅ splitTorus R (Fin n))
lemma Split.of_pi {ι:Type} [Finite ι] (e:G ≅ splitTorus R ι):G.Split:=by
 let:=Fintype.ofFinite ι
 exact ⟨_,⟨e ≪≫ piReindex _ (Fintype.equivFin ι).symm⟩⟩
lemma Split.bc (h:G.Split) (a:R →+* S):(G.bc a).Split:=by
 obtain ⟨n,⟨e⟩⟩:=h
 exact ⟨n,⟨(baseChange a).mapIso e⟩⟩
variable {K L:Type} [Field K] [Field L]
class IsTorus (G:GS K):Prop where
 smooth:G.IsSmooth
 finiteType:G.FiniteType
 geomConnected:G.GeomConnected
 geometric_split {L:Type} [Field L] [IsAlgClosed L] (a:K →+* L):(G.bc a).Split
class IsSplitTorus (G:GS K):Prop extends IsTorus G where
 split:G.Split
lemma IsSplitTorus.of_split (G:GS K) [G.IsSmooth] [G.FiniteType]
  [G.GeomConnected] (h:G.Split):G.IsSplitTorus where
 smooth:=inferInstance
 finiteType:=inferInstance
 geomConnected:=inferInstance
 geometric_split a:=h.bc a
 split:=h
instance:(trivial K).IsSplitTorus:=
 .of_split _ ⟨0,⟨(piEmpty (fun _:Fin 0 => Gm K)).symm⟩⟩
instance (G:GS K) [h:G.IsTorus] (a:K →+* L):(G.bc a).IsTorus where
 smooth:=by have:=h.smooth; infer_instance
 finiteType:=by have:=h.finiteType; infer_instance
 geomConnected:=by have:=h.geomConnected; infer_instance
 geometric_split b:=h.geometric_split (b.comp a)
instance (G:GS K) [h:G.IsSplitTorus] (a:K →+* L):(G.bc a).IsSplitTorus where
 split:=h.split.bc a
class IsSemiAV (G:GS K):Prop where
 smooth:G.IsSmooth
 finiteType:G.FiniteType
 geomConnected:G.GeomConnected
 exists_extension : ∃ (T:GS K) (A:AV K) (i:T ⟶ G) (p:G ⟶ A.toGS),
  T.IsTorus∧SmoothExact i p
class IsSplitSemiAV (G:GS K):Prop extends IsSemiAV G where
 exists_split_extension : ∃ (T:GS K) (A:AV K) (i:T ⟶ G) (p:G ⟶ A.toGS),
  T.IsSplitTorus∧SmoothExact i p
lemma IsSplitSemiAV.of_extension (T G:GS K) (A:AV K)
  [T.IsSplitTorus] [G.IsSmooth] [G.FiniteType] [G.GeomConnected]
  {i:T ⟶ G} {p:G ⟶ A.toGS} (h:SmoothExact i p):G.IsSplitSemiAV where
 smooth:=inferInstance
 finiteType:=inferInstance
 geomConnected:=inferInstance
 exists_extension:=⟨T,A,i,p,inferInstance,h⟩
 exists_split_extension:=⟨T,A,i,p,inferInstance,h⟩
instance (priority:=low) (G:GS K) [h:G.IsAV]:G.IsSplitSemiAV:=
 .of_extension (trivial K) G ⟨G,h⟩ (.right _)
instance (priority:=low) (G:GS K) [h:G.IsTorus]:G.IsSemiAV where
 smooth:=h.smooth
 finiteType:=h.finiteType
 geomConnected:=h.geomConnected
 exists_extension:=by
  have:=h.smooth
  exact ⟨G,AV.trivial K,𝟙 G,0,h,.left G⟩
noncomputable instance (priority:=low) projection362L155p1:BsdAux.TypeOf (@IsSemiAV.smooth) := @IsSemiAV.smooth
noncomputable instance (priority:=low) projection362L155p2:BsdAux.TypeOf (@IsSemiAV.finiteType) := @IsSemiAV.finiteType
noncomputable instance (priority:=low) projection362L155p3:BsdAux.TypeOf (@IsSemiAV.geomConnected) := @IsSemiAV.geomConnected
instance (priority:=low) (G:GS K) [G.IsSplitTorus]:G.IsSplitSemiAV:=
 .of_extension G G (AV.trivial K) (.left G)
instance (G:GS K) [h:G.IsSemiAV] (a:K →+* L):(G.bc a).IsSemiAV where
 smooth:=inferInstance
 finiteType:=inferInstance
 geomConnected:=inferInstance
 exists_extension:=by
  obtain ⟨T,A,i,p,hT,h⟩:=h.exists_extension
  exact ⟨T.bc a,A.bc a,i.bc a,p.bc a,inferInstance,h.bc a⟩
instance (G:GS K) [h:G.IsSplitSemiAV] (a:K →+* L):(G.bc a).IsSplitSemiAV where
 exists_split_extension:=by
  obtain ⟨T,A,i,p,hT,h⟩:=h.exists_split_extension
  exact ⟨T.bc a,A.bc a,i.bc a,p.bc a,inferInstance,h.bc a⟩
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace GS
lemma geomConn_comp_split {X Y Z:Scheme.{0}} (f:X ⟶ Y) (g:Y ⟶ Z)
  [GeometricallyConnected f] [GeometricallyConnected g] (s:Y ⟶ X) (hs:s ≫ f=𝟙 _):
  GeometricallyConnected (f ≫ g):=by
 constructor
 refine geometrically_iff_of_isClosedUnderIsomorphisms.mpr (fun K _ x => ?_)
 rw [← (pullbackRightPullbackFstIso g x f).hom.homeomorph.connectedSpace_iff,
  connectedSpace_iff_univ]
 have:ConnectedSpace ↥(pullback g x):=
  GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback g x)
 let t:pullback g x ⟶ pullback f (pullback.fst g x):=
  pullback.lift (pullback.fst _ _ ≫ s) (𝟙 _) (by simp [hs])
 have h:=Topology.IsQuotientMap.of_inverse t.continuous
  (pullback.snd f (pullback.fst g x)).continuous (by
   intro y; rw [← Scheme.Hom.comp_apply]; unfold t; rw [pullback.lift_snd]; rfl)
 exact Topology.IsCoinducing.isConnected_preimage_of_isClosed
  (Scheme.Hom.isConnected_preimage_singleton (pullback.snd _ _)) h.isCoinducing
  isClosed_univ isConnected_univ
lemma has_section (G:GS R):
  ∃ s,s ≫ G.scheme.hom=𝟙 _:=
 ⟨_,(Over.w (G.model.equiv (.id R) (0:G.pt _))).trans spMap_id⟩
variable {ι:Type} [Finite ι] {G H:GS R}
lemma LocallyFiniteType.of_iso (e:G ≅ H) [h:H.LocallyFiniteType]:G.LocallyFiniteType:=by
 obtain ⟨m,hm⟩:=h.exists_model
 exact ⟨modelOfIso e m,hm⟩
instance:(trivial R).LocallyFiniteType where
 exists_model:=by
  refine ⟨Sch.trivialModel R, ?_⟩
  change LocallyOfFiniteType (𝟙 (Spec (.of R)))
  infer_instance
instance [G.LocallyFiniteType] [H.LocallyFiniteType]:(G.prod H).LocallyFiniteType where
 exists_model:=by
  refine ⟨Sch.prodModel G.model H.model, ?_⟩
  change LocallyOfFiniteType (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
  infer_instance
instance (J:ι → GS R) [h : ∀ i,(J i).LocallyFiniteType]:(pi J).LocallyFiniteType:=
 pi_property LocallyFiniteType (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h
lemma FiniteType.of_iso (e:G ≅ H) [h:H.FiniteType]:G.FiniteType:=by
 obtain ⟨m,hm⟩:=h.exists_model
 exact ⟨modelOfIso e m,hm⟩
instance:(trivial R).FiniteType where
 exists_model:=by
  refine ⟨Sch.trivialModel R, ?_⟩
  change LocallyOfFiniteType (𝟙 (Spec (.of R)))∧QuasiCompact (𝟙 (Spec (.of R)))
  exact ⟨inferInstance,inferInstance⟩
instance [G.FiniteType] [H.FiniteType]:(G.prod H).FiniteType where
 exists_model:=by
  refine ⟨Sch.prodModel G.model H.model, ?_⟩
  change LocallyOfFiniteType (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom) ∧
   QuasiCompact (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
  exact ⟨inferInstance,inferInstance⟩
instance (J:ι → GS R) [h : ∀ i,(J i).FiniteType]:(pi J).FiniteType:=
 pi_property FiniteType (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h
lemma IsSmooth.of_iso (e:G ≅ H) [h:H.IsSmooth]:G.IsSmooth:=by
 obtain ⟨m,hm⟩:=h.exists_model
 exact ⟨modelOfIso e m,hm⟩
instance:(trivial R).IsSmooth where
 exists_model:=by
  refine ⟨Sch.trivialModel R, ?_⟩
  change Smooth (𝟙 (Spec (.of R)))
  infer_instance
instance [G.IsSmooth] [H.IsSmooth]:(G.prod H).IsSmooth where
 exists_model:=by
  refine ⟨Sch.prodModel G.model H.model, ?_⟩
  change Smooth (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
  infer_instance
instance (J:ι → GS R) [h : ∀ i,(J i).IsSmooth]:(pi J).IsSmooth:=
 pi_property IsSmooth (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h
lemma GeomConnected.of_iso (e:G ≅ H) [h:H.GeomConnected]:G.GeomConnected:=by
 obtain ⟨m,hm⟩:=h.exists_model
 exact ⟨modelOfIso e m,hm⟩
instance:(trivial R).GeomConnected where
 exists_model:=by
  refine ⟨Sch.trivialModel R, ?_⟩
  change GeometricallyConnected (𝟙 (Spec (.of R)))
  let:=geomInt_iso (𝟙 (Spec (.of R)))
  exact geomConn_of_geomInt _
instance [G.GeomConnected] [H.GeomConnected]:(G.prod H).GeomConnected where
 exists_model:=by
  refine ⟨Sch.prodModel G.model H.model, ?_⟩
  change GeometricallyConnected (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
  obtain ⟨s,h⟩:=H.has_section
  exact geomConn_comp_split _ _ (pullback.lift (𝟙 _) (G.scheme.hom ≫ s) (by simp [h]))
   (pullback.lift_fst _ _ _)
instance (J:ι → GS R) [h : ∀ i,(J i).GeomConnected]:(pi J).GeomConnected:=
 pi_property GeomConnected (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h
lemma Separated.of_iso (e:G ≅ H) [h:H.Separated]:G.Separated:=by
 obtain ⟨m,hm⟩:=h.exists_model
 exact ⟨modelOfIso e m,hm⟩
instance:(trivial R).Separated where
 exists_model:=by
  refine ⟨Sch.trivialModel R, ?_⟩
  change IsSeparated (𝟙 (Spec (.of R)))
  infer_instance
instance [G.Separated] [H.Separated]:(G.prod H).Separated where
 exists_model:=by
  refine ⟨Sch.prodModel G.model H.model, ?_⟩
  change IsSeparated (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
  infer_instance
instance (J:ι → GS R) [h : ∀ i,(J i).Separated]:(pi J).Separated:=
 pi_property Separated (fun e _ => .of_iso e) inferInstance (fun _ _ => by infer_instance) J h
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace GS
private lemma affineProperties (G:GS R) (m:G.Model)
  [Smooth m.obj.hom] [IsAffine m.obj.left]:
  G.IsSmooth∧G.FiniteType∧G.Separated:=
 ⟨⟨m,inferInstance⟩,⟨m,inferInstance,inferInstance⟩,⟨m,inferInstance⟩⟩
private lemma spSmooth [Algebra R S] [Algebra.Smooth R S]:
  Smooth (spMap (algebraMap R S)):=
 HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
local instance:Algebra.Smooth R (Polynomial R):={}
private lemma ga_props:(Ga R).IsSmooth∧(Ga R).FiniteType∧(Ga R).Separated:=by
 have:IsAffine (Ga.model R).obj.left:=inferInstanceAs (IsAffine (Spec (.of (Polynomial R))))
 have:Smooth (Ga.model R).obj.hom:=spSmooth (S:=Polynomial R)
 exact affineProperties (Ga R) (Ga.model R)
private lemma gm_props:(Gm R).IsSmooth∧(Gm R).FiniteType∧(Gm R).Separated:=by
 have:IsAffine (Gm.model R).obj.left:=
  inferInstanceAs (IsAffine (Spec (.of (LaurentPolynomial R))))
 have:Algebra.Smooth (Polynomial R) (LaurentPolynomial R):=
  .of_isLocalization_Away Polynomial.X
 have:IsScalarTower R (Polynomial R) (LaurentPolynomial R):=
  .of_algebraMap_eq fun r => by
   rw [LaurentPolynomial.algebraMap_eq_toLaurent]
   exact (Polynomial.toLaurent_C r).symm
 have:=Algebra.Smooth.comp R (Polynomial R) (LaurentPolynomial R)
 have:Smooth (Gm.model R).obj.hom:=spSmooth (S:=LaurentPolynomial R)
 exact affineProperties (Gm R) (Gm.model R)
lemma geomInt_of_models (G:GS R)
  (h : ∀ {K:Type} [Field K] (a:R →+* K),
   ∃ m:(G.bc a).Model,AlgebraicGeometry.IsIntegral m.obj.left):
  GeometricallyIntegral G.scheme.hom:=by
 constructor
 have:ObjectProperty.IsClosedUnderIsomorphisms AlgebraicGeometry.IsIntegral.{0}:=
  ⟨fun e h => AlgebraicGeometry.IsIntegral.of_isIso e.hom⟩
 refine geometrically_iff_of_isClosedUnderIsomorphisms.mpr (fun K _ x => ?_)
 obtain ⟨a,rfl⟩ : ∃ a,spMap a=x:=⟨_,spMap_spPreimage _⟩
 obtain ⟨m,hm⟩:=h a
 change AlgebraicGeometry.IsIntegral (G.model.bc a).obj.left
 exact AlgebraicGeometry.IsIntegral.of_isIso
  (Sch.compareModel m (G.model.bc a)).hom.left
instance:(Ga R).IsSmooth:=ga_props.1
instance:(Ga R).FiniteType:=ga_props.2.1
instance:(Ga R).Separated:=ga_props.2.2
lemma Ga.geomInt:GeometricallyIntegral (Ga R).scheme.hom:=by
 apply geomInt_of_models
 intro K _ a
 refine ⟨Ga.model K, ?_⟩
 change AlgebraicGeometry.IsIntegral (Spec (.of (Polynomial K)))
 infer_instance
instance:(Ga R).GeomConnected:=by
 have:=Ga.geomInt (R:=R)
 exact ⟨(Ga R).model,geomConn_of_geomInt _⟩
instance:(Gm R).IsSmooth:=gm_props.1
instance:(Gm R).FiniteType:=gm_props.2.1
instance:(Gm R).Separated:=gm_props.2.2
lemma Gm.geomInt:GeometricallyIntegral (Gm R).scheme.hom:=by
 apply geomInt_of_models
 intro K _ a
 refine ⟨Gm.model K, ?_⟩
 change AlgebraicGeometry.IsIntegral (Spec (.of (LaurentPolynomial K)))
 infer_instance
instance:(Gm R).GeomConnected:=by
 have:=Gm.geomInt (R:=R)
 exact ⟨(Gm R).model,geomConn_of_geomInt _⟩
def prodIso {G H G' H':GS R} (e:G ≅ G') (f:H ≅ H'):
  G.prod H ≅ G'.prod H':=
 isoOfBijective (prodMap e.hom f.hom) (fun a =>
  ((isoPt e a).toEquiv.prodCongr (isoPt f a).toEquiv).bijective)
def piUnit (G:GS R):G ≅ pi (fun _:Unit => G):=
 isoOfBijective (piLift fun _ => 𝟙 G) (fun _ =>
  ⟨fun _ _ h => congrFun h (),fun y => ⟨y (),rfl⟩⟩)
lemma Split.prod {G H:GS R} (h:G.Split) (h':H.Split):(G.prod H).Split:=by
 obtain ⟨m,⟨e⟩⟩:=h
 obtain ⟨n,⟨f⟩⟩:=h'
 let u:splitTorus R (Fin m⊕Fin n) ⟶ GS.prod (splitTorus R (Fin m)) (splitTorus R (Fin n)):=
  prodLift (piLift fun i => piπ (fun _:Fin m⊕Fin n => Gm R) (.inl i)) (piLift fun i => piπ (fun _:Fin m⊕Fin n => Gm R) (.inr i))
 have hu : ∀ {S} [CommRing S] (a:R →+* S),Function.Bijective (u.app a):=by
  intro S _ a
  exact (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) ((Gm R).pt a)).bijective
 exact Split.of_pi (prodIso e f ≪≫ (isoOfBijective u hu).symm)
lemma Split.of_iso {G H:GS R} (e:G ≅ H) (h:H.Split):G.Split:=by
 obtain ⟨m,⟨f⟩⟩:=h
 exact ⟨m,⟨e ≪≫ f⟩⟩
variable {K:Type} [Field K]
lemma IsTorus.of_iso {G H:GS K} (e:G ≅ H) [h:H.IsTorus]:G.IsTorus where
 smooth := .of_iso e
 finiteType := .of_iso e
 geomConnected := .of_iso e
 geometric_split a := .of_iso ((baseChange a).mapIso e) (h.geometric_split a)
lemma IsSplitTorus.of_iso {G H:GS K} (e:G ≅ H) [h:H.IsSplitTorus]:
  G.IsSplitTorus:=
 { toIsTorus := .of_iso e,split := .of_iso e h.split }
instance:(Gm K).IsSplitTorus:=
 .of_split _ (.of_pi (piUnit _))
instance (G H:GS K) [hg:G.IsTorus] [hh:H.IsTorus]:(G.prod H).IsTorus where
 smooth:=inferInstance
 finiteType:=inferInstance
 geomConnected:=inferInstance
 geometric_split a := .prod (hg.geometric_split a) (hh.geometric_split a)
instance (G H:GS K) [hg:G.IsSplitTorus] [hh:H.IsSplitTorus]:
  (G.prod H).IsSplitTorus where
 split:=hg.split.prod hh.split
instance {ι:Type} [Finite ι] (G:ι → GS K) [h : ∀ i,(G i).IsTorus]:
  (pi G).IsTorus:=
 pi_property IsTorus (fun e _ => .of_iso e) inferInstance
  (fun _ _ => by infer_instance) G h
instance {ι:Type} [Finite ι] (G:ι → GS K) [h : ∀ i,(G i).IsSplitTorus]:
  (pi G).IsSplitTorus:=
 pi_property IsSplitTorus (fun e _ => .of_iso e) inferInstance
  (fun _ _ => by infer_instance) G h
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
namespace Sch
variable {X Y Z:Sch R} {f:R →+* S} {g:R →+* T}
def Func (X:Sch R):Type:=Γ(X.scheme.left,⊤)
instance:CommRing X.Func:=
 inferInstanceAs (CommRing Γ(X.scheme.left,⊤))
def funcGamma (X:Sch R):X.Func ≃+* Γ(X.scheme.left,⊤):=
 RingEquiv.refl _
def funcProbe (X:Sch R):X.scheme.left ⟶ Spec (.of X.Func):=
 X.scheme.left.toSpecΓ
lemma funcProbe_comp_bijective (X:Sch R):
  Function.Bijective (fun a:S →+* X.Func => X.funcProbe ≫ spMap a):=by
 let E:(S →+* X.Func) ≃ (.of S ⟶ Γ(X.scheme.left,⊤)):=
  ⟨CommRingCat.ofHom,CommRingCat.Hom.hom,fun _ => rfl,fun _ => rfl⟩
 let e:=(E.trans Quiver.Hom.opEquiv).trans
  (ΓSpec.adjunction.homEquiv X.scheme.left (.op (.of S)))
 have he:(fun a:S →+* X.Func => X.funcProbe ≫ spMap a) =
   (e:(S →+* X.Func) → (X.scheme.left ⟶ Spec (.of S))):=by
  funext a
  exact (ΓSpec.adjunction.homEquiv_apply X.scheme.left _
   ((E.trans Quiver.Hom.opEquiv) a)).symm
 exact he.symm ▸ e.bijective
instance:Algebra R X.Func:=
 ((X.funcProbe_comp_bijective.surjective X.scheme.hom).choose).toAlgebra
lemma funcProbe_over:
  X.funcProbe ≫ spMap (algebraMap R X.Func)=X.scheme.hom:=
 (X.funcProbe_comp_bijective.surjective X.scheme.hom).choose_spec
def eval (X:Sch R) (x:X.pt f):X.Func →+* S:=
 spPreimage ((X.model.equiv f x).left ≫ X.funcProbe)
lemma spMap_eval (x:X.pt f):
  spMap (X.eval x)=(X.model.equiv f x).left ≫ X.funcProbe:=
 spMap_spPreimage _
lemma eval_over (x:X.pt f):(X.eval x).comp (algebraMap R X.Func)=f:=by
 apply spMap_injective
 rw [spMap_comp,spMap_eval,Category.assoc,funcProbe_over]
 exact Over.w _
lemma eval_map (i:S →+* T) (w:i.comp f=g) (x:X.pt f):
  X.eval (X.map i w x)=i.comp (X.eval x):=by
 apply spMap_injective
 rw [spMap_comp,spMap_eval,spMap_eval,X.model.naturality]
 exact Category.assoc _ _ _
@[simp] lemma eval_map_apply (i:S →+* T) (w:i.comp f=g) (x:X.pt f) (a:X.Func):
  X.eval (X.map i w x) a=i (X.eval x a):=
 DFunLike.congr_fun (eval_map i w x) _
@[simp] lemma eval_algebraMap (x:X.pt f) (r:R):
  X.eval x (algebraMap R X.Func r)=f r:=
 DFunLike.congr_fun (eval_over x) _
section
lemma eval_hom_ext {u v:S →+* X.Func}
  (h : ∀ {T} [CommRing T] {a:R →+* T} (x:X.pt a),
   (X.eval x).comp u=(X.eval x).comp v):u=v:=by
 apply (funcProbe_comp_bijective _).injective
 apply AffineDensity.ext
 intro T t
 let a:=spPreimage (t ≫ X.scheme.hom)
 obtain ⟨x,hx⟩:=(X.model.equiv a).surjective
  (Over.homMk t (spMap_spPreimage _).symm)
 have hx':(X.model.equiv a x).left=t:=congrArg (·.left) hx
 rw [← hx', ← Category.assoc, ← Category.assoc,
  ← spMap_eval, ← spMap_comp, ← spMap_comp,h]
lemma exists_hom_eval_spec (u:X ⟶ spec f):
  ∃ r:S →+* X.Func, ∀ {T} [CommRing T] {a:R →+* T} (x:X.pt a),
   (X.eval x).comp r=(u.app a x).val:=by
 obtain ⟨r,hr⟩:=(funcProbe_comp_bijective X).surjective
  (modelHom _ (specModel f) u).left
 refine ⟨r,fun {T} _ {a} x => ?_⟩
 apply spMap_injective
 dsimp only at hr
 rw [spMap_comp,spMap_eval,Category.assoc,hr]
 exact congrArg (·.left) (modelHom_app X.model (specModel f) u a x)
end
lemma func_ext {u v:X.Func}
  (h : ∀ {T} [CommRing T] {a:R →+* T} (x:X.pt a),X.eval x u=X.eval x v):
  u=v:=by
 have:Polynomial.eval₂RingHom (algebraMap R X.Func) u =
   Polynomial.eval₂RingHom (algebraMap R X.Func) v:=by
  apply eval_hom_ext
  intro T _ a x
  exact Polynomial.ringHom_ext (fun r => by simp) (by simp [h])
 simpa using DFunLike.congr_fun this Polynomial.X
section
variable (X)
variable (rhs : ∀ {S} [CommRing S] {a:R →+* S},X.pt a → S)
variable (h : ∀ {S T} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}
   (i:S →+* T) (w:i.comp f=g) (x:X.pt f),rhs (X.map i w x)=i (rhs x))
include h
lemma exists_func : ∃ u, ∀ {T} [CommRing T] {a:R →+* T} (x:X.pt a),
  X.eval x u=rhs x:=by
 let r:X ⟶ spec (Polynomial.C (R:=R)):=
  { app:=fun a x => ⟨Polynomial.eval₂RingHom a (rhs x),by ext; simp⟩
    naturality:=by
     intro _ _ _ _ f g i w x
     subst g
     apply Subtype.ext
     change Polynomial.eval₂RingHom _ _=i.comp (Polynomial.eval₂RingHom _ _)
     exact Polynomial.ringHom_ext (fun r => by simp) (by simp [h]) }
 obtain ⟨e,he⟩:=exists_hom_eval_spec r
 exact ⟨e Polynomial.X,fun x => (DFunLike.congr_fun (he x) Polynomial.X).trans
  (Polynomial.eval₂_X _ _)⟩
def mkFunc:X.Func:=(X.exists_func rhs h).choose
@[simp] theorem eval_mkFunc (x:X.pt f):
  X.eval x (X.mkFunc @rhs @h)=rhs x:=
 (X.exists_func rhs h).choose_spec x
end
section
variable (X)
variable (rhs : ∀ {S} [CommRing S] {a:R →+* S},X.pt a → T →+* S)
variable (h : ∀ {S U} [CommRing S] [CommRing U] {f:R →+* S} {g:R →+* U}
   (i:S →+* U) (w:i.comp f=g) (x:X.pt f),rhs (X.map i w x)=i.comp (rhs x))
include h
def mkFuncHom:T →+* X.Func where
 toFun b:=X.mkFunc (fun x => rhs x b) (fun i w x => DFunLike.congr_fun (h i w x) b)
 map_zero':=func_ext fun x => by simp
 map_one':=func_ext fun x => by simp
 map_add' _ _:=func_ext fun x => by simp only [eval_mkFunc]; simp
 map_mul' _ _:=func_ext fun x => by simp only [eval_mkFunc]; simp
@[simp] theorem eval_mkFuncHom (x:X.pt f) (t:T):
  X.eval x (X.mkFuncHom @rhs @h t)=rhs x t:=
 X.eval_mkFunc (fun x => rhs x t) (fun i w x => DFunLike.congr_fun (h i w x) t) x
end
def NatHom.pullFun (u:X ⟶ Y):Y.Func →ₐ[R] X.Func:=
 { X.mkFuncHom (fun x => Y.eval (u.app _ x))
    (fun i w x => by rw [u.naturality,eval_map]) with
   commutes':=by
    intro r
    apply func_ext
    intro _ _ _ x
    simp }
@[simp] lemma eval_pullFun (u:X ⟶ Y) (x:X.pt f) (v:Y.Func):
  X.eval x (u.pullFun v)=Y.eval (u.app f x) v:=by
 simp [NatHom.pullFun]
lemma pullFun_comp (u:X ⟶ Y) (v:Y ⟶ Z) (w:Z.Func):
  (u ≫ v).pullFun w=u.pullFun (v.pullFun w):=
 func_ext fun _ => by simp
@[simp] lemma pullFun_id (X:Sch R) (v:X.Func):
  (𝟙 X:X ⟶ X).pullFun v=v:=
 func_ext fun _ => by simp
def funcEquiv (e:X ≅ Y):Y.Func ≃ₐ[R] X.Func:=
 .ofAlgHom e.hom.pullFun e.inv.pullFun
  (by ext; simp [← pullFun_comp]) (by ext; simp [← pullFun_comp])
@[simp] lemma funcEquiv_apply (e:X ≅ Y) (w:Y.Func):
  funcEquiv e w=e.hom.pullFun w:=by rfl
def funcBc (X:Sch R) (a:R →+* S):X.Func →+* (X.bc a).Func:=
 (X.bc a).mkFuncHom (fun {_} _ {b} x => X.eval (f:=b.comp a) x)
  (fun i w x => eval_map i (right_whisker a w) x)
@[simp] lemma eval_funcBc (a:R →+* S) {b:S →+* T} (x:(X.bc a).pt b) (v:X.Func):
  (X.bc a).eval x (X.funcBc a v)=X.eval (f:=b.comp a) x v:=by
 unfold funcBc
 rw [eval_mkFuncHom]
@[simp] lemma funcBc_char (X:Sch R) (a:R →+* S) (r:R):
  X.funcBc a (algebraMap _ _ r)=algebraMap _ _ (a r):=
 func_ext fun _ => by simp
def evalPts (X:Sch R) [Algebra R S] (x:X.pts S):X.Func →ₐ[R] S:=
 { X.eval x with commutes':=X.eval_algebraMap x }
class Aff (X:Sch R):Prop where
 scheme (X):IsAffine X.scheme.left
lemma aff_iff_model (m:X.Model):X.Aff ↔ IsAffine m.obj.left:=by
 constructor
 · intro h
   have:=h.scheme
   exact .of_isIso (h:=by exact ‹_›) ((Over.forget _).mapIso (compareModel m X.model)).hom
 · intro h
   exact ⟨.of_isIso (h:=by exact ‹_›) ((Over.forget _).mapIso (compareModel X.model m)).hom⟩
lemma Aff.of_iso (e:X ≅ Y) [Y.Aff]:X.Aff:=
 have:IsAffine Y.scheme.left:=Aff.scheme Y
 ⟨.of_isIso (h:=by exact ‹_›) ((Over.forget _).mapIso ((toOver R).mapIso e)).hom⟩
instance (a:R →+* S):(spec a).Aff:=
 (aff_iff_model (specModel a)).mpr (inferInstanceAs (IsAffine (Spec (.of S))))
instance [h:X.Aff]:IsIso X.funcProbe:=by
 have:=h.scheme
 exact inferInstanceAs (IsIso X.scheme.left.toSpecΓ)
section
variable [X.Aff]
lemma eval_injective:Function.Injective (X.eval (f:=f)):=by
 intro x y h
 apply (X.model.equiv f).injective
 ext1
 rw [← cancel_mono X.funcProbe, ← spMap_eval, ← spMap_eval,h]
def gpt (X:Sch R) [X.Aff]:X.pts X.Func:=
 (X.model.equiv _).symm (Over.homMk (inv X.funcProbe) (by
  rw [← cancel_epi X.funcProbe,IsIso.hom_inv_id_assoc]
  exact funcProbe_over.symm))
@[simp] lemma eval_gpt (X:Sch R) [X.Aff]:
  X.eval X.gpt=RingHom.id X.Func:=by
 apply spMap_injective
 rw [spMap_eval,spMap_id,gpt,Equiv.apply_symm_apply]
 exact IsIso.inv_hom_id _
@[simp] lemma map_eval_gpt (x:X.pt f):
  X.map (X.eval x) (eval_over x) X.gpt=x:=by
 apply eval_injective
 rw [eval_map,eval_gpt]
 rfl
lemma eval_surj {u:X.Func →+* S} (w:u.comp (algebraMap R X.Func)=f):
  ∃ x:X.pt f,X.eval x=u:=
 ⟨X.map u w X.gpt,by rw [eval_map,eval_gpt]; rfl⟩
end
def ptsEquiv (X:Sch R) [X.Aff] (S:Type) [CommRing S] [Algebra R S]:
  X.pts S ≃ (X.Func →ₐ[R] S) where
 toFun:=X.evalPts
 invFun u:=X.map u.toRingHom u.comp_algebraMap X.gpt
 left_inv:=map_eval_gpt
 right_inv u:=AlgHom.ext (fun t => by
  change X.eval (X.map _ _ _) _=_
  erw [eval_map,eval_gpt]
  rfl)
def ofPullFun [Y.Aff] (v:Y.Func →ₐ[R] X.Func):X ⟶ Y where
 app _ x:=Y.map ((X.eval x).comp v.toRingHom)
  (by ext; simp) Y.gpt
 naturality i h x:=by
  apply eval_injective
  simp only [eval_map]
  rfl
@[simp] lemma pullFun_ofPullFun [Y.Aff] (v:Y.Func →ₐ[R] X.Func):
  (ofPullFun v).pullFun=v:=by
 ext
 apply func_ext
 intro S _ a x
 rw [eval_pullFun]
 simp [ofPullFun,eval_map]
end Sch
namespace GS
abbrev Func (G:GS R):=G.space.Func
abbrev Aff (G:GS R):=G.space.Aff
variable {G H:GS R} {f:R →+* S} {g:R →+* T}
abbrev eval (G:GS R) (x:G.pt f):=G.space.eval x
abbrev evalPts (G:GS R) [Algebra R S] (x:G.pts S):=G.space.evalPts x
abbrev NatHom.pullFun (u:G ⟶ H):H.Func →ₐ[R] G.Func:=u.space.pullFun
abbrev gpt (G:GS R) [G.Aff]:G.pts G.Func:=G.space.gpt
abbrev funcBc (G:GS R) (a:R →+* S):G.Func →+* (G.bc a).Func:=G.space.funcBc a
lemma eval_over (x:G.pt f):(G.eval x).comp (algebraMap R G.Func)=f:=
 G.space.eval_over x
lemma eval_map (i:S →+* T) (w:i.comp f=g) (x:G.pt f):
  G.eval (G.map i w x)=i.comp (G.eval x):=
 G.space.eval_map i w x
@[simp] lemma eval_map_apply (i:S →+* T) (w:i.comp f=g) (x:G.pt f) (a:G.Func):
  G.eval (G.map i w x) a=i (G.eval x a):=
 DFunLike.congr_fun (eval_map i w x) _
@[simp] lemma eval_algebraMap (x:G.pt f) (r:R):
  G.eval x (algebraMap R G.Func r)=f r:=
 DFunLike.congr_fun (eval_over x) _
lemma func_ext {u v:G.Func}
  (h : ∀ {T} [CommRing T] {a:R →+* T} (x:G.pt a),G.eval x u=G.eval x v):
  u=v:=Sch.func_ext h
@[simp] lemma eval_pullFun (u:G ⟶ H) (x:G.pt f) (v:H.Func):
  G.eval x (u.pullFun v)=H.eval (u.app f x) v:=
 Sch.eval_pullFun u.space x v
@[simp] lemma eval_funcBc (a:R →+* S) {b:S →+* T} (x:(G.bc a).pt b) (v:G.Func):
  (G.bc a).eval x (G.funcBc a v)=G.eval (f:=b.comp a) x v:=
 G.space.eval_funcBc a x v
variable [G.Aff]
@[simp] lemma eval_gpt (G:GS R) [G.Aff]:
  G.eval G.gpt=RingHom.id G.Func:=Sch.eval_gpt _
@[simp] lemma map_eval_gpt (x:G.pt f):
  G.map (G.eval x) (eval_over x) G.gpt=x:=
 Sch.map_eval_gpt (X:=G.space) x
abbrev ptsEquiv (G:GS R) [G.Aff] (S:Type) [CommRing S] [Algebra R S]:
  G.pts S ≃ (G.Func →ₐ[R] S):=G.space.ptsEquiv S
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
lemma dominant_iff_generic {X Y:Scheme} [IrreducibleSpace X] [IrreducibleSpace Y]
  (u:X ⟶ Y):IsDominant u ↔ u (genericPoint X)=genericPoint Y:=by
 constructor
 · intro h
   have e:=(genericPoint_spec X).image u.continuous
   rw [Set.image_univ,u.denseRange.closure_eq] at e
   exact e.eq (genericPoint_spec Y)
 · intro h
   constructor
   have:Dense {genericPoint Y}:=dense_iff_closure_eq.mpr (genericPoint_closure Y)
   exact this.mono (Set.singleton_subset_iff.mpr ⟨_,h⟩)
namespace Sch
variable {X Y Z:Sch R} {f:R →+* S} {g:R →+* T}
lemma AffChart.nontrivial (c:X.AffChart) {p:X.scheme.left} (h:p∈c.opens):
  Nontrivial c.S:=by
 obtain ⟨q, -⟩:=(c.mem_opens _).mp h
 cases subsingleton_or_nontrivial c.S
 · change PrimeSpectrum c.S at q
   exact isEmptyElim q
 · assumption
lemma exists_affChart_nontrivial (X:Sch R) [Nonempty X.scheme.left]:
  ∃ c:X.AffChart,Nontrivial c.S:=by
 obtain ⟨c,h⟩:=X.exists_affChart (Classical.ofNonempty)
 exact ⟨c,c.nontrivial h⟩
variable [AlgebraicGeometry.IsIntegral X.scheme.left]
instance AffChart.instIsDomain (c:X.AffChart) [Nontrivial c.S]:IsDomain c.S:=
 (affine_isIntegral_iff (.of c.S)).mp (isIntegral_of_isOpenImmersion (X.probe c.pt))
def Generic (X:Sch R) [AlgebraicGeometry.IsIntegral X.scheme.left] (x:X.pt f):Prop:=
 ∀ p,X.probe x p=genericPoint X.scheme.left
lemma Generic.map {x:X.pt f} (hx:X.Generic x) (i:S →+* T) (h:i.comp f=g):
  X.Generic (X.map i h x):=by
 intro p
 rw [probe_map]
 exact hx _
namespace AffChart
variable (c:X.AffChart) [Nontrivial c.S]
lemma probe_bot:
  X.probe c.pt (⊥:PrimeSpectrum c.S)=genericPoint X.scheme.left:=by
 have:=genericPoint_eq_of_isOpenImmersion (X.probe c.pt)
 rw [genericPoint_eq_bot_of_affine] at this
 exact this
lemma genericPoint_mem:genericPoint X.scheme.left∈c.opens:=
 ⟨_,c.probe_bot⟩
lemma contains_generic {x:X.pt f} (hx:X.Generic x):c.contains x:=by
 rintro _ ⟨p,rfl⟩
 rw [hx]
 exact c.genericPoint_mem
lemma generic_map_pt_iff (i:c.S →+* S) (h:i.comp c.a=f):
  X.Generic (X.map i h c.pt) ↔ ∀ t:nonZeroDivisors c.S,IsUnit (i t):=by
 rw [Generic,probe_map]
 constructor
 · intro hx t
   rw [← Ideal.span_singleton_eq_top]
   by_contra e
   obtain ⟨P,hP,le⟩:=Ideal.exists_le_maximal _ e
   let p:PrimeSpectrum S:=⟨P,hP.isPrime⟩
   have eq:PrimeSpectrum.comap i p=⊥:=
    (X.probe c.pt).isOpenEmbedding.injective ((hx p).trans c.probe_bot.symm)
   have:(t:c.S)∈(PrimeSpectrum.comap i p).asIdeal:=
    le (Ideal.subset_span (Set.mem_singleton _))
   rw [eq] at this
   exact mem_nonZeroDivisors_iff_ne_zero.mp t.prop this
 · intro hx p
   change PrimeSpectrum S at p
   have eq:PrimeSpectrum.comap i p=⊥:=by
    apply PrimeSpectrum.ext
    apply bot_unique
    intro t ht
    change t=0
    by_contra e
    exact p.asIdeal.notMem_of_isUnit (hx ⟨t,mem_nonZeroDivisors_iff_ne_zero.mpr e⟩) ht
   exact (congrArg (X.probe c.pt) eq).trans c.probe_bot
end AffChart
structure GenericField (X:Sch R) [AlgebraicGeometry.IsIntegral X.scheme.left] where
 F:Type
 [field:Field F]
 [alg:Algebra R F]
 pt:X.pts F
 generic:X.Generic pt
 lift : ∀ {S:Type} [CommRing S] {f:R →+* S} {x:X.pt f},X.Generic x →
  ∃ (i:F →+* S) (h:i.comp (algebraMap R F)=f),X.map i h pt=x
 uniq : ∀ {S:Type} [CommRing S] {f:R →+* S} {i j:F →+* S}
  {hi:i.comp (algebraMap R F)=f} {hj:j.comp (algebraMap R F)=f},
  X.map i hi pt=X.map j hj pt → i=j
noncomputable instance projection400L129p1:BsdAux.TypeOf (@GenericField.field) := @GenericField.field
noncomputable instance projection400L129p2:BsdAux.TypeOf (@GenericField.alg) := @GenericField.alg
lemma nonempty_genericField (X:Sch R) [AlgebraicGeometry.IsIntegral X.scheme.left]:
  Nonempty X.GenericField:=by
 obtain ⟨c,_⟩:=X.exists_affChart_nontrivial
 let F:=FractionRing c.S
 let:Algebra R F:=((algebraMap c.S F).comp c.a).toAlgebra
 have w:(algebraMap c.S F).comp c.a=algebraMap R F:=rfl
 refine ⟨⟨F,X.map _ w c.pt,
  (c.generic_map_pt_iff _ w).mpr (IsLocalization.map_units F), ?_, ?_⟩⟩
 · intro S _ f x hx
   obtain ⟨i,h,rfl⟩:=c.exists_lift (c.contains_generic hx)
   have u:=(c.generic_map_pt_iff i h).mp hx
   let j:F →+* S:=IsLocalization.lift u
   have e:j.comp (algebraMap c.S F)=i:=IsLocalization.lift_comp u
   have k:j.comp (algebraMap R F)=f:=by
    rw [← w, ← RingHom.comp_assoc,e,h]
   exact ⟨j,k,X.map_map_eq e _⟩
 · intro S _ f i j hi hj h
   rw [map_map,map_map] at h
   exact IsLocalization.ringHom_ext (nonZeroDivisors c.S) (c.map_inj h)
variable (X)
noncomputable def genericField:X.GenericField:=Classical.choice X.nonempty_genericField
def ff:Type:=X.genericField.F
instance:Field X.ff:=X.genericField.field
instance:Algebra R X.ff:=X.genericField.alg
def eta:X.pts X.ff:=X.genericField.pt
lemma generic_eta:X.Generic X.eta:=X.genericField.generic
lemma support_eta:X.support X.eta=genericPoint X.scheme.left:=X.generic_eta _
lemma eta_inj {i j:X.ff →+* S} {hi:i.comp (algebraMap R X.ff)=f}
  {hj:j.comp (algebraMap R X.ff)=f}
  (h:X.map i hi X.eta=X.map j hj X.eta):i=j:=
 X.genericField.uniq h
lemma eta_inj' [Algebra R S] {i j:X.ff →ₐ[R] S}
  (h:X.mapPts i X.eta=X.mapPts j X.eta):i=j:=
 AlgHom.coe_ringHom_injective (X.eta_inj h)
variable {X}
lemma Generic.exists_map_eta {x:X.pt f} (hx:X.Generic x):
  ∃ (i:X.ff →+* S) (h:i.comp (algebraMap R X.ff)=f),X.map i h X.eta=x:=
 X.genericField.lift hx
lemma Generic.exists_mapPts_eta [Algebra R S] {x:X.pts S} (hx:X.Generic x):
  ∃ i:X.ff →ₐ[R] S,X.mapPts i X.eta=x:=by
 obtain ⟨i,h,e⟩:=hx.exists_map_eta
 exact ⟨⟨i,DFunLike.congr_fun h⟩,e⟩
namespace AffChart
variable (c:X.AffChart) [Nontrivial c.S]
lemma contains_eta:c.contains X.eta:=c.contains_generic X.generic_eta
def toFF:c.S →+* X.ff:=c.lift c.contains_eta
lemma toFF_a:c.toFF.comp c.a=algebraMap R X.ff:=c.lift_a c.contains_eta
lemma map_toFF:X.map _ c.toFF_a c.pt=X.eta:=c.map_lift _
lemma isFractionRing:
  letI:=c.toFF.toAlgebra
  IsFractionRing c.S X.ff:=by
 let:=c.toFF.toAlgebra
 let F:=FractionRing c.S
 have h:=(c.generic_map_pt_iff (algebraMap c.S F) rfl).mpr (IsLocalization.map_units F)
 obtain ⟨i,k,e⟩:=h.exists_map_eta
 rw [← c.map_toFF,map_map] at e
 have w:i.comp (algebraMap c.S X.ff)=algebraMap c.S F:=c.map_inj e
 let j:X.ff →ₐ[c.S] F:=⟨i,DFunLike.congr_fun w⟩
 have hj:Function.Bijective j:=by
  refine ⟨j.injective,fun z => ?_⟩
  obtain ⟨x,y,-,rfl⟩:=IsFractionRing.div_surjective c.S z
  exact ⟨algebraMap _ _ x/algebraMap _ _ y,by rw [map_div₀,j.commutes,j.commutes]⟩
 exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective j hj).symm
end AffChart
instance:IsDominant (X.probe X.eta):=
 (dominant_iff_generic _).mpr (X.generic_eta _)
lemma hom_ext_eta {u v:X ⟶ Y} [IsSeparated Y.scheme.hom]
  (h:u.onPts X.ff X.eta=v.onPts X.ff X.eta):u=v:=by
 apply (toOver R).map_injective
 ext1
 change u.scheme.left=v.scheme.left
 refine ext_of_isDominant_of_isSeparated Y.scheme.hom (by simp) (X.probe X.eta) ?_
 rw [← probe_app, ← probe_app]
 exact congrArg _ h
variable [AlgebraicGeometry.IsIntegral Y.scheme.left]
 [AlgebraicGeometry.IsIntegral Z.scheme.left]
lemma Generic.app {x:X.pt f} (hx:X.Generic x) (u:X ⟶ Y) [h:IsDominant u.scheme.left]:
  Y.Generic (u.app f x):=by
 intro p
 rw [probe_app,Scheme.Hom.comp_apply,hx]
 exact (dominant_iff_generic _).mp h
omit [AlgebraicGeometry.IsIntegral X.scheme.left] [AlgebraicGeometry.IsIntegral Y.scheme.left]
 [AlgebraicGeometry.IsIntegral Z.scheme.left] in
instance dominant_comp (u:X ⟶ Y) (v:Y ⟶ Z)
  [IsDominant u.scheme.left] [IsDominant v.scheme.left]:
  IsDominant (u ≫ v).scheme.left:=by
 rw [scheme_comp,Over.comp_left]
 infer_instance
variable (u:X ⟶ Y) (v:Y ⟶ Z) [IsDominant u.scheme.left] [IsDominant v.scheme.left]
namespace NatHom
def ffMap:Y.ff →ₐ[R] X.ff:=
 (X.generic_eta.app u).exists_mapPts_eta.choose
lemma map_ffMap:Y.mapPts u.ffMap Y.eta=u.onPts X.ff X.eta:=
 (X.generic_eta.app u).exists_mapPts_eta.choose_spec
def genericDegree:ℕ:=
 letI:=u.ffMap.toRingHom.toAlgebra
 Module.finrank Y.ff X.ff
end NatHom
instance dominant_id (X:Sch R):IsDominant (𝟙 X:X ⟶ X).scheme.left:=by
 rw [scheme_id,Over.id_left]
 infer_instance
end Sch
end BSD.Common
end CurveBSD
end
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory IsLocalRing
noncomputable section
namespace BSD.Common.Sch
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
 {f:R →+* S} {g:R →+* T}
variable (X:Sch R) (p:X.scheme.left)
def stalk:Type:=X.scheme.left.presheaf.stalk p
instance:CommRing (X.stalk p):=by unfold stalk; infer_instance
instance:IsLocalRing (X.stalk p):=by unfold stalk; infer_instance
instance:Algebra R (X.stalk p):=
 (spPreimage (X.scheme.left.fromSpecStalk p ≫ X.scheme.hom)).toAlgebra
lemma localPt_aux:
  ∃ x:X.pts (X.stalk p),X.probe x=X.scheme.left.fromSpecStalk p:=
 exists_probe_of_over _ (spMap_spPreimage _).symm
def localPt:X.pts (X.stalk p):=(localPt_aux X p).choose
lemma probe_localPt:X.probe (X.localPt p)=X.scheme.left.fromSpecStalk p:=
 (localPt_aux X p).choose_spec
@[simp]
lemma support_localPt:X.support (X.localPt p)=p:=by
 rw [support,probe_localPt]
 exact Scheme.fromSpecStalk_closedPoint
lemma localPt_inj {i j:X.stalk p →+* S} {hi:i.comp (algebraMap R _)=f}
  {hj:j.comp (algebraMap R _)=f}
  (h:X.map i hi (X.localPt p)=X.map j hj (X.localPt p)):
  i=j:=by
 have e:=congrArg (X.probe ·) h
 rw [probe_map,probe_map,probe_localPt] at e
 have mc:=cancel_mono (X.scheme.left.fromSpecStalk p) (g:=spMap i) (h:=spMap j)
 exact spMap_injective (mc.mp e)
lemma localPt_inj' [Algebra R S] {i j:X.stalk p →ₐ[R] S}
  (h:X.mapPts i (X.localPt p)=X.mapPts j (X.localPt p)):
  i=j:=
 AlgHom.coe_ringHom_injective (X.localPt_inj p h)
variable {X p}
private lemma lift_aux (x:X.pt f) (i:X.stalk p →+* S)
  (e:spMap i ≫ X.scheme.left.fromSpecStalk p=X.probe x):
  ∃ h:i.comp (algebraMap R _)=f,X.map i h (X.localPt p)=x:=by
 rw [← X.probe_localPt] at e
 refine ⟨spMap_injective ?_,X.probe_injective (by rw [probe_map,e])⟩
 rw [spMap_comp, ← probe_over (X.localPt p), ← Category.assoc,e,probe_over]
section
variable [IsLocalRing S]
lemma exists_map_localPt_of_eq {x:X.pt f} (h:X.support x=p):
  ∃ (i:X.stalk p →+* S) (e:i.comp (algebraMap R _)=f),
   X.map i e (X.localPt p)=x∧IsLocalHom i:=by
 subst p
 obtain ⟨e,he⟩:=lift_aux (p:=X.support x) x (Scheme.stalkClosedPointTo (X.probe x)).hom
  (Scheme.Spec_stalkClosedPointTo_fromSpecStalk _)
 exact ⟨_,e,he,Scheme.isLocalHom_stalkClosedPointTo' _⟩
lemma exists_map_localPt {x:X.pt f} (h:X.support x ⤳ p):
  ∃ (i:X.stalk p →+* S) (e:i.comp (algebraMap R _)=f),
   X.map i e (X.localPt p)=x:=by
 obtain ⟨e,he⟩:=lift_aux (p:=p) (X.localPt (X.support x))
  (X.scheme.left.presheaf.stalkSpecializes h).hom
  (by rw [probe_localPt]; exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)
 obtain ⟨j,k,a,-⟩:=exists_map_localPt_of_eq (x:=x) rfl
 rw [← he] at a; erw [map_map] at a
 exact ⟨_,_,a⟩
lemma exists_mapPts_localPt [Algebra R S] {x:X.pts S} (h:X.support x ⤳ p):
  ∃ i:X.stalk p →ₐ[R] S,X.mapPts i (X.localPt p)=x:=by
 obtain ⟨i,e,m⟩:=exists_map_localPt h
 exact ⟨⟨i,DFunLike.congr_fun e⟩,m⟩
lemma support_map_localPt_iff (i:X.stalk p →+* S)
  (h:i.comp (algebraMap R _)=f):
  X.support (X.map i h (X.localPt p))=p ↔ IsLocalHom i:=by
 constructor
 · intro e
   obtain ⟨j,hj,m,l⟩:=exists_map_localPt_of_eq e
   exact (X.localPt_inj p m) ▸ l
 · intro l
   rw [support_map,support_localPt]
end
variable {q:X.scheme.left}
namespace NatHom
variable {Y:Sch R} (u:X ⟶ Y)
variable {r:Y.scheme.left}
def stalkMap (e:u.scheme.left p=r):Y.stalk r →ₐ[R] X.stalk p:=
 (exists_mapPts_localPt (x:=u.onPts _ (X.localPt p)) (p:=r) (by
  rw [onPts,support_app,support_localPt,e])).choose
lemma map_stalkMap (e:u.scheme.left p=r):
  Y.mapPts (u.stalkMap e) (Y.localPt r)=u.onPts _ (X.localPt p):=
 (exists_mapPts_localPt (x:=u.onPts _ (X.localPt p)) (p:=r) (by
  rw [onPts,support_app,support_localPt,e])).choose_spec
instance (e:u.scheme.left p=r):IsLocalHom (u.stalkMap e).toRingHom:=by
 apply (support_map_localPt_iff _ (u.stalkMap e).comp_algebraMap).mp
 change Y.support (Y.mapPts _ _)=r
 rw [map_stalkMap,onPts,support_app,support_localPt,e]
lemma stalkMap_eq (p:X.scheme.left):
  (u.stalkMap (p:=p) rfl).toRingHom=(u.scheme.left.stalkMap p).hom:=by
 obtain ⟨h,m⟩:=lift_aux (p:=u.scheme.left p) (u.app _ (X.localPt p))
  (u.scheme.left.stalkMap p).hom (by
   rw [probe_app,probe_localPt]
   exact Scheme.SpecMap_stalkMap_fromSpecStalk u.scheme.left)
 exact Y.localPt_inj _ ((u.map_stalkMap rfl).trans m.symm)
lemma stalkMap_bijective_of_open [IsOpenImmersion u.scheme.left]
  (e:u.scheme.left p=r):Function.Bijective (u.stalkMap e):=by
 subst r
 change Function.Bijective (u.stalkMap (p:=p) rfl).toRingHom
 rw [stalkMap_eq]
 exact (asIso (u.scheme.left.stalkMap p)).commRingCatIsoToRingEquiv.bijective
end NatHom
namespace AffChart
variable (c:X.AffChart) (hp:p∈c.opens)
lemma contains_localPt:c.contains (X.localPt p) ↔ p∈c.opens:=by
 rw [contains_iff,support_localPt]
include hp
def prime:PrimeSpectrum c.S:=
 ((c.mem_opens p).mp hp).choose
lemma probe_prime:X.probe c.pt (c.prime hp)=p:=
 ((c.mem_opens p).mp hp).choose_spec
lemma prime_eq (q:PrimeSpectrum c.S) (h:X.probe c.pt q=p):
  c.prime hp=q:=
 (X.probe c.pt).isOpenEmbedding.injective ((c.probe_prime hp).trans h.symm)
lemma prime_eq_comap [IsLocalRing S] (i:c.S →+* S) (e:i.comp c.a=f):
  c.prime hp=PrimeSpectrum.comap i (closedPoint S) ↔
   X.support (X.map i e c.pt)=p:=by
 rw [support,probe_map]; erw [Scheme.Hom.comp_apply]
 change _ ↔ X.probe c.pt (PrimeSpectrum.comap i (closedPoint S))=p
 exact ⟨fun h => h ▸ c.probe_prime hp,c.prime_eq hp _⟩
def germ:c.S →+* X.stalk p:=c.lift (c.contains_localPt.mpr hp)
lemma germ_a:(c.germ hp).comp c.a=algebraMap R _:=
 c.lift_a _
lemma map_germ:X.map _ (c.germ_a hp) c.pt=X.localPt p:=
 c.map_lift _
lemma prime_germ:
  PrimeSpectrum.comap (c.germ hp) (closedPoint _)=c.prime hp:=by
 symm
 rw [prime_eq_comap _ _ _ (c.germ_a hp),map_germ,support_localPt]
lemma unit_germ (s:c.S):
  IsUnit (c.germ hp s) ↔ s∉(c.prime hp).asIdeal:=by
 rw [← prime_germ]
 exact notMem_maximalIdeal.symm
lemma germ_ext {i j:X.stalk p →+* S}
  (h:i.comp (c.germ hp)=j.comp (c.germ hp)):i=j:=by
 have k:i.comp (algebraMap R _)=j.comp (algebraMap R _):=by
  rw [← c.germ_a hp, ← RingHom.comp_assoc,h]; rfl
 apply X.localPt_inj p (hi:=k) (hj:=rfl)
 rw [← c.map_germ hp,map_map]
 exact X.map_map_eq h.symm _ |>.symm
lemma stalk_isLocalization:
  letI:=(c.germ hp).toAlgebra
  IsLocalization.AtPrime (X.stalk p) (c.prime hp).asIdeal:=by
 let:=(c.germ hp).toAlgebra
 let P:=(c.prime hp).asIdeal
 let L:=Localization.AtPrime P
 have u (s:P.primeCompl):IsUnit (c.germ hp s):=(c.unit_germ hp s).mpr s.prop
 let j:L →+* X.stalk p:=IsLocalization.lift u
 have ej:j.comp (algebraMap c.S L)=c.germ hp:=IsLocalization.lift_comp u
 have m:X.support (X.map (algebraMap c.S L) rfl c.pt)=p:=
  (c.prime_eq_comap hp _ rfl).mp (PrimeSpectrum.ext
   (IsLocalization.AtPrime.under_maximalIdeal L P).symm)
 obtain ⟨i,k,e,-⟩:=exists_map_localPt_of_eq m
 rw [← c.map_germ hp,map_map] at e
 have ei:=c.map_inj e
 have ji:j.comp i = .id _:=c.germ_ext hp (by rw [RingHom.comp_assoc,ei,ej]; rfl)
 have ij:i.comp j = .id _:=
  IsLocalization.ringHom_ext P.primeCompl (by rw [RingHom.comp_assoc,ej,ei]; rfl)
 let e':L ≃ₐ[c.S] X.stalk p:={
  j with
  invFun:=i
  left_inv:=DFunLike.congr_fun ij
  right_inv:=DFunLike.congr_fun ji
  commutes':=DFunLike.congr_fun ej
 }
 exact IsLocalization.isLocalization_of_algEquiv P.primeCompl e'
end AffChart
section integral
variable (X p) [AlgebraicGeometry.IsIntegral X.scheme.left]
instance:IsDomain (X.stalk p):=by unfold stalk; infer_instance
def stalkFF:X.stalk p →ₐ[R] X.ff:=
 (exists_mapPts_localPt (p:=p) (x:=X.eta) (by
  rw [support_eta]; exact genericPoint_specializes p)).choose
lemma map_stalkFF:X.mapPts (X.stalkFF p) (X.localPt p)=X.eta:=
 (exists_mapPts_localPt (p:=p) (x:=X.eta) (by
  rw [support_eta]; exact genericPoint_specializes p)).choose_spec
instance:Algebra (X.stalk p) X.ff:=(X.stalkFF p).toRingHom.toAlgebra
instance:IsScalarTower R (X.stalk p) X.ff:=
 .of_algebraMap_eq' (X.stalkFF p).comp_algebraMap.symm
variable {X p}
lemma AffChart.stalkFF_germ (c:X.AffChart) [Nontrivial c.S] (hp:p∈c.opens):
  (X.stalkFF p).toRingHom.comp (c.germ hp)=c.toFF:=by
 have h:=X.map_stalkFF p
 rw [← c.map_germ hp,mapPts,map_map, ← c.map_toFF] at h
 exact c.map_inj h
instance:IsFractionRing (X.stalk p) X.ff:=by
 obtain ⟨c,h⟩:=X.exists_affChart p
 have:=c.nontrivial h
 let:=c.toFF.toAlgebra
 let:=(c.germ h).toAlgebra
 have:IsScalarTower c.S (X.stalk p) X.ff := .of_algebraMap_eq' (c.stalkFF_germ h).symm
 have:=c.isFractionRing
 have:=c.stalk_isLocalization h
 exact IsFractionRing.isFractionRing_of_isLocalization _ _ _
  (c.prime h).asIdeal.primeCompl_le_nonZeroDivisors
variable (X p) in
lemma stalkFF_injective:Function.Injective (X.stalkFF p):=
 IsFractionRing.injective (X.stalk p) X.ff
lemma NatHom.stalkFF_stalkMap {Y:Sch R} [AlgebraicGeometry.IsIntegral Y.scheme.left]
  (u:X ⟶ Y) [IsDominant u.scheme.left] {r} (e:u.scheme.left p=r):
  (X.stalkFF p).comp (u.stalkMap e)=u.ffMap.comp (Y.stalkFF r):=by
 apply Y.localPt_inj' r
 simp [← mapPts_mapPts,map_stalkMap, ← onPts_mapPts,map_stalkFF,map_ffMap]
variable (X) in
lemma stalkFF_generic:Function.Bijective (X.stalkFF (genericPoint _)):=by
 let p:=genericPoint X.scheme.left
 have g:X.Generic (X.localPt p):=by
  intro q
  rw [probe_localPt]
  have h:X.scheme.left.fromSpecStalk p q ⤳ p:=
   Scheme.range_fromSpecStalk.subset ⟨_,rfl⟩
  exact (h.antisymm (genericPoint_specializes _)).eq
 obtain ⟨i,e⟩:=g.exists_mapPts_eta
 have s:(X.stalkFF p).comp i = .id _ _:=by
  apply X.eta_inj'
  rw [← mapPts_mapPts,e,map_stalkFF,mapPts_id]
 exact ⟨X.stalkFF_injective p,fun x => ⟨i x,DFunLike.congr_fun s x⟩⟩
end integral
end BSD.Common.Sch
end
end CurveBSD
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
 {f:R →+* S} {g:R →+* T} {k:R →+* U}
namespace Sch
abbrev HomOver (X Y:Sch R) (S:Type) [CommRing S] [Algebra R S]:=
 X.bc (algebraMap R S) ⟶ Y.bc (algebraMap R S)
variable {X Y Z:Sch R}
namespace NatHom
abbrev onBase (u:X.bc f ⟶ Y.bc f):X.pt f → Y.pt f:=
 u.app (.id _)
@[simp] lemma id_onBase (x:X.pt f):(𝟙 _:X.bc f ⟶ X.bc f).onBase x=x:=rfl
@[simp] lemma comp_onBase (u:X.bc f ⟶ Y.bc f) (v:Y.bc f ⟶ Z.bc f) (x:X.pt f):
  (u ≫ v).onBase x=v.onBase (u.onBase x):=rfl
@[simp] lemma bc_onBase (u:X ⟶ Y) (f:R →+* S):
  (u.bc f).onBase=u.app f:=rfl
def bcMap (u:X.bc f ⟶ Y.bc f) (i:S →+* T) (h:i.comp f=g):
  X.bc g ⟶ Y.bc g:=
 h ▸ (u.bc i:X.bc (i.comp f) ⟶ Y.bc (i.comp f))
@[simp] lemma id_bcMap (i:S →+* T) (h:i.comp f=g):
  (𝟙 _:X.bc f ⟶ X.bc f).bcMap i h=𝟙 _:=by subst g; rfl
@[simp] lemma comp_bcMap (u:X.bc f ⟶ Y.bc f) (v:Y.bc f ⟶ Z.bc f)
  (i:S →+* T) (h:i.comp f=g):
  (u ≫ v).bcMap i h=u.bcMap i h ≫ v.bcMap i h:=by subst g; rfl
@[simp] lemma bc_bcMap (u:X ⟶ Y) (i:S →+* T) (h:i.comp f=g):
  (u.bc f).bcMap i h=u.bc g:=by subst g; rfl
@[simp] lemma bcMap_id (u:X.bc f ⟶ Y.bc f):
  u.bcMap (g:=f) (.id S) rfl=u:=rfl
abbrev baseChange (u:X ⟶ Y) (S:Type) [CommRing S] [Algebra R S]:
  X.HomOver Y S:=
 u.bc (algebraMap R S)
variable [Algebra R S] [Algebra R T] [Algebra R U]
@[simp] lemma id_baseChange:
  (𝟙 X:X ⟶ X).baseChange S=𝟙 _:=rfl
@[simp] lemma comp_baseChange (u:X ⟶ Y) (v:Y ⟶ Z):
  (u ≫ v).baseChange S=u.baseChange S ≫ v.baseChange S:=rfl
@[simp] lemma baseChange_onBase (u:X ⟶ Y):
  (u.baseChange S).onBase=u.onPts S:=rfl
abbrev mapOver (u:X.HomOver Y S) (i:S →ₐ[R] T):X.HomOver Y T:=
 u.bcMap _ i.comp_algebraMap
@[simp] lemma id_mapOver (i:S →ₐ[R] T):
  (𝟙 _:X.HomOver X S).mapOver i=𝟙 _:=id_bcMap ..
@[simp] lemma comp_mapOver (u:X.HomOver Y S) (v:Y.HomOver Z S) (i:S →ₐ[R] T):
  (u ≫ v).mapOver i=u.mapOver i ≫ v.mapOver i:=
 comp_bcMap _ _ _ i.comp_algebraMap
@[simp] lemma baseChange_mapOver (u:X ⟶ Y) (i:S →ₐ[R] T):
  (u.baseChange S).mapOver i=u.baseChange T:=
 bc_bcMap _ _ i.comp_algebraMap
@[simp] lemma mapOver_id (u:X.HomOver Y S):u.mapOver (.id _ _)=u:=rfl
abbrev extendOver (u:X.HomOver Y S) (T:Type) [CommRing T] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]:X.HomOver Y T:=
 u.mapOver (IsScalarTower.toAlgHom R S T)
@[simp] lemma extendOver_self (u:X.HomOver Y S):u.extendOver S=u:=rfl
section
variable [Algebra S T] [IsScalarTower R S T]
@[simp] lemma id_extendOver:
  (𝟙 _:X.HomOver X S).extendOver T=𝟙 _:=id_mapOver _
@[simp] lemma comp_extendOver (u:X.HomOver Y S) (v:Y.HomOver Z S):
  (u ≫ v).extendOver T=u.extendOver T ≫ v.extendOver T:=
 comp_mapOver _ _ _
@[simp] lemma baseChange_extendOver (u:X ⟶ Y):
  (u.baseChange S).extendOver T=u.baseChange T:=
 baseChange_mapOver _ _
end
abbrev gal (u:X.HomOver Y S) (σ:S ≃ₐ[R] S):X.HomOver Y S:=
 u.mapOver σ.toAlgHom
@[simp] lemma gal_one (u:X.HomOver Y S):u.gal 1=u:=rfl
@[simp] lemma id_gal (σ:S ≃ₐ[R] S):
  (𝟙 _:X.HomOver X S).gal σ=𝟙 _:=id_mapOver _
@[simp] lemma comp_gal (u:X.HomOver Y S) (v:Y.HomOver Z S) (σ:S ≃ₐ[R] S):
  (u ≫ v).gal σ=u.gal σ ≫ v.gal σ:=
 comp_mapOver _ _ _
@[simp] lemma baseChange_gal (u:X ⟶ Y) (σ:S ≃ₐ[R] S):
  (u.baseChange S).gal σ=u.baseChange S:=
 baseChange_mapOver _ _
end NatHom
abbrev bcMapIso (e:X.bc f ≅ Y.bc f) (i:S →+* T) (h:i.comp f=g):
  X.bc g ≅ Y.bc g where
 hom:=e.hom.bcMap i h
 inv:=e.inv.bcMap i h
 hom_inv_id:=by rw [← NatHom.comp_bcMap]; simp
 inv_hom_id:=by rw [← NatHom.comp_bcMap]; simp
end Sch
namespace GS
abbrev HomOver (X Y:GS R) (S:Type) [CommRing S] [Algebra R S]:=
 X.bc (algebraMap R S) ⟶ Y.bc (algebraMap R S)
variable {X Y Z:GS R}
namespace NatHom
abbrev onBase (u:X.bc f ⟶ Y.bc f):X.pt f →+ Y.pt f:=
 u.app (.id _)
@[simp] lemma id_onBase (x:X.pt f):(𝟙 _:X.bc f ⟶ X.bc f).onBase x=x:=rfl
@[simp] lemma comp_onBase (u:X.bc f ⟶ Y.bc f) (v:Y.bc f ⟶ Z.bc f) (x:X.pt f):
  (u ≫ v).onBase x=v.onBase (u.onBase x):=rfl
@[simp] lemma bc_onBase (u:X ⟶ Y) (f:R →+* S):
  (u.bc f).onBase=u.app f:=rfl
def bcMap (u:X.bc f ⟶ Y.bc f) (i:S →+* T) (h:i.comp f=g):
  X.bc g ⟶ Y.bc g:=
 h ▸ (u.bc i:X.bc (i.comp f) ⟶ Y.bc (i.comp f))
@[simp] lemma id_bcMap (i:S →+* T) (h:i.comp f=g):
  (𝟙 _:X.bc f ⟶ X.bc f).bcMap i h=𝟙 _:=by subst g; rfl
@[simp] lemma comp_bcMap (u:X.bc f ⟶ Y.bc f) (v:Y.bc f ⟶ Z.bc f)
  (i:S →+* T) (h:i.comp f=g):
  (u ≫ v).bcMap i h=u.bcMap i h ≫ v.bcMap i h:=by subst g; rfl
@[simp] lemma bc_bcMap (u:X ⟶ Y) (i:S →+* T) (h:i.comp f=g):
  (u.bc f).bcMap i h=u.bc g:=by subst g; rfl
@[simp] lemma bcMap_id (u:X.bc f ⟶ Y.bc f):
  u.bcMap (g:=f) (.id S) rfl=u:=rfl
lemma bcMap_bcMap (u:X.bc f ⟶ Y.bc f) (i:S →+* T) (hi:i.comp f=g)
  (j:T →+* U) (hj:j.comp g=k):
  (u.bcMap i hi).bcMap j hj=u.bcMap (j.comp i) (ringHom_triangle hi hj):=by
 subst g k; rfl
lemma bcMap_naturality (u:X.bc f ⟶ Y.bc f) (i:S →+* T)
  (h:i.comp f=g) (x:X.pt f):
  (u.bcMap i h).onBase (X.map i h x)=Y.map i h (u.onBase x):=by
 subst g
 exact u.naturality (f := .id S) (g:=i) i rfl x
abbrev baseChange (u:X ⟶ Y) (S:Type) [CommRing S] [Algebra R S]:
  X.HomOver Y S:=
 u.bc (algebraMap R S)
variable [Algebra R S] [Algebra R T] [Algebra R U]
@[simp] lemma id_baseChange:
  (𝟙 X:X ⟶ X).baseChange S=𝟙 _:=rfl
@[simp] lemma comp_baseChange (u:X ⟶ Y) (v:Y ⟶ Z):
  (u ≫ v).baseChange S=u.baseChange S ≫ v.baseChange S:=rfl
@[simp] lemma baseChange_onBase (u:X ⟶ Y):
  (u.baseChange S).onBase=u.onPts S:=rfl
abbrev mapOver (u:X.HomOver Y S) (i:S →ₐ[R] T):X.HomOver Y T:=
 u.bcMap _ i.comp_algebraMap
@[simp] lemma id_mapOver (i:S →ₐ[R] T):
  (𝟙 _:X.HomOver X S).mapOver i=𝟙 _:=id_bcMap ..
@[simp] lemma comp_mapOver (u:X.HomOver Y S) (v:Y.HomOver Z S) (i:S →ₐ[R] T):
  (u ≫ v).mapOver i=u.mapOver i ≫ v.mapOver i:=
 comp_bcMap _ _ _ i.comp_algebraMap
@[simp] lemma baseChange_mapOver (u:X ⟶ Y) (i:S →ₐ[R] T):
  (u.baseChange S).mapOver i=u.baseChange T:=
 bc_bcMap _ _ i.comp_algebraMap
@[simp] lemma mapOver_id (u:X.HomOver Y S):u.mapOver (.id _ _)=u:=rfl
lemma mapOver_mapOver (u:X.HomOver Y S) (i:S →ₐ[R] T) (j:T →ₐ[R] U):
  (u.mapOver i).mapOver j=u.mapOver (j.comp i):=
 bcMap_bcMap u _ i.comp_algebraMap _ j.comp_algebraMap
abbrev extendOver (u:X.HomOver Y S) (T:Type) [CommRing T] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]:X.HomOver Y T:=
 u.mapOver (IsScalarTower.toAlgHom R S T)
@[simp] lemma extendOver_self (u:X.HomOver Y S):u.extendOver S=u:=rfl
section
variable [Algebra S T] [IsScalarTower R S T]
@[simp] lemma id_extendOver:
  (𝟙 _:X.HomOver X S).extendOver T=𝟙 _:=id_mapOver _
@[simp] lemma comp_extendOver (u:X.HomOver Y S) (v:Y.HomOver Z S):
  (u ≫ v).extendOver T=u.extendOver T ≫ v.extendOver T:=
 comp_mapOver _ _ _
@[simp] lemma baseChange_extendOver (u:X ⟶ Y):
  (u.baseChange S).extendOver T=u.baseChange T:=
 baseChange_mapOver _ _
end
abbrev gal (u:X.HomOver Y S) (σ:S ≃ₐ[R] S):X.HomOver Y S:=
 u.mapOver σ.toAlgHom
@[simp] lemma gal_one (u:X.HomOver Y S):u.gal 1=u:=rfl
lemma gal_mul (u:X.HomOver Y S) (σ τ:S ≃ₐ[R] S):
  u.gal (σ*τ)=(u.gal τ).gal σ:=
 (mapOver_mapOver _ τ.toAlgHom σ.toAlgHom).symm
@[simp] lemma id_gal (σ:S ≃ₐ[R] S):
  (𝟙 _:X.HomOver X S).gal σ=𝟙 _:=id_mapOver _
@[simp] lemma comp_gal (u:X.HomOver Y S) (v:Y.HomOver Z S) (σ:S ≃ₐ[R] S):
  (u ≫ v).gal σ=u.gal σ ≫ v.gal σ:=
 comp_mapOver _ _ _
@[simp] lemma baseChange_gal (u:X ⟶ Y) (σ:S ≃ₐ[R] S):
  (u.baseChange S).gal σ=u.baseChange S:=
 baseChange_mapOver _ _
end NatHom
abbrev bcMapIso (e:X.bc f ≅ Y.bc f) (i:S →+* T) (h:i.comp f=g):
  X.bc g ≅ Y.bc g where
 hom:=e.hom.bcMap i h
 inv:=e.inv.bcMap i h
 hom_inv_id:=by rw [← NatHom.comp_bcMap]; simp
 inv_hom_id:=by rw [← NatHom.comp_bcMap]; simp
end GS
namespace GS
variable {X Y:GS R}
abbrev bcMapAddHom (X Y:GS R) (i:S →+* T) (h:i.comp f=g):
  (X.bc f ⟶ Y.bc f) →+ (X.bc g ⟶ Y.bc g) where
 toFun u:=u.bcMap i h
 map_zero':=by subst g; rfl
 map_add' _ _:=by subst g; rfl
abbrev baseChangeAddHom (X Y:GS R) (S:Type) [CommRing S] [Algebra R S]:
  (X ⟶ Y) →+ X.HomOver Y S where
 toFun u:=u.baseChange S
 map_zero':=rfl
 map_add' _ _:=rfl
abbrev onBaseAddHom (X Y:GS R) (f:R →+* S):
  (X.bc f ⟶ Y.bc f) →+ (X.pt f →+ Y.pt f):=
 evalHom _ _ (.id S)
abbrev mapOverAddHom [Algebra R S] [Algebra R T] (X Y:GS R) (i:S →ₐ[R] T):
  X.HomOver Y S →+ X.HomOver Y T:=
 bcMapAddHom X Y _ i.comp_algebraMap
abbrev homOverGalAction (X Y:GS R) (S:Type) [CommRing S] [Algebra R S]:
  DistribMulAction (S ≃ₐ[R] S) (X.HomOver Y S) where
 smul σ u:=u.gal σ
 one_smul _:=rfl
 mul_smul _ _ u:=u.gal_mul _ _
 smul_zero σ:=(mapOverAddHom X Y σ.toAlgHom).map_zero
 smul_add σ:=(mapOverAddHom X Y σ.toAlgHom).map_add
namespace NatHom
@[simp] lemma zero_onBase:
  (0:X.bc f ⟶ Y.bc f).onBase=0:=
 map_zero (onBaseAddHom X Y f)
@[simp] lemma add_onBase (u v:X.bc f ⟶ Y.bc f):
  (u+v).onBase=u.onBase+v.onBase:=
 map_add (onBaseAddHom X Y f) u v
@[simp] lemma neg_onBase (u:X.bc f ⟶ Y.bc f):
  (-u).onBase = -u.onBase:=
 map_neg (onBaseAddHom X Y f) u
@[simp] lemma sub_onBase (u v:X.bc f ⟶ Y.bc f):
  (u-v).onBase=u.onBase-v.onBase:=
 map_sub (onBaseAddHom X Y f) u v
@[simp] lemma nsmul_onBase (n:ℕ) (u:X.bc f ⟶ Y.bc f):
  (n•u).onBase=n•u.onBase:=
 map_nsmul (onBaseAddHom X Y f) n u
@[simp] lemma zsmul_onBase (n:ℤ) (u:X.bc f ⟶ Y.bc f):
  (n•u).onBase=n•u.onBase:=
 map_zsmul (onBaseAddHom X Y f) n u
@[simp] lemma zero_bcMap (i:S →+* T) (h:i.comp f=g):
  (0:X.bc f ⟶ Y.bc f).bcMap i h=0:=
 map_zero (bcMapAddHom X Y i h)
@[simp] lemma add_bcMap (i:S →+* T) (h:i.comp f=g) (u v:X.bc f ⟶ Y.bc f):
  (u+v).bcMap i h=u.bcMap i h+v.bcMap i h:=
 map_add (bcMapAddHom X Y i h) u v
@[simp] lemma neg_bcMap (i:S →+* T) (h:i.comp f=g) (u:X.bc f ⟶ Y.bc f):
  (-u).bcMap i h = -u.bcMap i h:=
 map_neg (bcMapAddHom X Y i h) u
@[simp] lemma sub_bcMap (i:S →+* T) (h:i.comp f=g) (u v:X.bc f ⟶ Y.bc f):
  (u-v).bcMap i h=u.bcMap i h-v.bcMap i h:=
 map_sub (bcMapAddHom X Y i h) u v
@[simp] lemma nsmul_bcMap (i:S →+* T) (h:i.comp f=g) (n:ℕ) (u:X.bc f ⟶ Y.bc f):
  (n•u).bcMap i h=n•u.bcMap i h:=
 map_nsmul (bcMapAddHom X Y i h) n u
@[simp] lemma zsmul_bcMap (i:S →+* T) (h:i.comp f=g) (n:ℤ) (u:X.bc f ⟶ Y.bc f):
  (n•u).bcMap i h=n•u.bcMap i h:=
 map_zsmul (bcMapAddHom X Y i h) n u
variable [Algebra R S]
@[simp] lemma zero_baseChange:
  (0:X ⟶ Y).baseChange S=0:=
 map_zero (baseChangeAddHom X Y S)
@[simp] lemma add_baseChange (u v:X ⟶ Y):
  (u+v).baseChange S=u.baseChange S+v.baseChange S:=
 map_add (baseChangeAddHom X Y S) u v
@[simp] lemma neg_baseChange (u:X ⟶ Y):
  (-u).baseChange S = -u.baseChange S:=
 map_neg (baseChangeAddHom X Y S) u
@[simp] lemma sub_baseChange (u v:X ⟶ Y):
  (u-v).baseChange S=u.baseChange S-v.baseChange S:=
 map_sub (baseChangeAddHom X Y S) u v
@[simp] lemma nsmul_baseChange (n:ℕ) (u:X ⟶ Y):
  (n•u).baseChange S=n•u.baseChange S:=
 map_nsmul (baseChangeAddHom X Y S) n u
@[simp] lemma zsmul_baseChange (n:ℤ) (u:X ⟶ Y):
  (n•u).baseChange S=n•u.baseChange S:=
 map_zsmul (baseChangeAddHom X Y S) n u
@[simp] lemma zero_gal (σ:S ≃ₐ[R] S):
  (0:X.HomOver Y S).gal σ=0:=
 map_zero (mapOverAddHom X Y σ.toAlgHom)
@[simp] lemma add_gal (σ:S ≃ₐ[R] S) (u v:X.HomOver Y S):
  (u+v).gal σ=u.gal σ+v.gal σ:=
 map_add (mapOverAddHom X Y σ.toAlgHom) u v
@[simp] lemma neg_gal (σ:S ≃ₐ[R] S) (u:X.HomOver Y S):
  (-u).gal σ = -u.gal σ:=
 map_neg (mapOverAddHom X Y σ.toAlgHom) u
@[simp] lemma sub_gal (σ:S ≃ₐ[R] S) (u v:X.HomOver Y S):
  (u-v).gal σ=u.gal σ-v.gal σ:=
 map_sub (mapOverAddHom X Y σ.toAlgHom) u v
@[simp] lemma nsmul_gal (σ:S ≃ₐ[R] S) (n:ℕ) (u:X.HomOver Y S):
  (n•u).gal σ=n•u.gal σ:=
 map_nsmul (mapOverAddHom X Y σ.toAlgHom) n u
@[simp] lemma zsmul_gal (σ:S ≃ₐ[R] S) (n:ℤ) (u:X.HomOver Y S):
  (n•u).gal σ=n•u.gal σ:=
 map_zsmul (mapOverAddHom X Y σ.toAlgHom) n u
variable [Algebra R T]
@[simp] lemma zero_mapOver (i:S →ₐ[R] T):
  (0:X.HomOver Y S).mapOver i=0:=
 map_zero (mapOverAddHom X Y i)
@[simp] lemma add_mapOver (i:S →ₐ[R] T) (u v:X.HomOver Y S):
  (u+v).mapOver i=u.mapOver i+v.mapOver i:=
 map_add (mapOverAddHom X Y i) u v
@[simp] lemma neg_mapOver (i:S →ₐ[R] T) (u:X.HomOver Y S):
  (-u).mapOver i = -u.mapOver i:=
 map_neg (mapOverAddHom X Y i) u
@[simp] lemma sub_mapOver (i:S →ₐ[R] T) (u v:X.HomOver Y S):
  (u-v).mapOver i=u.mapOver i-v.mapOver i:=
 map_sub (mapOverAddHom X Y i) u v
@[simp] lemma nsmul_mapOver (i:S →ₐ[R] T) (n:ℕ) (u:X.HomOver Y S):
  (n•u).mapOver i=n•u.mapOver i:=
 map_nsmul (mapOverAddHom X Y i) n u
@[simp] lemma zsmul_mapOver (i:S →ₐ[R] T) (n:ℤ) (u:X.HomOver Y S):
  (n•u).mapOver i=n•u.mapOver i:=
 map_zsmul (mapOverAddHom X Y i) n u
variable [Algebra S T] [IsScalarTower R S T]
@[simp] lemma zero_extendOver:
  (0:X.HomOver Y S).extendOver T=0:=
 map_zero (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T))
@[simp] lemma add_extendOver (u v:X.HomOver Y S):
  (u+v).extendOver T=u.extendOver T+v.extendOver T:=
 map_add (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) u v
@[simp] lemma neg_extendOver (u:X.HomOver Y S):
  (-u).extendOver T = -u.extendOver T:=
 map_neg (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) u
@[simp] lemma sub_extendOver (u v:X.HomOver Y S):
  (u-v).extendOver T=u.extendOver T-v.extendOver T:=
 map_sub (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) u v
@[simp] lemma nsmul_extendOver (n:ℕ) (u:X.HomOver Y S):
  (n•u).extendOver T=n•u.extendOver T:=
 map_nsmul (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) n u
@[simp] lemma zsmul_extendOver (n:ℤ) (u:X.HomOver Y S):
  (n•u).extendOver T=n•u.extendOver T:=
 map_zsmul (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) n u
end NatHom
namespace NatHom
end NatHom
end GS
end BSD.Common
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace Sch
variable (X:Sch R) {a:R →+* S} {b:R →+* T} {c:R →+* U}
lemma bcProj_comp (a:R →+* S) (i:S →+* T):
  (X.bc a).bcProj i ≫ X.bcProj a=X.bcProj (i.comp a):=by
 apply test_ext_left
 intro _ _ b x
 rw [← Category.assoc,bcProj_app,bcProj_app]
 exact (bcProj_app X (i.comp a) b x).symm
lemma bcProj_id:X.bcProj (.id R)=𝟙 X.scheme.left:=by
 apply test_ext_left
 intros
 rw [bcProj_app]
 symm
 exact Category.comp_id _
def bcProjMap (i:S →+* T) (h:i.comp a=b):
  (X.bc b).scheme.left ⟶ (X.bc a).scheme.left:=
 h ▸ ((X.bc a).bcProj i:
  (X.bc (i.comp a)).scheme.left ⟶ _)
lemma bcProjMap_congr {i j:S →+* T} {h:i.comp a=b} {h':j.comp a=b}
  (e:i=j):X.bcProjMap i h=X.bcProjMap j h':=by subst j; rfl
lemma bcProjMap_id:
  X.bcProjMap (a:=a) (b:=a) (.id S) rfl=𝟙 _:=
 (X.bc a).bcProj_id
lemma bcProjMap_comp (i:S →+* T) (hi:i.comp a=b)
  (j:T →+* U) (hj:j.comp b=c):
  X.bcProjMap j hj ≫ X.bcProjMap i hi =
   X.bcProjMap (j.comp i) (ringHom_triangle hi hj):=by
 subst b c
 exact (X.bc a).bcProj_comp _ _
lemma bcProjMap_comp_assoc (i:S →+* T) (hi:i.comp a=b) (j:T →+* U) (hj:j.comp b=c)
  {BXZ} (BXw:_ ⟶ BXZ):
  X.bcProjMap j hj ≫ X.bcProjMap i hi ≫ BXw=X.bcProjMap (j.comp i) (ringHom_triangle hi hj) ≫ BXw:=by
 apply BX.Follow.one
 apply bcProjMap_comp <;> assumption
lemma bcProjMap_proj (i:S →+* T) (h:i.comp a=b):
  X.bcProjMap i h ≫ X.bcProj a=X.bcProj b:=by
 subst b
 exact X.bcProj_comp a i
lemma bcProjMap_proj_assoc (i:S →+* T) (h:i.comp a=b)
  {BXZ} (BXw:_ ⟶ BXZ):
  X.bcProjMap i h ≫ X.bcProj a ≫ BXw=X.bcProj b ≫ BXw:=by
 apply BX.Follow.one
 apply bcProjMap_proj <;> assumption
lemma isPullback_bcProjMap (i:S →+* T) (h:i.comp a=b):
  IsPullback (X.bcProjMap i h) (X.bc b).scheme.hom (X.bc a).scheme.hom (spMap i):=by
 subst b
 exact (X.bc a).isPullback_bc i
lemma bcProjMap_hom (i:S →+* T) (h:i.comp a=b):
  X.bcProjMap i h ≫ (X.bc a).scheme.hom =
   (X.bc b).scheme.hom ≫ spMap i:=
 (X.isPullback_bcProjMap i h).w
lemma bcProjMap_hom_assoc (i:S →+* T) (h:i.comp a=b)
  {BXZ} (BXw:_ ⟶ BXZ):
  X.bcProjMap i h ≫ (X.bc a).scheme.hom ≫ BXw=(X.bc b).scheme.hom ≫ spMap i ≫ BXw:=by
 apply BX.Follow.two
 apply bcProjMap_hom <;> assumption
variable {X} {Y:Sch R}
lemma bcProjMap_naturality (u:X.bc a ⟶ Y.bc a) (i:S →+* T) (h:i.comp a=b):
  (u.bcMap i h).scheme.left ≫ Y.bcProjMap i h =
   X.bcProjMap i h ≫ u.scheme.left:=by
 subst b
 exact bcProj_naturality u i
lemma bcProjMap_naturality_assoc (u:X.bc a ⟶ Y.bc a) (i:S →+* T) (h:i.comp a=b)
  {BXZ} (BXw:_ ⟶ BXZ):
  (u.bcMap i h).scheme.left ≫ Y.bcProjMap i h ≫ BXw=X.bcProjMap i h ≫ u.scheme.left ≫ BXw:=by
 apply BX.Follow.two
 apply bcProjMap_naturality <;> assumption
def NatHom.unbase (u:X.bc a ⟶ Y.bc a):
  (X.bc a).scheme.left ⟶ Y.scheme.left:=
 u.scheme.left ≫ Y.bcProj a
open NatHom
end Sch
structure RingNet (I:Type) [Preorder I] (S:Type) [CommRing S] where
 obj:I → Type
 [ring : ∀ i,CommRing (obj i)]
 map : ∀ {i j},i≤j → (obj i →+* obj j)
 ι : ∀ i,obj i →+* S
 map_refl : ∀ i,map (le_refl i) = .id _
 map_trans : ∀ {i j k} (h:i≤j) (h':j≤k),(map h').comp (map h)=map (h.trans h')
 ι_map : ∀ {i j} (h:i≤j),(ι j).comp (map h)=ι i
 surj : ∀ x:S, ∃ i y,ι i y=x
 inj : ∀ {i x y},ι i x=ι i y → ∃ j, ∃ h:i≤j,map h x=map h y
noncomputable instance projection383L169p1:BsdAux.TypeOf (@RingNet.ring) := @RingNet.ring
namespace RingNet
open Opposite Filter
variable {I:Type} [Preorder I] (D:RingNet I S)
structure Base (a:R →+* S) where
 of : ∀ i,R →+* D.obj i
 map_of : ∀ {i j} (h:i≤j),(D.map h).comp (of i)=of j
 ι_of : ∀ i,(D.ι i).comp (of i)=a
lemma ι_map_apply {i j:I} (h:i≤j) (x:D.obj i):
  D.ι j (D.map h x)=D.ι i x:=
 DFunLike.congr_fun (D.ι_map h) x
abbrev ringDiagram:I ⥤ CommRingCat.{0} where
 obj i := .of (D.obj i)
 map h:=CommRingCat.ofHom (D.map h.le)
 map_id i:=congrArg CommRingCat.ofHom (D.map_refl i)
 map_comp f g:=congrArg CommRingCat.ofHom (D.map_trans f.le g.le).symm
abbrev ringCocone:Cocone D.ringDiagram where
 pt := .of S
 ι:=
  { app i:=CommRingCat.ofHom (D.ι i)
    naturality _ _ f:=by
     exact congrArg CommRingCat.ofHom (D.ι_map f.le) }
abbrev specDiagram:=D.ringDiagram.op ⋙ Scheme.Spec
abbrev specCone:Cone D.specDiagram:=
 Scheme.Spec.mapCone D.ringCocone.op
def ringIsColimit [IsDirectedOrder I] [Nonempty I]:IsColimit D.ringCocone:=by
 have:=reflectsColimit_of_reflectsIsomorphisms D.ringDiagram (forget CommRingCat)
 apply isColimitOfReflects (forget CommRingCat)
 apply Types.FilteredColimit.isColimitOf'
 · intro x
   obtain ⟨i,y,h⟩:=D.surj x
   exact ⟨i,y,h.symm⟩
 intro i x y h
 obtain ⟨j,g,h⟩:=D.inj (i:=i) (x:=x) (y:=y) h
 exact ⟨j,homOfLE g,h⟩
def specIsLimit [IsDirectedOrder I] [Nonempty I]:IsLimit D.specCone:=
 isLimitOfPreserves _ D.ringIsColimit.op
namespace Base
variable {D} {a:R →+* S} (b:D.Base a) (X:Sch R)
open Sch
abbrev diagram:Iᵒᵖ ⥤ Scheme.{0} where
 obj i:=(X.bc (b.of i.unop)).scheme.left
 map f:=X.bcProjMap _ (b.map_of f.unop.le)
 map_id i:=Eq.trans (X.bcProjMap_congr (D.map_refl i.unop)) X.bcProjMap_id
 map_comp f g:=by
  rw [bcProjMap_comp]
  exact X.bcProjMap_congr (D.map_trans _ _).symm
abbrev cone:Cone (b.diagram X) where
 pt:=(X.bc a).scheme.left
 π:=
  { app i:=X.bcProjMap _ (b.ι_of i.unop)
    naturality i j f:=by
     change 𝟙 (X.bc a).scheme.left ≫ X.bcProjMap _ (b.ι_of j.unop) =
      X.bcProjMap _ (b.ι_of i.unop) ≫ X.bcProjMap _ (b.map_of f.unop.le)
     rw [Category.id_comp,bcProjMap_comp]
     exact X.bcProjMap_congr (D.ι_map _).symm }
abbrev toSpec:b.diagram X ⟶ D.specDiagram where
 app i:=(X.bc (b.of i.unop)).scheme.hom
 naturality _ _ f:=X.bcProjMap_hom _ (b.map_of f.unop.le)
def isLimit [IsDirectedOrder I] [Nonempty I]:IsLimit (b.cone X):=
 have:=IsCofiltered.isConnected Iᵒᵖ
 isLimitOfIsPullbackOfIsConnected (b.toSpec X) (b.cone X) D.specCone
  ⟨(X.bc a).scheme.hom,fun i => (X.bcProjMap_hom _ (b.ι_of i.unop)).symm⟩
  (fun i => X.isPullback_bcProjMap _ (b.ι_of i.unop)) D.specIsLimit
instance {i j} (f:i ⟶ j):IsAffineHom ((b.diagram X).map f):=
 MorphismProperty.of_isPullback (P := @IsAffineHom)
  (X.isPullback_bcProjMap _ (b.map_of f.unop.le)).flip inferInstance
instance [QuasiCompact X.scheme.hom] (i:Iᵒᵖ):
  CompactSpace ((b.diagram X).obj i):=
 (quasiCompact_iff_compactSpace _).mp
  (MorphismProperty.of_isPullback (X.isPullback_bc (b.of i.unop)) inferInstance)
instance [QuasiSeparated X.scheme.hom] (i:Iᵒᵖ):
  QuasiSeparatedSpace ((b.diagram X).obj i):=
 (quasiSeparated_iff_quasiSeparatedSpace _).mp
  (MorphismProperty.of_isPullback (X.isPullback_bc (b.of i.unop)) inferInstance)
abbrev toBase:b.diagram X ⟶ (Functor.const _).obj (Spec (.of R)) where
 app i:=X.bcProj (b.of i.unop) ≫ X.scheme.hom
 naturality i j f:=by
  change X.bcProjMap _ (b.map_of f.unop.le) ≫ X.bcProj (b.of j.unop) ≫ X.scheme.hom =
   (X.bcProj (b.of i.unop) ≫ X.scheme.hom) ≫ 𝟙 (Spec (.of R))
  rw [bcProjMap_proj_assoc,Category.comp_id]
variable {X} {Y:Sch R} [IsDirectedOrder I] [Nonempty I]
end Base
instance (i):CompactSpace (D.specDiagram.obj i):=
 inferInstanceAs (CompactSpace (Spec _))
instance (i):QuasiSeparatedSpace (D.specDiagram.obj i):=
 inferInstanceAs (QuasiSeparatedSpace (Spec _))
instance {i j} (f:i ⟶ j):IsAffineHom (D.specDiagram.map f):=
 inferInstanceAs (IsAffineHom (spMap (D.map f.unop.le)))
namespace Base
variable {D} {a:R →+* S} (b:D.Base a) {X Y:Sch R}
abbrev fromSpec:D.specDiagram ⟶ (Functor.const _).obj (Spec (.of R)) where
 app i:=spMap (b.of i.unop)
 naturality i j f:=by
  change spMap (D.map f.unop.le) ≫ spMap (b.of j.unop) =
   spMap (b.of i.unop) ≫ 𝟙 (Spec (.of R))
  rw [Category.comp_id, ← spMap_comp,b.map_of]
open Sch
variable [IsDirectedOrder I] [Nonempty I]
lemma exists_pt [LocallyOfFinitePresentation X.scheme.hom] (x:X.pt a):
  ∃ i, ∃ y:X.pt (b.of i),X.map _ (b.ι_of i) y=x:=by
 obtain ⟨i,g,hg,hover⟩:=Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
  _ b.fromSpec X.scheme.hom _ D.specIsLimit (X.model.equiv _ x).left (by
   ext1; funext i
   change spMap (D.ι i.unop) ≫ spMap (b.of i.unop)=(X.model.equiv _ x).left ≫ X.scheme.hom
   rw [Over.w, ← spMap_comp,b.ι_of]; rfl)
 obtain ⟨y,hy⟩:=(X.model.equiv (b.of i.unop)).surjective (Over.homMk g hover)
 refine ⟨i.unop,y,(X.model.equiv _).injective ?_⟩
 rw [X.model.naturality,hy]
 ext1
 exact hg
lemma exists_pt_eq [LocallyOfFiniteType X.scheme.hom] {i} {x y:X.pt (b.of i)}
  (h:X.map _ (b.ι_of i) x=X.map _ (b.ι_of i) y):
  ∃ j, ∃ hij:i≤j,X.map _ (b.map_of hij) x=X.map _ (b.map_of hij) y:=by
 have e:=congrArg (X.model.equiv a) h
 rw [X.model.naturality,X.model.naturality] at e
 obtain ⟨j,f,hf⟩:=Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
  _ b.fromSpec X.scheme.hom _ D.specIsLimit (i:=op i)
  (X.model.equiv _ x).left (X.model.equiv _ y).left
  (Over.w (X.model.equiv _ x)).symm (Over.w (X.model.equiv _ y)).symm
  (congrArg (·.left) e)
 refine ⟨j.unop,f.unop.le,(X.model.equiv _).injective ?_⟩
 rw [X.model.naturality,X.model.naturality]
 ext1
 exact hf
end Base
structure Tail (i:I) where
 val:I
 le:i≤val
instance (i:I):Preorder (Tail i):=
 Preorder.lift Tail.val
instance (i:I):Nonempty (Tail i):=⟨i,le_rfl⟩
variable [IsDirectedOrder I]
instance (i:I):IsDirectedOrder (Tail i):=by
 constructor
 intro j k
 obtain ⟨l,hj,hk⟩:=directed_of (· ≤ ·) j.val k.val
 exact ⟨⟨l,j.le.trans hj⟩,hj,hk⟩
abbrev tail (i:I):RingNet (Tail i) S where
 obj j:=D.obj j.val
 map h:=D.map h
 ι j:=D.ι j.val
 map_refl j:=D.map_refl _
 map_trans h h':=D.map_trans h h'
 ι_map h:=D.ι_map h
 surj x:=by
  obtain ⟨j,y,e⟩:=D.surj x
  obtain ⟨k,hi,hj⟩:=directed_of (· ≤ ·) i j
  exact ⟨⟨k,hi⟩,_,(D.ι_map_apply hj y).trans e⟩
 inj {j} _ _ h:=by
  obtain ⟨k,hj,e⟩:=D.inj h
  exact ⟨⟨k,j.le.trans hj⟩,hj,e⟩
abbrev tailBase (i:I):(D.tail i).Base (D.ι i) where
 of j:=D.map j.le
 map_of _:=D.map_trans _ _
 ι_of _:=D.ι_map _
end RingNet
end BSD.Common
end CurveBSD
end
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace BSD.Common.Arch
lemma eq_of_joint {R:CommRingCat} {ι:Type*} (S:ι → CommRingCat)
  (φ : ∀ i,R ⟶ S i) (hinj : ∀ a b,(∀ i,φ i a=φ i b) → a=b)
  (hcov : ∀ x:Spec R, ∃ i y,Spec.map (φ i) y=x) {X:Scheme}
  (f g:Spec R ⟶ X)
  (h : ∀ i,Spec.map (φ i) ≫ f=Spec.map (φ i) ≫ g):
  f=g:=by
 have surj:Function.Surjective (equalizer.ι f g):=by
  intro x
  obtain ⟨i,y,rfl⟩:=hcov x
  exact ⟨equalizer.lift _ (h i) y,by rw [← Scheme.Hom.comp_apply,equalizer.lift_ι]⟩
 let:IsClosedImmersion (equalizer.ι f g):=
  .of_isPreimmersion _ (by rw [surj.range_eq]; exact isClosed_univ)
 have:IsIso (equalizer.ι f g):=by
  apply IsClosedImmersion.isIso_of_injective_of_isAffine
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1
  refine hinj _ _ (fun i ↦ ?_)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
   ← Scheme.ΓSpecIso_naturality, ← equalizer.lift_ι _ (h i),Scheme.Hom.comp_appTop]
  simp only [ConcreteCategory.comp_apply,hab]
 rw [← cancel_epi (equalizer.ι f g),equalizer.condition]
variable {R S:Type} [CommRing R] [CommRing S]
lemma spec_trivSq_surjective {M:Type} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]:
  Function.Surjective (Spec.map (CommRingCat.ofHom
   (TrivSqZeroExt.fstHom R R M).toRingHom)):=by
 let φ:=(TrivSqZeroExt.fstHom R R M).toRingHom
 have h:Function.Surjective φ:=fun r ↦ ⟨⟨r,0⟩,rfl⟩
 change Function.Surjective (PrimeSpectrum.comap φ)
 rw [← Set.range_eq_univ,range_comap_of_surjective _ _ h,
  PrimeSpectrum.zeroLocus_eq_univ_iff]
 rintro ⟨r,m⟩ hr
 change r=0 at hr
 subst r
 apply mem_nilradical.mpr
 exact ⟨2,(pow_two (TrivSqZeroExt.inr m:TrivSqZeroExt R M)).trans
  (TrivSqZeroExt.inr_mul_inr R m m)⟩
lemma pair_ext {X:Scheme}
  (f g:Spec (.of (TrivSqZeroExt R (R×R))) ⟶ X)
  (h₁:let p:=Spec.map (CommRingCat.ofHom
   (TrivSqZeroExt.map (LinearMap.fst R R R)).toRingHom)
   p ≫ f=p ≫ g)
  (h₂:let p:=Spec.map (CommRingCat.ofHom
   (TrivSqZeroExt.map (LinearMap.snd R R R)).toRingHom)
   p ≫ f=p ≫ g):
  f=g:=by
 let q (i:Bool):=if i then LinearMap.fst R R R else LinearMap.snd R R R
 refine eq_of_joint (fun _:Bool ↦ CommRingCat.of (DualNumber R))
  (fun i ↦ CommRingCat.ofHom (TrivSqZeroExt.map (q i)).toRingHom) ?_ ?_ _ _ ?_
 · intro a b h
   change ∀ i,TrivSqZeroExt.map (q i) a=TrivSqZeroExt.map (q i) b at h
   refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_)
   · simpa only [TrivSqZeroExt.fst_map] using congrArg TrivSqZeroExt.fst (h true)
   · simpa only [TrivSqZeroExt.snd_map] using! congrArg TrivSqZeroExt.snd (h true)
   · simpa only [TrivSqZeroExt.snd_map] using! congrArg TrivSqZeroExt.snd (h false)
 · intro x
   obtain ⟨y,rfl⟩:=spec_trivSq_surjective x
   refine ⟨true,Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.fstHom R R R).toRingHom) y, ?_⟩
   rw [← Scheme.Hom.comp_apply, ← Spec.map_comp]
   apply congrArg (fun φ ↦ Spec.map φ y)
   ext a
   exact TrivSqZeroExt.fst_map (q true) a
 · rintro (_ | _)
   · exact h₂
   · exact h₁
end BSD.Common.Arch
namespace BSD.Common.DualNum
variable {R S T:Type*} [CommRing R] [CommRing S] [CommRing T]
abbrev proj (R:Type*) [CommRing R]:DualNumber R →+* R:=
 (TrivSqZeroExt.fstHom R R R).toRingHom
@[simp]
lemma proj_apply (x:DualNumber R):proj R x=x.fst:=rfl
def map (φ:R →+* S):DualNumber R →+* DualNumber S where
 toFun x:=⟨φ x.fst,φ x.snd⟩
 map_zero':=by ext <;> simp
 map_one':=by ext <;> simp
 map_add' x y:=TrivSqZeroExt.ext (map_add φ x.fst y.fst) (map_add φ x.snd y.snd)
 map_mul' x y:=by
  refine TrivSqZeroExt.ext (map_mul φ x.fst y.fst) ?_
  change φ (x.fst*y.snd+x.snd*y.fst) =
   φ x.fst*φ y.snd+φ x.snd*φ y.fst
  rw [map_add,map_mul,map_mul]
@[simp]
lemma map_fst (φ:R →+* S) (x:DualNumber R):(map φ x).fst=φ x.fst:=rfl
@[simp]
lemma map_snd (φ:R →+* S) (x:DualNumber R):(map φ x).snd=φ x.snd:=rfl
@[simp]
lemma map_id (R:Type*) [CommRing R]:map (.id R) = .id _:=rfl
@[simp]
lemma algebraMap_fst (x:R):((algebraMap R (DualNumber R)) x).fst=x:=rfl
@[simp]
lemma algebraMap_snd (x:R):((algebraMap R (DualNumber R)) x).snd=0:=rfl
lemma map_comp_algebraMap (φ:R →+* S):
  (map φ).comp (algebraMap R _)=(algebraMap S (DualNumber S)).comp φ:=by
 ext x <;> simp
def scale (a:R):DualNumber R →+* DualNumber R where
 toFun x:=⟨x.fst,a*x.snd⟩
 map_zero':=by ext <;> simp
 map_one':=by ext <;> simp
 map_add' x y:=TrivSqZeroExt.ext rfl (mul_add a x.snd y.snd)
 map_mul' x y:=by
  refine TrivSqZeroExt.ext rfl ?_
  change a*(x.fst*y.snd+x.snd*y.fst) =
   x.fst*(a*y.snd)+a*x.snd*y.fst
  ring
@[simp]
lemma scale_fst (a:R) (x:DualNumber R):(scale a x).fst=x.fst:=rfl
@[simp]
lemma scale_snd (a:R) (x:DualNumber R):(scale a x).snd=a*x.snd:=rfl
lemma scale_comp_algebraMap (a:R):
  (scale a).comp (algebraMap R _)=algebraMap R (DualNumber R):=by
 ext <;> simp
lemma scale_zero:scale (0:R)=(algebraMap R _).comp (proj R):=by
 ext <;> simp
lemma scale_one:scale (1:R) = .id _:=by ext <;> simp
lemma scale_mul (a b:R):scale (a*b)=(scale a).comp (scale b):=by
 ext <;> simp
lemma map_comp_scale (φ:R →+* S) (a:R):
  (map φ).comp (scale a)=(scale (φ a)).comp (map φ):=by
 ext <;> simp
end BSD.Common.DualNum
end CurveBSD
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common.GS
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T] (G:GS R)
lemma map_apply_congr {f:R →+* S} {g:R →+* T} {i j:S →+* T}
  {hi:i.comp f=g} {hj:j.comp f=g} (x:G.pt f) (h:i=j):
  G.map i hi x=G.map j hj x:=by
 cases h; rfl
structure Lie where
 val:G.pts (DualNumber R)
 reduce_eq_zero:G.map (g:=RingHom.id R) (DualNum.proj R) rfl val=0
section
variable {G}
lemma Lie.ext {a₁ a₂:Lie G}
  (h1:a₁.val=a₂.val):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Lie.mk.injEq]
 exact h1
end
abbrev LieOver (S:Type) [CommRing S] [Algebra R S]:Type:=
 (G.bc (algebraMap R S)).Lie
namespace Lie
lemma val_injective:Function.Injective (@val _ _ G):=fun _ _ h => Lie.ext h
instance:Zero G.Lie:=⟨⟨0,map_zero _⟩⟩
instance:Add G.Lie:=⟨fun x y => ⟨x.val+y.val,by rw [map_add,x.reduce_eq_zero,y.reduce_eq_zero,zero_add]⟩⟩
instance:Neg G.Lie:=⟨fun x => ⟨-x.val,by rw [map_neg,x.reduce_eq_zero,neg_zero]⟩⟩
instance:Sub G.Lie:=⟨fun x y => ⟨x.val-y.val,by rw [map_sub,x.reduce_eq_zero,y.reduce_eq_zero,sub_zero]⟩⟩
variable {G}
@[simp] lemma zero_val:(0:G.Lie).val=0:=rfl
@[simp] lemma add_val (x y:G.Lie):(x+y).val=x.val+y.val:=rfl
@[simp] lemma neg_val (x:G.Lie):(-x).val = -x.val:=rfl
@[simp] lemma sub_val (x y:G.Lie):(x-y).val=x.val-y.val:=rfl
abbrev scale (a:R) (x:G.Lie):G.Lie where
 val:=G.map _ (DualNum.scale_comp_algebraMap a) x.val
 reduce_eq_zero:=by
  erw [map_map]
  exact x.reduce_eq_zero
lemma scale_zero_scalar (x:G.Lie):scale 0 x=0:=by
 apply Lie.ext
 have e:G.map (f:=RingHom.id R) (algebraMap R (DualNumber R))
   (g:=algebraMap R _) rfl 0=0:=map_zero _
 rw [← x.reduce_eq_zero (G:=G)] at e
 erw [map_map] at e
 exact (G.map_apply_congr _ DualNum.scale_zero).trans e
lemma scale_one (x:G.Lie):scale 1 x=x:=by
 apply Lie.ext
 exact (G.map_apply_congr _ DualNum.scale_one).trans (G.map_id x.val)
lemma scale_mul (a b:R) (x:G.Lie):scale (a*b) x=scale a (scale b x):=by
 apply Lie.ext
 dsimp only [scale]
 erw [map_map]
 exact G.map_apply_congr _ (DualNum.scale_mul a b)
variable (G)
lemma pair_ext (p q:G.pts (TrivSqZeroExt R (R×R)))
  (h₁:let f:=TrivSqZeroExt.map (LinearMap.fst R R R)
   G.map f.toRingHom f.comp_algebraMap p=G.map f.toRingHom f.comp_algebraMap q)
  (h₂:let f:=TrivSqZeroExt.map (LinearMap.snd R R R)
   G.map f.toRingHom f.comp_algebraMap p=G.map f.toRingHom f.comp_algebraMap q):
  p=q:=by
 let m:=G.model
 have h (f:TrivSqZeroExt R (R×R) →ₐ[R] DualNumber R)
   (eq:G.map f.toRingHom f.comp_algebraMap p=G.map f.toRingHom f.comp_algebraMap q):
   spMap f.toRingHom ≫ (m.equiv _ p).left=spMap f.toRingHom ≫ (m.equiv _ q).left:=by
  have e:=(m.naturality _ f.comp_algebraMap p).symm.trans
   ((congrArg (m.equiv _) eq).trans (m.naturality _ f.comp_algebraMap q))
  exact congrArg (fun x => x.left) e
 apply (m.equiv _).injective
 ext1
 exact Arch.pair_ext _ _ (h _ h₁) (h _ h₂)
variable {G}
lemma scale_add_scalar (a b:R) (x:G.Lie):
  scale (a+b) x=scale a x+scale b x:=by
 let q (m:R×R):=
  TrivSqZeroExt.map (LinearMap.toSpanSingleton R (R×R) m)
 let p (m:R×R):G.pts (TrivSqZeroExt R (R×R)):=
  G.map (q m).toRingHom (q m).comp_algebraMap x.val
 have read (ℓ:(R×R) →ₗ[R] R) (m:R×R):
   G.map (TrivSqZeroExt.map ℓ).toRingHom (TrivSqZeroExt.map ℓ).comp_algebraMap (p m)
    = (scale (ℓ m) x).val:=by
  unfold p
  erw [map_map]
  apply map_apply_congr
  apply RingHom.ext; intro z
  apply TrivSqZeroExt.ext
  · simp [q]
  · simp [q,mul_comm]
 have eq:p (a,b)=p (a,0)+p (0,b):=by
  apply pair_ext
  · dsimp only
    rw [map_add,read,read,read]
    simp; exact congrArg (@val _ _ G) (scale_zero_scalar x)
  · dsimp only
    rw [map_add,read,read,read]
    simp; exact congrArg (@val _ _ G) (scale_zero_scalar x)
 let ℓ:=LinearMap.fst R R R+LinearMap.snd R R R
 have e:=read ℓ (a,b)
 rw [eq,map_add,read,read] at e
 apply Lie.ext
 simpa [ℓ] using e.symm
instance smul {A:Type*} [CommSemiring A] [Algebra A R]:SMul A G.Lie:=
 ⟨fun a => scale (algebraMap A R a)⟩
lemma nat_scale (n:ℕ) (x:G.Lie):(scale (n:R) x).val=n•x.val:=by
 induction n with
 | zero => simp; exact congrArg (@val _ _ G) (scale_zero_scalar x)
 | succ n ih => rw [Nat.cast_succ,scale_add_scalar,scale_one,add_val,ih,succ_nsmul]
lemma int_scale (n:ℤ) (x:G.Lie):(scale (n:R) x).val=n•x.val:=by
 rcases Int.eq_nat_or_neg n with ⟨m,rfl | rfl⟩
 · simp; exact nat_scale m x
 · rw [neg_smul,natCast_zsmul, ← nat_scale]
   rw [eq_neg_iff_add_eq_zero, ← add_val, ← scale_add_scalar]
   simp; exact congrArg (@val _ _ G) (scale_zero_scalar x)
instance:AddCommGroup G.Lie:=
 Function.Injective.addCommGroup _ (val_injective G) rfl (fun _ _ => rfl)
  (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => nat_scale _ _) (fun _ _ => int_scale _ _)
variable {A B:Type*} [CommSemiring A] [CommSemiring B] [Algebra A R] [Algebra B R]
lemma smul_eq_scale (a:A) (x:G.Lie):a•x=scale (algebraMap A R a) x:=rfl
instance:Module A G.Lie :=
 { one_smul x:=by rw [smul_eq_scale,map_one,scale_one]
 , zero_smul x:=by rw [smul_eq_scale,map_zero,scale_zero_scalar]
 , mul_smul a b x:=by simp only [smul_eq_scale,map_mul,scale_mul]
 , add_smul a b x:=by simp only [smul_eq_scale,map_add,scale_add_scalar]
 , smul_zero a:=by apply Lie.ext; exact map_zero (G.map _ _)
 , smul_add a x y:=by apply Lie.ext; exact map_add (G.map _ _) _ _ }
instance [SMul A B] [IsScalarTower A B R]:IsScalarTower A B G.Lie where
 smul_assoc a b x:=by
  have h:=smul_assoc a b (1:R)
  rw [Algebra.smul_def,Algebra.smul_def a,Algebra.smul_def b,mul_one,mul_one] at h
  simp only [smul_eq_scale,h,scale_mul]
instance:SMulCommClass A B G.Lie where
 smul_comm a b x:=by simp only [smul_eq_scale, ← scale_mul,mul_comm]
def valHom (G:GS R):G.Lie →+ G.pts (DualNumber R):=
 ⟨⟨val,rfl⟩,fun _ _ => rfl⟩
end Lie
variable {G} {H I:GS R}
def NatHom.lie (u:G ⟶ H):G.Lie →ₗ[R] H.Lie where
 toFun x:=
  { val:=u.app _ x.val
    reduce_eq_zero:=by erw [← u.naturality,x.reduce_eq_zero,map_zero] }
 map_add' x y:=by apply Lie.ext; exact map_add (u.app _) _ _
 map_smul' a x:=by
  apply Lie.ext
  exact u.naturality (DualNum.scale a) (DualNum.scale_comp_algebraMap a) x.val
@[simp]
lemma lie_val (u:G ⟶ H) (x:G.Lie):(u.lie x).val=u.app _ x.val:=rfl
@[simp]
lemma id_lie (G:GS R):(𝟙 G:G ⟶ G).lie=LinearMap.id:=rfl
@[simp]
lemma comp_lie (u:G ⟶ H) (v:H ⟶ I):(u ≫ v).lie=v.lie.comp u.lie:=rfl
@[simp]
lemma zero_lie:(0:G ⟶ H).lie=0:=rfl
@[simp]
lemma add_lie (u v:G ⟶ H):(u+v).lie=u.lie+v.lie:=rfl
def lieAddHom (G H:GS R):(G ⟶ H) →+ (G.Lie →ₗ[R] H.Lie):=
 ⟨⟨NatHom.lie,rfl⟩,add_lie⟩
def lieEquiv (e:G ≅ H):G.Lie ≃ₗ[R] H.Lie where
 __:=e.hom.lie
 invFun:=e.inv.lie
 left_inv x:=by
  change (e.hom ≫ e.inv).lie x=x
  simp
 right_inv x:=by
  change (e.inv ≫ e.hom).lie x=x
  simp
variable (G) {f:R →+* S} {g:R →+* T}
lemma lieMap_triangle (i:S →+* T) (h:i.comp f=g):
  (DualNum.map i).comp ((algebraMap S (DualNumber S)).comp f) =
  (algebraMap T (DualNumber T)).comp g:=by
 rw [← RingHom.comp_assoc,DualNum.map_comp_algebraMap,RingHom.comp_assoc,h]
def lieMap (i:S →+* T) (h:i.comp f=g):
  (G.bc f).Lie →ₛₗ[i] (G.bc g).Lie where
 toFun x:=
  { val:=G.map _ (lieMap_triangle i h) x.val
    reduce_eq_zero:=by
     change G.map (g:=g) (DualNum.proj T) _ _=0
     have q:=congrArg (G.map i h) x.reduce_eq_zero
     change G.map _ _ (G.map _ _ _)=_ at q
     rw [map_map,map_zero] at q
     rw [map_map]
     exact q }
 map_add' _ _:=by apply Lie.ext; exact map_add (G.map _ _) _ _
 map_smul' a x:=by
  apply Lie.ext
  change G.map _ _ (G.map _ _ _)=G.map _ _ (G.map _ _ _)
  rw [map_map,map_map]
  exact G.map_apply_congr _ (DualNum.map_comp_scale i a)
lemma lieMap_val (i:S →+* T) (h:i.comp f=g) (x:(G.bc f).Lie):
  (G.lieMap i h x).val=G.map _ (lieMap_triangle i h) x.val:=rfl
@[simp]
lemma lieMap_id (x:(G.bc f).Lie):G.lieMap (g:=f) (.id S) rfl x=x:=by
 apply Lie.ext
 exact G.map_id x.val
lemma lieMap_lieMap {U:Type} [CommRing U] {k:R →+* U} (i:S →+* T)
  (hi:i.comp f=g) (j:T →+* U) (hj:j.comp g=k) (x:(G.bc f).Lie):
  G.lieMap j hj (G.lieMap i hi x) =
   G.lieMap (j.comp i) (ringHom_triangle hi hj) x:=by
 apply Lie.ext
 exact G.map_map _ (lieMap_triangle i hi) _ (lieMap_triangle j hj) x.val
abbrev lieBaseChange (f:R →+* S):G.Lie →ₛₗ[f] (G.bc f).Lie:=
 G.lieMap (f := .id R) f rfl
lemma lieMap_lieBaseChange (i:S →+* T) (hi:i.comp f=g) (x:G.Lie):
  G.lieMap i hi (G.lieBaseChange f x)=G.lieBaseChange g x:=by
 subst g
 exact G.lieMap_lieMap (f := .id R) (g:=f) f rfl i rfl x
abbrev lieExtend (S:Type) [CommRing S] [Algebra R S]:G.Lie →ₗ[R] G.LieOver S where
 toFun x:=G.lieBaseChange (algebraMap R S) x
 map_add':=map_add _
 map_smul' a x:=(G.lieBaseChange (algebraMap R S)).map_smulₛₗ a x
end BSD.Common.GS
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common.GS
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
 (G:GS R) {H:GS R} {f:R →+* S} {g:R →+* T} {k:R →+* U}
variable {G} in
@[simp] lemma neg_lie (u:G ⟶ H):(-u).lie = -u.lie:=rfl
variable {G} in
@[simp] lemma sub_lie (u v:G ⟶ H):(u-v).lie=u.lie-v.lie:=rfl
variable {G} in
@[simp] lemma nsmul_lie (n:ℕ) (u:G ⟶ H):(n•u).lie=n•u.lie:=
 map_nsmul (lieAddHom G H) _ _
variable {G} in
@[simp] lemma zsmul_lie (n:ℤ) (u:G ⟶ H):(n•u).lie=n•u.lie:=
 map_zsmul (lieAddHom G H) _ _
variable {G} in
@[simp] lemma lieEquiv_apply (e:G ≅ H) (x:G.Lie):lieEquiv e x=e.hom.lie x:=rfl
variable {G} in
@[simp] lemma lieEquiv_symm_apply (e:G ≅ H) (x:H.Lie):
  (lieEquiv e).symm x=e.inv.lie x:=rfl
abbrev lieTransport {f f':R →+* S} (h:f=f'):
  (G.bc f).Lie ≃ₗ[S] (G.bc f').Lie where
 __:=G.lieMap (.id S) h
 invFun:=G.lieMap (.id S) h.symm
 left_inv:=by subst h; intro; simp
 right_inv:=by subst h; intro; simp
@[simp] lemma lieTransport_rfl (x:(G.bc f).Lie):
  G.lieTransport rfl x=x:=G.lieMap_id x
section
variable {A:Type*} [CommSemiring A] [Algebra A S] [Algebra A T]
abbrev lieMapLinear (i:S →ₐ[A] T) (h:i.toRingHom.comp f=g):
  (G.bc f).Lie →ₗ[A] (G.bc g).Lie where
 toFun:=G.lieMap _ h
 map_add':=map_add _
 map_smul' a x:=by
  rw [RingHom.id_apply, ← algebraMap_smul S a x,LinearMap.map_smulₛₗ,
   show i.toRingHom _=algebraMap A T a from i.commutes a,algebraMap_smul]
end
abbrev lieMapExtend [Algebra S T]
  (h:(algebraMap S T).comp f=g):
  (G.bc f).Lie →ₗ[S] (G.bc g).Lie:=
 G.lieMapLinear (IsScalarTower.toAlgHom S S T) h
abbrev NatHom.lieOver {G:GS R} (u:G ⟶ H)
  (S:Type) [CommRing S] [Algebra R S]:G.LieOver S →ₗ[S] H.LieOver S:=
 (u.bc (algebraMap R S)).lie
abbrev lieExtendOver (S T:Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]:
  G.LieOver S →ₗ[S] G.LieOver T:=
 G.lieMapExtend (IsScalarTower.algebraMap_eq R S T).symm
variable [Algebra R S] [Algebra R T] [Algebra R U]
abbrev lieMapOver (i:S →ₐ[R] T):G.LieOver S →ₗ[R] G.LieOver T:=
 G.lieMapLinear i i.comp_algebraMap
@[simp] lemma lieMapOver_id (x:G.LieOver S):G.lieMapOver (.id _ _) x=x:=
 G.lieMap_id x
lemma lieMapOver_lieMapOver (i:S →ₐ[R] T) (j:T →ₐ[R] U) (x:G.LieOver S):
  G.lieMapOver j (G.lieMapOver i x)=G.lieMapOver (j.comp i) x:=
 G.lieMap_lieMap _ i.comp_algebraMap _ j.comp_algebraMap x
@[simp] lemma lieExtend_self (x:G.Lie):G.lieExtend R x=x:=
 G.lieMap_id (f := .id R) x
@[simp] lemma lieExtendOver_self (x:G.LieOver S):
  G.lieExtendOver S S x=x:=G.lieMap_id x
@[simp] lemma lieMapOver_lieExtend (i:S →ₐ[R] T) (x:G.Lie):
  G.lieMapOver i (G.lieExtend S x)=G.lieExtend T x:=
 G.lieMap_lieBaseChange _ i.comp_algebraMap x
@[simp] lemma lieExtendOver_lieExtend [Algebra S T] [IsScalarTower R S T] (x:G.Lie):
  G.lieExtendOver S T (G.lieExtend S x)=G.lieExtend T x:=
 G.lieMapOver_lieExtend (IsScalarTower.toAlgHom R S T) x
instance:DistribMulAction (S ≃ₐ[R] S) (G.LieOver S) where
 smul e:=G.lieMapOver e.toAlgHom
 one_smul x:=G.lieMapOver_id x
 mul_smul e e' x:=(G.lieMapOver_lieMapOver e'.toAlgHom e.toAlgHom x).symm
 smul_zero e:=(G.lieMapOver e.toAlgHom).map_zero
 smul_add e:=(G.lieMapOver e.toAlgHom).map_add
@[simp] lemma smul_lieExtend (e:S ≃ₐ[R] S) (x:G.Lie):
  e•G.lieExtend S x=G.lieExtend S x:=
 G.lieMapOver_lieExtend e.toAlgHom x
instance:SMulCommClass (S ≃ₐ[R] S) R (G.LieOver S):=
 ⟨fun e r x => (G.lieMapOver e.toAlgHom).map_smul r x⟩
variable {G}
variable (G)
abbrev lieOverAddHom (G H:GS R) (S:Type) [CommRing S] [Algebra R S]:
  (G ⟶ H) →+ (G.LieOver S →ₗ[S] H.LieOver S) where
 toFun u:=u.lieOver S
 map_zero':=rfl
 map_add' _ _:=rfl
@[simp] lemma id_lieOver:(𝟙 G:G ⟶ G).lieOver S=LinearMap.id:=rfl
variable {G}
@[simp] lemma comp_lieOver {I:GS R} (u:G ⟶ H) (v:H ⟶ I):
  (u ≫ v).lieOver S=(v.lieOver S).comp (u.lieOver S):=rfl
@[simp] lemma zero_lieOver:(0:G ⟶ H).lieOver S=0:=rfl
@[simp] lemma add_lieOver (u v:G ⟶ H):
  (u+v).lieOver S=u.lieOver S+v.lieOver S:=rfl
@[simp] lemma neg_lieOver (u:G ⟶ H):(-u).lieOver S = -u.lieOver S:=rfl
@[simp] lemma sub_lieOver (u v:G ⟶ H):
  (u-v).lieOver S=u.lieOver S-v.lieOver S:=rfl
@[simp] lemma nsmul_lieOver (n:ℕ) (u:G ⟶ H):
  (n•u).lieOver S=n•u.lieOver S:=
 map_nsmul (lieOverAddHom G H S) _ _
@[simp] lemma zsmul_lieOver (n:ℤ) (u:G ⟶ H):
  (n•u).lieOver S=n•u.lieOver S:=
 map_zsmul (lieOverAddHom G H S) _ _
end BSD.Common.GS
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory Function
variable {K:Type} [Field K]
structure GroupModel (R:Type) [CommRing R] [Algebra R K] (G:GS K) where
 scheme:GS R
 generic:scheme.bc (algebraMap R K) ⟶ G
namespace GroupModel
variable {R:Type} [CommRing R] [Algebra R K] {G:GS K} (M:GroupModel R G)
structure IsNeron:Prop where
 smooth:M.scheme.IsSmooth
 separated:M.scheme.Separated
 iso:IsIso M.generic
 ump : ∀ (X:Sch R),(∃ m:X.Model,Smooth m.obj.hom) →
  Bijective (fun f:X ⟶ M.scheme.space => f.bc (algebraMap R K))
instance:Nonempty (GroupModel R G):=by
 let unit:GS R:={
  pt:=fun _ => Unit
  map:=fun _ _ => 0
  representable:=⟨{
   obj:=Over.mk (𝟙 _)
   equiv:=fun _ => ⟨fun _ => Over.mkIdTerminal.from _,fun _ => (),
    fun _ => rfl,fun _ => Over.mkIdTerminal.hom_ext _ _⟩
   naturality:=fun _ _ _ => Over.mkIdTerminal.hom_ext _ _
  }⟩
 }
 exact ⟨⟨unit,0⟩⟩
end GroupModel
namespace GS
def neron (G:GS K) (R:Type) [CommRing R] [Algebra R K]:GroupModel R G:=
 Classical.epsilon GroupModel.IsNeron
structure IsNeutral {G H:GS K} (i:H ⟶ G):Prop where
 smooth:H.IsSmooth
 finiteType:H.FiniteType
 geomConnected:H.GeomConnected
 ump : ∀ (X:GS K),X.IsSmooth → X.FiniteType → X.GeomConnected →
  Bijective (fun f:X ⟶ H => f ≫ i)
end GS
section Local
variable {F:Type} [NontriviallyNormedField F] [LocalFld F]
namespace AV
variable (A:AV F)
abbrev localNeron:=A.toGS.neron (LocalInt F)
def special:GS (LocalRes F):=
 A.localNeron.scheme.bc (IsLocalRing.residue (LocalInt F))
structure Good:Prop where
 isAV:A.special.IsAV
 proper:IsProper A.localNeron.scheme.scheme.hom
end AV
end Local
section Global
open NumberField
namespace AV
variable [NumberField K] [Places K] (A:AV K)
end AV
end Global
end CurveBSD.BSD.Common
end
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.Common.Intersection.Cells
def clip {α:Type*} (N:ℕ) (x:α → ℕ):α → ℕ:=fun i => min (x i) N
def Clips {α:Type*} (S:Set (α → ℕ)) (N:ℕ):Prop:=
 ∀ x,clip N x∈S → x∈S
lemma exists_clips {α:Type*} [Fintype α] {S:Set (α → ℕ)} (hs:IsLowerSet S):
  ∃ N,Clips S N:=by
 unfold Clips
 by_contra! h
 choose x hx hn using h
 obtain ⟨g,hg⟩:=wellQuasiOrdered_le.exists_monotone_subseq x
 let n:=Finset.univ.sup (x (g 0))
 have hle:x (g 0)≤clip (g n) (x (g n)):=fun i =>
  le_min (hg 0 n (Nat.zero_le _) i)
   ((Finset.le_sup (f:=x (g 0)) (Finset.mem_univ i)).trans (g.strictMono.id_le n))
 exact hn _ (hs hle (hx _))
variable {ι:Type*} {κ:ι → Type*}
abbrev Exps {ι:Type*} (κ:ι → Type*):=Sigma κ → ℕ
def deg [∀ i,Fintype (κ i)]:Exps κ →+ (ι → ℕ) where
 toFun a i := ∑ j,a ⟨i,j⟩
 map_zero':=funext fun _ => Finset.sum_const_zero
 map_add' _ _:=funext fun _ => Finset.sum_add_distrib
lemma deg_apply [∀ i,Fintype (κ i)] (a:Exps κ) (i:ι):
  deg a i = ∑ j,a ⟨i,j⟩:=rfl
section
variable [Fintype ι] [∀ i,Fintype (κ i)]
lemma finite_deg (n:ι → ℕ):{a:Exps κ | deg a=n}.Finite:=by
 classical
 refine (Set.finite_Iic (fun v:Sigma κ => n v.1)).subset ?_
 rintro a (ha:deg a=n) ⟨i,j⟩
 rw [← ha]
 exact Finset.single_le_sum (f:=fun j => a ⟨i,j⟩) (by intros; simp) (Finset.mem_univ j)
end
structure Cell (S:Set (Exps κ)) (N:ℕ) where
 base:Exps κ
 mem:base∈S
 le : ∀ v,base v≤N
lemma Cell.ext {S:Set (Exps κ)} {N:ℕ} {a₁ a₂:Cell S N}
  (h1:a₁.base=a₂.base):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Cell.mk.injEq]
 exact h1
instance [Fintype ι] [∀ i,Fintype (κ i)] (S:Set (Exps κ)) (N:ℕ):
  Fintype (Cell S N):=by
 classical
 let f (c:Cell S N):Set.Iic (fun _ => N):=⟨c.base,c.le⟩
 exact Fintype.ofInjective f (fun _ _ h => Cell.ext (congrArg Subtype.val h))
namespace Cell
variable {S:Set (Exps κ)} {N:ℕ} (c:Cell S N)
lemma mem_of_clip (h:Clips S N) {a:Exps κ} (ha:clip N a=c.base):a∈S:=
 h a (ha.symm ▸ c.mem)
lemma mem_of_supported (hs:IsLowerSet S) (h:Clips S N)
  (a:Exps κ) (ha : ∀ v,c.base v≠N → a v=0):a∈S:=
 h a (hs (show clip N a≤c.base from fun v => by
  change min _ _≤_
  by_cases hv:c.base v=N
  · simp [hv]
  simp [ha v hv]) c.mem)
variable [∀ i,Fintype (κ i)]
def free (i:ι):Finset (κ i):=Finset.univ.filter fun j => c.base ⟨i,j⟩=N
abbrev Slice (n:ι → ℕ):={a:Exps κ // deg a=n∧clip N a=c.base}
lemma card_slice [Fintype ι] (m:ι → ℕ):
  Nat.card (c.Slice (deg c.base+m)) =
   ∏ i,((c.free i).card+m i-1).choose (m i):=by
 classical
 let B (i:ι):=(c.free i).finsuppAntidiag (m i)
 have memB (i:ι) (f:κ i →₀ ℕ):
   f∈B i ↔ (∑ j,f j)=m i ∧ ∀ j,f j≠0 → c.base ⟨i,j⟩=N:=by
  rw [Finset.mem_finsuppAntidiag',Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Finset.subset_iff,free]
 let emb (f : ∀ i,B i):Exps κ:=fun ⟨i,j⟩ => (f i).val j
 have he (f : ∀ i,B i):
   deg (c.base+emb f)=deg c.base+m∧clip N (c.base+emb f)=c.base:=by
  have hf i:=(memB i _).mp (f i).property
  rw [map_add,show deg (emb f)=m from funext fun i => (hf i).1]
  refine ⟨rfl, ?_⟩
  funext ⟨i,j⟩
  change min (c.base ⟨i,j⟩+(f i).val j) N=_
  have:=c.le ⟨i,j⟩
  have:=(hf i).2 j
  omega
 let e (f : ∀ i,B i):c.Slice (deg c.base+m):=⟨_,he f⟩
 have ei:Function.Injective e:=by
  intro f g h
  have:=add_left_cancel (show c.base+emb f=c.base+emb g from congrArg Subtype.val h)
  funext i
  exact Subtype.ext (Finsupp.ext (fun j => congrFun this ⟨i,j⟩))
 have es:Function.Surjective e:=by
  rintro ⟨a,ha,h⟩
  have le:c.base≤a:=by
   rw [← h]
   exact fun v => min_le_left _ _
  obtain ⟨b,rfl⟩:=exists_add_of_le le
  rw [map_add,add_right_inj] at ha
  let f (i:ι):κ i →₀ ℕ:=Finsupp.equivFunOnFinite.symm (fun j => b ⟨i,j⟩)
  have hf (i:ι):f i∈B i:=by
   refine (memB ..).mpr ⟨congrFun ha i, ?_⟩
   intro j hj
   change b ⟨i,j⟩≠0 at hj
   have h':min (c.base ⟨i,j⟩+b ⟨i,j⟩) N=_:=congrFun h ⟨i,j⟩
   omega
  exact ⟨fun i => ⟨_,hf i⟩,rfl⟩
 rw [← Nat.card_congr (Equiv.ofBijective _ ⟨ei,es⟩),Nat.card_pi]
 simp only [Fintype.card_coe,Nat.card_eq_fintype_card,B,Finset.card_finsuppAntidiag_nat_eq_choose]
def power (i:ι):ℕ:=(c.free i).card-1
def Active:Prop := ∀ i,0<(c.free i).card
lemma Active.power_self {c:Cell S N} (h:c.Active) (i:ι):
  c.power i+1=(c.free i).card:=
 Nat.sub_add_cancel (h i)
lemma Active.power_lt {c:Cell S N} (h:c.Active) (i:ι):
  c.power i<Fintype.card (κ i):=
 Nat.succ_le_iff.mp (by rw [← Nat.add_one,h.power_self]; exact Finset.card_le_univ _)
lemma card_slice_active [Fintype ι] (h:c.Active) (m:ι → ℕ):
  Nat.card (c.Slice (deg c.base+m)) =
   ∏ i,(m i+c.power i).choose (c.power i):=by
 rw [c.card_slice]
 apply Finset.prod_congr rfl
 intro i _
 rw [show (c.free i).card+m i-1=m i+c.power i by have:=h.power_self i; omega,
  Nat.choose_symm_add]
lemma card_slice_inactive [Fintype ι] (h : ¬ c.Active) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
  Nat.card (c.Slice (deg c.base+m))=0:=by
 rw [c.card_slice]
 unfold Active at h
 obtain ⟨i,hi⟩:=not_forall.mp h
 exact Finset.prod_eq_zero (Finset.mem_univ i)
  (Nat.choose_eq_zero_of_lt (by have:=hm i; omega))
end Cell
variable [Fintype ι] [∀ i,Fintype (κ i)]
lemma card_slice_total {S:Set (Exps κ)} {N:ℕ} (hs:IsLowerSet S) (h:Clips S N)
  (n:ι → ℕ):
  Nat.card {a:Exps κ // deg a=n∧a∈S} =
   ∑ c:Cell S N,Nat.card (c.Slice n):=by
 have (c:Cell S N):Finite (c.Slice n):=
  ((finite_deg n).subset (t:={a:Exps κ | deg a=n∧clip N a=c.base})
   (fun _ hx => hx.1)).to_subtype
 let f:(Σ c:Cell S N,c.Slice n) → {a:Exps κ // deg a=n∧a∈S}:=
  fun ⟨c,a⟩ => ⟨a,a.prop.1,c.mem_of_clip h a.prop.2⟩
 have fi:Function.Injective f:=by
  rintro ⟨c,a,ha,ha'⟩ ⟨d,b,hb,hb'⟩ e
  obtain rfl:a=b:=congrArg Subtype.val e
  obtain rfl:c=d:=Cell.ext (ha'.symm.trans hb')
  rfl
 have fs:Function.Surjective f:=by
  rintro ⟨a,ha,has⟩
  let c:Cell S N:=⟨clip N a,hs (show clip N a≤a from fun _ => min_le_left ..) has,
   fun _ => min_le_right ..⟩
  exact ⟨⟨c,a,ha,rfl⟩,rfl⟩
 rw [← Nat.card_congr (Equiv.ofBijective _ ⟨fi,fs⟩),Nat.card_sigma]
open Topology
lemma tendsto_choose (z a k:ℕ):
  Tendsto (fun n:ℕ => ((z+n*a+k).choose k:ℚ)/(n:ℚ)^k)
   atTop (𝓝 ((a:ℚ)^k/k.factorial)):=by
 have h (i:ℕ):
   Tendsto (fun n:ℕ => ((z+n*a+1+i:ℕ):ℚ)/n) atTop (𝓝 (a:ℚ)):=by
  have t:=(tendsto_const_nhds (x:=(a:ℚ))).add
   ((tendsto_const_nhds (x:=(z:ℚ)+1+i)).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  push_cast
  field_simp
  ring
 have p:=(tendsto_finsetProd (Finset.range k) (fun i _ => h i)).div_const (k.factorial:ℚ)
 rw [Finset.prod_const,Finset.card_range] at p
 refine p.congr fun n => ?_
 rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,
  ← Nat.cast_prod, ← Nat.ascFactorial_eq_prod_range,
  Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_right_comm,
  mul_div_cancel_left₀ _ (by exact_mod_cast k.factorial_ne_zero)]
open Classical in
lemma Cell.tendsto_slice {S:Set (Exps κ)} {N:ℕ} (c:Cell S N)
  (d:ℕ) (bound:c.Active → ∑ i,c.power i≤d)
  (z:ℕ) (hz : ∀ i,deg c.base i<z) (a:ι → ℕ):
  Tendsto (fun n:ℕ => (Nat.card (c.Slice (fun i => z+n*a i)):ℚ)/(n:ℚ)^d)
   atTop (𝓝 (if c.Active ∧ ∑ i,c.power i=d then
    ∏ i,(a i:ℚ)^(c.power i)/(c.power i).factorial else 0)):=by
 let m i:=z-deg c.base i
 have e (n:ℕ):(fun i => z+n*a i)=deg c.base+fun i => m i+n*a i:=by
  funext i
  rw [Pi.add_apply, ← add_assoc,Nat.add_sub_cancel' (hz i).le]
 simp_rw [e]
 by_cases hc:c.Active
 case neg =>
  have hzero (n:ℕ):
    Nat.card (c.Slice (deg c.base+fun i => m i+n*a i))=0:=
   c.card_slice_inactive hc _ fun i => by
    have:=hz i
    dsimp [m]
    omega
  simp [hc,hzero]
 simp_rw [c.card_slice_active hc,Nat.cast_prod]
 have p:=tendsto_finsetProd Finset.univ (fun i _ => tendsto_choose (m i) (a i) (c.power i))
 simp_rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum] at p
 obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (bound hc)
 cases r with
 | zero =>
   simpa [hc,Finset.prod_div_distrib] using p
 | succ r =>
   rw [ite_eq_right (fun h => by have:=h.2; omega)]
   simp_rw [pow_add _ (∑ i,c.power i), ← div_div]
   exact p.div_atTop ((tendsto_pow_atTop (by simp)).comp tendsto_natCast_atTop_atTop)
open Classical in
lemma tendsto_total {S:Set (Exps κ)} {N:ℕ}
  (hs:IsLowerSet S) (h:Clips S N)
  (d:ℕ) (bound : ∀ c:Cell S N,c.Active → ∑ i,c.power i≤d)
  (a:ι → ℕ):
  ∀ᶠ z:ℕ in atTop,
   Tendsto (fun n:ℕ =>
     (Nat.card {x:Exps κ // deg x=(fun i => z+n*a i)∧x∈S}:ℚ)/(n:ℚ)^d)
    atTop (𝓝 (
     ∑ c:{c:Cell S N // c.Active ∧ ∑ i,c.power i=d},
      ∏ i,(a i:ℚ)^(c.val.power i)/(c.val.power i).factorial)):=by
 have : ∀ᶠ z:ℕ in atTop, ∀ (c:Cell S N) i,deg c.base i<z:=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_gt_atTop _
 filter_upwards [this] with z hz
 have p:=tendsto_finsetSum Finset.univ (fun c _ =>
  Cell.tendsto_slice c d (bound c) z (hz c) a)
 rw [← Finset.sum_filter,Finset.sum_subtype
  (p:=fun c => c.Active ∧ ∑ i,c.power i=d) _ (by simp)] at p
 simp_rw [card_slice_total hs h,Nat.cast_sum,Finset.sum_div]
 exact p
end BSD.Common.Intersection.Cells
end CurveBSD
end
namespace CurveBSD.BSD.Common.GenericFree
open scoped TensorProduct
open Submodule
variable (R:Type) {A:Type} [CommRing R] [CommRing A] [Algebra R A]
 {n:ℕ} (x:Fin n → A)
def mon (e:Fin n → ℕ):A := ∏ i,x i^e i
lemma mon_add (e f:Fin n → ℕ):mon x (e+f)=mon x e*mon x f:=by
 simp [mon,pow_add,Finset.prod_mul_distrib]
lemma span_mon (hx:Algebra.adjoin R (Set.range x)=⊤):
  span R (Set.range (mon x))=⊤:=by
 rw [eq_top_iff, ← Algebra.top_toSubmodule, ← hx,Algebra.adjoin_eq_span]
 refine span_mono ?_
 intro a h
 change a∈Submonoid.closure _ at h
 induction h using Submonoid.closure_induction with
 | mem a ha =>
   obtain ⟨i,rfl⟩:=ha
   refine ⟨fun j ↦ if i=j then 1 else 0, ?_⟩
   simp [mon,apply_ite]
 | one => exact ⟨0,by simp [mon]⟩
 | mul a b _ _ ia ib =>
   obtain ⟨e,rfl⟩:=ia
   obtain ⟨f,rfl⟩:=ib
   exact ⟨_,mon_add ..⟩
def lower (e:Fin n → ℕ):Submodule R A:=
 span R (mon x '' {f | toLex f<toLex e})
def Bad (e:Fin n → ℕ):Prop := ∃ r:R,r≠0∧r•mon x e∈lower R x e
lemma mem_lower_mono {r:R} {e f:Fin n → ℕ} (h:r•mon x e∈lower R x e) (hef:e≤f):
  r•mon x f∈lower R x f:=by
 obtain ⟨g,rfl⟩:=exists_add_of_le hef
 have H:lower R x e≤(lower R x (e+g)).comap (LinearMap.mulRight R (mon x g)):=by
  refine span_le.mpr ?_
  rintro _ ⟨d,hd,rfl⟩
  change mon x d*mon x g∈lower R x _
  rw [← mon_add]
  refine subset_span ⟨_, ?_,rfl⟩
  exact add_lt_add_left (show toLex d<toLex e from hd) (toLex g)
 rw [mon_add, ← smul_mul_assoc]
 exact H h
lemma independent:
  LinearIndependent R (fun e:{e // ¬Bad R x e} ↦ mon x e.val):=by
 rw [linearIndependent_iff]
 intro l h
 by_contra hl
 obtain ⟨e,he,hmax⟩:=Finset.exists_max_image l.support (fun e ↦ toLex e.val)
  (Finsupp.support_nonempty_iff.mpr hl)
 apply e.property
 refine ⟨l e,Finsupp.mem_support_iff.mp he, ?_⟩
 rw [Finsupp.linearCombination_apply,Finsupp.sum, ← Finset.add_sum_erase _ _ he] at h
 rw [eq_neg_of_add_eq_zero_left h]
 refine neg_mem (Submodule.sum_mem _ ?_)
 intro d hd
 obtain ⟨hne,hd⟩:=Finset.mem_erase.mp hd
 apply Submodule.smul_mem
 exact subset_span ⟨_,lt_of_le_of_ne (hmax d hd)
  (fun heq ↦ hne (Subtype.ext (toLex.injective heq))),rfl⟩
lemma uniform [IsDomain R]:
  ∃ r:R,r≠0 ∧ ∀ e,Bad R x e → r•mon x e∈lower R x e:=by
 let s:={e | Minimal (Bad R x) e}
 have hfin:s.Finite:=by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro e he d hd hne hle
  exact hne (Minimal.eq_of_le hd he.1 hle)
 let:=hfin.fintype
 choose r hne hr using fun e:s ↦ e.property.1
 refine ⟨∏ d,r d,Finset.prod_ne_zero_iff.mpr (fun d _ ↦ hne d),fun e he ↦ ?_⟩
 obtain ⟨d,⟨hd,hle⟩,hmin⟩:=wellFounded_lt.has_min {d | Bad R x d∧d≤e} ⟨e,he,le_rfl⟩
 have hd':d∈s:=⟨hd,fun f hf hfd ↦ by
  by_contra h
  exact hmin f ⟨hf,hfd.trans hle⟩ (lt_of_le_not_ge hfd h)⟩
 obtain ⟨a,ha⟩:=Finset.dvd_prod_of_mem r (Finset.mem_univ ⟨d,hd'⟩)
 rw [ha,mul_comm,mul_smul]
 exact Submodule.smul_mem _ _ (mem_lower_mono R x (hr _) hle)
variable [IsDomain R]
lemma exists_basis_mon (hx:Algebra.adjoin R (Set.range x)=⊤):
  ∃ r:R,r≠0 ∧ ∀ (S:Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S],
   ∃ b:Module.Basis {e // ¬Bad R x e} S (S ⊗[R] A),
    ∀ e,b e=1 ⊗ₜ mon x e.val:=by
 obtain ⟨r,hne,hr⟩:=uniform R x
 refine ⟨r,hne, ?_⟩
 intro S _ _ _
 let f:=TensorProduct.mk R S A 1
 refine ⟨Module.Basis.mk ((independent R x).of_isLocalizedModule S (Submonoid.powers r) f) ?_,
  fun e ↦ Module.Basis.mk_apply ..⟩
 set M:Submodule S (S ⊗[R] A):=span S _
 rw [← span_eq_top_of_isLocalizedModule S (Submonoid.powers r) f (span_mon R x hx),span_le]
 rintro _ ⟨_,⟨e,rfl⟩,rfl⟩
 change f (mon x e)∈M
 induction e using (InvImage.wf (toLex (α:=Fin n → ℕ)) wellFounded_lt).induction with
 | _ e ih =>
   by_cases he:Bad R x e
   · apply (M.smul_mem_iff_of_isUnit (IsLocalization.Away.algebraMap_isUnit r)).mp
     rw [algebraMap_smul, ← map_smul]
     have H:lower R x e≤(M.restrictScalars R).comap f:=by
      refine span_le.mpr ?_
      rintro _ ⟨d,hd,rfl⟩
      exact ih d hd
     exact H (hr e he)
   exact subset_span ⟨⟨_,he⟩,rfl⟩
variable [Algebra.FiniteType R A]
omit [IsDomain R] in
lemma exists_fin_generators (M:Submonoid A) (h:Algebra.adjoin R (M:Set A)=⊤):
  ∃ (n:ℕ) (x:Fin n → A),(∀ i,x i∈M)∧Algebra.adjoin R (Set.range x)=⊤:=by
 suffices h : ∃ T:Set A,T.Finite∧T⊆M∧Algebra.adjoin R T=⊤ by
  obtain ⟨T,hT,hsub,hgen⟩:=h
  have:=hT.to_subtype
  obtain ⟨n,⟨e⟩⟩:=Finite.exists_equiv_fin T
  refine ⟨_,Subtype.val∘e.symm,fun i ↦ hsub (e.symm i).property, ?_⟩
  rwa [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,Subtype.range_val]
 obtain ⟨s,hs⟩:=Algebra.FiniteType.out (R:=R) (A:=A)
 have H:=congrArg Subalgebra.toSubmodule h
 rw [Algebra.adjoin_eq_span,M.closure_eq,Algebra.top_toSubmodule] at H
 choose t ht ht' using fun i:s ↦ mem_span_finite_of_mem_span
  (show i.val∈span R (M:Set A) by rw [H]; trivial)
 let T := ⋃ i,(t i:Set A)
 have hfin:T.Finite:=Set.finite_iUnion fun i ↦ Finset.finite_toSet _
 refine ⟨T,hfin,Set.iUnion_subset ht, ?_⟩
 rw [eq_top_iff, ← hs,Algebra.adjoin_le_iff]
 intro a ha
 exact Algebra.span_le_adjoin R T (span_mono (Set.subset_iUnion (fun i ↦ (t i:Set A)) ⟨a,ha⟩) (ht' ⟨a,ha⟩))
lemma exists_basis (M:Submonoid A) (h:Algebra.adjoin R (M:Set A)=⊤):
  ∃ r:R,r≠0 ∧ ∀ (S:Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S],
   ∃ (ι:Type) (b:Module.Basis ι S (S ⊗[R] A)),
    ∀ i, ∃ x∈M,b i=1 ⊗ₜ x:=by
 obtain ⟨n,y,hmem,hy⟩:=exists_fin_generators R M h
 obtain ⟨r,hr,h⟩:=exists_basis_mon R y hy
 refine ⟨r,hr,fun S _ _ _ ↦ ?_⟩
 obtain ⟨b,hb⟩:=h S
 exact ⟨_,b,fun e ↦ ⟨_,M.prod_mem (fun i _ ↦ M.pow_mem (hmem i) _),hb e⟩⟩
variable (A)
lemma exists_free:
  ∃ r:R,r≠0 ∧ ∀ (S:Type) [CommRing S] [Algebra R S] [IsLocalization.Away r S],
   Module.Free S (S ⊗[R] A):=by
 obtain ⟨r,hr,h⟩:=exists_basis R (⊤:Submonoid A) (Algebra.adjoin_univ R A)
 refine ⟨r,hr,fun S _ _ _ ↦ ?_⟩
 obtain ⟨_,b,_⟩:=h S
 exact Module.Free.of_basis b
end CurveBSD.BSD.Common.GenericFree
section
open Filter
namespace CurveBSD.BSD.P1
open Complex Filter
open scoped Topology
lemma tendsto_avg_exp (w:ℝ):
  Tendsto (fun b:ℝ => b⁻¹ • ∫ t in (0:ℝ)..b,exp (I*w*t)) atTop
   (𝓝 (if w=0 then 1 else 0)):=by
 split
 next h =>
  subst w
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  simp [hb.ne']
 next h =>
  have hne:I*(w:ℂ)≠0:=mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr h)
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.mul_const
   ((1+1)/‖I*(w:ℂ)‖) |>.trans_eq (by simp))
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [integral_exp_mul_complex hne,norm_smul,norm_div,ofReal_zero,mul_zero,exp_zero,
   norm_inv,Real.norm_of_nonneg hb.le]
  gcongr
  exact (norm_sub_le ..).trans (by simp [norm_exp])
end CurveBSD.BSD.P1
end
end
