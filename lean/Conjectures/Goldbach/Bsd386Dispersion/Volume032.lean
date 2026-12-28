import Conjectures.Goldbach.Bsd386Dispersion.Volume014
import Conjectures.Goldbach.Bsd386Dispersion.Volume018
import Conjectures.Goldbach.Bsd386Dispersion.Volume031
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Polynomial.Expand
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H
open MeasureTheory Filter Topology
open Set
variable {a b:ℝ}
lemma Lam_finite_Icc (ha:0<a) (b:ℝ):Lam (Icc a b)<⊤:=
 Lam_finite (isClosed_Icc.isOpen_compl.mem_nhds fun h => ha.not_ge h.1)
lemma Lam_finite_Ioc (ha:0<a) (b:ℝ):Lam (Ioc a b)<⊤:=
 lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) (Lam_finite_Icc ha b)
lemma integrable_Lam (ha:0<a) (b:ℝ):IntegrableOn (fun x => x) (Ioc a b) Lam:=
 (Lam_integrableOn_Icc ha continuous_id').mono_set Ioc_subset_Icc_self
lemma integral_Lam (ha:0<a) (hab:a≤b):
  ∫ x in Ioc a b,x ∂Lam=Real.log b-Real.log a:=by
 rw [Lam_integral_id ha hab,Real.log_div (ha.trans_le hab).ne' ha.ne']
lemma mass_Lam (ha:0<a) (hab:a≤b):
  Lam.real (Ioc a b)=a⁻¹-b⁻¹:=by
 rw [LamReal_Ioc ha hab,one_div,one_div]
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.P2.Pencil
open scoped PowerSeries
def Coded (P:Pencil):Prop:=
 (P.Gen=Unit ∨ ∃ n,P.Gen=Fin n)∧P.Point=Option (AlgebraicClosure ℚ)
private def alphabet:Option ℕ → Type
 | none => Unit
 | some n => Fin n
private structure Code where
 size:Option ℕ
 fin:Fintype (alphabet size)
 unit:alphabet size
 start:alphabet size → ℕ
 table:alphabet size → alphabet size → PencilMon (alphabet size) →₀ (AlgebraicClosure ℚ)
 tGen:Option (AlgebraicClosure ℚ) → alphabet size → (AlgebraicClosure ℚ)⟦X⟧
 tX:Option (AlgebraicClosure ℚ) → (AlgebraicClosure ℚ)⟦X⟧
 tY:Option (AlgebraicClosure ℚ) → (AlgebraicClosure ℚ)⟦X⟧
private def Code.data (c:Code):PencilData:=
 @PencilData.mk (alphabet c.size) c.fin c.unit c.start c.table (Option (AlgebraicClosure ℚ)) c.tGen c.tX c.tY
  inferInstance
private def decode:{c:Code // c.data.Good} → {P:Pencil // P.Coded}:=
 fun ⟨c,gc⟩ => ⟨⟨c.data,gc⟩,by
  refine ⟨?_,rfl⟩
  change alphabet c.size=Unit ∨ ∃ n,alphabet c.size=Fin n
  cases c.size with
  | none => exact Or.inl rfl
  | some n => exact Or.inr ⟨n,rfl⟩⟩
instance:Small.{0} {P:Pencil // P.Coded}:=by
 apply small_of_surjective (f:=decode)
 rintro ⟨⟨@⟨G,fin,e,s,m,X,g,x,y,ne⟩,h⟩,hc⟩
 obtain ⟨n,hn⟩ : ∃ n,G=alphabet n:=by
  rcases hc.1 with h' | ⟨n,h'⟩
  · exact ⟨none,h'⟩
  · exact ⟨some n,h'⟩
 have hX:X=Option (AlgebraicClosure ℚ):=hc.2
 subst G
 subst X
 exact ⟨⟨⟨n,fin,e,s,m,g,x,y⟩,h⟩,rfl⟩
end CurveBSD.BSD.P2.Pencil
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R:Type} [CommRing R]
variable {X Y:Sch R}
namespace Sch
structure Arg (X:Sch R) where
 S:Test R
 x:X.pt S.ι
namespace Arg
instance:CoeSort (Arg X) Type:=⟨fun p => p.S⟩
abbrev ι (p:Arg X):=p.S.ι
abbrev of {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f):Arg X:=
 ⟨Test.of f,x⟩
structure Hom (p q:Arg X) where
 base:p.S ⟶ q.S
 comm:X.mapT base p.x=q.x
instance:Category (Arg X) where
 Hom:=Hom
 id p:=⟨𝟙 _,X.mapT_id _⟩
 comp i j:=⟨i.base ≫ j.base,by rw [← X.mapT_mapT,i.comm,j.comm]⟩
variable {p q r:Arg X}
abbrev Hom.φ (i:p ⟶ q):p →+* q:=i.base.φ
lemma hom_ext {i j:p ⟶ q} (h:i.φ=j.φ):i=j:=by
 cases i; cases j; cases Test.hom_ext h; rfl
@[simp] theorem id_base:(𝟙 p:p ⟶ p).base=𝟙 _:=rfl
@[simp] theorem id_φ:(𝟙 p:p ⟶ p).φ = .id p:=rfl
@[simp] theorem comp_base (i:p ⟶ q) (j:q ⟶ r):(i ≫ j).base=i.base ≫ j.base:=rfl
@[simp] theorem comp_φ (i:p ⟶ q) (j:q ⟶ r):(i ≫ j).φ=j.φ.comp i.φ:=rfl
def hom {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} {x:X.pt f} {y:X.pt g}
   (i:S →+* T) (h:i.comp f=g) (e:X.map i h x=y)
  : of x ⟶ of y:=⟨⟨i,h⟩,e⟩
abbrev under (p:Arg X) (T:Test p):Arg X:=
 ⟨_,X.mapT (p.S.underHom T) p.x⟩
def underHom (p:Arg X) (T:Test p):p ⟶ p.under T:=
 ⟨p.S.underHom T,rfl⟩
lemma under_induction {P : ∀ {q:Arg X},(p ⟶ q) → Prop}
  (h : ∀ T:Test p,P (p.underHom T)) (i:p ⟶ q):P i:=by
 rcases q with ⟨T,y⟩
 rcases i with ⟨a,e⟩
 change p.S ⟶ T at a
 change X.mapT a p.x=y at e
 subst y
 induction a using Test.under_induction with
 | _ T => exact h T
def factor (i:p ⟶ q) (j:p ⟶ r) (a:q →+* r) (w:a.comp i.φ=j.φ):q ⟶ r:=by
 have wa:a.comp q.ι=r.ι:=calc
  _=(a.comp i.φ).comp p.ι:=(congrArg (a.comp ·) i.base.w).symm
  _=r.ι:=by rw [w]; exact j.base.w
 let b:q.S ⟶ r.S:=⟨a,wa⟩
 refine ⟨b, ?_⟩
 have t:i.base ≫ b=j.base:=Test.hom_ext w
 rw [← i.comm,X.mapT_mapT,t,j.comm]
abbrev Hom.FF (i:p ⟶ q):=i.φ.FaithfullyFlat
lemma ff_square {i:p ⟶ q} (hi:i.FF) (j:p ⟶ r):
  ∃ (z:Arg X) (a:q ⟶ z) (b:r ⟶ z),b.FF∧i ≫ a=j ≫ b:=by
 obtain ⟨U,_,b,a,hb,e⟩:=BSD.Common.ff_square hi j.φ
 let β:=r.underHom (.of b)
 exact ⟨_,factor i (j ≫ β) a e.symm,β,hb,hom_ext e.symm⟩
abbrev push (p:Arg X) (u:X ⟶ Y):Arg Y:=
 ⟨p.S,u.app _ p.x⟩
def Hom.push (i:p ⟶ q) (u:X ⟶ Y):p.push u ⟶ q.push u:=
 ⟨i.base,(u.naturalityT _ _).symm.trans (congrArg _ i.comm)⟩
lemma naturality (u:X ⟶ Y) (i:p ⟶ q):
  Y.mapT i.base (u.app _ p.x)=u.app _ q.x:=(i.push u).comm
lemma under_push (p:Arg X) (u:X ⟶ Y) (T:Test p):
  (p.under T).push u=(p.push u).under T:=
 congrArg (Arg.mk _) (u.naturalityT _ _)
abbrev unbc {S:Type} [CommRing S] (i:R →+* S) (p:Arg (X.bc i)):Arg X:=
 of (f:=p.ι.comp i) p.x
def Hom.unbc {S:Type} [CommRing S] {f:R →+* S} {p q:Arg (X.bc f)}
  (i:p ⟶ q):p.unbc f ⟶ q.unbc f:=
 hom i.φ (right_whisker f i.base.w) i.comm
lemma descend_ff {i:p ⟶ q} (hi:i.FF) (y:Y.pt q.ι)
  (h : ∀ {r} (a b:q ⟶ r),i ≫ a=i ≫ b → Y.mapT a.base y=Y.mapT b.base y):
  ∃ x,Y.mapT i.base x=y:=by
 refine Y.descend_ff hi i.base.w y ?_
 intro U _ k a b ha hb e
 let α:q.S ⟶ Test.of k:=⟨a,ha⟩
 let r:Arg X:=⟨_,X.mapT α q.x⟩
 let j:q ⟶ r:=⟨α,rfl⟩
 exact h j (factor i (i ≫ j) b e.symm) (hom_ext e)
end Arg
end Sch
structure Ctx (X:Sch R) where
 obj:X.Arg → Type
 map {p q} (i:p ⟶ q):obj p → obj q
 map_id {p} (s:obj p):map (𝟙 _) s=s
 map_map {p q r} (i:p ⟶ q) (j:q ⟶ r) (s:obj p):
  map j (map i s)=map (i ≫ j) s
 cover (p:X.Arg) : ∃ (q:X.Arg) (i:p ⟶ q),i.FF∧Nonempty (obj q)
instance:CoeFun (Ctx X) (fun _ => X.Arg → Type):=⟨Ctx.obj⟩
namespace Ctx
@[simp] theorem rewrite454L153p1:BsdAux.TypeOf (@map_id) := @map_id
@[simp] theorem rewrite454L153p2:BsdAux.TypeOf (@map_map) := @map_map
structure Hom (C D:Ctx X) where
 app {p}:C p → D p
 naturality {p q} (i:p ⟶ q) (s:C p):app (C.map i s)=D.map i (app s)
instance:Category (Ctx X) where
 Hom:=Hom
 id _:=⟨id,fun _ _ => rfl⟩
 comp f g:=⟨fun t => g.app (f.app t),fun _ _ => by rw [f.naturality,g.naturality]⟩
lemma cover_under (C:Ctx X) (p:X.Arg):
  ∃ T:Test p,T.ι.FaithfullyFlat∧Nonempty (C (p.under T)):=by
 obtain ⟨q,i,hi,h⟩:=C.cover p
 induction i using Sch.Arg.under_induction with
 | _ T => exact ⟨T,hi,h⟩
abbrev pull (C:Ctx Y) (u:X ⟶ Y):Ctx X where
 obj p:=C (p.push u)
 map i:=C.map (i.push u)
 map_id s:=C.map_id s
 map_map i j:=C.map_map (i.push u) (j.push u)
 cover p:=by
  obtain ⟨T,h,k⟩:=C.cover_under (p.push u)
  exact ⟨_,p.underHom T,h,by rwa [p.under_push]⟩
abbrev bc (C:Ctx X) {S:Type} [CommRing S] (i:R →+* S):Ctx (X.bc i) where
 obj p:=C (p.unbc i)
 map a:=C.map (a.unbc)
 map_id s:=C.map_id s
 map_map a b:=C.map_map a.unbc b.unbc
 cover p:=by
  obtain ⟨T,h,k⟩:=C.cover_under (p.unbc i)
  exact ⟨_,p.underHom T,h,k⟩
abbrev unit (X:Sch R):Ctx X where
 obj _:=Unit
 map _ _:=()
 map_id _:=rfl
 map_map _ _ _:=rfl
 cover p:=⟨p,𝟙 _,ff_id _,⟨()⟩⟩
def terminal (C:Ctx X):C ⟶ unit X:=
 ⟨fun _ => (),fun _ _ => rfl⟩
abbrev prod (C D:Ctx X):Ctx X where
 obj p:=C p×D p
 map i s:=(C.map i s.1,D.map i s.2)
 map_id _:=by simp
 map_map _ _ _:=by simp
 cover p:=by
  obtain ⟨q,i,h,⟨s⟩⟩:=C.cover p
  obtain ⟨r,j,k,⟨t⟩⟩:=D.cover q
  exact ⟨_,i ≫ j,ff_comp h k,⟨C.map j s,t⟩⟩
def fst (C D:Ctx X):C.prod D ⟶ C:=⟨fun s => s.1,fun _ _ => rfl⟩
def snd (C D:Ctx X):C.prod D ⟶ D:=⟨fun s => s.2,fun _ _ => rfl⟩
abbrev lifts (u:Y ⟶ X) (hu:Sch.FpqcEpi u):Ctx X where
 obj p:={ y:Y.pt p.ι // u.app _ y=p.x }
 map i y:=⟨Y.mapT i.base y.1,by rw [u.naturalityT,y.2,i.comm]⟩
 map_id y:=Subtype.ext (Y.mapT_id _)
 map_map i j y:=Subtype.ext (Y.mapT_mapT i.base j.base _)
 cover p:=by
  obtain ⟨_,_,i,h,y,e⟩:=hu p.x
  exact ⟨_,p.underHom (.of i),h,⟨y,e⟩⟩
variable (C:Ctx X)
lemma hom_ext {u v:X ⟶ Y}
  (h : ∀ (p:X.Arg) (_:C p),u.app _ p.x=v.app _ p.x):
  u=v:=by
 suffices ∀ p:X.Arg,u.app _ p.x=v.app _ p.x from Sch.hom_ext fun _ x => this (.of x)
 intro p
 obtain ⟨q,i,hi,⟨s⟩⟩:=C.cover p
 apply Y.map_injective_ff hi i.base.w
 exact (i.push u).comm.trans ((h q s).trans (i.push v).comm.symm)
lemma desc (f : ∀ p:X.Arg,C p → Y.pt p.ι)
  (hn : ∀ {p q:X.Arg} (i:p ⟶ q) (s:C p),Y.mapT i.base (f p s)=f q (C.map i s))
  (hi : ∀ p s t,f p s=f p t):
  ∃ u:X ⟶ Y, ∀ p:X.Arg, ∀ s,u.app _ p.x=f p s:=by
 let graph:Sch.PartialGraph X Y:={
  rel _ x y := ∃ s,y=f (.of x) s
  uniq:=by
   rintro _ _ _ _ _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
   exact hi _ _ _
  map:=by
   rintro _ _ _ _ _ _ i w x _ ⟨s,rfl⟩
   exact ⟨_,hn (Sch.Arg.hom (x:=x) i w rfl) s⟩
  cover x:=by
   obtain ⟨T,h,⟨s⟩⟩:=C.cover_under (.of x)
   exact ⟨_,_,_,h,_,s,rfl⟩ }
 exact ⟨graph.hom,fun _ s => graph.hom_app ⟨s,rfl⟩⟩
structure Code where
 app {p:X.Arg}:C p → C p → pˣ
 cocycle {p:X.Arg} (s t u:C p):app s t*app t u=app s u
 naturality {p q:X.Arg} (i:p ⟶ q) (s t:C p):
  app (C.map i s) (C.map i t)=Units.map i.φ.toMonoidHom (app s t)
namespace Code
variable {C} {p q:X.Arg}
lemma ext {a b:C.Code}
  (h : ∀ (p:X.Arg) (s t:C p),a.app s t=b.app s t):a=b:=by
 cases a; cases b; congr; funext; apply h
@[simp] lemma app_self (a:C.Code) (s:C p):a.app s s=1:=by
 apply mul_right_cancel (b:=a.app s s)
 rw [cocycle,one_mul]
instance:One C.Code:=⟨⟨fun _ _ => 1,fun _ _ _ => one_mul _,fun _ _ _ => (map_one _).symm⟩⟩
instance:Mul C.Code:=⟨fun a b => {
 app s t:=a.app s t*b.app s t
 cocycle _ _ _:=by rw [mul_mul_mul_comm,cocycle,cocycle]
 naturality _ _ _:=by rw [naturality,naturality,map_mul] }⟩
instance:Inv C.Code:=⟨fun a => {
 app s t:=(a.app s t)⁻¹
 cocycle _ _ _:=by rw [← mul_inv,cocycle]
 naturality _ _ _:=by rw [naturality,map_inv] }⟩
instance:CommGroup C.Code where
 one_mul a:=ext fun _ s t => one_mul (a.app s t)
 mul_one a:=ext fun _ s t => mul_one (a.app s t)
 mul_assoc a b c:=ext fun _ s t => mul_assoc (a.app s t) (b.app s t) (c.app s t)
 mul_comm a b:=ext fun _ s t => mul_comm (a.app s t) (b.app s t)
 inv_mul_cancel a:=ext fun _ s t => inv_mul_cancel (a.app s t)
def eval (s t:C p):C.Code →* pˣ:=⟨⟨fun a => a.app s t,rfl⟩,fun _ _ => rfl⟩
variable (a b:C.Code) (s t:C p)
@[simp] lemma one_app:(1:C.Code).app s t=1:=rfl
@[simp] lemma mul_app:(a*b).app s t=a.app s t*b.app s t:=rfl
@[simp] lemma inv_app:a⁻¹.app s t=(a.app s t)⁻¹:=rfl
@[simp] lemma div_app:(a/b).app s t=a.app s t/b.app s t:=map_div (eval s t) a b
@[simp] lemma pow_app (n:ℕ):(a^n).app s t=(a.app s t)^n:=map_pow (eval s t) a n
@[simp] lemma zpow_app (n:ℤ):(a^n).app s t=(a.app s t)^n:=map_zpow (eval s t) a n
def restrict {D:Ctx X} (u:D ⟶ C):C.Code →* D.Code where
 toFun a:={
  app s t:=a.app (u.app s) (u.app t)
  cocycle _ _ _:=a.cocycle _ _ _
  naturality _ _ _:=by rw [u.naturality,u.naturality,a.naturality] }
 map_one':=rfl
 map_mul' _ _:=rfl
def pull (u:Y ⟶ X):C.Code →* (C.pull u).Code where
 toFun a:={
  app:=a.app
  cocycle:=a.cocycle
  naturality i:=a.naturality (i.push u) }
 map_one':=rfl
 map_mul' _ _:=rfl
def bc {S:Type} [CommRing S] (i:R →+* S):C.Code →* (C.bc i).Code where
 toFun a:={
  app:=a.app
  cocycle:=a.cocycle
  naturality j:=a.naturality j.unbc }
 map_one':=rfl
 map_mul' _ _:=rfl
end Code
end Ctx
end CurveBSD.BSD.Common
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject
universe u
variable {A:Arith.{u}} {X Y Z:A.C}
section Value
variable {C:Type u} [SmallCategory C] [Abelian C] {X Y:C}
 {M:Type*} [AddCommMonoid M] [PartialOrder M] (L:Len C M)
private lemma value_push_mono (f:X ⟶ Y) [Mono f] (S:Subobject X):
  L.size (S.push f)=L.size S:=
 L.rk_of_mono (S.arrow ≫ f)
private lemma value_push (f:X ⟶ Y) (S:Subobject X):
  L.size (S.push f)+L.size (S⊓Subobject.pull f ⊥)=L.size S:=by
 have e:(kernelSubobject (S.arrow ≫ f)).push S.arrow =
   S⊓Subobject.pull f ⊥:=by
  rw [← Subobject.pull_bot,Subobject.pull_comp,Subobject.push_pull,
    imageSubobject_mono,Subobject.mk_arrow]
 rw [← e,value_push_mono L S.arrow,add_comm]
 exact L.size_kernel_add_rk _
private lemma value_pull_epi (f:X ⟶ Y) [Epi f] (T:Subobject Y):
  L.size (T.pull f)=L.size T+L.size (Subobject.pull f ⊥):=by
 rw [← value_push L f (T.pull f),Subobject.push_pull_of_epi,
   inf_eq_right.mpr (Subobject.pull_mono _ bot_le)]
private lemma value_exchange (f:X ⟶ Y) (S:Subobject X) (T:Subobject Y):
  L.size (S.push f⊔T)+L.size (S⊓T.pull f)=L.size S+L.size T:=by
 have e:(S.push (f ≫ T.proj)).pull T.proj=S.push f⊔T:=by
  rw [Subobject.push_comp,Subobject.pull_push, ← Subobject.pull_bot,
    Subobject.pull_proj_bot,sup_comm]
 have h:=value_push L (f ≫ T.proj) S
 rw [Subobject.pull_comp,Subobject.pull_proj_bot] at h
 rw [← e,value_pull_epi,Subobject.pull_proj_bot,add_right_comm,h]
end Value
lemma subdeg_exchange (f:X ⟶ Y) (S:Subobject X) (T:Subobject Y):
  subdeg (S.push f⊔T)+subdeg (S⊓T.pull f)=subdeg S+subdeg T:=
 congrArg degPart (value_exchange A.weight f S T)
lemma subdeg_modular (S T:Subobject X):
  subdeg (S⊔T)+subdeg (S⊓T)=subdeg S+subdeg T:=by
 simpa only [Subobject.push_id,Subobject.pull_id] using subdeg_exchange (𝟙 X) S T
lemma subdeg_push (f:X ⟶ Y) (S:Subobject X):
  subdeg (S.push f)=subdeg S-subdeg (S⊓kernelSubobject f):=by
 rw [← Subobject.pull_bot]
 exact eq_sub_of_add_eq (congrArg degPart (value_push A.weight f S))
lemma subdeg_push_mono (f:X ⟶ Y) [Mono f] (S:Subobject X):
  subdeg (S.push f)=subdeg S:=
 congrArg degPart (value_push_mono A.weight f S)
lemma subdeg_kernelSubobject (f:X ⟶ Y):
  subdeg (kernelSubobject f)=deg (kernel f):=
 subdeg_mk (kernel.ι f)
lemma subdeg_image (f:X ⟶ Y):
  subdeg (imageSubobject f)=deg X-deg (kernel f):=by
 rw [deg_kernel,sub_sub_cancel]
lemma subdeg_pull (f:X ⟶ Y) (T:Subobject Y):
  subdeg (T.pull f)=subdeg (imageSubobject f⊓T)+deg (kernel f):=by
 rw [← Subobject.push_pull,subdeg_push,
  inf_eq_right.mpr (Subobject.kernel_le_pull f T),
  subdeg_kernelSubobject,sub_add_cancel]
lemma subdeg_pull_epi (f:X ⟶ Y) [Epi f] (T:Subobject Y):
  subdeg (T.pull f)=subdeg T+deg (kernel f):=by
 rw [subdeg_pull, ← Subobject.push_pull,Subobject.push_pull_of_epi]
lemma size_cut_exchange (f:X ⟶ Y) (U:Cut X) (V:Cut Y):
  size (pushCut f U⊔V)+size (U⊓pullCut f V)=size U+size V:=
 value_exchange (Length.std _) (A.η.map f) U V
lemma size_pushCut (f:X ⟶ Y) (U:Cut X):
  size (pushCut f U)=size U-size (U⊓pullCut f ⊥):=
 eq_sub_of_add_eq (value_push (Length.std _) (A.η.map f) U)
lemma size_pushCut_le (f:X ⟶ Y) (U:Cut X):
  size (pushCut f U) ≤ size U := by
 rw [size_pushCut]
 exact sub_le_self _ (size_nonneg _)
lemma size_pullCut_bot (f:X ⟶ Y):
  size (pullCut f ⊥)=mass (kernel f):=by
 rw [pullCut_bot,size_liftCut]
 exact mass_mk (kernel.ι f)
lemma size_pullCut (f:X ⟶ Y) (V:Cut Y):
  size (pullCut f V)=size (pushCut f ⊤⊓V)+size (pullCut f ⊥):=by
 rw [← pushCut_pullCut,size_pushCut,inf_eq_right.mpr (pullCut_mono f bot_le),
  sub_add_cancel]
lemma size_pushCut_mono (f:X ⟶ Y) [Mono (A.η.map f)] (U:Cut X):
  size (pushCut f U)=size U:=
 value_push_mono (Length.std _) (A.η.map f) U
lemma size_pullCut_epi (f:X ⟶ Y) [Epi (A.η.map f)] (V:Cut Y):
  size (pullCut f V)=size V+mass (kernel f):=by
 rw [size_pullCut,pushCut_top_of_epi,top_inf_eq,size_pullCut_bot]
lemma dirDist_pushCut (f:X ⟶ Y) (U:Cut X) (V:Cut Y):
  dirDist (pushCut f U) V=dirDist U (pullCut f V):=by
 rw [dirDist_eq_size_sup_sub,dirDist]
 exact sub_eq_sub_iff_add_eq_add.mpr (size_cut_exchange f U V)
lemma dirDist_pushCut_le (f:X ⟶ Y) (U V:Cut X):
  dirDist (pushCut f U) (pushCut f V)≤dirDist U V:=by
 rw [dirDist_pushCut,pullCut_pushCut]
 exact dirDist_mono le_rfl le_sup_right
lemma dirDist_pullCut_le (f:X ⟶ Y) (U V:Cut Y):
  dirDist (pullCut f U) (pullCut f V)≤dirDist U V:=by
 rw [← dirDist_pushCut,pushCut_pullCut]
 exact dirDist_mono inf_le_right le_rfl
lemma dist_pushCut_le (f:X ⟶ Y) (U V:Cut X):
  dist (pushCut f U) (pushCut f V)≤dist U V:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add U V]
 exact add_le_add (dirDist_pushCut_le f U V) (dirDist_pushCut_le f V U)
lemma lipschitz_pushCut (f:X ⟶ Y):
  LipschitzWith 1 (pushCut f):=
 .of_dist_le_mul fun U V => by simpa using dist_pushCut_le f U V
lemma continuous_pushCut (f:X ⟶ Y):
  Continuous (pushCut f):=
 (lipschitz_pushCut f).continuous
lemma dist_pullCut_le (f:X ⟶ Y) (U V:Cut Y):
  dist (pullCut f U) (pullCut f V)≤dist U V:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add U V]
 exact add_le_add (dirDist_pullCut_le f U V) (dirDist_pullCut_le f V U)
lemma lipschitz_pullCut (f:X ⟶ Y):
  LipschitzWith 1 (pullCut f):=
 .of_dist_le_mul fun U V => by simpa using dist_pullCut_le f U V
lemma continuous_pullCut (f:X ⟶ Y):
  Continuous (pullCut f):=
 (lipschitz_pullCut f).continuous
lemma isometry_pushCut (f:X ⟶ Y) [Mono (A.η.map f)]:
  Isometry (pushCut f):=
 .of_dist_eq (fun U V => le_antisymm (dist_pushCut_le f U V) (by
  simpa only [pullCut_pushCut_of_mono] using
   dist_pullCut_le f (pushCut f U) (pushCut f V)))
variable {U V:Cut X}
lemma subdeg_sat (U:Cut X):subdeg (sat U)=cutDeg U:=rfl
@[simp] theorem cutDeg_top (X:A.C):cutDeg (⊤:Cut X)=deg X:=by
 rw [← subdeg_sat,sat_top,subdeg_top]
@[simp] theorem cutDeg_bot (X:A.C) [Bundle X]:cutDeg (⊥:Cut X)=0:=by
 rw [← subdeg_sat,sat_bot,subdeg_bot]
lemma cutDeg_bot_nonneg (X:A.C):0≤cutDeg (⊥:Cut X):=
 Torsion.deg_nonneg inferInstance
lemma subdeg_le_cutDeg (S:Subobject X):
  subdeg S≤cutDeg (liftCut S):=
 subdeg_le (le_sat_liftCut S) (rational_liftCut S).liftCut_sat.symm
lemma Saturated.cutDeg_liftCut {S:Subobject X} (hs:Saturated S):
  cutDeg (liftCut S)=subdeg S:=by
 rw [← subdeg_sat,hs.sat_liftCut]
theorem saturated_of_cutDeg_le {S : Subobject X} (h : cutDeg (liftCut S) ≤ subdeg S) :
  Saturated S:=by
 have hr:=rational_liftCut S
 have e:=eq_of_subdeg_le (le_sat_liftCut S) hr.liftCut_sat.symm h
 rw [e]
 exact hr.saturated
lemma subdeg_eq_cutDeg (S:Subobject X):
  subdeg S=cutDeg (liftCut S) ↔ Saturated S:=
 ⟨fun h => saturated_of_cutDeg_le h.ge,fun h => h.cutDeg_liftCut.symm⟩
lemma Rational.exchange {V:Cut Y} (hu:Rational U) (hv:Rational V)
  (f:X ⟶ Y):
  cutDeg U+cutDeg V≤cutDeg (pushCut f U⊔V)+cutDeg (U⊓pullCut f V):=by
 conv_lhs => rw [← subdeg_sat, ← subdeg_sat V, ← subdeg_exchange f]
 apply add_le_add
 · simpa only [liftCut_sup,liftCut_push,hu.liftCut_sat,hv.liftCut_sat] using
    subdeg_le_cutDeg ((sat U).push f⊔sat V)
 · rw [← subdeg_sat,hu.sat_inf (hv.pull f),hv.sat_pull]
lemma Rational.exchange_le_iff {V:Cut Y} (hu:Rational U) (hv:Rational V)
  (f:X ⟶ Y):
  cutDeg (pushCut f U⊔V)+cutDeg (U⊓pullCut f V)≤cutDeg U+cutDeg V ↔
   Saturated ((sat U).push f⊔sat V):=by
 rw [← subdeg_sat U, ← subdeg_sat V, ← subdeg_exchange f,
  ← subdeg_sat (U⊓_),hu.sat_inf (hv.pull f),hv.sat_pull,add_le_add_iff_right]
 have e:liftCut ((sat U).push f⊔sat V)=pushCut f U⊔V:=by
  rw [liftCut_sup,liftCut_push,hu.liftCut_sat,hv.liftCut_sat]
 rw [← e]
 exact ⟨saturated_of_cutDeg_le,fun h => h.cutDeg_liftCut.le⟩
lemma Rational.supermodular (hu:Rational U) (hv:Rational V):
  cutDeg U+cutDeg V≤cutDeg (U⊔V)+cutDeg (U⊓V):=by
 simpa only [pushCut_id,pullCut_id] using hu.exchange hv (𝟙 X)
lemma Rational.supermodular_le_iff (hu:Rational U) (hv:Rational V):
  cutDeg (U⊔V)+cutDeg (U⊓V)≤cutDeg U+cutDeg V ↔
   Saturated (sat U⊔sat V):=by
 simpa only [pushCut_id,pullCut_id,Subobject.push_id] using
  hu.exchange_le_iff hv (𝟙 X)
lemma Rational.cutDeg_pull_epi (hu:Rational U) (f:Y ⟶ X) [Epi f]:
  cutDeg (pullCut f U)=cutDeg U+deg (kernel f):=by
 rw [← subdeg_sat,hu.sat_pull,subdeg_pull_epi,subdeg_sat]
lemma Rational.cutDeg_push_ge (hu:Rational U) (f:X ⟶ Y):
  cutDeg U-cutDeg (U⊓pullCut f ⊥)≤cutDeg (pushCut f U):=by
 apply sub_le_iff_le_add.mpr
 have h:=hu.exchange (rational_bot _) f
 rw [sup_bot_eq] at h
 exact (le_add_of_nonneg_right (cutDeg_bot_nonneg _)).trans h
lemma Rational.cutDeg_push_mono (hu:Rational U) (f:X ⟶ Y) [Mono f]
  (him:Saturated (imageSubobject f)):
  cutDeg (pushCut f U)=cutDeg U:=by
 rw [← subdeg_sat,hu.sat_push_mono f him,subdeg_push_mono,subdeg_sat]
lemma Rational.cutDeg_push_iso (hu:Rational U) (f:X ⟶ Y) [IsIso f]:
  cutDeg (pushCut f U)=cutDeg U:=
 hu.cutDeg_push_mono f (saturated_image_of_epi f)
lemma subdeg_bounded (X:A.C):
  ∃ r, ∀ S:Subobject X,subdeg S≤r:=by
 obtain ⟨B,hb,f,hf⟩:=exists_bundle_epi X
 obtain ⟨r,hr⟩:=A.deg_bounded B (bundle_iff.mp hb)
 refine ⟨r-deg (kernel f),fun S => ?_⟩
 rw [le_sub_iff_add_le, ← subdeg_pull_epi]
 exact hr _
lemma cutDeg_bounded (X:A.C):
  ∃ r, ∀ U:Cut X,Rational U → cutDeg U≤r:=
 (subdeg_bounded X).imp fun _ h U _ => h (sat U)
private lemma isClosed_cutDeg_bundle (X:A.C) [hb:Bundle X] (r:ℝ):
  IsClosed {U:Cut X | Rational U∧r≤cutDeg U}:=by
 have e:{U:Cut X | Rational U∧r≤cutDeg U} =
   {U | ∃ S, liftCut S = U ∧ r ≤ subdeg S} := by
  ext U
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu,h⟩; exact ⟨_,hu.liftCut_sat,h⟩
  · rintro ⟨S,rfl,h⟩; exact ⟨rational_liftCut _,h.trans (subdeg_le_cutDeg _)⟩
 rw [e]
 exact A.degree_usc X (bundle_iff.mp hb) r
lemma isClosed_cutDeg (X:A.C) (r:ℝ):
  IsClosed {U:Cut X | Rational U∧r≤cutDeg U}:=by
 obtain ⟨B,hb,f,hf⟩:=exists_bundle_epi X
 have e:{U:Cut X | Rational U∧r≤cutDeg U} =
   pullCut f ⁻¹' {U | Rational U∧r+deg (kernel f)≤cutDeg U}:=by
  ext U
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,rational_pull_iff]
  apply and_congr_right
  intro hu
  rw [hu.cutDeg_pull_epi f,add_le_add_iff_right]
 rw [e]
 exact (isClosed_cutDeg_bundle B _).preimage (continuous_pullCut f)
open Filter Topology
lemma le_cutDeg_of_frequently {ι:Type*} {l:Filter ι} {P:ι → Cut X}
  {r:ℝ} (hp:Tendsto P l (𝓝 U))
  (h : ∀ s<r, ∃ᶠ i in l,Rational (P i)∧s≤cutDeg (P i)):
  Rational U∧r≤cutDeg U:=by
 have hs : ∀ s<r,Rational U∧s≤cutDeg U:=
  fun s hs => (isClosed_cutDeg X s).mem_of_frequently_of_tendsto (h s hs) hp
 obtain ⟨s,h⟩:=exists_lt r
 exact ⟨(hs s h).1,le_of_forall_lt_imp_le_of_dense (fun t ht => (hs t ht).2)⟩
lemma le_cutDeg_of_tendsto_of_frequently {ι:Type*} {l:Filter ι} {P:ι → Cut X}
  {r:ℝ} {b:ι → ℝ} (hp:Tendsto P l (𝓝 U)) (hb:Tendsto b l (𝓝 r))
  (h : ∃ᶠ i in l,Rational (P i)∧b i≤cutDeg (P i)):
  Rational U∧r≤cutDeg U:=by
 apply le_cutDeg_of_frequently hp
 intro s hs
 have hbs : ∀ᶠ i in l,s≤b i:=hb.eventually (le_mem_nhds hs)
 exact (h.and_eventually hbs).mono fun _ hh => ⟨hh.1.1,hh.2.trans hh.1.2⟩
lemma le_cutDeg_of_tendsto {ι:Type*} {l:Filter ι} [l.NeBot] {P:ι → Cut X}
  {r:ℝ} {b:ι → ℝ} (hp:Tendsto P l (𝓝 U)) (hb:Tendsto b l (𝓝 r))
  (h : ∀ᶠ i in l,Rational (P i)∧b i≤cutDeg (P i)):
  Rational U∧r≤cutDeg U:=
 le_cutDeg_of_tendsto_of_frequently hp hb h.frequently
lemma le_cutDegree (r:ℝ) (U:Cut X):
  (r:WithBot ℝ)≤cutDegree U ↔ Rational U∧r≤cutDeg U:=by
 by_cases h:Rational U <;> simp [cutDegree,h]
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject
universe u
variable {A:Arith.{u}} {X Y Z:A.C}
lemma neutral_of_degree (h:deg X=0) (h' : ∀ S:Subobject X,subdeg S≤0):
  Neutral X:=by
 have hb:Bundle X:=
  ⟨fun S hs => isZero_of_mass_deg (len_of_isZero hs) (h' _)⟩
 exact ⟨h,h'⟩
lemma deg_eq_zero (X:A.C) [Neutral X]:deg X=0:=
 Neutral.deg_zero
lemma subdeg_nonpos [Neutral X] (S:Subobject X):subdeg S≤0:=
 Neutral.deg_sub S
lemma cutDeg_nonpos [Neutral X] (U:Cut X):cutDeg U≤0:=
 subdeg_nonpos _
lemma deg_nonpos_of_mono (f:X ⟶ Y) [Mono f] [Neutral Y]:deg X≤0:=by
 rw [← subdeg_mk f]
 exact subdeg_nonpos _
lemma deg_nonneg_of_epi (f:X ⟶ Y) [Epi f] [Neutral X]:0≤deg Y:=by
 have h:=deg_nonpos_of_mono (kernel.ι f)
 rwa [deg_kernel,deg_eq_zero X,Subobject.image_eq_top_iff.mpr inferInstance,
   subdeg_top,sub_nonpos] at h
lemma neutral_of_mono (f:X ⟶ Y) [Mono f] [Neutral Y] (h:0≤deg X):
  Neutral X:=
 neutral_of_degree ((deg_nonpos_of_mono f).antisymm h)
  (fun S => deg_nonpos_of_mono (S.arrow ≫ f))
lemma neutral_of_epi (f:X ⟶ Y) [Epi f] [Neutral X] (h:deg Y≤0):
  Neutral Y:=by
 apply neutral_of_degree (h.antisymm (deg_nonneg_of_epi f))
 intro S
 have hh:=deg_nonneg_of_epi (f ≫ S.proj)
 rw [deg_quot,sub_nonneg] at hh
 exact hh.trans h
lemma Neutral.of_iso (e:X ≅ Y) (hy:Neutral Y):Neutral X:=
 neutral_of_mono e.hom (deg_nonneg_of_epi e.inv)
lemma Neutral.of_isZero (h:IsZero X):Neutral X:=
 neutral_of_degree (deg_of_isZero h) fun S => (deg_of_isZero (h.of_mono S.arrow)).le
instance:Neutral (0:A.C) := .of_isZero (isZero_zero _)
lemma neutral_of_shortExact {s:ShortComplex A.C} (h:s.ShortExact)
  (h1:Neutral s.X₁) (h3:Neutral s.X₃):Neutral s.X₂:=by
 apply neutral_of_degree
 · rw [deg_shortExact h,deg_eq_zero s.X₁,deg_eq_zero s.X₃,add_zero]
 intro S
 have:=h.mono_f
 have hpre:subdeg (S⊓kernelSubobject s.g)≤0:=by
  rw [inf_comm, ← s.exact_iff_image_eq_kernel.mp h.exact, ← Subobject.push_pull,
   subdeg_push_mono]
  exact subdeg_nonpos _
 have hh:=subdeg_nonpos (S.push s.g)
 rw [subdeg_push,sub_nonpos] at hh
 exact hh.trans hpre
instance [hx:Neutral X] [hy:Neutral Y]:Neutral (X ⊞ Y):=by
 let s:ShortComplex A.C := .mk (biprod.inl:X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd
 have h:s.Splitting:=⟨biprod.fst,biprod.inr,biprod.inl_fst,biprod.inr_snd,biprod.total⟩
 exact neutral_of_shortExact h.shortExact hx hy
instance {ι:Type*} [Finite ι] (B:ι → A.C) [hb : ∀ i,Neutral (B i)]:
  Neutral (⨁ B):=by
 classical
 induction hn:Nat.card ι using Nat.strong_induction_on generalizing ι with
 | ind n ih =>
   rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
   · exact .of_isZero ((IsZero.iff_id_eq_zero _).mpr
      (biproduct.hom_ext _ _ (fun j => isEmptyElim j)))
   let:=Fintype.ofFinite ι
   have hlt:Nat.card {j:ι // j≠i}<n:=by
    rw [← hn,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x:=i) (by simp)
   have h':Neutral (⨁ fun j:{j:ι // j≠i} => B j.val):=ih _ hlt _ rfl
   exact neutral_of_shortExact (.mk' (ShortComplex.exact_cokernel (biproduct.ι B i))
      (inferInstanceAs (Mono (biproduct.ι B i)))
      (inferInstanceAs (Epi (cokernel.π (biproduct.ι B i)))))
    (hb i) (h'.of_iso (cokernelBiproductιIso B i))
section Objects
variable [Neutral X]
theorem neutral_sub {S : Subobject X} (hs : 0 ≤ subdeg S) : Neutral (S : A.C) :=
 neutral_of_mono S.arrow hs
theorem neutral_quot {S : Subobject X} (hs : 0 ≤ subdeg S) : Neutral S.quot :=
 neutral_of_epi S.proj (by rw [deg_quot,sub_nonpos,deg_eq_zero]; exact hs)
theorem saturated_of_nonneg {S : Subobject X} (hs : 0 ≤ subdeg S) :
  Saturated S:=
 (neutral_quot hs).toBundle
lemma clear_of_nonneg {U:Cut X} (hu:Rational U) (h:0≤cutDeg U):
  Clear U:=
 ⟨hu,(cutDeg_nonpos U).antisymm h⟩
lemma Clear.neutral {U:Cut X} (hu:Clear U):Neutral (sat U:A.C):=
 neutral_sub hu.cutDeg_zero.ge
lemma Clear.quot {U:Cut X} (hu:Clear U):Neutral (sat U).quot:=
 neutral_quot hu.cutDeg_zero.ge
variable [Neutral Y]
lemma subdeg_image_eq_zero (f:X ⟶ Y):subdeg (imageSubobject f)=0:=by
 apply (subdeg_nonpos _).antisymm
 rw [subdeg_image,sub_nonneg,deg_eq_zero X]
 exact deg_nonpos_of_mono (kernel.ι f)
lemma saturated_image (f:X ⟶ Y):Saturated (imageSubobject f):=
 saturated_of_nonneg (subdeg_image_eq_zero f).ge
instance (f:X ⟶ Y):Neutral (kernel f):=
 neutral_of_mono (kernel.ι f) (by
  rw [deg_kernel,deg_eq_zero X,subdeg_image_eq_zero,sub_zero])
instance (f:X ⟶ Y):Neutral (cokernel f):=
 neutral_of_epi (cokernel.π f) (by
  rw [deg_cokernel,deg_eq_zero Y,subdeg_image_eq_zero,sub_zero])
instance (f:X ⟶ Y):Neutral (image f):=
 neutral_of_mono (image.ι f) (deg_nonneg_of_epi (factorThruImage f))
lemma epi_generic_iff (f:X ⟶ Y):Epi (A.η.map f) ↔ Epi f:=by
 rw [← Subobject.image_eq_top_iff, ← Subobject.image_eq_top_iff, ← liftCut_image,
  ← top_le_iff, ← top_le_iff,(saturated_image f).le_iff,liftCut_top]
lemma Rational.cutDeg_push_of_mono (f:X ⟶ Y) [Mono f] {U:Cut X} (hu:Rational U):
  cutDeg (pushCut f U)=cutDeg U:=
 hu.cutDeg_push_mono f (saturated_image f)
omit [Neutral Y] in
theorem subdeg_le_push (f : X ⟶ Y) (S : Subobject X) : subdeg S ≤ subdeg (S.push f) := by
 rw [subdeg_push]
 exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (subdeg_nonpos _))
theorem subdeg_le_pull (f : X ⟶ Y) (T : Subobject Y) : subdeg T ≤ subdeg (T.pull f) :=
 calc
  _=subdeg (⊤:Subobject X)+subdeg T:=by rw [subdeg_top,deg_eq_zero,zero_add]
  _=subdeg (Subobject.push f ⊤⊔T)+subdeg (T.pull f):=by
   rw [← subdeg_exchange f,top_inf_eq]
  _≤_:=add_le_of_nonpos_left (subdeg_nonpos _)
end Objects
lemma Rational.cutDeg_le_push [Neutral X] (f:X ⟶ Y) {U:Cut X} (hu:Rational U):
  cutDeg U≤cutDeg (pushCut f U):=
 (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (cutDeg_nonpos _))).trans
  (hu.cutDeg_push_ge f)
lemma Rational.cutDeg_le_pull [Neutral X] [Neutral Y] (f:X ⟶ Y)
  {V:Cut Y} (hv:Rational V):cutDeg V≤cutDeg (pullCut f V):=by
 rw [← subdeg_sat, ← subdeg_sat (pullCut _ _),hv.sat_pull]
 exact subdeg_le_pull _ _
@[simp] theorem clear_bot (X:A.C) [Bundle X]:Clear (⊥:Cut X):=
 ⟨rational_bot X,cutDeg_bot X⟩
@[simp] theorem clear_top (X:A.C) [Neutral X]:Clear (⊤:Cut X):=
 ⟨rational_top X,(cutDeg_top X).trans (deg_eq_zero X)⟩
variable [Neutral X] [Neutral Y]
variable {U V:Cut X}
lemma Clear.push (h:Clear U) (f:X ⟶ Y):Clear (pushCut f U):=
 clear_of_nonneg (h.rational.push f) (h.cutDeg_zero.ge.trans (h.rational.cutDeg_le_push f))
lemma Clear.pull (h:Clear U) (f:Y ⟶ X):Clear (pullCut f U):=
 clear_of_nonneg (h.rational.pull f) (h.cutDeg_zero.ge.trans (h.rational.cutDeg_le_pull f))
lemma Clear.sat_push (h:Clear U) (f:X ⟶ Y):
  sat (pushCut f U)=(sat U).push f:=
 (saturated_of_nonneg (h.cutDeg_zero.ge.trans (subdeg_le_push f (sat U)))).sat_eq
  (by rw [liftCut_push,h.rational.liftCut_sat])
lemma Clear.cutDeg_le_inf (hv:Clear V) (hu:Rational U):
  cutDeg U≤cutDeg (U⊓V):=by
 have h:=hu.supermodular hv.rational
 rw [hv.cutDeg_zero,add_zero] at h
 exact h.trans (add_le_of_nonpos_left (cutDeg_nonpos _))
lemma Clear.cutDeg_le_sup (hv:Clear V) (hu:Rational U):
  cutDeg U≤cutDeg (U⊔V):=by
 have h:=hu.supermodular hv.rational
 rw [hv.cutDeg_zero,add_zero] at h
 exact h.trans (add_le_of_nonpos_right (cutDeg_nonpos _))
lemma Clear.inf (hu:Clear U) (hv:Clear V):Clear (U⊓V):=
 clear_of_nonneg (hu.rational.inf hv.rational)
  (hu.cutDeg_zero.ge.trans (hv.cutDeg_le_inf hu.rational))
lemma Clear.sup (hu:Clear U) (hv:Clear V):Clear (U⊔V):=
 clear_of_nonneg (hu.rational.sup hv.rational)
  (hu.cutDeg_zero.ge.trans (hv.cutDeg_le_sup hu.rational))
lemma Clear.sat_sup (hu:Clear U) (hv:Clear V):
  sat (U⊔V)=sat U⊔sat V:=by
 have hs:Saturated (sat U⊔sat V):=
  (hu.rational.supermodular_le_iff hv.rational).mp (by
   rw [(hu.sup hv).cutDeg_zero,(hu.inf hv).cutDeg_zero,hu.cutDeg_zero,hv.cutDeg_zero])
 exact hs.sat_eq (by rw [liftCut_sup,hu.rational.liftCut_sat,hv.rational.liftCut_sat])
lemma isClosed_clear (X:A.C) [Neutral X]:
  IsClosed {U:Cut X | Clear U}:=by
 have e (U:Cut X):Clear U ↔ Rational U∧0≤cutDeg U:=
  ⟨fun h => ⟨h.rational,h.cutDeg_zero.ge⟩,fun h => clear_of_nonneg h.1 h.2⟩
 simp_rw [e]
 exact isClosed_cutDeg _ _
lemma clear_of_tendsto {ι:Type*} {l:Filter ι} [l.NeBot] {P:ι → Cut X}
  (hp:Filter.Tendsto P l (nhds U)) (h : ∀ᶠ i in l,Clear (P i)):Clear U:=
 (isClosed_clear X).mem_of_tendsto hp h
lemma clear_finset_inf {ι:Type*} {s:Finset ι} {P:ι → Cut X}
  (h : ∀ i∈s,Clear (P i)):Clear (s.inf P):=
 Finset.inf_induction (clear_top X) (fun _ h₁ _ h₂ => h₁.inf h₂) h
lemma clear_sInf {s:Set (Cut X)} (h : ∀ U∈s,Clear U):
  Clear (sInf s):=by
 classical
 have e:sInf s = ⨅ U:s,(U:Cut X):=by rw [sInf_eq_iInf,iInf_subtype]
 rw [e]
 exact clear_of_tendsto (tendsto_finset_inf _)
  (Filter.Eventually.of_forall fun _ => clear_finset_inf fun U _ => h _ U.2)
lemma clear_iInf {ι:Sort*} {P:ι → Cut X} (h : ∀ i,Clear (P i)):
  Clear (⨅ i,P i):=by
 rw [← sInf_range]
 apply clear_sInf
 rintro _ ⟨i,rfl⟩
 exact h i
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject
universe u
variable {A:Arith.{u}} {X Y Z:A.C}
open Functor.LaxMonoidal
lemma tensorCut_eq_push (U:Cut X) (V:Cut Y):
  (tensorCut U V)=(U.tensor V).push (μ A.η X Y):=
 Subobject.image_comp _ _
lemma tensorCut_mono {U U':Cut X} {V V':Cut Y}
  (hu:U≤U') (hv:V≤V'):(tensorCut U V)≤(tensorCut U' V'):=by
 simpa only [tensorCut_eq_push] using
  Subobject.push_mono (μ A.η X Y) (Subobject.tensor_mono hu hv)
@[simp] theorem size_tensorCut (U:Cut X) (V:Cut Y):
  size ((tensorCut U V))=size U*size V:=by
 rw [tensorCut,imageSubobject_mono,size_mk]
 exact len_tensor _ _
@[simp] theorem tensorCut_bot (U:Cut X) (Y:A.C):(tensorCut U (⊥:Cut Y))=⊥:=by
 rw [tensorCut_eq_push,Subobject.tensor_bot,Subobject.push_bot]
@[simp] theorem bot_tensorCut (X:A.C) (V:Cut Y):(tensorCut (⊥:Cut X) V)=⊥:=by
 rw [tensorCut_eq_push,Subobject.bot_tensor,Subobject.push_bot]
@[simp] theorem tensorCut_top_top (X Y:A.C):(tensorCut (⊤:Cut X) (⊤:Cut Y))=⊤:=by
 rw [tensorCut_eq_push,Subobject.tensor_top_top,Subobject.push_top,
   Subobject.image_eq_top_iff]
 infer_instance
lemma tensorCut_inf_inf (U U':Cut X) (V V':Cut Y):
  (tensorCut (U⊓U') (V⊓V'))=(tensorCut U V)⊓(tensorCut U' V'):=by
 simp only [tensorCut_eq_push,Subobject.tensor_inf_inf,Subobject.push_inf]
lemma tensorCut_eq_inf (U:Cut X) (V:Cut Y):
  (tensorCut U V)=(tensorCut U ⊤)⊓(tensorCut ⊤ V):=by
 rw [← tensorCut_inf_inf,inf_top_eq,top_inf_eq]
lemma tensorCut_inf (U:Cut X) (V V':Cut Y):
  (tensorCut U (V⊓V'))=(tensorCut U V)⊓(tensorCut U V'):=by
 rw [← tensorCut_inf_inf,inf_idem]
lemma inf_tensorCut (U U':Cut X) (V:Cut Y):
  (tensorCut (U⊓U') V)=(tensorCut U V)⊓(tensorCut U' V):=by
 rw [← tensorCut_inf_inf,inf_idem]
lemma tensorCut_sup (U:Cut X) (V V':Cut Y):
  (tensorCut U (V⊔V'))=(tensorCut U V)⊔(tensorCut U V'):=by
 simp only [tensorCut_eq_push,Subobject.tensor_sup,Subobject.push_sup]
lemma sup_tensorCut (U U':Cut X) (V:Cut Y):
  (tensorCut (U⊔U') V)=(tensorCut U V)⊔(tensorCut U' V):=by
 simp only [tensorCut_eq_push,Subobject.sup_tensor,Subobject.push_sup]
lemma liftCut_tensor (S:Subobject X) (T:Subobject Y):
  liftCut (S.tensor T)=(tensorCut (liftCut S) (liftCut T)):=
 (S.fmap_tensor A.η T).trans (tensorCut_eq_push _ _).symm
lemma Rational.tensor {U:Cut X} {V:Cut Y} (hu:Rational U) (hv:Rational V):
  Rational ((tensorCut U V)):=by
 obtain ⟨S,rfl⟩:=hu; obtain ⟨T,rfl⟩:=hv
 exact ⟨_,liftCut_tensor S T⟩
variable {X' Y':A.C}
lemma pushCut_tensor (f:X ⟶ X') (g:Y ⟶ Y') (U:Cut X) (V:Cut Y):
  pushCut (f ⊗ₘ g) ((tensorCut U V))=(tensorCut (pushCut f U) (pushCut g V)):=by
 rw [tensorCut_eq_push,tensorCut_eq_push,pushCut, ← Subobject.push_comp,
  ← μ_natural,Subobject.push_comp,Subobject.push_tensor]
lemma pushCut_whiskerRight (f:X ⟶ X') (U:Cut X) (V:Cut Y):
  pushCut (f ▷ Y) ((tensorCut U V))=(tensorCut (pushCut f U) V):=by
 rw [← tensorHom_id,pushCut_tensor,pushCut_id]
lemma pushCut_whiskerLeft (g:Y ⟶ Y') (U:Cut X) (V:Cut Y):
  pushCut (X ◁ g) ((tensorCut U V))=(tensorCut U (pushCut g V)):=by
 rw [← id_tensorHom,pushCut_tensor,pushCut_id]
lemma pushCut_braiding (U:Cut X) (V:Cut Y):
  pushCut (β_ X Y).hom ((tensorCut U V))=(tensorCut V U):=by
 rw [tensorCut_eq_push,tensorCut_eq_push,pushCut, ← Subobject.push_comp,
  Functor.Braided.braided,Subobject.push_comp,Subobject.push_tensor_braiding]
lemma pushCut_associator (U:Cut X) (V:Cut Y) (W:Cut Z):
  pushCut (α_ X Y Z).hom ((tensorCut (((tensorCut U V))) W))=(tensorCut U (((tensorCut V W)))):=by
 simp only [tensorCut_eq_push]
 rw [pushCut, ← Subobject.push_tensor_whiskerRight, ← Subobject.push_comp,
   ← Subobject.push_comp,associativity,Subobject.push_comp,
   Subobject.push_tensor_associator,Subobject.push_comp,
   Subobject.push_tensor_whiskerLeft]
private lemma ε_push_top:Subobject.push (ε A.η) ⊤=⊤:=by
 rw [Subobject.push_top,Subobject.image_eq_top_iff]; infer_instance
lemma pushCut_leftUnitor (U:Cut X):
  pushCut (λ_ X).hom ((tensorCut ⊤ U))=U:=by
 rw [tensorCut_eq_push, ← ε_push_top, ← Subobject.push_tensor_whiskerRight,pushCut,
  ← Subobject.push_comp, ← Subobject.push_comp, ← left_unitality]
 exact Subobject.push_top_tensor_leftUnitor U
lemma pushCut_rightUnitor (U:Cut X):
  pushCut (ρ_ X).hom ((tensorCut U ⊤))=U:=by
 rw [tensorCut_eq_push, ← ε_push_top, ← Subobject.push_tensor_whiskerLeft,pushCut,
  ← Subobject.push_comp, ← Subobject.push_comp, ← right_unitality]
 exact Subobject.push_tensor_top_rightUnitor U
private lemma pull_eq {e:X ≅ Y} {U:Cut X} {V:Cut Y}
  (h:pushCut e.hom U=V):pullCut e.hom V=U:=by
 rw [← h,pullCut_pushCut_of_mono]
private lemma inv_push_eq {e:X ≅ Y} {U:Cut X} {V:Cut Y}
  (h:pushCut e.hom U=V):pushCut e.inv V=U:=
 (pullCut_iso _ _).symm.trans (pull_eq h)
lemma pullCut_braiding (U:Cut X) (V:Cut Y):
  pullCut (β_ X Y).hom ((tensorCut V U))=(tensorCut U V):=
 pull_eq (pushCut_braiding U V)
lemma pushCut_associator_inv (U:Cut X) (V:Cut Y) (W:Cut Z):
  pushCut (α_ X Y Z).inv ((tensorCut U (tensorCut V W)))=(tensorCut (((tensorCut U V))) W):=
 inv_push_eq (pushCut_associator U V W)
lemma pullCut_tensor_bot (f:X ⟶ X') (g:Y ⟶ Y'):
  pullCut (f ⊗ₘ g) ⊥ =
   (tensorCut (pullCut f ⊥) ⊤)⊔(tensorCut ⊤ (pullCut g ⊥)):=by
 rw [tensorCut_eq_push,tensorCut_eq_push, ← Subobject.push_sup]
 apply Subobject.pull_injective (μ A.η X Y)
 rw [Subobject.pull_push_of_mono,pullCut, ← Subobject.pull_comp, ← μ_natural,
   Subobject.pull_comp,Subobject.pull_bot,
   Subobject.kernel_eq_bot_iff.mpr inferInstance,Subobject.pull_bot,
   Subobject.kernel_tensor]
 rw [pullCut,pullCut,Subobject.pull_bot,Subobject.pull_bot]
lemma pullCut_tensor (f:X ⟶ X') (g:Y ⟶ Y') (U:Cut X') (V:Cut Y'):
  pullCut (f ⊗ₘ g) ((tensorCut U V)) =
   pullCut (f ⊗ₘ g) ⊥⊔(tensorCut (pullCut f U) (pullCut g V)):=by
 rw [← pullCut_pushCut,pushCut_tensor,pushCut_pullCut,pushCut_pullCut,
   tensorCut_inf_inf, ← pushCut_tensor,tensorCut_top_top, ← pushCut_pullCut,
   pullCut_pushCut,sup_eq_right.mpr (pullCut_mono _ bot_le)]
lemma mono_tensor_generic (f:X ⟶ X') (g:Y ⟶ Y')
  [Mono (A.η.map f)] [Mono (A.η.map g)]:
  Mono (A.η.map (f ⊗ₘ g)):=by
 rw [← Subobject.kernel_eq_bot_iff, ← Subobject.pull_bot]
 change pullCut _ ⊥=⊥
 rw [pullCut_tensor_bot,pullCut_bot_of_mono f,pullCut_bot_of_mono g,
  tensorCut_bot _ Y,bot_tensorCut,sup_bot_eq]
lemma pullCut_tensor_mono (f:X ⟶ X') (g:Y ⟶ Y')
  [Mono (A.η.map f)] [Mono (A.η.map g)] (U:Cut X') (V:Cut Y'):
  pullCut (f ⊗ₘ g) ((tensorCut U V))=(tensorCut (pullCut f U) (pullCut g V)):=by
 have:=mono_tensor_generic f g
 rw [pullCut_tensor,pullCut_bot_of_mono,bot_sup_eq]
lemma pullCut_whiskerRight (f:X ⟶ X') (U:Cut X') (Y:A.C):
  pullCut (f ▷ Y) ((tensorCut U ⊤))=(tensorCut (pullCut f U) ⊤):=by
 rw [← tensorHom_id,pullCut_tensor,pullCut_tensor_bot,pullCut_id,
   tensorCut_bot,sup_bot_eq,pullCut_id]
 exact sup_eq_right.mpr (tensorCut_mono (pullCut_mono f bot_le) le_rfl)
lemma pullCut_whiskerLeft (X:A.C) (g:Y ⟶ Y') (V:Cut Y'):
  pullCut (X ◁ g) ((tensorCut ⊤ V))=(tensorCut ⊤ (pullCut g V)):=by
 rw [← id_tensorHom,pullCut_tensor,pullCut_tensor_bot,pullCut_id,
   bot_tensorCut,bot_sup_eq,pullCut_id]
 exact sup_eq_right.mpr (tensorCut_mono le_rfl (pullCut_mono g bot_le))
lemma pullCut_whiskerRight_mono (f:X ⟶ X') [Mono (A.η.map f)]
  (U:Cut X') (V:Cut Y):
  pullCut (f ▷ Y) ((tensorCut U V))=(tensorCut (pullCut f U) V):=by
 rw [← tensorHom_id,pullCut_tensor_mono,pullCut_id]
lemma dirDist_tensorCut_left (U:Cut X) (V V':Cut Y):
  dirDist ((tensorCut U V)) ((tensorCut U V'))=size U*dirDist V V':=by
 rw [dirDist, ← tensorCut_inf,size_tensorCut,size_tensorCut,dirDist,mul_sub]
lemma dirDist_tensorCut_right (U U':Cut X) (V:Cut Y):
  dirDist ((tensorCut U V)) ((tensorCut U' V))=dirDist U U'*size V:=by
 rw [dirDist, ← inf_tensorCut,size_tensorCut,size_tensorCut,dirDist,sub_mul]
lemma dist_tensorCut_left (U:Cut X) (V V':Cut Y):
  dist ((tensorCut U V)) ((tensorCut U V'))=size U*dist V V':=by
 rw [dist_eq_dirDist_add,dirDist_tensorCut_left,dirDist_tensorCut_left,
  dist_eq_dirDist_add,mul_add]
lemma dist_tensorCut_right (U U':Cut X) (V:Cut Y):
  dist ((tensorCut U V)) ((tensorCut U' V))=dist U U'*size V:=by
 rw [dist_eq_dirDist_add,dirDist_tensorCut_right,dirDist_tensorCut_right,
  dist_eq_dirDist_add,add_mul]
lemma lipschitz_tensorCut_left (U:Cut X) (Y:A.C):
  LipschitzWith ⟨size U,size_nonneg _⟩ (fun V:Cut Y => (tensorCut U V)):=
 .of_dist_le_mul (fun _ _ => (dist_tensorCut_left ..).le)
lemma lipschitz_tensorCut_right (X:A.C) (V:Cut Y):
  LipschitzWith ⟨size V,size_nonneg _⟩ (fun U:Cut X => (tensorCut U V)):=
 .of_dist_le_mul (fun U U' => by rw [mul_comm,dist_tensorCut_right]; exact le_rfl)
lemma lipschitz_tensorCut (X Y:A.C):
  LipschitzWith (⟨mass Y,mass_nonneg _⟩+⟨mass X,mass_nonneg _⟩)
   (fun p:Cut X×Cut Y => (tensorCut p.1 p.2)):=
 .uncurry (f:=tensorCut)
  (fun V => (lipschitz_tensorCut_right X V).weaken (size_cut_le _))
  (fun U => (lipschitz_tensorCut_left U Y).weaken (size_cut_le _))
lemma continuous_tensorCut:
  Continuous (fun p:Cut X×Cut Y => (tensorCut p.1 p.2)):=
 (lipschitz_tensorCut X Y).continuous
section Joins
variable {L M:Type*} [CompleteLattice L] [TopologicalSpace L]
 [CompleteLattice M] [TopologicalSpace M] [OrderClosedTopology M]
 {f:L → M} {ι:Sort*}
lemma map_iSup_of_sup_of_continuous [SupConvergenceClass L] [Nonempty ι]
  (hs : ∀ x y,f (x⊔y)=f x⊔f y) (hc:Continuous f) (g:ι → L):
  f (⨆ i,g i) = ⨆ i,f (g i):=by
 let s:={x | f x ≤ ⨆ i,f (g i)}
 have hm:Monotone f:=by
  intro x y h
  rw [← sup_eq_right, ← hs,sup_eq_right.mpr h]
 have hd:Directed (· ≤ ·) (fun x:s => (x:L)):=by
  intro x y
  refine ⟨⟨x.1⊔y.1, ?_⟩,le_sup_left,le_sup_right⟩
  exact (hs _ _).le.trans (sup_le x.2 y.2)
 have hx (i:ι):g i∈s:=le_iSup (fun j => f (g j)) i
 have:Nonempty s:=⟨⟨_,hx (Classical.arbitrary ι)⟩⟩
 apply le_antisymm _ hm.le_map_iSup
 calc
  _≤f (⨆ x:s,(x:L)):=
   hm (iSup_le fun i => le_iSup (fun x:s => (x:L)) ⟨_,hx i⟩)
  _ = ⨆ x:s,f x:=BSD.SharedCat.map_iSup_directed hm hc hd
  _≤_:=iSup_le fun x => x.2
lemma map_iInf_of_inf_of_continuous [InfConvergenceClass L] [Nonempty ι]
  (hs : ∀ x y,f (x⊓y)=f x⊓f y) (hc:Continuous f) (g:ι → L):
  f (⨅ i,g i) = ⨅ i,f (g i):=
 map_iSup_of_sup_of_continuous (L:=Lᵒᵈ) (M:=Mᵒᵈ) hs hc g
lemma tensorCut_iSup (U:Cut X) (V:ι → Cut Y):
  (tensorCut U (⨆ i,V i)) = ⨆ i,(tensorCut U (V i)):=by
 cases isEmpty_or_nonempty ι
 · simp
 exact map_iSup_of_sup_of_continuous (tensorCut_sup U)
  (lipschitz_tensorCut_left U Y).continuous V
lemma iSup_tensorCut (U:ι → Cut X) (V:Cut Y):
  (tensorCut (⨆ i,U i) V) = ⨆ i,(tensorCut (U i) V):=by
 cases isEmpty_or_nonempty ι
 · simp
 exact map_iSup_of_sup_of_continuous (fun x y => sup_tensorCut x y V)
  (lipschitz_tensorCut_right X V).continuous U
end Joins
end CurveBSD.BSD.P2.H
end
namespace CurveBSD.BSD.Common.Br
open Function
open scoped Classical in
def invariant (F:Type) [NontriviallyNormedField F]:Br F →+ QModZ:=
 if _:LocalFld F then (localInv F).toAddMonoidHom
 else Classical.epsilon (fun f:Br F →+ QModZ => Injective f)
lemma invariant_local (F:Type) [NontriviallyNormedField F] [LocalFld F]:
  invariant F=(localInv F).toAddMonoidHom:=by
 unfold invariant
 rw [dite_eq_left (inferInstance:LocalFld F)]
variable {K:Type} [Field K] [NumberField K] [Places K] (v:IPlace K)
private lemma trivial (F:Type) [Field F] [CharZero F] [Subsingleton (GalAbs F)]:
  Subsingleton (Br F):=
 (unitsRep F).subsingleton_H_of_subsingleton (by decide)
private lemma gal_trivial (F:Type) [Field F] [IsAlgClosed F]:
  Subsingleton (GalAbs F):=by
 constructor
 intro σ τ
 ext x
 let i:AlgebraicClosure F →ₐ[F] F:=IsAlgClosed.lift
 obtain ⟨x,rfl⟩ : ∃ y,algebraMap F _ y=x:=
  ⟨i x,i.injective (i.commutes _)⟩
 rw [AlgEquiv.commutes,AlgEquiv.commutes]
private lemma norm_real (hv:v.IsReal) (x:AlgebraicClosure v.Completion):
  algebraMap v.Completion _ (Algebra.norm v.Completion x)=x*v.localConj x:=by
 classical
 have h:(1:GalAbs v.Completion)≠v.localConj:=
  fun e => v.localConj_eq_one_iff.mp e.symm hv
 rw [Algebra.norm_eq_prod_automorphisms]
 exact Fintype.prod_eq_mul 1 v.localConj h fun g hg =>
  False.elim (hg.2 ((v.local_eq_or g).resolve_left hg.1))
private lemma not_norm_real (hv:v.IsReal) (x:AlgebraicClosure v.Completion):
  Algebra.norm v.Completion x ≠ -1:=by
 intro h
 have he:=norm_real v hv x
 rw [h,map_neg,map_one] at he
 have h':=congrArg v.toComplex he
 rw [map_neg,map_one,map_mul,v.localConj_spec hv] at h'
 have hh:=congrArg Complex.re (h'.trans (Complex.mul_conj _))
 rw [Complex.neg_re,Complex.one_re,Complex.ofReal_re] at hh
 exact (show (-1:ℝ)<0 by norm_num).not_ge (hh ▸ Complex.normSq_nonneg _)
private lemma sign_norm (hv:v.IsReal) (x:v.Completionˣ):
  ∃ y:(AlgebraicClosure v.Completion)ˣ,
   Units.map (Algebra.norm v.Completion) y=x ∨
   Units.map (Algebra.norm v.Completion) y=(-1)*x:=by
 obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq
  (algebraMap v.Completion (AlgebraicClosure v.Completion) x) (by decide:0<2)
 have h0:z≠0:=by
  rintro rfl
  rw [sq,zero_mul] at hz
  exact (Units.map (algebraMap v.Completion (AlgebraicClosure v.Completion)).toMonoidHom x).ne_zero hz.symm
 have h:(Algebra.norm v.Completion z)^2=(x:v.Completion)^2:=by
  rw [← map_pow,hz,Algebra.norm_algebraMap,
   ← IsGalois.card_aut_eq_finrank,v.card_two hv]
 refine ⟨Units.mk0 z h0, ?_⟩
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
 · exact .inl (Units.ext e)
 · exact .inr (Units.ext (e.trans (neg_one_mul _).symm))
private lemma real_case (hv:v.IsReal)
  (χ:Char v.Completion) (hχ:χ.hom≠1):
  χ.val v.localConj≠0 ∧
  χ.symbol (-1)≠0 ∧ ∀ b,b=0∨b=χ.symbol (-1):=by
 have hn:χ.val v.localConj≠0:=by
  intro h
  apply hχ
  ext g
  rcases v.local_eq_or g with rfl|rfl
  · exact map_one χ.hom
  · exact h
 let E:=AlgebraicClosure v.Completion
 let i:=GalAbs.lift v.Completion E
 have:Subsingleton (GalAbs E):=gal_trivial _
 have he:(GalAbs.restrict i).range=χ.hom.ker:=by
  ext g
  constructor
  · rintro ⟨u,rfl⟩
    rw [Subsingleton.elim u 1,map_one]
    exact χ.hom.ker.one_mem
  · intro hg
    rcases v.local_eq_or g with rfl|rfl
    · exact ⟨1,map_one _⟩
    · exact (hn hg).elim
 refine ⟨hn, ?_, ?_⟩
 · intro h
   obtain ⟨y,hy⟩:=(χ.symbol_eq_zero_iff_norm i he _).mp h
   exact not_norm_real v hv y (congrArg Units.val hy)
 · intro b
   have:=trivial E
   obtain ⟨x,rfl⟩:=(χ.res_eq_zero_iff_symbol i he b).mp (Subsingleton.elim ..)
   obtain ⟨y,hy|hy⟩:=sign_norm v hv x
   · exact .inl ((χ.symbol_eq_zero_iff_norm i he _).mpr ⟨y,hy⟩)
   · right
     apply add_left_cancel (a:=χ.symbol (-1))
     have hsq:(-1:v.Completionˣ) * -1=1:=Units.ext (by
      change (-1:v.Completion) * -1=1; simp)
     rw [← χ.symbol_mul, ← χ.symbol_mul,hsq,χ.symbol_one]
     exact (χ.symbol_eq_zero_iff_norm i he _).mpr ⟨y,hy⟩
private lemma real_char (hv:v.IsReal) : ∃ χ:Char v.Completion,χ.hom≠1:=by
 obtain ⟨a⟩:=exists_cyclicAux (K:=K) ∅ (by decide:0<1)
 exact ⟨Char.restrict ⟨a.char,a.open_ker⟩ v.prolong,
  a.char_real v (v.localDegree_eq_one_iff.mpr hv)⟩
private lemma real_invariant (hv:v.IsReal):
  Injective (invariant v.Completion) ∧
   ∀ t,(∃ b,invariant v.Completion b=t) ↔ 2•t=0:=by
 obtain ⟨χ,hχ⟩:=real_char v hv
 obtain ⟨-,hn,h⟩:=real_case v hv χ hχ
 have hi:Injective (invariant v.Completion):=by
  unfold invariant
  split
  · exact (localInv _).injective
  · refine Classical.epsilon_spec (show ∃ f:Br v.Completion →+ QModZ,Injective f from ?_)
    have hex : ∃ f:QModZ.Dual (Br v.Completion),f (χ.symbol (-1))≠0:=by
     by_contra! hno
     exact hn (QModZ.eq_zero hno)
    obtain ⟨f,hf⟩:=hex
    exact ⟨f,(injective_iff_map_eq_zero _).mpr fun b hb =>
     (h b).resolve_right (fun e => hf (e ▸ hb))⟩
 refine ⟨hi,fun t => ?_⟩
 have hc:Nat.card (Br v.Completion)=2:=
  Nat.card_eq_two_iff.mpr ⟨_,_,hn.symm,Set.eq_univ_of_forall h⟩
 have hc':=(Nat.card_congr (AddMonoidHom.ofInjective hi).symm.toEquiv).trans hc
 have:Finite (invariant v.Completion).range:=
  Nat.finite_of_card_ne_zero (by rw [hc']; decide)
 change t∈(invariant v.Completion).range ↔ _
 rw [eq_torsion (invariant v.Completion).range,hc',QModZ.mem_torsion]
lemma invariant_arch:
  Injective (invariant v.Completion) ∧
   ∀ t,(∃ b,invariant v.Completion b=t) ↔
    (if v.localDegree=1 then 2•t=0 else t=0):=by
 by_cases h:v.localDegree=1
 · simp only [ite_eq_left h]
   exact real_invariant v (v.localDegree_eq_one_iff.mp h)
 · simp only [ite_eq_right h]
   have:=v.subsingleton_gal (v.localDegree_eq_one_iff.not.mp h)
   have:=trivial v.Completion
   exact ⟨fun _ _ _ => Subsingleton.elim .., fun t =>
    ⟨by rintro ⟨b,rfl⟩; rw [Subsingleton.elim b 0,map_zero],
     by rintro rfl; exact ⟨0,map_zero _⟩⟩⟩
lemma invariant_injective (v:Place K):Injective (invariant v.Completion):=by
 cases v with
 | finite v =>
   change Injective (invariant v.Completion)
   rw [invariant_local]
   exact (localInv _).injective
 | infinite v => exact (invariant_arch v).1
private lemma invariant_real_sign (hv:v.IsReal) (χ:Char v.Completion)
  (hχ:χ.hom≠1)
  (t:QModZ) (ht:2•t=0) (hne:t≠0):
  t=invariant v.Completion (χ.symbol (-1)):=by
 obtain ⟨b,rfl⟩:=((real_invariant v hv).2 _).mpr ht
 rcases (real_case v hv χ hχ).2.2 b with rfl|rfl
 · exact (hne (map_zero _)).elim
 · rfl
lemma represent_arch (χ:Char v.Completion)
  (f:v.Completionˣ →* Multiplicative QModZ)
  (hχ:v.localDegree=1 → χ.hom≠1)
  (hf:v.localDegree=1 → f (-1)≠1)
  (b:Br v.Completion):
  ∃ x,χ.symbol x=b∧(f x).toAdd=invariant v.Completion b:=by
 by_cases hb:b=0
 · exact ⟨1,by rw [hb,χ.symbol_one],by rw [hb,map_zero,map_one]; rfl⟩
 have hv:v.IsReal:=by
  by_contra h
  have:=v.subsingleton_gal h
  have:=trivial v.Completion
  exact hb (Subsingleton.elim ..)
 have h:=v.localDegree_eq_one_iff.mpr hv
 obtain rfl:=((real_case v hv χ (hχ h)).2.2 b).resolve_left hb
 refine ⟨_,rfl,invariant_real_sign v hv χ (hχ h) _ ?_ (hf h)⟩
 change f (-1)^2=1
 rw [← map_pow]
 simp
private lemma invariant_symbol_arch (χ:Char v.Completion):
  invariant v.Completion (χ.symbol (-1))=χ.val v.localConj ∧
  ∀ t:QModZ,(∃ x,invariant v.Completion (χ.symbol x)=t) ↔ ∃ g,χ.val g=t:=by
 by_cases hχ:χ.hom=1
 · have hz (g):χ.val g=0:=by unfold Char.val; rw [hχ]; rfl
   simp [χ.symbol_trivial hz,hz]
 have hv:v.IsReal:=by
  by_contra h
  have:=v.subsingleton_gal h
  exact hχ (DFunLike.ext _ _ fun g => by rw [Subsingleton.elim g 1,map_one,map_one])
 obtain ⟨hne,-,he⟩:=real_case v hv χ hχ
 have ht:2•χ.val v.localConj=0:=by
  change χ.hom v.localConj^2=1
  rw [← map_pow,v.localConj_sq,map_one]
 have h:=invariant_real_sign v hv χ hχ _ ht hne
 refine ⟨h.symm,fun t => ?_⟩
 constructor
 · rintro ⟨x,rfl⟩
   rcases he (χ.symbol x) with hx|hx
   · exact ⟨1,by rw [hx,map_zero,χ.val_one]⟩
   · exact ⟨_,by rw [h,hx]⟩
 · rintro ⟨g,rfl⟩
   rcases v.local_eq_or g with rfl|rfl
   · exact ⟨1,by rw [χ.symbol_one,map_zero,χ.val_one]⟩
   · exact ⟨_,h.symm⟩
lemma invariant_symbol_range (v:Place K) (χ:Char v.Completion) (t:QModZ):
  (∃ x,invariant v.Completion (χ.symbol x)=t) ↔ ∃ g,χ.val g=t:=by
 cases v with
 | finite v =>
   change (∃ x,invariant v.Completion (χ.symbol x)=t) ↔ _
   rw [invariant_local]
   exact localInv_symbol_range χ t
 | infinite v => exact (invariant_symbol_arch v χ).2 t
end CurveBSD.BSD.Common.Br
end
section
section
noncomputable section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology MeasureTheory
variable {X:Type*} [Lattice X] [Shifted X]
variable {x y z w:X} {r s t:ℝ}
class FiniteArea (X:Type*) [Lattice X] [Shifted X]:Prop where
 integrable_gap : ∀ x y:X,IntegrableOn (fun t => gap y (shift t x)) (Ioi 0)
export FiniteArea (integrable_gap)
instance [MetricSpace X] [Loose X]:FiniteArea X:=⟨integrableOn_gap⟩
lemma antitone_gap (x y:X):Antitone fun t => gap y (shift t x):=
 fun _ _ h => gap_mono le_rfl (monotone_shift_left x h)
lemma lipschitz_gap (x y:X):
  LipschitzWith ⟨mass X,mass_nonneg⟩ (fun t => gap y (shift t x)):=by
 refine LipschitzWith.of_dist_le_mul ?_
 suffices h : ∀ s t, s ≤ t → dist (gap y (shift s x)) (gap y (shift t x)) ≤ mass X * dist s t by
  intro s t
  rcases le_total s t with l|l
  · exact h s t l
  · rw [dist_comm,dist_comm s]
    exact h t s l
 intro s t l
 obtain ⟨p,q⟩:=gap_shift_right_aux x y l
 rw [Real.dist_eq,abs_of_nonneg p,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l),
  mul_comm]
 exact q
lemma continuous_gap (x y:X):Continuous fun t => gap y (shift t x):=
 (lipschitz_gap x y).continuous
private lemma convex_of_mid (f:ℝ → ℝ) (hf:Continuous f)
  (hm : ∀ x y,x≤y → f ((x+y)/2)≤(f x+f y)/2):
  ConvexOn ℝ univ f:=by
 have h (x y:ℝ):f ((x+y)/2)≤(f x+f y)/2:=by
  rcases le_total x y with k|k
  · exact hm _ _ k
  · rw [add_comm x,add_comm (f x)]
    exact hm _ _ k
 refine ⟨convex_univ,fun x _ y _ a b ha hb e => ?_⟩
 rw [show a=1-b by linarith]
 refine CAT.interval_of_mid (s:={t | f ((1-t)*x+t*y)≤(1-t)*f x+t*f y})
  (isClosed_le (by fun_prop) (by fun_prop)) (by simp) (by simp) ?_ ⟨hb,by linarith⟩
 simp only [Set.mem_ofPred_eq]
 intro r hr s hs
 rw [show (1-(r+s)/2)*x+(r+s)/2*y=((1-r)*x+r*y+((1-s)*x+s*y))/2 by ring]
 exact (h _ _).trans (by linarith only [hr,hs])
lemma convex_gap (x y:X):
  ConvexOn ℝ univ (fun t => gap y (shift t x)):=by
 refine convex_of_mid _ (continuous_gap x y) ?_
 intro s t h
 have k:=gap_shift_decr x y (show s≤(s+t)/2 by linarith)
  (show 0≤(t-s)/2 by linarith)
 rw [show (s+t)/2+(t-s)/2=t by ring,show s+(t-s)/2=(s+t)/2 by ring] at k
 linarith only [k]
variable [FiniteArea X]
lemma tendsto_gap (x y:X):Tendsto (fun t => gap y (shift t x)) atTop (𝓝 0):=by
 rw [tendsto_order]
 refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (gap_nonneg ..), ?_⟩
 intro b hb
 obtain ⟨s,hs⟩ : ∃ s,gap y (shift s x)<b:=by
  by_contra! h
  have hi:IntegrableOn (fun _ => b) (Ioi (0:ℝ)):=
   (integrable_gap x y).mono' aestronglyMeasurable_const
    (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg hb.le]; exact h s)
  simp [integrableOn_const_iff,hb.ne'] at hi
 exact (eventually_ge_atTop s).mono fun t ht => (antitone_gap x y ht).trans_lt hs
private def Tail (x y:X) (f:ℝ → ℝ):=
 ∀ s t,(t-s) * - f s≤gap y (shift t x)-gap y (shift s x)
variable {f:ℝ → ℝ}
section
omit [FiniteArea X]
private lemma exists_tail (x y:X) : ∃ f,Tail x y f:=by
 let g:=fun t => gap y (shift t x)
 have hc:ConvexOn ℝ univ g:=convex_gap x y
 refine ⟨fun s => -derivWithin g (Iio s) s,fun s t => ?_⟩
 rw [neg_neg]
 change _≤g t-g s
 have hs:s∈interior (Set.univ:Set ℝ):=by simp
 rcases lt_trichotomy s t with k|rfl|k
 · rw [← le_div_iff₀' (sub_pos.mpr k), ← slope_def_field]
   exact (hc.leftDeriv_le_rightDeriv_of_mem_interior hs).trans
    (hc.rightDeriv_le_slope_of_mem_interior hs trivial k)
 · simp
 · have h:=hc.slope_le_leftDeriv_of_mem_interior trivial hs k
   rw [slope_def_field,div_le_iff₀ (sub_pos.mpr k)] at h
   linarith only [h]
private lemma Tail.anti (hf:Tail x y f):Antitone f:=by
 intro s t k
 rcases k.eq_or_lt with rfl|h
 · exact le_rfl
 apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
 linarith only [hf s t,hf t s]
private lemma Tail.lim (hf:Tail x y f) (t:ℝ) {l:Filter ℝ} [l.NeBot]
  {s v:ℝ} (hs:Tendsto id l (𝓝 s)) (hv:Tendsto f l (𝓝 v)):
  (t-s) * -v≤gap y (shift t x)-gap y (shift s x):=
 le_of_tendsto_of_tendsto' ((hs.const_sub t).mul hv.neg)
  (((continuous_gap x y).tendsto s |>.comp hs).const_sub _) (fun u => hf u t)
private lemma Tail.right (hf:Tail x y f):Tail x y f.rightLim:=
 fun s t => hf.lim t (tendsto_id.mono_left nhdsWithin_le_nhds) (hf.anti.tendsto_rightLim s)
private lemma Tail.left (hf:Tail x y f):Tail x y f.leftLim:=
 fun s t => hf.lim t (tendsto_id.mono_left nhdsWithin_le_nhds) (hf.anti.tendsto_leftLim s)
private lemma Tail.flip (hf:Tail x y f):Tail y x (fun s => mass X-f (-s)):=by
 intro s t
 have e (u:ℝ):=gap_sub_gap x (shift u y)
 simp only [gap_shift_left,vol_shift] at e
 linarith only [e s,e t,hf (-s) (-t)]
end
private lemma Tail.top (hf:Tail x y f):Tendsto f atTop (𝓝 0):=by
 have h:=(tendsto_gap x y).comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
 refine squeeze_zero (fun t => ?_) (fun t => ?_) h
 · have k:=antitone_gap x y (show t≤t+1 by linarith)
   linarith only [hf t (t+1),k]
 · change f t≤gap y (shift (t + -1) x)
   linarith only [hf t (t + -1),gap_nonneg y (shift t x)]
private lemma Tail.bot (hf:Tail x y f):Tendsto f atBot (𝓝 (mass X)):=by
 simpa [Function.comp_def] using
  (hf.flip.top.comp tendsto_neg_atBot_atTop).const_sub (mass X)
private structure Law_BX15714bb54b5d (x y:X) (μ:Measure ℝ):Prop where
 finite:IsFiniteMeasure μ
 total:μ.real univ=mass X
 int:Integrable (fun t => t) μ
 call (s:ℝ):(∫ t,(t-s)⁺ ∂μ)=gap y (shift s x)
 neg_call (s:ℝ):(∫ t,(-t-s)⁺ ∂μ)=gap x (shift s y)
private lemma exists_law (x y:X) : ∃ μ,Law_BX15714bb54b5d x y μ:=by
 obtain ⟨g,hg⟩:=exists_tail x y
 let f:=g.rightLim
 have hf:Tail x y f:=hg.right
 obtain ⟨μ,hfin,hmu,hge,hgt⟩:=P2.exists_law_of_tail hf.anti hf.top hf.bot
  hf.anti.tendsto_leftLim (fun s => by
   simpa only [show f.rightLim s=f s from rightLim_rightLim (hg.anti.tendsto_rightLim s)]
    using hf.anti.tendsto_rightLim s)
 have hl:=P2.integral_call_eq (μ:=μ) measurable_id'
  (fun s t => by
   change _ * -μ.real (Ici s)≤_
   rw [hge]
   exact hf.left s t)
  (tendsto_gap x y)
 have hr:=P2.integral_call_eq (μ:=μ) measurable_id'.neg
  (fun s t => by
   simp only [Pi.neg_apply]
   rw [show {v:ℝ | s ≤ -v}=(Ioi (-s))ᶜ by ext; simp; constructor <;> intro <;> linarith,
    measureReal_compl measurableSet_Ioi,hmu,hgt]
   exact hf.flip s t)
  (tendsto_gap y x)
 refine ⟨μ,hfin,hmu,?_,fun s => (hl s).2,fun s => (hr s).2⟩
 refine ((hl 0).1.sub (hr 0).1).congr ?_
 filter_upwards with t
 simp
def disp (x y:X):Measure ℝ:=(exists_law x y).choose
private lemma law_disp (x y:X):Law_BX15714bb54b5d x y (disp x y):=(exists_law x y).choose_spec
instance (x y:X):IsFiniteMeasure (disp x y):=(law_disp x y).finite
@[simp] lemma disp_real_univ (x y:X):(disp x y).real univ=mass X:=(law_disp x y).total
@[simp] lemma disp_univ (x y:X):disp x y univ=ENNReal.ofReal (mass X):=by
 rw [← disp_real_univ x y,ofReal_measureReal]
lemma disp_prob (h:mass X=1) (x y:X):IsProbabilityMeasure (disp x y):=⟨by simp [h]⟩
lemma disp_integrable (x y:X):Integrable (fun t => t) (disp x y):=(law_disp x y).int
lemma disp_call (x y:X) (s:ℝ):
  (∫ t,(t-s)⁺ ∂disp x y)=gap y (shift s x):=(law_disp x y).call s
lemma disp_neg_call (x y:X) (s:ℝ):
  (∫ t,(-t-s)⁺ ∂disp x y)=gap x (shift s y):=(law_disp x y).neg_call s
lemma disp_put (x y:X) (s:ℝ):
  (∫ t,(s-t)⁺ ∂disp x y)=gap (shift s x) y:=by
 simpa [gap_shift_left,sub_eq_add_neg,add_comm] using disp_neg_call x y (-s)
lemma disp_pos (x y:X):(∫ t,t⁺ ∂disp x y)=gap y x:=by
 simpa using disp_call x y 0
lemma disp_neg (x y:X):(∫ t,t⁻ ∂disp x y)=gap x y:=by
 simpa using disp_neg_call x y 0
lemma disp_mean (x y:X):(∫ t,t ∂disp x y)=vol y-vol x:=by
 rw [← gap_sub_gap, ← disp_pos, ← disp_neg,
  ← integral_sub (f:=fun t => t⁺) (g:=fun t => t⁻) (disp_integrable x y).pos_part (disp_integrable x y).neg_part]
 simp
lemma disp_eq {μ:Measure ℝ} [IsFiniteMeasure μ]
  (hi:Integrable (fun t => t) μ)
  (h : ∀ s:ℝ,(∫ t,(t-s)⁺ ∂μ)=gap y (shift s x)):
  disp x y=μ:=
 P2.ext_of_integral_call (disp_integrable ..) hi
  fun s => (disp_call x y s).trans (h s).symm
lemma disp_eq_map {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsFiniteMeasure μ]
  {f:α → ℝ} (hi:Integrable f μ)
  (h : ∀ s:ℝ,(∫ t,(f t-s)⁺ ∂μ)=gap y (shift s x)):
  disp x y=μ.map f:=
 disp_eq ((integrable_map_measure (by fun_prop) hi.aestronglyMeasurable.aemeasurable).mpr hi)
  fun s => by rw [integral_map hi.aestronglyMeasurable.aemeasurable (by fun_prop)]; exact h s
lemma disp_swap (x y:X):disp y x=(disp x y).map (fun t => -t):=
 disp_eq_map (disp_integrable x y).neg (disp_neg_call x y)
lemma disp_shift (x y:X) (r t:ℝ):
  disp (shift r x) (shift t y)=(disp x y).map (fun u => u+(t-r)):=by
 refine disp_eq_map ((disp_integrable x y).add (integrable_const _)) (fun s => ?_)
 rw [gap_shift_left,shift_shift,shift_shift, ← disp_call]
 refine integral_congr_ae (Eventually.of_forall fun u => ?_)
 dsimp
 congr 1
 ring
lemma disp_shift_left (x y:X) (r:ℝ):
  disp (shift r x) y=(disp x y).map (fun u => u-r):=by
 simpa [sub_eq_add_neg] using disp_shift x y r 0
lemma disp_shift_right (x y:X) (t:ℝ):
  disp x (shift t y)=(disp x y).map (fun u => u+t):=by
 simpa using disp_shift x y 0 t
@[simp] lemma disp_shift_shift (x y:X) (t:ℝ):
  disp (shift t x) (shift t y)=disp x y:=by
 simp [disp_shift]
end CurveBSD.BSD.H2
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology MeasureTheory
variable {X:Type*} [Lattice X] [Shifted X]
variable {x y z w:X} {r s t:ℝ}
private lemma tri (x:ℝ):(∫ s in Ioi (0:ℝ),(x-s)⁺)=x⁺ ^ 2/2:=by
 rw [← (P2.Layer.triangle_integral (posPart_nonneg x)).2]
 refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
 have:0<s:=hs
 simp only [posPart_def]
 grind
private lemma sq_aux {μ:Measure ℝ} [IsFiniteMeasure μ] {f g:ℝ → ℝ}
  (mf:Measurable f) (hi:Integrable f μ)
  (h : ∀ s,(∫ t,(f t-s)⁺ ∂μ)=g s)
  (hg:IntegrableOn g (Ioi 0)):
  Integrable (fun t => (f t)⁺ ^ 2) μ ∧
  (∫ t,(f t)⁺ ^ 2 ∂μ)=2 * ∫ s in Ioi (0:ℝ),g s:=by
 have k:Integrable (Function.uncurry fun s t => (f t-s)⁺)
   ((volume.restrict (Ioi 0)).prod μ):=by
  rw [integrable_prod_iff]
  · refine ⟨Eventually.of_forall fun s => P2.integrable_call hi s, ?_⟩
    simp_rw [Function.uncurry,Real.norm_of_nonneg (posPart_nonneg _),h]
    exact hg
  · change AEStronglyMeasurable (fun p:ℝ×ℝ => (f p.2-p.1)⁺) _
    fun_prop
 constructor
 · simpa [Function.uncurry,tri] using k.integral_prod_right.mul_const 2
 · have e:=integral_integral_swap k
   simp_rw [h,tri,integral_div] at e
   rw [e]; ring
section
variable [FiniteArea X]
lemma sq_pos_aux (x y:X):
  Integrable (fun t => t⁺ ^ 2) (disp x y) ∧
  (∫ t,t⁺ ^ 2 ∂disp x y)=area y x:=
 sq_aux measurable_id' (disp_integrable ..) (disp_call x y) (integrable_gap ..)
lemma sq_neg_aux (x y:X):
  Integrable (fun t => t⁻^2) (disp x y) ∧
  (∫ t,t⁻^2 ∂disp x y)=area x y:=
 sq_aux measurable_id'.neg (disp_integrable ..).neg (disp_neg_call x y) (integrable_gap ..)
lemma disp_sq_pos (x y:X):
  (∫ t,t⁺ ^ 2 ∂disp x y)=area y x:=(sq_pos_aux x y).2
lemma disp_sq_neg (x y:X):
  (∫ t,t⁻^2 ∂disp x y)=area x y:=(sq_neg_aux x y).2
lemma sq_split (t:ℝ):t^2=t⁻^2+t⁺ ^ 2:=by
 rcases le_total t 0 with h|h
 · simp [negPart_of_nonpos h,posPart_eq_zero.mpr h]
 · simp [h]
lemma disp_integrable_sq (x y:X):
  Integrable (fun t => t^2) (disp x y):=
 ((sq_neg_aux x y).1.add (sq_pos_aux x y).1).congr
  (Eventually.of_forall fun t => (sq_split t).symm)
lemma disp_memLp (x y:X):MemLp (fun t => t) 2 (disp x y):=
 (memLp_two_iff_integrable_sq (by fun_prop)).mpr (disp_integrable_sq ..)
lemma disp_sq_area (x y:X):
  (∫ t,t^2 ∂disp x y)=area x y+area y x:=by
 rw [← disp_sq_pos x y, ← disp_sq_neg, ← integral_add (sq_neg_aux ..).1 (sq_pos_aux ..).1]
 exact integral_congr_ae (Eventually.of_forall sq_split)
lemma disp_ae_upper_iff:
  (∀ᵐ t ∂disp x y, t ≤ s) ↔ gap y (shift s x) = 0 := by
 rw [← disp_call,integral_eq_zero_iff_of_nonneg_ae
  (Eventually.of_forall fun t => posPart_nonneg _) (P2.integrable_call (disp_integrable ..) s)]
 simp [EventuallyEq]
lemma disp_ae_lower_iff:
  (∀ᵐ t ∂disp x y,s≤t) ↔ gap (shift s x) y=0:=by
 rw [← disp_put,integral_eq_zero_iff_of_nonneg_ae (f:=fun t => (s-t)⁺)
  (Eventually.of_forall fun t => posPart_nonneg _)
  ((integrable_const s).sub (disp_integrable ..)).pos_part]
 simp [EventuallyEq]
lemma disp_ae_upper (h : y ≤ shift s x) : ∀ᵐ t ∂disp x y, t ≤ s :=
 disp_ae_upper_iff.mpr (gap_of_le h)
lemma disp_ae_lower (h:shift s x≤y) : ∀ᵐ t ∂disp x y,s≤t:=
 disp_ae_lower_iff.mpr (gap_of_le h)
lemma disp_ae_nonneg (h:x≤y) : ∀ᵐ t ∂disp x y,0≤t:=disp_ae_lower (by simpa)
lemma disp_inf_shift (x y:X) (r:ℝ):
  disp x (y⊓shift r x)=(disp x y).map (fun t => min t r):=by
 refine disp_eq_map ((disp_integrable ..).inf (integrable_const r)) (fun s => ?_)
 rcases le_total r s with h|h
 · rw [gap_of_le (inf_le_right.trans (monotone_shift_left x h))]
   exact integral_eq_zero_of_ae (Eventually.of_forall fun _ =>
    posPart_eq_zero.mpr (sub_nonpos.mpr (min_le_right _ _ |>.trans h)))
 calc
  _=gap y (shift s x)-gap y (shift r x):=by
   have hi (a:ℝ):Integrable (fun t => (t-a)⁺) (disp x y):=
    P2.integrable_call (disp_integrable ..) a
   rw [← disp_call, ← disp_call, ← integral_sub (hi _) (hi _)]
   refine integral_congr_ae (Eventually.of_forall fun t => ?_)
   simp only [posPart_def]; grind
  _=_:=by
   rw [gap_inf,gap_inf,gap_inf,inf_assoc,inf_eq_right.mpr (monotone_shift_left x h)]
   ring
lemma disp_sup_shift (x y:X) (r:ℝ):
  disp x (y⊔shift r x)=(disp x y).map (fun t => max t r):=by
 refine disp_eq_map ((disp_integrable ..).sup (integrable_const r)) (fun s => ?_)
 rcases le_total r s with h|h
 · rw [gap,sup_assoc,sup_eq_right.mpr (monotone_shift_left x h), ← gap, ← disp_call]
   refine integral_congr_ae (Eventually.of_forall fun t => ?_)
   simp only [posPart_def]; grind
 calc
  _=(∫ t,(t-r)⁺+(r-s) ∂disp x y):=by
   refine integral_congr_ae (Eventually.of_forall fun t => ?_)
   simp only [posPart_def]; grind
  _=_:=by
   rw [integral_add (f:=fun t => (t-r)⁺) (P2.integrable_call (disp_integrable ..) _)
    (integrable_const _),integral_const,disp_real_univ,smul_eq_mul,disp_call,
    gap,gap,sup_assoc,sup_eq_left.mpr (monotone_shift_left x h),vol_shift,vol_shift]
   ring
end
variable [MetricSpace X] [Loose X]
lemma near_iff_disp_sq:
  Near x y ↔ (∫ t,t^2 ∂disp x y)=dist x y^2:=by
 rw [near_iff_area_sum,disp_sq_area]
lemma Near.disp_sq (h:Near x y):
  (∫ t,t^2 ∂disp x y)=dist x y^2:=near_iff_disp_sq.mp h
variable [Zero X] [Based X]
@[simp] lemma disp_zero_mean (x:X):(∫ t,t ∂disp 0 x)=vol x:=by rw [disp_mean]; simp
lemma IsInd.disp_ae (h:IsInd x) : ∀ᵐ t ∂disp 0 x,t=0∨t=1:=by
 have e : ∫ t,t-t^2 ∂disp 0 x=0:=by
  rw [integral_sub (disp_integrable ..) (disp_integrable_sq ..),disp_zero_mean,
   (bound_ind h).near.disp_sq,h.dist_sq,sub_self]
 rw [integral_eq_zero_iff_of_nonneg_ae (f:=fun t => t-t^2) _
  ((disp_integrable ..).sub (disp_integrable_sq ..))] at e
 · filter_upwards [e] with t ht
   change t-t^2=0 at ht
   exact (mul_eq_zero.mp (show t*(t-1)=0 by linarith)).imp_right sub_eq_zero.mp
 · filter_upwards [disp_ae_nonneg h.nonneg,disp_ae_upper h.le] with t ht hu
   change 0≤t-t^2; nlinarith
lemma IsInd.vol_eq_tail (h:IsInd x) (hs:0<s) (hs':s≤1):
  vol x=(disp 0 x).real (Ici s):=by
 calc
  _ = ∫ t,(Ici s).indicator (fun _ => (1:ℝ)) t ∂disp 0 x:=by
   rw [← disp_zero_mean]
   refine integral_congr_ae (h.disp_ae.mono ?_)
   rintro _ (rfl|rfl)
   · exact (indicator_of_notMem (show (0:ℝ)∉Ici s from hs.not_ge) _).symm
   · exact (indicator_of_mem (mem_Ici.mpr hs') (fun _ => (1:ℝ))).symm
  _=_:=by rw [integral_indicator_const _ measurableSet_Ici,smul_eq_mul,mul_one]
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology MeasureTheory
variable {X:Type*} [Lattice X] [Shifted X] [FiniteArea X]
variable {x y z w:X} {r s t:ℝ}
lemma area_sort (x y z w:X):
  area (x⊓y) (z⊓w)+area (x⊔y) (z⊔w)≤area x z+area y w:=by
 unfold area
 rw [← mul_add, ← mul_add, ← integral_add (integrable_gap ..) (integrable_gap ..),
  ← integral_add (integrable_gap ..) (integrable_gap ..)]
 refine mul_le_mul_of_nonneg_left (integral_mono
  ((integrable_gap ..).add (integrable_gap ..))
  ((integrable_gap ..).add (integrable_gap ..)) (fun t => ?_)) (by norm_num)
 simp only [shift_inf,shift_sup]
 exact gap_sort ..
lemma gap_eq_zero_of_area (h:area x y=0):gap x y=0:=by
 rw [← disp_sq_pos y x,integral_eq_zero_iff_of_nonneg (f:=fun t:ℝ => t⁺ ^ 2)
  (fun _ => sq_nonneg _) (sq_pos_aux ..).1] at h
 rw [← disp_pos]
 refine integral_eq_zero_of_ae ?_
 filter_upwards [h] with t ht
 simpa using ht
lemma area_triangle (x y z:X) {a b:ℝ} (ha:0<a) (hb:0<b):
  area x z/(a+b)≤area x y/a+area y z/b:=by
 have hab:=add_pos ha hb
 have e (x y:X) {a:ℝ} (ha:0<a):
   area x y/a=2 * ∫ t in Ioi (0:ℝ),gap x (shift (a*t) y):=by
  rw [integral_comp_mul_left_Ioi (fun t => gap x (shift t y)) 0 ha,mul_zero,area,smul_eq_mul]
  ring
 have i (x y:X) {a:ℝ} (ha:0<a):
   IntegrableOn (fun t => gap x (shift (a*t) y)) (Ioi 0):=
  (integrableOn_Ioi_comp_mul_left_iff (fun t => gap x (shift t y)) 0 ha).mpr
   (by rw [mul_zero]; exact integrable_gap ..)
 rw [e _ _ hab,e _ _ ha,e _ _ hb,← mul_add,
  ← integral_add (i _ _ ha) (i _ _ hb)]
 refine mul_le_mul_of_nonneg_left (integral_mono (i _ _ hab)
  ((i _ _ ha).add (i _ _ hb)) (fun t => ?_)) (by norm_num)
 simp only [add_mul, ← shift_shift]
 rw [← gap_shift_shift (a*t) y]
 exact gap_triangle ..
lemma area_sum_shift (s:ℝ) (x y:X):
  area (shift s x) y+area y (shift s x) =
   area x y+area y x+2*s*(vol x-vol y)+s^2*mass X:=by
 rw [← disp_sq_area, ← disp_sq_area,disp_shift_left,integral_map (by fun_prop) (by fun_prop)]
 have hi:=disp_integrable_sq x y
 have hj:=(disp_integrable x y).const_mul (2*s)
 calc
  _ = ∫ t,t^2-(2*s)*t+s^2 ∂disp x y:=
   integral_congr_ae (Eventually.of_forall fun t => by ring)
  _=_:=by
   rw [integral_add (f:=fun t => t^2-(2*s)*t) (hi.sub hj) (integrable_const _),
    integral_sub hi hj,integral_const_mul,disp_mean,integral_const,disp_real_univ,
    smul_eq_mul]
   ring
def areaDist (x y:X) := √(area x y+area y x)
omit [FiniteArea X] in
lemma areaDist_sq (x y:X):
  areaDist x y^2=area x y+area y x:=
 Real.sq_sqrt (add_nonneg (area_nonneg ..) (area_nonneg ..))
omit [FiniteArea X] in
@[simp] lemma areaDist_self (x:X):areaDist x x=0:=by simp [areaDist]
variable (hv:StrictMono (vol:X → ℝ))
include hv
lemma le_of_area_zero (h:area x y=0):x≤y:=by
 by_contra k
 exact (sub_pos.mpr (hv (lt_of_le_of_ne le_sup_right
  (Ne.symm (mt sup_eq_right.mp k))))).ne' (gap_eq_zero_of_area h)
lemma eq_of_areaDist_zero (h:areaDist x y=0):x=y:=by
 have e:=(areaDist_sq x y).symm
 rw [h] at e
 obtain ⟨l,r⟩:=(add_eq_zero_iff_of_nonneg (area_nonneg ..) (area_nonneg ..)).mp
  (e.trans (by norm_num))
 exact le_antisymm (le_of_area_zero hv l) (le_of_area_zero hv r)
lemma areaDist_triangle (x y z:X):areaDist x z≤areaDist x y+areaDist y z:=by
 rcases (show 0≤areaDist x y from Real.sqrt_nonneg _).eq_or_lt with h|ha
 · simp [eq_of_areaDist_zero hv h.symm]
 rcases (show 0≤areaDist y z from Real.sqrt_nonneg _).eq_or_lt with h|hb
 · simp [eq_of_areaDist_zero hv h.symm]
 have hz:=area_triangle z y x hb ha
 rw [add_comm (areaDist y z),add_comm (_/areaDist y z)] at hz
 have h:=add_le_add (area_triangle x y z ha hb) hz
 rw [add_add_add_comm (area x y/_), ← add_div, ← add_div, ← add_div,
  ← areaDist_sq, ← areaDist_sq, ← areaDist_sq,
  sq (areaDist x y),sq (areaDist y z),mul_div_cancel_right₀ _ ha.ne',
  mul_div_cancel_right₀ _ hb.ne',div_le_iff₀ (add_pos ha hb), ← sq] at h
 exact le_of_sq_le_sq h (by positivity)
abbrev areaMetric:MetricSpace X where
 dist:=areaDist
 dist_self:=areaDist_self
 dist_comm x y:=by rw [areaDist,areaDist,add_comm]
 dist_triangle:=areaDist_triangle hv
 eq_of_dist_eq_zero:=eq_of_areaDist_zero hv
omit hv
lemma loose_of_area [MetricSpace X]
  (he : ∀ x y:X,dist x y^2=area x y+area y x):Loose X where
 dist_sq_shift t x y:=by rw [he,he]; exact area_sum_shift ..
 dist_sq_sort x y z w:=by
  simp only [he]
  linarith only [area_sort x y z w,area_sort z w x y]
lemma tight_of_area [MetricSpace X]
  (he : ∀ x y:X,dist x y^2=area x y+area y x):Tight X:=by
 have:=loose_of_area he
 exact ⟨fun x y => near_iff_area_sum.mpr (he x y).symm⟩
include hv
lemma areaLoose:letI:=areaMetric hv; Loose X:=by
 let:=areaMetric hv
 exact loose_of_area areaDist_sq
lemma areaTight:letI:=areaMetric hv; Tight X:=by
 let:=areaMetric hv
 exact tight_of_area areaDist_sq
omit hv
variable [MetricSpace X]
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology MeasureTheory
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma area_rectT (hx:x≤z) (hy:y≤w):
  area x y+area z w≤area x w+area z y:=by
 unfold area
 rw [← mul_add, ← mul_add, ← integral_add (integrableOn_gap ..) (integrableOn_gap ..),
  ← integral_add (integrableOn_gap ..) (integrableOn_gap ..)]
 refine mul_le_mul_of_nonneg_left (integral_mono
  ((integrableOn_gap ..).add (integrableOn_gap ..))
  ((integrableOn_gap ..).add (integrableOn_gap ..))
  fun t => gap_rect hx (monotone_shift t hy)) (by norm_num)
lemma area_mono (hx:x≤z) (hy:w≤y):area x y≤area z w:=
 mul_le_mul_of_nonneg_left
  (integral_mono (integrableOn_gap ..) (integrableOn_gap ..)
   fun t => gap_mono hx (monotone_shift t hy)) (by norm_num)
private lemma pos_sq_lower (a b:ℝ):2*(b-a)*a⁺ ≤ b⁺ ^ 2-a⁺ ^ 2:=by
 rcases le_total a 0 with h|h
 · simp [posPart_eq_zero.mpr h]
 rw [posPart_of_nonneg h]
 nlinarith [show b≤b⁺ from le_max_left ..,sq_nonneg (b⁺ - a)]
lemma disp_eq_of_area (hn:Near x y) {α:Type*} [MeasurableSpace α]
  {μ:Measure α} [IsFiniteMeasure μ] {f:α → ℝ}
  (hf:MemLp f 2 μ)
  (h : ∀ t,area y (shift t x) = ∫ a,(f a-t)⁺ ^ 2 ∂μ):
  disp x y=μ.map f:=by
 refine disp_eq_map (hf.integrable (by norm_num)) (fun s => ?_)
 let c := ∫ a,(f a-s)⁺ ∂μ
 have hi (t:ℝ):MemLp (fun a => (f a-t)⁺) 2 μ:=(hf.sub (memLp_const t)).pos_part
 have hs (t:ℝ):2*(s-t)*c≤area y (shift t x)-area y (shift s x):=by
  unfold c
  rw [h,h, ← integral_const_mul, ← integral_sub (hi _).integrable_sq (hi _).integrable_sq]
  refine integral_mono (((hi _).integrable (by norm_num)).const_mul _)
   ((hi _).integrable_sq.sub (hi _).integrable_sq) fun a => ?_
  dsimp only [Pi.sub_apply]
  rw [show s-t=(f a-t)-(f a-s) by ring]
  exact pos_sq_lower ..
 have hd:HasDerivAt (fun t => area y (shift t x)) (-2*gap y (shift s x)) s:=by
  simp only [(hn.symm.shift_right _).symm.area_sup]
  exact deriv_dist_sq_sup ..
 have hm:IsLocalMin (fun t => area y (shift t x)+t*(2*c)) s:=
  Eventually.of_forall fun t => by
   change area y (shift s x)+s*(2*c)≤_
   linarith only [hs t]
 change c=_
 linarith only [hm.hasDerivAt_eq_zero (hd.add ((hasDerivAt_id' s).mul_const (2*c)))]
lemma area_of_ge [Tight X] (h:y≤x):area x y=dist x y^2:=by
 rw [(near x y).area_inf,inf_eq_right.mpr h]
lemma tendsto_area_left [Tight X] (x y:X):
  Tendsto (fun t => area (shift t x) y) atBot (𝓝 0):=by
 simp only [(near y _).area_sup]
 simpa [Function.comp_def] using (tendsto_const_nhds (x:=y) |>.dist
  ((near x y).tendsto_sup.comp tendsto_neg_atBot_atTop)).pow 2
private def cut (a x:X) (t:ℝ):=x⊓shift t a
private lemma mean_cut (a x:X) (t:ℝ):
  (∫ v,min v t ∂disp a x)=vol (cut a x t)-vol a:=by
 rw [← disp_mean,cut,disp_inf_shift,integral_map (by fun_prop) (by fun_prop)]
variable {Y:Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y]
variable {Z:Type*} [Lattice Z] [Shifted Z] [MetricSpace Z] [Loose Z]
structure IsTensorFactor (T:X → Y → Z):Prop where
 massX:mass X=1
 massY:mass Y=1
 mono {x x' y y'}:x≤x' → y≤y' → T x y≤T x' y'
 shiftL t x y:T (shift t x) y=shift t (T x y)
 shiftR t x y:T x (shift t y)=shift t (T x y)
 dist_sq x y x' y':dist (T x y) (T x' y')^2 =
  dist x x'^2+dist y y'^2+2*(vol x-vol x')*(vol y-vol y')
namespace IsTensorFactor
variable {T:X → Y → Z}
section
omit [Loose X] [Loose Y] [Loose Z]
lemma swap (h:IsTensorFactor T):IsTensorFactor (fun y x => T x y):=
 ⟨h.massY,h.massX,fun k l => h.mono l k,fun _ _ _ => h.shiftR .., fun _ _ _ => h.shiftL ..,
  fun _ _ _ _ => by rw [h.dist_sq]; ring⟩
lemma isometryL (h:IsTensorFactor T) (b:Y):Isometry (fun x => T x b):=
 Isometry.of_dist_eq fun _ _ => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [h.dist_sq])
end
omit [Loose Y] in
private lemma incr [Tight Z] (h:IsTensorFactor T)
  (a x:X) (b y:Y) (hst:s≤t):
  area (T (cut a x t) b) (T a y)-area (T (cut a x s) b) (T a y) ≤
  2*(vol (cut a x t)-vol (cut a x s))*gap (shift s b) y +
   (t-s)*(vol (cut a x t)-vol (cut a x s)):=by
 have mc:cut a x s≤cut a x t:=
  inf_le_inf le_rfl (monotone_shift_left a hst)
 have d:dist (cut a x t) (cut a x s)^2 ≤
   (t-s)*(vol (cut a x t)-vol (cut a x s)):=by
  rw [dist_comm]
  refine dist_sq_le_vol mc ?_
  simp only [cut,shift_inf,shift_shift,sub_add_cancel]
  exact inf_le_inf (le_shift_self (sub_nonneg.mpr hst) x) le_rfl
 let u:=b⊓shift (-s) y
 have v:vol b-vol u=gap (shift s b) y:=by rw [gap_shift_left,gap_inf]
 have l:T (cut a x s) u≤T a y:=calc
  _≤T (shift s a) (shift (-s) y):=h.mono inf_le_right inf_le_right
  _=_:=by simp [h.shiftL,h.shiftR]
 have k:T (cut a x s) u≤T (cut a x s) b:=h.mono le_rfl inf_le_left
 have m:=h.mono mc (le_refl b)
 have e:=area_rectT m l
 rw [area_of_ge k,area_of_ge (k.trans m),h.dist_sq,h.dist_sq,v,dist_self] at e
 linarith only [e,d]
private abbrev P (a x:X) (b y:Y):=(disp a x).prod (disp b y)
private def M (a x:X) (b y:Y) (t:ℝ):=
 ∫ z,(min z.1 t-z.2)⁺ ^ 2 ∂P a x b y
private def N (a x:X) (b y:Y):=
 ∫ z,(z.1-z.2)⁺ ^ 2 ∂P a x b y
private lemma minLp (a x:X) (t:ℝ):MemLp (fun v => min v t) 2 (disp a x):=
 (disp_memLp ..).inf (memLp_const t)
private lemma intM (a x:X) (b y:Y) (t:ℝ):
  Integrable (fun z => (min z.1 t-z.2)⁺ ^ 2) (P a x b y):=
 (((minLp a x t).comp_fst _).sub ((disp_memLp ..).comp_snd _)).pos_part.integrable_sq
private lemma diffLp (a x:X) (b y:Y):
  MemLp (fun z => z.1-z.2) 2 (P a x b y):=
 ((disp_memLp ..).comp_fst _).sub ((disp_memLp ..).comp_snd _)
private lemma leN (a x:X) (b y:Y) (t:ℝ):M a x b y t≤N a x b y:=
 integral_mono (intM ..) (diffLp ..).pos_part.integrable_sq fun _ =>
  pow_le_pow_left₀ (posPart_nonneg _) (max_le_max (sub_le_sub_right (min_le_left ..) _) le_rfl) _
private lemma incrM (a x:X) (b y:Y) (hst:s≤t):
  2*(vol (cut a x t)-vol (cut a x s))*gap (shift s b) y ≤
  M a x b y t-M a x b y s:=by
 have k:(∫ v,min v t-min v s ∂disp a x)=vol (cut a x t)-vol (cut a x s):=by
  rw [integral_sub ((minLp ..).integrable (by norm_num))
   ((minLp ..).integrable (by norm_num)),mean_cut,mean_cut]; ring
 have hi:Integrable (fun z => (min z.1 t-min z.1 s)*(s-z.2)⁺) (P a x b y):=
  (((minLp ..).sub (minLp ..)).comp_fst _).integrable_mul
   (((memLp_const s).sub (disp_memLp ..)).pos_part.comp_snd _)
 rw [← k, ← disp_put,mul_assoc, ← integral_prod_mul, ← integral_const_mul,
  M,M, ← integral_sub (intM ..) (intM ..)]
 refine integral_mono (hi.const_mul _) ((intM ..).sub (intM ..)) fun z => ?_
 dsimp
 rcases le_total z.1 s with h|h
 · simp [h,h.trans hst]
 rw [min_eq_right h]
 convert! pos_sq_lower (s-z.2) (min z.1 t-z.2) using 1
 ring
variable [Tight Z]
private lemma area_le [Tight X] (h:IsTensorFactor T)
  (a x:X) (b y:Y):area (T x b) (T a y)≤N a x b y:=by
 let D (s:ℝ):=area (T (cut a x s) b) (T a y)
 have hl:Tendsto D atTop (𝓝 (area (T x b) (T a y))):=by
  simp only [D,(near _ _).area_inf]
  have k:=((h.isometryL b).continuous.tendsto x).comp (near a x).tendsto_inf
  exact (k.dist (k.inf_nhds tendsto_const_nhds)).pow 2
 refine le_of_tendsto' hl fun t => ?_
 rw [← sub_nonpos]
 refine ge_of_tendsto (tendsto_area_left (T a b) (T a y)) ?_
 filter_upwards [eventually_le_atBot t] with s hst
 have hd:D t-D s≤M a x b y t-M a x b y s:=
  P2.incr_le_incr D (M a x b y) (fun s => vol (cut a x s)) hst fun _ _ _ l _ =>
   (h.incr a x b y l.le).trans (add_le_add (incrM _ _ _ _ l.le) le_rfl)
 rw [← h.shiftL]
 refine le_trans (b:=D s) ?_ (area_mono (h.mono inf_le_right le_rfl) le_rfl)
 have ms:0≤M a x b y s:=integral_nonneg fun _ => sq_nonneg _
 linarith only [hd,ms,leN a x b y t]
variable [Tight X] [Tight Y]
private lemma area_eq (h:IsTensorFactor T)
  (a x:X) (b y:Y):area (T x b) (T a y)=N a x b y:=by
 suffices he:N b y a x+N a x b y=dist (T x b) (T a y)^2 by
  have l:=h.swap.area_le b y a x
  have e:=(near (T x b) (T a y)).area_sum
  exact le_antisymm (h.area_le ..) (by linarith only [he,l,e])
 have fst:MemLp Prod.fst 2 (P a x b y):=(disp_memLp ..).comp_fst _
 have snd:MemLp Prod.snd 2 (P a x b y):=(disp_memLp ..).comp_snd _
 have e:N b y a x = ∫ z,(z.2-z.1)⁺ ^ 2 ∂P a x b y:=by
  unfold N P
  rw [← Measure.prod_swap,integral_map (by fun_prop) (by fun_prop)]
  rfl
 rw [e,N, ← integral_add (μ:=P a x b y)
  (f:=fun z => (z.2-z.1)⁺ ^ 2) (snd.sub fst).pos_part.integrable_sq
  (g:=fun z => (z.1-z.2)⁺ ^ 2) (fst.sub snd).pos_part.integrable_sq]
 calc
  _ = ∫ z,z.1^2+z.2^2-2*(z.1*z.2) ∂P a x b y:=by
   refine integral_congr_ae (Eventually.of_forall fun z => ?_)
   simpa only [negPart_def,neg_sub,posPart_def] using (sq_split (z.1-z.2)).symm.trans
    (show (z.1-z.2)^2=z.1^2+z.2^2-2*(z.1*z.2) from by ring)
  _=_:=by
   rw [integral_sub (μ:=P a x b y) (f:=fun z => z.1^2+z.2^2)
     (g:=fun z => 2*(z.1*z.2)) (fst.integrable_sq.add snd.integrable_sq)
     ((fst.integrable_mul snd).const_mul _),
    integral_add fst.integrable_sq snd.integrable_sq,integral_const_mul]
   unfold P
   rw [integral_fun_fst (fun t => t^2),integral_fun_snd (fun t => t^2),
    integral_prod_mul (fun t => t) (fun t => t),disp_mean,disp_mean,
    (near a x).disp_sq,(near b y).disp_sq,disp_real_univ,disp_real_univ,
    h.massX,h.massY,one_smul,one_smul,h.dist_sq,dist_comm a]
   ring
private lemma prod_map (μ ν:Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f:ℝ → ℝ} (hf:Measurable f):
  μ.prod (ν.map f)=(μ.prod ν).map (Prod.map id f):=by
 simpa using Measure.map_prod_map μ ν measurable_id hf
lemma convolution (h:IsTensorFactor T) (x:X) (y:Y) (a:X) (b:Y):
  disp (T x y) (T a b)=Measure.conv (disp x a) (disp y b):=by
 rw [disp_swap b y,Measure.conv,prod_map _ _ (by fun_prop),
  Measure.map_map (by fun_prop) (by fun_prop),
  show _∘Prod.map id (fun u:ℝ => -u)=(fun z:ℝ×ℝ => z.1-z.2) from by
   ext; simp [sub_eq_add_neg]]
 refine disp_eq_of_area (near _ _) (diffLp ..) fun t => ?_
 rw [← h.shiftR,h.area_eq]
 unfold N P
 rw [disp_shift_right,prod_map _ _ (by fun_prop),integral_map (by fun_prop) (by fun_prop)]
 simp [sub_add_eq_sub_sub]
end IsTensorFactor
end CurveBSD.BSD.H2
end
namespace CurveBSD.BSD.H2
open CAT
open ProbabilityTheory
open scoped BigOperators
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [FiniteArea X] [Zero X]
structure Spread (s:Set X) (I:Type*) [Fintype I] where
 map:(I → X) → X
 diagonal {x}:x∈s → map (fun _ => x)=x
 dist_sq {x y}:(∀ i,x i∈s) → (∀ i,y i∈s) →
  dist (map x) (map y)^2=𝔼 i,dist (x i) (y i)^2
 gaussian {x}:(∀ i,x i∈s) →
  disp 0 (map x)=gaussianReal 0 (dist 0 (map x)^2).toNNReal
def HasDyadic (s:Set X):Prop:=
 ∀ k:ℕ,Nonempty (Spread s (Fin (2^k)))
namespace Spread
variable {s:Set X} {I:Type*} [Fintype I] (F:Spread s I)
variable {x y:I → X}
def restrict {s':Set X} (h:s'⊆s):Spread s' I where
 map:=F.map
 diagonal hx:=F.diagonal (h hx)
 dist_sq hx hy:=F.dist_sq (fun i => h (hx i)) (fun i => h (hy i))
 gaussian hx:=F.gaussian (fun i => h (hx i))
variable [CAT0 X]
variable [IsCone X]
end Spread
namespace HasDyadic
variable {s:Set X}
lemma restrict (h:HasDyadic s) {s':Set X} (hs:s'⊆s):HasDyadic s':=
 fun k => (h k).map (fun F => F.restrict hs)
lemma gaussian (h:HasDyadic s) {x} (hx:x∈s):
  disp 0 x=gaussianReal 0 (dist 0 x^2).toNNReal:=by
 let ⟨F⟩:=h 0
 rw [← F.diagonal hx]
 exact F.gaussian (fun _ => hx)
end HasDyadic
end CurveBSD.BSD.H2
section
open Filter
namespace CurveBSD.BSD.P1
open Common
namespace MFunc
def Matches (F:ℂ → ℂ) (f:MFunc):Prop:=
 ∀ z,1<z.re → f z=F z
open scoped Classical in
def continuation (F:ℂ → ℂ):MFunc:=
 if h : ∃ f,Matches F f then h.choose else 1
open Filter Topology
lemma ext_right {f g:MFunc} (h : ∀ z,1<z.re → f z=g z):f=g:=by
 apply ext_germ 2
 have h2:(1:ℝ)<(2:ℂ).re:=by norm_num
 have he : ∀ᶠ z:ℂ in 𝓝 2,1<z.re:=
  (Complex.continuous_re.tendsto _).eventually (lt_mem_nhds h2)
 exact (he.filter_mono nhdsWithin_le_nhds).mono h
lemma continuation_eq {F} {f} (h:Matches F f):continuation F=f:=by
 have ex:=Exists.intro f h
 rw [continuation,dite_eq_left ex]
 exact ext_right fun z hz => (ex.choose_spec z hz).trans (h z hz).symm
end MFunc
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
def irrEuler (r:Irr Gal(K/ℚ)):Euler (FPlace ℚ):=
 frobPoly false (r.rep.comp (GalAbs.quotient IsAlgClosed.lift).toMonoidHom)
open scoped Classical in
def signedOrder (r:Irr Gal(K/ℚ)) (s:ℂ):ℤ:=
 if InStrip s then (MFunc.continuation (irrEuler r).L).ord s else 0
def mult (r:Irr Gal(K/ℚ)) (y:ℝ):ℕ:=
 (signedOrder r (center y)).toNat
lemma inStrip_of_signedOrder_ne_zero {r:Irr Gal(K/ℚ)} {s:ℂ}
  (h:signedOrder r s≠0):InStrip s:=by
 by_contra hs; simp [signedOrder,hs] at h
end CurveBSD.BSD.P1
end
namespace CurveBSD.BSD.P1
open Common
def Y (A:ArtinRep ℚ):=arch A.dPlus A.dMinus A.logConductor
def raw (A:ArtinRep ℚ) (s:ℂ):=
 (s*(s-1))^A.invDim*Y A s*A.euler.L s
def xi (A:ArtinRep ℚ):MFunc:=
 MFunc.continuation (raw A)
end CurveBSD.BSD.P1
section
open Filter
namespace CurveBSD.BSD.P1.MFunc
open Complex
open scoped ComplexConjugate
variable {f:MFunc} {a:ℝ} {z s:ℂ}
def pk (z s:ℂ):ℝ:=((z-s)⁻¹).re
lemma pk_nonneg (h:s.re≤z.re):0≤pk z s:=by
 rw [pk,inv_re,sub_re]
 exact div_nonneg (sub_nonneg.mpr h) (normSq_nonneg _)
private lemma recover {ι:Type} {u:ι → ℝ} {R:ι → ι} {x:ℝ}
  (h:HasSum (fun s => u s+u (R s)) (x+x))
  (he:Function.Involutive R)
  (hb : ∀ s, ‖u s‖ ≤ |u s+u (R s)|):
  HasSum u x:=by
 have hu:=(h.summable.abs.of_norm_bounded hb).hasSum
 have h':=h.unique (hu.add ((he.toPerm R).hasSum_iff.mpr hu))
 rw [show x = ∑' s,u s by linarith]
 exact hu
private lemma poisson_two (hf:f.Had) (he:f.FE):
  HasSum (fun s => (f.ord s:ℝ)*pk 2 s) (f.reg 2).re:=by
 have hz:f.ord 2=0:=hf.ord_zero (by left; simp)
 let u (s):=(f.ord s:ℝ)*pk 2 s
 let R (s:ℂ):=1-conj s
 have hw:f.ord (R 2)=0:=(he.ord_reflect _).trans hz
 have h:HasSum (fun s => u s+u (R s)) ((f.reg 2).re+(f.reg 2).re):=by
  have h:=hasSum_re (hf.expansion 2 (R 2))
  rw [reg_eq hw,he.log_reflect hz, ← reg_eq hz,sub_neg_eq_add,add_re,conj_re] at h
  apply h.congr_fun
  intro s
  have hRs:f.ord (R s)=f.ord s:=he.ord_reflect s
  have e:R 2-s = -conj (2-R s):=by simp [R]; ring
  unfold u
  rw [dk,e,inv_neg, ← map_inv₀,sub_neg_eq_add,mul_re,add_re,conj_re,hRs]
  simp [pk,mul_add]
 refine recover h (by intro; simp [R]) fun s => ?_
 have hRs:f.ord (R s)=f.ord s:=he.ord_reflect s
 rw [← Real.norm_eq_abs,hRs, ← mul_add]
 by_cases h0:f.ord s=0
 · simp [h0]
 have hp (s) (hs:f.ord s≠0):0≤pk 2 s:=
  pk_nonneg ((hf.support hs).2.trans (by norm_num))
 rw [norm_mul,norm_mul,Real.norm_of_nonneg (hp _ h0),
  Real.norm_of_nonneg (add_nonneg (hp _ h0) (hp _ (hRs ▸ h0)))]
 exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hp _ (hRs ▸ h0))) (norm_nonneg _)
lemma Had.hasSum_pk (hf:f.Had) (he:f.FE) (z):
  HasSum (fun s => (f.ord s:ℝ)*pk z s) (f.reg z).re:=by
 have h:=(hasSum_re (hf.expansion z 2)).add (poisson_two hf he)
 rw [sub_re,sub_add_cancel] at h
 exact h.congr_fun fun s => by simp [dk,pk,mul_re,mul_sub]
open Filter Topology in
private lemma regular_center (f:MFunc) : ∃ t,f.ord (center t)=0:=by
 have hc:Tendsto center (𝓝[≠] 0) (𝓝[≠] (center 0)):=by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨((show Continuous center by unfold center; fun_prop).tendsto _).mono_left nhdsWithin_le_nhds,
   eventually_mem_nhdsWithin.mono (fun _ h => center_injective.ne h)⟩
 obtain ⟨t,ht⟩:=(hc.eventually (f.eventually_ne _)).exists
 exact ⟨t,ord_zero.mpr ht⟩
lemma Had.poisson (hf:f.Had) (he:f.FE)
  (hc : ∀ s,f.ord s≠0 → s.re=1/2) (ha:3/2≤a) (v:ℝ):
  HasSum (fun u:ℝ => (f.ord (center u):ℝ)*(a/(a^2+(u-v)^2)))
   (logDeriv f (center v+a)).re:=by
 have h1:Far (center v+a):=by left; simp; linarith
 obtain ⟨t,ht⟩:=regular_center f
 have hi:(logDeriv f (center t)).re=0:=by
  have hr:=congrArg re (he.log_reflect ht)
  simp at hr
  linarith
 have h:=hasSum_re (hf.expansion (center v+a) (center t))
 rw [reg_eq (hf.ord_zero h1),reg_eq ht,sub_re,hi,sub_zero] at h
 have h':=(center_injective.hasSum_iff (by
  intro s hs
  have:f.ord s=0:=not_not.mp fun hn => hs ⟨_,center_im_eq (hc s hn)⟩
  simp [this])).mpr h
 refine h'.congr_fun fun u => ?_
 rw [Function.comp_apply]
 simp [mul_re,dk,inv_re,normSq_apply]
 left
 ring
end CurveBSD.BSD.P1.MFunc
end
namespace CurveBSD.BSD.P1.MFunc
open Set Complex
def rt (y:ℝ):ℂ:=2+I*y
@[simp] theorem rt_re (y):(rt y).re=2:=by simp [rt]
@[simp] theorem rt_im (y):(rt y).im=y:=by simp [rt]
lemma far_rt (y):Far (rt y) := .inl (rt_re y).ge
def lcost (y:ℝ):ℝ:=Real.log (2 + |y|)
lemma lcost_lb (y):1/2≤lcost y:=by
 calc
  _=1-(2:ℝ)⁻¹:=by norm_num
  _≤Real.log 2:=Real.one_sub_inv_le_log_of_pos (by norm_num)
  _≤_:=Real.log_le_log (by norm_num) (le_add_of_nonneg_right (abs_nonneg y))
lemma lcost_pos (y):0<lcost y:=lt_of_lt_of_le (by norm_num) (lcost_lb y)
structure Light (m:ℂ → ℕ):Prop where
 strip {a}:m a≠0 → a.re∈Icc 0 1
 budget : ∃ C:ℝ,0<C ∧ ∀ (y:ℝ) (s:Finset ℂ),
  (∑ a∈s,(m a:ℝ)*pk (rt y) a)≤C*lcost y
variable {m n:ℂ → ℕ} {f:MFunc} {a z:ℂ} {y:ℝ}
namespace Light
lemma zero:Light 0 where
 strip:=by simp
 budget:=⟨1,one_pos,fun y s => by simpa using (lcost_pos y).le⟩
lemma add (hm:Light m) (hn:Light n):Light (m+n) where
 strip {a} h:=by
  by_cases ha:m a=0
  · apply hn.strip; simpa [ha] using h
  · exact hm.strip ha
 budget:=by
  obtain ⟨C,hC,hc⟩:=hm.budget
  obtain ⟨D,hD,hd⟩:=hn.budget
  refine ⟨C+D,by positivity,fun y s => ?_⟩
  simpa [add_mul,Finset.sum_add_distrib] using add_le_add (hc y s) (hd y s)
lemma nsmul (hm:Light m) (k:ℕ):Light (k•m):=by
 induction k with
 | zero => rw [zero_smul]; exact zero
 | succ k ih => rw [succ_nsmul]; exact ih.add hm
lemma sum {ι:Type*} (s:Finset ι) {w:ι → ℂ → ℕ} (h : ∀ i,Light (w i)):
  Light (∑ i∈s,w i):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty]; exact zero
 | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
end Light
def mass (f:MFunc) (a:ℂ):=(f.ord a).natAbs
lemma cast_mass (f:MFunc) (a:ℂ):(f.mass a:ℝ) = |(f.ord a:ℝ)| := by
 simp [mass]
lemma mass_ne:f.mass a≠0 ↔ f.ord a≠0:=Int.natAbs_ne_zero
def BoundRight (f:MFunc):Prop:=
 ∃ C:ℝ,0<C ∧ ∀ y, ‖logDeriv f (rt y)‖ ≤ C*lcost y
lemma Had.light (hf:f.Had) (he:f.FE) (h : ∀ a,0≤f.ord a) (hr:f.BoundRight):
  Light f.mass where
 strip ha:=hf.support (mass_ne.mp ha)
 budget:=by
  obtain ⟨C,hC,hc⟩:=hr
  refine ⟨C,hC,fun y s => ?_⟩
  have hp (a):0≤(f.ord a:ℝ):=by exact_mod_cast h a
  simp_rw [cast_mass,fun a => abs_of_nonneg (hp a)]
  have hs:=hf.hasSum_pk he (rt y)
  rw [reg_eq (hf.ord_zero (far_rt _))] at hs
  refine (sum_le_hasSum s (fun a _ => ?_) hs).trans ((re_le_norm _).trans (hc y))
  by_cases ha:f.ord a=0
  · simp [ha]
  exact mul_nonneg (hp _) (pk_nonneg ((hf.support ha).2.trans (by norm_num)))
private lemma pk_lower (ha:a.re∈Icc 0 1) (hi:a.im∈Icc y (y+1)):
  1≤5*pk (rt y) a:=by
 rw [pk,inv_re, ← mul_div_assoc,
  le_div_iff₀ (normSq_pos.mpr ((far_rt _).sub_ne ha)),normSq_apply]
 obtain ⟨_,_⟩:=ha
 obtain ⟨_,_⟩:=hi
 simp
 nlinarith
namespace Light
lemma count (h:Light m):
  ∃ C:ℝ,0<C ∧ ∀ (y:ℝ) (s:Finset ℂ),(∀ a∈s,a.im∈Icc y (y+1)) →
   ∑ a∈s,(m a:ℝ)≤C*lcost y:=by
 obtain ⟨C,hC,hc⟩:=h.budget
 refine ⟨5*C,by positivity,fun y s hs => ?_⟩
 rw [mul_assoc]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc y s) (by norm_num))
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun a ha => ?_
 by_cases h0:m a=0
 · simp [h0]
 rw [mul_left_comm]
 exact le_mul_of_one_le_right (by positivity) (pk_lower (h.strip h0) (hs _ ha))
open MeasureTheory in
private lemma gap {x D η:ℝ} (hη:0<η) (hs:η≤1/4) (hD:D*η<1/4)
  (h : ∀ s:Finset ℂ,(∀ a∈s,a.im∈Icc x (x+1)) → ∑ a∈s,(m a:ℝ)≤D):
  ∃ y∈Icc x (x+1), ∀ a,m a≠0 → η ≤ |y-a.im| := by
 let S:={a:ℂ | m a≠0∧a.im∈Icc x (x+1)}
 have hc (s:Finset ℂ) (hs:(s:Set ℂ)⊆S):(s.card:ℝ)≤D:=by
  calc
   _ = ∑ _∈s,(1:ℝ):=by simp
   _ ≤ ∑ a∈s,(m a:ℝ):=Finset.sum_le_sum fun a ha => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hs ha).1
   _≤_:=h s fun a ha => (hs ha).2
 have hf:S.Finite:=by
  by_contra hinf
  obtain ⟨n,hn⟩:=exists_nat_gt D
  obtain ⟨s,hs,he⟩:=Set.Infinite.exists_subset_card_eq hinf n
  exact hn.not_ge (he ▸ hc s hs)
 have hb:=hc hf.toFinset hf.coe_toFinset.subset
 by_contra! h
 have hsub:Icc (x+1/4) (x+3/4) ⊆ ⋃ a∈hf.toFinset,Ioo (a.im-η) (a.im+η):=by
  rintro y ⟨hy,hy'⟩
  obtain ⟨a,ha,hlt⟩:=h y ⟨by linarith,by linarith⟩
  obtain ⟨_,_⟩:=abs_lt.mp hlt
  exact mem_iUnion₂.mpr ⟨a,hf.mem_toFinset.mpr ⟨ha,by linarith,by linarith⟩,
   by linarith,by linarith⟩
 have hv:=(measure_mono (μ:=volume) hsub).trans (measure_biUnion_finset_le _ _)
 simp_rw [Real.volume_Icc,Real.volume_Ioo,
  show ∀ t,t+η-(t-η)=2*η by intro; ring] at hv
 rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity),Finset.sum_const,
  nsmul_eq_mul,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv
 linarith [mul_le_mul_of_nonneg_right hb hη.le]
end Light
def Gap (m:ℂ → ℕ) (c y:ℝ):Prop:=
 ∀ a, m a ≠ 0 → c / lcost y ≤ min 1 |y - a.im|
private lemma lcost_cmp {x:ℝ} (hy:y∈Icc x (x+1)):lcost x≤2*lcost y:=by
 have hb : |x| ≤ |y| + 1:=abs_le.mpr
  ⟨by linarith [hy.2,neg_le_abs y],by linarith [hy.1,le_abs_self y]⟩
 unfold lcost
 rw [two_mul, ← Real.log_mul (by positivity) (by positivity)]
 exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg y])
lemma Light.heights (h:Light m):
  ∃ c:ℝ,0<c ∧ ∀ x, ∃ y∈Icc x (x+1),Gap m c y:=by
 obtain ⟨C,hC,hc⟩:=h.count
 let b:=min (1/8) (1/8/C)
 have hb:0<b:=by unfold b; positivity
 refine ⟨b/2,by positivity,fun x => ?_⟩
 have hη:b/lcost x≤1/4:=by
  rw [div_le_iff₀ (lcost_pos _)]
  exact (min_le_left _ _).trans (by linarith [lcost_lb x])
 have hD:C*lcost x*(b/lcost x)<1/4:=by
  rw [mul_assoc,mul_div_cancel₀ _ (lcost_pos _).ne',mul_comm]
  exact lt_of_le_of_lt ((le_div_iff₀ hC).mp (min_le_right ..)) (by norm_num)
 obtain ⟨y,hy,hg⟩:=gap (div_pos hb (lcost_pos _)) hη hD (hc x)
 refine ⟨y,hy,fun a ha => le_trans ?_ (le_min (hη.trans (by norm_num)) (hg a ha))⟩
 rw [div_div]
 exact div_le_div_of_nonneg_left hb.le (lcost_pos _) (lcost_cmp hy)
private lemma dk_horizontal (hz:z.re∈Icc (-1) 2) (hy:z.im=y)
  (ha:a.re∈Icc 0 1):
  min 1 ‖z-a‖ * ‖dk z (rt y) a‖ ≤ 12*pk (rt y) a:=by
 let w:=rt y
 have hw:1≤(w-a).re:=by simp [w]; linarith [ha.2]
 have hn:w-a≠0:=(far_rt _).sub_ne ha
 have hp:=norm_pos_iff.mpr hn
 rw [pk,inv_re,normSq_eq_norm_sq]
 obtain he | he:=eq_or_ne (z-a) 0
 · rw [he,norm_zero,min_eq_right (by norm_num),zero_mul]
   have:0≤(rt y-a).re:=zero_le_one.trans hw
   positivity
 have hd : ‖w-z‖ ≤ 3:=by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp [w,hy,abs_of_nonneg (sub_nonneg.mpr hz.2)]
  linarith [hz.1]
 have hb:min 1 ‖z-a‖ * ‖w-a‖ ≤ 4 * ‖z-a‖ := calc
  _ ≤ min 1 ‖z-a‖ * (3 + ‖z-a‖) :=
   mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub w z a).trans
    (add_le_add_left hd _)) (by positivity)
  _≤_:=by
   rw [mul_add]
   linarith [min_le_right 1 ‖z-a‖,
    mul_le_mul_of_nonneg_right (min_le_left 1 ‖z-a‖) (norm_nonneg (z-a))]
 rw [dk,inv_sub_inv he hn,sub_sub_sub_cancel_right,norm_div,norm_mul]
 change _*(‖w-z‖ / (‖z-a‖ * ‖w-a‖))≤12*((w-a).re / ‖w-a‖^2)
 have:=norm_pos_iff.mpr he
 field_simp
 rw [mul_right_comm]
 refine (mul_le_mul hb hd (by positivity) (by positivity)).trans ?_
 linarith [mul_le_mul_of_nonneg_left hw this.le]
lemma Light.dk_sum (hm:Light m):
  ∃ C:ℝ,0<C ∧ ∀ (y:ℝ) (z:ℂ),z.re∈Icc (-1) 2 → z.im=y →
   ∀ s:Finset ℂ,
    (∑ a∈s,(m a:ℝ)*(min 1 ‖z-a‖ * ‖dk z (rt y) a‖))≤C*lcost y:=by
 obtain ⟨C,hC,hc⟩:=hm.budget
 refine ⟨12*C,by positivity,fun y z hz hy s => ?_⟩
 rw [mul_assoc]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc y s) (by norm_num))
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun a _ => ?_
 rw [mul_left_comm 12]
 by_cases ha:m a=0
 · simp [ha]
 exact mul_le_mul_of_nonneg_left (dk_horizontal hz hy (hm.strip ha)) (by positivity)
variable {c:ℝ}
theorem Gap.ord_zero (hg : Gap m c y) (hc : 0 < c) (hm : f.mass ≤ m) (hz : z.im = y) :
  f.ord z=0:=by
 by_contra h
 have hp : 0 < m z := (Nat.pos_of_ne_zero (mass_ne.mpr h)).trans_le (hm z)
 have:=(div_pos hc (lcost_pos _)).trans_le ((hg z hp.ne').trans (min_le_right _ _))
 simp [hz] at this
lemma Had.horizontal (hf:f.Had) (hr:f.BoundRight)
  (hl : Light m) (hm : f.mass ≤ m) (hc : 0 < c) :
  ∃ B:ℝ,0<B ∧ ∀ y,Gap m c y → ∀ z:ℂ,z.re∈Icc (-1) 2 → z.im=y →
   ‖logDeriv f z‖ ≤ B*lcost y^2:=by
 obtain ⟨D,hD,hd⟩:=hr
 obtain ⟨C,hC,hb⟩:=hl.dk_sum
 refine ⟨C/c+2*D,by positivity,fun y hg z hz hy => ?_⟩
 have hp:=lcost_pos y
 rw [add_mul]
 refine (norm_le_norm_sub_add _ (logDeriv f (rt y))).trans (add_le_add ?_ ?_)
 · have hs:=hf.expansion z (rt y)
   rw [reg_eq (hg.ord_zero hc hm hy),reg_eq (hf.ord_zero (far_rt _))] at hs
   rw [show C/c*lcost y^2=C*lcost y/(c/lcost y) by field_simp]
   rw [le_div_iff₀ (by positivity)]
   refine le_of_tendsto (hs.norm.mul_const _) (Filter.Eventually.of_forall fun s => ?_)
   refine ((mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity)).trans
    (le_trans ?_ (hb y z hz hy s)))
   rw [Finset.sum_mul]
   refine Finset.sum_le_sum fun a _ => ?_
   rw [norm_mul,norm_intCast, ← cast_mass,mul_assoc,mul_comm _ (c/_)]
   by_cases ha:m a=0
   · have:f.mass a=0:=Nat.eq_zero_of_le_zero ((hm a).trans_eq ha)
     simp [ha,this]
   have hi : |y-a.im| ≤ ‖z-a‖ := by simpa [hy] using abs_im_le_norm (z-a)
   have hi' : c / lcost y ≤ min 1 ‖z - a‖ := (hg a ha).trans (min_le_min le_rfl hi)
   gcongr
   exact hm a
 · refine (hd y).trans ?_
   linarith [mul_le_mul_of_nonneg_left (lcost_lb y) (mul_nonneg hD.le hp.le)]
end CurveBSD.BSD.P1.MFunc
section
open Filter
namespace CurveBSD.BSD.P1.MFunc
open Set Filter Topology MeasureTheory Complex
open scoped ComplexConjugate Real
variable {H:ℂ → ℂ} {f:MFunc} {a b c d:ℝ}
private lemma rect_sum {ι:Type*} (s:Finset ι) {g:ι → ℂ → ℂ}
  (h : ∀ i∈s,ContinuousOn (g i) (rectBoundary a b c d)):
  rectIntegral a b c d (fun z => ∑ i∈s,g i z) =
   ∑ i∈s,rectIntegral a b c d (g i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [rectIntegral]
 | insert i s hi ih =>
   rw [Finset.forall_mem_insert] at h
   simp only [Finset.sum_insert hi]
   rw [rectIntegral_add h.1 (continuousOn_finsetSum s h.2),ih h.2]
private lemma box (a b c d:ℝ):IsCompact (Icc a b ×ℂ Icc c d):=
 isCompact_Icc.reProdIm isCompact_Icc
private lemma residues (hh:Differentiable ℂ H) (hab:a≤b) (hcd:c≤d)
  (hn : ∀ z∈rectBoundary a b c d,f.ord z=0):
  rectIntegral a b c d (fun z => H z*logDeriv f z) =
   2*π*I * ∑ s∈f.cuts (box a b c d),(f.ord s:ℂ)*H s:=by
 let t:=f.cuts (box a b c d)
 have hout {s} (hs:s∈t):s∉rectBoundary a b c d:=
  mt (hn s) (mem_cuts.mp hs).2
 let g (z):=H z*logDeriv (f.remainder t) z
 have hg:DifferentiableOn ℂ g (Icc a b ×ℂ Icc c d):=by
  intro z hz
  have hx:=f.ord_rem_cuts (box a b c d) hz
  have ha:=analyticAt hx
  exact ((hh z).mul
   (ha.deriv.div ha (ord_zero.mp hx)).differentiableAt).differentiableWithinAt
 let k (s z):=(f.ord s:ℂ)*(H z/(z-s))
 have hk (s) (hs:s∈t):ContinuousOn (k s) (rectBoundary a b c d):=
  continuousOn_const.mul (hh.continuous.continuousOn.div
   (continuousOn_id.sub continuousOn_const) fun z hz =>
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (hout hs)))
 have he:EqOn (fun z => H z*logDeriv f z)
   (fun z => g z + ∑ s∈t,k s z) (rectBoundary a b c d):=by
  intro z hz
  dsimp [g,t]
  rw [log_rem_cuts _ _ (rectBoundary_subset hab hcd hz),reg_eq (hn z hz),
   mul_sub, ← add_sub_right_comm]
  simp [k,div_eq_mul_inv,mul_left_comm _ (H z),Finset.mul_sum]
 rw [rectIntegral_congr he,
  rectIntegral_add (hg.continuousOn.mono (rectBoundary_subset hab hcd))
   (continuousOn_finsetSum t hk),rect_sum t hk,
  rectIntegral_zero (by rwa [uIcc_of_le hab,uIcc_of_le hcd]),zero_add,Finset.mul_sum]
 refine Finset.sum_congr rfl fun s hs => ?_
 obtain ⟨hre,him⟩:=(mem_cuts.mp hs).1
 have ho:=hout hs
 rw [rectBoundary,uIcc_of_le hab,uIcc_of_le hcd] at ho
 have hr:s.re∈Ioo a b:=
  ⟨hre.1.lt_of_ne fun e => ho (.inr ⟨Or.inl e.symm,him⟩),
   hre.2.lt_of_ne fun e => ho (.inr ⟨Or.inr e,him⟩)⟩
 have hi:s.im∈Ioo c d:=
  ⟨him.1.lt_of_ne fun e => ho (.inl ⟨hre,Or.inl e.symm⟩),
   him.2.lt_of_ne fun e => ho (.inl ⟨hre,Or.inr e⟩)⟩
 unfold k
 rw [rectIntegral_const_mul,rectIntegral_cauchy hr hi hh.differentiableOn,mul_left_comm]
structure Test (H:ℂ → ℂ):Prop where
 diff:Differentiable ℂ H
 bound : ∃ C:ℝ,0<C ∧ ∀ z,z.re∈Icc (-1) 2 → ‖H z‖ ≤ C/(1 + |z.im|)^2
private lemma support (hf:f.Had) {a} (ha:f.ord a≠0):a.re∈Icc (-1) 2:=
 Icc_subset_Icc (by norm_num) (by norm_num) (hf.support ha)
private lemma Test.summable (h:Test H) (hf:f.Had):
  Summable fun a => (f.ord a:ℂ)*H a:=by
 obtain ⟨C,_,hC⟩:=h.bound
 apply (hf.summable_abs.mul_left C).of_norm_bounded
 intro a
 by_cases ha:f.ord a=0
 · simp [ha]
 rw [norm_mul,norm_intCast]
 refine (mul_le_mul_of_nonneg_left (hC _ (support hf ha))
  (abs_nonneg _)).trans_eq ?_
 ring
variable {m:ℂ → ℕ}
private lemma vanishes (h:Test H) (hf:f.Had) (hr:f.BoundRight)
  (hl : Light m) (hm : f.mass ≤ m)
  (hc:0<c) {y:ℝ → ℝ} (hg : ∀ t,Gap m c (y t))
  (hy:Tendsto (fun t => |y t|) atTop atTop):
  Tendsto (fun t => ∫ x:ℝ in -1..2,
   H (x+I*y t)*logDeriv f (x+I*y t)) atTop (𝓝 0):=by
 obtain ⟨B,hB,hb⟩:=hf.horizontal hr hl hm hc
 obtain ⟨C,hC,bh⟩:=h.bound
 have ht:Tendsto (fun t => 2 + |y t|) atTop atTop:=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num)) hy
 have ht':Tendsto (fun t => lcost (y t)/(2 + |y t|)) atTop (𝓝 0):=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
 have ht'':=((ht'.pow 2).const_mul (4*C*B)).mul_const |2- -1|
 rw [zero_pow (by decide),mul_zero,zero_mul] at ht''
 refine squeeze_zero_norm (fun t =>
  intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_) ht''
 let z:=x+I*y t
 have hz:z.re∈Icc (-1) 2:=by
  rw [← uIcc_of_le (by norm_num)]
  simpa [z] using uIoc_subset_uIcc hx
 have hi:z.im=y t:=by simp [z]
 have hz' : ‖H z‖ ≤ 4*C/(2 + |y t|)^2:=by
  refine (bh z hz).trans ?_
  rw [hi,div_le_div_iff₀ (by positivity) (by positivity),mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (y t)]) hC.le
 rw [norm_mul]
 refine (mul_le_mul hz' (hb _ (hg t) z hz hi) (by positivity) (by positivity)).trans_eq ?_
 rw [div_pow]
 ring
private def LD (f:MFunc) (H:ℂ → ℂ) (x y:ℝ):=
 H (x+I*y)*logDeriv f (x+I*y)
private lemma contour_aux (h:Test H) (hf:f.Had) (hr:f.BoundRight)
  (hl : Light m) (hm : f.mass ≤ m)
  (hri:Integrable (LD f H 2)) (hle:Integrable (LD f H (-1))):
  2*π*(∑' a,(f.ord a:ℂ)*H a) =
   (∫ y,LD f H 2 y) - ∫ y,LD f H (-1) y:=by
 obtain ⟨c,hc,hg⟩:=hl.heights
 choose v hvb hv using hg
 let u (t):=v (-t-1)
 have hu (t):Gap m c (u t):=hv _
 have ht:Tendsto v atTop atTop:=
  tendsto_atTop_mono (fun t => (hvb t).1) tendsto_id
 have hb:Tendsto u atTop atBot:=
  tendsto_atBot_mono (fun t => by simpa [u] using (hvb (-t-1)).2) tendsto_neg_atTop_atBot
 let s (t):=f.cuts (box (-1) 2 (u t) (v t))
 have hs (a) (ha:(f.ord a:ℂ)*H a≠0) : ∀ᶠ t in atTop,a∈s t:=by
  have h0:f.ord a≠0:=by intro e; simp [e] at ha
  filter_upwards [hb.eventually (eventually_le_atBot a.im),
   ht.eventually (eventually_ge_atTop a.im)] with t h₁ h₂
  exact mem_cuts.mpr ⟨⟨support hf h0,h₁,h₂⟩,h0⟩
 have h₁:=(tendsto_parts (h.summable hf).hasSum hs).const_mul (2*π*I)
 have h₂:=vanishes h hf hr hl hm hc hu (tendsto_abs_atBot_atTop.comp hb)
 have h₃:=vanishes h hf hr hl hm hc hv (tendsto_abs_atTop_atTop.comp ht)
 have h₄:=(intervalIntegral_tendsto_integral hri hb ht).const_mul I
 have h₅:=(intervalIntegral_tendsto_integral hle hb ht).const_mul I
 have hlim:=((h₂.sub h₃).add h₄).sub h₅
 rw [sub_zero,zero_add, ← mul_sub] at hlim
 apply mul_left_cancel₀ I_ne_zero
 rw [← mul_assoc,mul_comm I]
 refine tendsto_nhds_unique_of_eventuallyEq h₁ hlim ?_
 filter_upwards [hb.eventually (eventually_le_atBot 0),ht.eventually (eventually_ge_atTop 0)]
  with t h₁ h₂
 refine (residues h.diff (by norm_num) (h₁.trans h₂) (fun z hz => ?_)).symm
 rcases hz with ⟨_,h⟩ | ⟨h,_⟩
 · rcases (show z.im=u t∨z.im=v t from h) with he | he
   · exact (hu t).ord_zero hc hm he
   · exact (hv t).ord_zero hc hm he
 · apply hf.ord_zero
   rcases (show z.re = -1∨z.re=2 from h) with he | he
   · exact .inr he.le
   · exact .inl he.ge
lemma Had.contour (hf:f.Had) (he:f.FE) (hr:f.BoundRight)
  (hl : Light m) (hm : f.mass ≤ m) (h : Test H)
  (hs : ∀ z:ℂ,H (1-conj z)=conj (H z))
  (hi:Integrable (fun y => H (rt y)*logDeriv f (rt y))):
  HasSum (fun a => (f.ord a:ℂ)*H a)
   (((∫ y,H (rt y)*logDeriv f (rt y)).re/π:ℝ):ℂ):=by
 have eq:LD f H (-1)=fun y => -conj (LD f H 2 y):=by
  funext y
  have hy:((-1:ℝ):ℂ)+I*y=1-conj (((2:ℝ):ℂ)+I*y):=by
   apply Complex.ext <;> norm_num
  rw [LD,LD,hy,hs,he.log_reflect (hf.ord_zero (by left; simp)),map_mul,mul_neg]
 have rv:(fun y => H (rt y)*logDeriv f (rt y))=LD f H 2:=by
  funext; simp [LD,rt]
 rw [rv] at hi ⊢
 have hle:Integrable (LD f H (-1)):=by
  rw [eq]
  exact (conjCLE.toContinuousLinearMap.integrable_comp hi).neg
 have haux:=contour_aux h hf hr hl hm hi hle
 rw [eq,integral_neg,integral_conj,sub_neg_eq_add,add_conj] at haux
 apply (h.summable hf).hasSum_iff.mpr
 have hp:(π:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_ne_zero
 apply mul_left_cancel₀ (mul_ne_zero (by norm_num) hp:(2*π:ℂ)≠0)
 rw [haux]
 push_cast
 field_simp
lemma Had.contour_clear (n:ℕ) (hf:f.Had) (he:f.FE)
  (hr:(f/poleFactor n).BoundRight)
  (hl : Light m) (hm : (f / poleFactor n).mass ≤ m)
  (h:Test H) (hs : ∀ z:ℂ,H (1-conj z)=conj (H z))
  (hi:Integrable (fun y => H (rt y)*logDeriv (f/poleFactor n:MFunc) (rt y))):
  (∑' a,(f.ord a:ℂ)*H a).re=n*(H 0+H 1).re +
   (∫ y,H (rt y)*logDeriv (f/poleFactor n:MFunc) (rt y)).re/π:=by
 have he':(f/poleFactor n).FE:=by
  rw [div_eq_mul_inv]
  exact he.mul (poleFactor_fe n).inv
 have h':=(poleFactor_sum n H).add
  ((hf.div (poleFactor_had n)).contour he' hr hl hm h hs hi)
 have h'':=h'.congr_fun (show ∀ a,(f.ord a:ℂ)*H a=_ from fun _ => by simp [sub_mul])
 rw [h''.tsum_eq]
 simp
end CurveBSD.BSD.P1.MFunc
end
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.Common.CRep
open CurveBSD
open CategoryTheory CategoryTheory Filter Function
variable {R:Type} [CommRing R]
section ZHat
variable (M:CRep R (Multiplicative ZHat)) [Finite M] [DiscreteTopology M]
omit [Finite M] in
lemma injective_Z1_gen:Injective (Z1.eval (M:=M) ZHat.gen):=by
 intro x y h
 change x ZHat.gen=y ZHat.gen at h
 apply Z1.ext; intro g
 refine ZHat.denseRange_pow_gen.induction_on g
  (isClosed_eq x.continuous y.continuous) fun n => ?_
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ,Z1.mul,Z1.mul,ih,h]
lemma bijective_Z1_gen:Bijective (Z1.eval (M:=M) ZHat.gen):=by
 refine ⟨M.injective_Z1_gen,fun x => ?_⟩
 let T:Equiv.Perm M:={
  toFun:=fun y => x+M.ρ ZHat.gen y
  invFun:=fun y => M.ρ ZHat.gen⁻¹ (y-x)
  left_inv:=fun y => by simp
  right_inv:=fun y => by simp
 }
 let:TopologicalSpace (Equiv.Perm M):=⊥
 let:DiscreteTopology (Equiv.Perm M):=⟨rfl⟩
 obtain ⟨f,hf⟩:=ZHat.exists_lift T
 have hc y:Continuous (fun g => f g y):=
  (continuous_of_discreteTopology (f:=fun e:Equiv.Perm M => e y)).comp f.continuous
 have ha g y:f g y=f g 0+M.ρ g y:=by
  refine ZHat.denseRange_pow_gen.induction_on g
   (isClosed_eq (hc y) ((hc 0).add (continuous_ρ continuous_id continuous_const))) fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',map_mul,hf,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
    simp [T,add_assoc]
 have he g g':f (g*g') 0=f g 0+M.ρ g (f g' 0):=by
  rw [map_mul]; exact ha ..
 refine ⟨Z1.mk _ (hc 0) he,?_⟩
 change f ZHat.gen 0=x
 simp [hf,T]
lemma surjective_H_zhat {N:CRep R (Multiplicative ZHat)} [DiscreteTopology N]
  (f:M ⟶ N) (hf:Surjective f):Surjective (f.H 1):=by
 intro y
 obtain ⟨c,hc⟩:=H1.mk_surjective (N.h1Equiv y)
 obtain ⟨x,hx⟩:=hf (c ZHat.gen)
 obtain ⟨b,hb⟩:=M.bijective_Z1_gen.2 x
 refine ⟨M.h1Equiv.symm (H1.mk b),N.h1Equiv.injective ?_⟩
 rw [h1Equiv_natural,LinearEquiv.apply_symm_apply,Hom.H1_mk, ← hc]
 exact congrArg H1.mk (N.injective_Z1_gen ((congrArg f.hom hb).trans hx))
lemma subsingleton_H_zhat (i : ℤ) (hi : 1 < i) : Subsingleton (M.H i) := by
 obtain ⟨n,rfl⟩ : ∃ n:ℕ,i = ↑(n+1)+1:=⟨(i-2).toNat,by omega⟩
 induction n using Nat.strong_induction_on generalizing M with
 | ind n ih =>
   suffices ∀ x:M.H (↑(n+1)+1),x=0 from ⟨fun x y => (this x).trans (this y).symm⟩
   intro x
   obtain ⟨N,hN⟩:=(M.eventually_efface_quotient (by omega) x).exists
   let e:=M.tableSES N.quotient
   obtain ⟨y,rfl⟩:=((e.exact₁ _).ex x).mp hN
   rw [((e.exact₃ _).ex y)]
   cases n with
   | zero => exact surjective_H_zhat _ _ e.surjective y
   | succ n =>
     have:Subsingleton ((M.tableQ N.quotient).H (↑(n+1)+1)):=ih n (by omega) _ (by omega)
     exact ⟨0,this.allEq ..⟩
end ZHat
variable {K:Type} [Field K] [NumberField K] [Places K]
private lemma away (S:Finset Nat.Primes) : ∀ᶠ v:FPlace K in Filter.cofinite,v.p∉S:=
 FPlace.tendsto_p.eventually (show ∀ᶠ p in Filter.cofinite,p∉S from S.finite_toSet.compl_mem_cofinite)
lemma eventually_unramLoc {s:Set Nat.Primes} (M:CRep R (GalRam K s))
  [DiscreteTopology M] (r:Ref K) (i:ℤ) (f:M.absGal.cochains.X i):
  ∀ᶠ v:FPlace K in Filter.cofinite, ∀ hv:v.p∉s,
   let l:=r.loc (.finite v)
   let q:=l.comp (localFrobSection v.Completion)
   (M.absGal.rest l).f i f =
    (map (M:=M.unram r v) _ (M.unramHom r v hv)).f i ((M.absGal.rest q).f i f):=by
 rcases lt_or_ge i 0 with hi|hi
 · filter_upwards with v
   intro hv l q
   exact (ModuleCat.isZero_iff_subsingleton.mp (cochains_isZero_neg hi)).allEq ..
 obtain ⟨n,rfl⟩ : ∃ n:ℕ,i = ↑n:=⟨i.toNat,by omega⟩
 change M.absGal.Cochain n at f
 obtain ⟨S,g,hg⟩:=(GalS.eventually_factor_tuple f).exists
 filter_upwards [away (K:=K) S] with v hv
 intro _ l q
 ext x
 change f (l∘x)=f (q∘(localDegreeMap v.Completion∘x))
 rw [hg,hg]
 exact congrArg g (funext fun _ => (GalRam.unramLoc_degree r v (s:=S) hv _).symm)
lemma eventually_unramLocH {s:Set Nat.Primes} (M:CRep R (GalRam K s))
  [DiscreteTopology M] (r:Ref K) (i:ℤ) (x:M.absGal.H i):
  ∀ᶠ v:FPlace K in Filter.cofinite, ∀ hv:v.p∉s,
   let l:=r.loc (.finite v)
   let q:=l.comp (localFrobSection v.Completion)
   M.absGal.restH l i x =
    mapH (M:=M.unram r v) _ (M.unramHom r v hv) i (M.absGal.restH q i x):=by
 obtain ⟨f,hf,rfl⟩:=M.absGal.cochains.exists_cls i x
 filter_upwards [M.eventually_unramLoc r i f] with v h
 intro hv l q
 unfold restH mapH
 erw [CochainComplex.homologyMap_cls,CochainComplex.homologyMap_cls,CochainComplex.homologyMap_cls]
 exact CochainComplex.cls_congr _ _ (h hv)
lemma eventually_restH_loc_zero (M:CRep R (GalAbs K)) [Finite M] [DiscreteTopology M]
  (r : Ref K) (i : ℤ) (hi : 1 < i) (x : M.H i) :
    ∀ᶠ v in Filter.cofinite, M.restH (r.loc v) i x = 0 := by
 obtain ⟨S,hS⟩:=M.exists_unramOutside
 let A:=M.descend hS
 apply Place.eventually_cofinite_iff.mpr
 filter_upwards [A.eventually_unramLocH r i x,away S] with v h hv
 have:=(A.unram r v).subsingleton_H_zhat i hi
 exact (h hv).trans ((congrArg (mapH (M:=A.unram r v) _ (A.unramHom r v hv) i)
  (this.allEq _ 0)).trans (map_zero _))
end CurveBSD.BSD.Common.CRep
end
noncomputable section
namespace CurveBSD.BSD.Common.Br
open Function
variable {K L:Type} [Field K] [NumberField K] [Places K]
  [Field L] [NumberField L] [Places L]
abbrev loc (v:Place K):=res v.prolong
abbrev Char.atPlace (χ:Char K) (v:Place K):=χ.restrict v.prolong
lemma loc_finite (b:Br K):{v:Place K | loc v b≠0}.Finite:=by
 obtain ⟨n,h⟩:=exists_cost b
 have:NeZero n:=⟨h.pos.ne'⟩
 obtain ⟨x,rfl⟩:=(muRep.mem_range_toBr K n b).mpr h.smul
 change ∀ᶠ v:Place K in Filter.cofinite,loc v _=0
 filter_upwards [(muRep K n).eventually_restH_loc_zero (Ref.canon K) 2 (by decide) x]
  with v hv
 unfold loc
 rw [← muRep.toBr_res₂,muRep.res₂_apply]
 change (muRep K n).restH (GalAbs.restrict v.prolong) 2 x=0 at hv
 rw [hv,map_zero,map_zero]
private lemma loc_res_zero [Algebra K L]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (b:Br K)
  (hb : ∀ v,loc v b=0 ∨
    ∃ χ:Char K,(GalAbs.restrict i).range≤χ.hom.ker ∧
     ∃ x,loc v b=(χ.atPlace v).symbol x)
  (w:Place L):loc w (res i b)=0:=by
 let v:=w.below K
 let:=w.baseAlg K
 let:=w.completionAlg (show w.below K=v from rfl)
 have:=w.baseAlg_tower K
 have:IsScalarTower K v.Completion w.Completion:=
  .of_algebraMap_eq (fun x => ((w.isCompletionTower rfl).comm x).symm)
 let j:=GalAbs.lift v.Completion w.Completion
 let k:=GalAbs.lift K w.Completion
 rw [loc,res_trans _ _ k, ← res_trans v.prolong j k]
 change res j (loc v b)=0
 rcases hb v with h|⟨χ,he,x,hx⟩
 · rw [h,map_zero]
 · rw [hx,Char.res_symbol,Char.atPlace,Char.restrict_trans _ _ k,
    ← Char.restrict_trans i w.prolong k]
   exact ((χ.restrict i).restrict w.prolong).symbol_trivial (fun g =>
    (χ.mem_ker _).mp (he ⟨GalAbs.restrict w.prolong g,rfl⟩)) _
abbrev inclUnit (v:Place K):=Units.map (algebraMap K v.Completion).toMonoidHom
lemma loc_symbol (v:Place K) (χ:Char K) (x:Kˣ):
  loc v (χ.symbol x)=(χ.atPlace v).symbol (inclUnit v x):=
 χ.res_symbol v.prolong x
lemma symbol_zero_of_loc (χ:Char K) (x:Kˣ) (h : ∀ v,loc v (χ.symbol x)=0):
  χ.symbol x=0:=by
 rw [χ.symbol_zero,hasse_norm _ χ.open_ker]
 exact fun v => ((χ.atPlace v).symbol_zero _).mp
  ((loc_symbol v χ x).symm.trans (h v))
lemma inject_global (b:Br K) (h : ∀ v,loc v b=0):b=0:=by
 obtain ⟨n,hb⟩:=exists_cost b
 induction n using Nat.strong_induction_on generalizing K with
 | ind n ih =>
   by_cases hb0:b=0
   · exact hb0
   refine eq_zero_of_forall_prime b fun p hp => ?_
   have:Fact p.Prime:=⟨hp⟩
   obtain ⟨m,hlt,E,hE,i,hm,he⟩:=hb.decrease p hb0
   have:=NumberField.of_module_finite K E
   have hi:=ih m hlt (res i b) (loc_res_zero i b (fun v => .inl (h v))) hm
   rcases he with hd|⟨χ,hχ⟩
   · exact ⟨_,hd,smul_res_kernel i b hi⟩
   · obtain ⟨x,rfl⟩:=(χ.res_eq_zero_iff_symbol i hχ b).mp hi
     exact (hb0 (symbol_zero_of_loc χ x h)).elim
lemma global_symbol_of_loc (χ:Char K) (b:Br K)
  (h : ∀ v, ∃ x,loc v b=(χ.atPlace v).symbol x):
  ∃ x,χ.symbol x=b:=by
 have:=χ.finite_ext
 have:=NumberField.of_module_finite K χ.extField
 obtain ⟨i,hi⟩:=exists_prolong_fixed _ χ.open_ker
 rw [← χ.res_eq_zero_iff_symbol i hi]
 exact inject_global _ (loc_res_zero i b (fun v => .inr ⟨χ,hi.le,h v⟩))
lemma lift_symbol_iff (χ:Char K) (y : ∀ v:Place K,v.Completionˣ):
  (∃ b, ∀ v,loc v b=(χ.atPlace v).symbol (y v)) ↔
  ∃ x:Kˣ, ∀ v,NormFrom (χ.atPlace v).hom (y v/inclUnit v x):=by
 simp only [← Char.symbol_zero,Char.symbol_div,sub_eq_zero, ← loc_symbol]
 constructor
 · rintro ⟨b,h⟩
   obtain ⟨x,rfl⟩:=global_symbol_of_loc χ b (fun v => ⟨_,h v⟩)
   exact ⟨x,fun v => (h v).symm⟩
 · rintro ⟨x,h⟩
   exact ⟨_,fun v => (h v).symm⟩
lemma unram_finite (χ:Char K) (v:FPlace K):
  (χ.atPlace (.finite v)).Unram ↔ v.inertia≤χ.hom.ker:=
 (Subgroup.map_le_iff_le_comap (f:=v.loc.toMonoidHom)
  (K:=localInertia v.Completion) (H:=χ.hom.ker)).symm
open LocalFld
lemma frob_formula (χ:Char K) (v:FPlace K) (hv:v.inertia≤χ.hom.ker)
  (x:v.Completionˣ):
  invariant v.Completion ((χ.atPlace (.finite v)).symbol x) =
   (ord v.Completion x).toAdd•χ.val v.arithFrob:=by
 rw [invariant_local]
 exact localInv_unram (F:=v.Completion) _ ((unram_finite χ v).mpr hv) x
lemma norm_iff (v:FPlace K) (x:v.Completionˣ) (m:ℤ):
  ‖(x:v.Completion)‖ ^ v.localDegree=(v.q:ℝ)^(-m) ↔
  (ord v.Completion x).toAdd=m:=by
 have h : ‖(x:v.Completion)‖ ^ v.localDegree =
   (v.q:ℝ)^(-(ord v.Completion x).toAdd):=by
  rw [← v.card_localRes]
  exact norm_pow_finrank v.Completion v.p x
 have hq:1<(v.q:ℝ):=by exact_mod_cast v.one_lt_q
 rw [h,(zpow_right_strictMono₀ hq).injective.eq_iff,neg_inj]
section Aux
variable {S:Finset (FPlace K)} {n:ℕ} (a:CyclicAux S n)
private def aux:Char K:=⟨a.char,a.open_ker⟩
private lemma represent_finite (v:FPlace K) (hv:v∈S)
  (b:Br v.Completion) (hb:n•b=0):
  ∃ x,((aux a).atPlace (.finite v)).symbol x=b ∧
   (a.loc (.finite v) x).toAdd=invariant v.Completion b:=by
 let χ:Char v.Completion:=(aux a).atPlace (.finite v)
 have hd:n∣χ.order:=by
  apply dvd_trans (a.high v hv)
  change addOrderOf (χ.val (localFrob v.Completion))∣χ.order
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (χ.order_val _)
 have ht:χ.order•invariant v.Completion b=0:=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_trans
   (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul,hb,map_zero])) hd)
 obtain ⟨x,hx⟩:=(invariant_symbol_range (.finite v) χ _).mpr ((χ.mem_range _).mpr ht)
 refine ⟨x,invariant_injective (.finite v) hx, ?_⟩
 rw [a.loc_finite v hv x _ ((norm_iff v x _).mpr rfl)]
 exact (frob_formula (aux a) v (a.unram v hv) x).symm.trans hx
private lemma finprod_iff {ι:Type} (f:ι → QModZ):
  (∏ᶠ i,Multiplicative.ofAdd (f i))=1 ↔ (∑ᶠ i,f i)=0:=by
 by_cases h:(support f).Finite
 · have h':HasFiniteMulSupport (fun i => Multiplicative.ofAdd (f i)):=h
   rw [finsum_eq_sum _ h,finprod_eq_prod _ h', ← ofAdd_sum]
   rfl
 · rw [finsum_of_infinite_support h,finprod_of_infinite_mulSupport]
   · simp
   · exact h
include a in
private lemma exact_of_aux (b : ∀ v:Place K,Br v.Completion)
  (hb:{v | b v≠0}.Finite)
  (hS : ∀ v,b (.finite v)≠0 → v∈S) (hn : ∀ v,n•b v=0):
  (∃ x, ∀ v,loc v x=b v) ↔ (∑ᶠ v:Place K,invariant v.Completion (b v))=0:=by
 have step (v:Place K):
   ∃ y,((aux a).atPlace v).symbol y=b v ∧
    a.loc v y = .ofAdd (invariant v.Completion (b v))∧(b v=0 → y=1):=by
  by_cases h:b v=0
  · rw [h,map_zero]
    exact ⟨1,Char.symbol_one _,map_one _,fun _ => rfl⟩
  suffices ∃ y,((aux a).atPlace v).symbol y=b v ∧
    (a.loc v y).toAdd=invariant v.Completion (b v) by
   obtain ⟨y,h1,h2⟩:=this
   exact ⟨y,h1,h2,fun h0 => (h h0).elim⟩
  cases v with
  | finite v => exact represent_finite a v (hS _ h) _ (hn _)
  | infinite v => exact represent_arch v _ _ (a.char_real v) (a.loc_real v) _
 choose y hy hl hy0 using step
 have hf:{v | y v≠1}.Finite:=
  hb.subset fun v hv h => hv (hy0 v h)
 calc
  _ ↔ ∃ x, ∀ v,loc v x=((aux a).atPlace v).symbol (y v):=by simp only [hy]
  _ ↔ _:=by
   rw [lift_symbol_iff]
   refine (a.norm_iff y hf).trans ?_
   rw [finprod_congr hl]
   exact finprod_iff _
end Aux
lemma exact_global (b : ∀ v:Place K,Br v.Completion)
  (hb:{v | b v≠0}.Finite):
  (∃ x, ∀ v,loc v x=b v) ↔ (∑ᶠ v:Place K,invariant v.Completion (b v))=0:=by
 have hs:{v | b (.finite v)≠0}.Finite:=
  hb.preimage (f:=Place.finite) (fun _ _ _ _ => Place.finite.inj)
 let n := ∏ v∈hb.toFinset,addOrderOf (b v)
 have hn:0<n:=Finset.prod_pos fun _ _ => finite_order _
 obtain ⟨a⟩:=exists_cyclicAux hs.toFinset hn
 refine exact_of_aux a b hb (fun _ hv => hs.mem_toFinset.mpr hv) (fun v => ?_)
 by_cases hz:b v=0
 · rw [hz,smul_zero]
 · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (Finset.dvd_prod_of_mem (fun w => addOrderOf (b w)) (hb.mem_toFinset.mpr hz))
lemma res_loc (r:Ref K) (v:Place K):res (r v)=loc v:=
 res_independent _ _
def normalized:BHN:=
 {
  inv:=invariant
  bijective_local:=fun F _ _ => by
   rw [invariant_local]; exact (localInv F).bijective
  res_local:=by
   intro _ _ _ _ _ _ _ _ i x
   rw [invariant_local,invariant_local]
   exact localInv_res i x
  arch:=invariant_arch
  injective_global:=fun r x h =>
   inject_global x (by simpa only [res_loc] using h)
  finite_support:=fun r x => by
   simpa only [res_loc] using loc_finite x
  exact_global:=fun r y hy => by
   simpa only [res_loc] using exact_global y hy
  res_independent:=res_independent
 }
namespace Char
variable (χ:Char K)
private def art (v:Place K):v.Completionˣ →* Multiplicative QModZ where
 toFun x := .ofAdd (invariant v.Completion ((χ.atPlace v).symbol x))
 map_one':=by rw [symbol_one,map_zero]; rfl
 map_mul' _ _:=by rw [symbol_mul,map_add]; rfl
private lemma art_trivial (v:Place K) (x):
  χ.art v x=1 ↔ (χ.atPlace v).symbol x=0:=
 map_eq_zero_iff (invariant v.Completion) (invariant_injective v)
lemma artinLift:Nonempty (ArtinLift χ.hom):=by
 refine ⟨⟨χ.art, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
 · intro v
   ext t
   exact invariant_symbol_range v (χ.atPlace v) t.toAdd
 · intro v x
   exact (χ.art_trivial v x).trans ((χ.atPlace v).symbol_zero x)
 · intro v
   exact ((unram_finite χ v).symm.trans (unram_iff_units (F:=v.Completion) _)).trans
    (forall_congr' fun x => imp_congr_right fun _ => (χ.art_trivial (.finite v) x).symm)
 · intro v hv x m hm
   obtain rfl:=(norm_iff _ _ _).mp hm
   exact congrArg Multiplicative.ofAdd (frob_formula χ v hv x)
 · intro x
   change {v:Place K | ¬ χ.art v (inclUnit v x)=1}.Finite
   simp only [art_trivial, ← loc_symbol]
   exact loc_finite _
 · intro x
   change (∏ᶠ v:Place K,Multiplicative.ofAdd
    (invariant v.Completion ((χ.atPlace v).symbol (inclUnit v x))))=1
   rw [finprod_iff]
   simp only [← loc_symbol]
   exact (exact_global _ (loc_finite _)).mp ⟨_,fun _ => rfl⟩
end Char
end CurveBSD.BSD.Common.Br
end
section
open CurveBSD Representation
namespace CurveBSD.BSD.Common.EulerImpl
open CurveBSD
open Representation Representation
open scoped RepNotation
section
variable {K:Type} [Field K] [NumberField K] [Places K]
  (geo:Bool) (v:FPlace K)
private noncomputable def frob:
  Subgroup.normalizer (localInertia v.Completion:Set (GalAbs v.Completion)):=
 ⟨if geo then (localFrob _)⁻¹ else localFrob _,by
  rw [Subgroup.normalizer_eq_top_iff.mpr (by infer_instance)]
  trivial⟩
private lemma degree_frob:
  localDegreeMap _ (frob geo v).val=(if geo then ZHat.gen⁻¹ else ZHat.gen):=by
 cases geo <;> simp [frob]
variable {k V W:Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
private noncomputable def poly (τ:Representation k (GalAbs v.Completion) V):Polynomial k:=
 inertiaCharpoly τ _ (frob geo v)
private lemma poly_loc (ρ:Representation k (GalAbs K) V):
  poly geo v (ρ.pull v.loc.toMonoidHom)=frobPoly geo ρ v:=by
 rw [frobPoly_eq]
 refine inertiaCharpoly_pull ρ v.loc.toMonoidHom v.inertia _
  (v.frob geo) (frob geo v) rfl ?_
 have h:v.loc.toMonoidHom (frob geo v).val=(v.frob geo).val:=by
  cases geo
  · rfl
  · exact map_inv v.loc.toMonoidHom (localFrob _)
 rw [h,inv_mul_cancel]
 exact v.inertia.one_mem
private lemma poly_equiv [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {τ:Representation k (GalAbs v.Completion) V} {τ':Representation k (GalAbs v.Completion) W} (e:(Representation.Equiv τ τ')):
  poly geo v τ=poly geo v τ':=
 charpoly_inertiaRep_equiv e _ (frob geo v)
private lemma poly_pi {I:Type*} [Fintype I] {U:I → Type*}
  [∀ i,AddCommGroup (U i)] [∀ i,Module k (U i)] [∀ i,FiniteDimensional k (U i)]
  (τ : ∀ i,Representation k (GalAbs v.Completion) (U i)):
  poly geo v (pi τ) = ∏ i,poly geo v (τ i):=
 charpoly_inertiaRep_pi τ _ (frob geo v)
private lemma poly_coind [Infinite k] {L:Type} [Field L] [NumberField L] [Places L]
  [Algebra K L] (w:FPlace L) (r:GalAbs w.Completion →ₜ* (GalAbs v.Completion))
  [r.toMonoidHom.range.FiniteIndex]
  (hr : ∀ a,localDegreeMap _ (r a)=(localDegreeMap _ a)^w.inertiaDeg K)
  (τ:Representation k (GalAbs w.Completion) V):
  poly geo v (coind r.toMonoidHom τ) =
   (poly geo w τ).expand k (w.inertiaDeg K):=by
 refine inertiaCharpoly_coind_deg τ r.toMonoidHom
  (localDegreeMap _).toMonoidHom (localDegreeMap _).toMonoidHom
  _ _ (frob geo v) (frob geo w) _ (w.inertiaDeg_pos K)
  (ker_localDegreeMap _).symm (ker_localDegreeMap _).symm ?_
  (localDegreeMap_surjective _) ((degree_frob geo w).trans (degree_frob geo v).symm) hr
 change localDegreeMap _ _=_∨localDegreeMap _ _=_
 rw [degree_frob]
 split <;> simp
end
variable {K L:Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Places K] [Places L] [Algebra K L]
  {k V:Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]
  (geo:Bool) (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (ρ:Representation k (GalAbs L) V) (v:FPlace K)
private lemma localData:
  ∃ (r : ∀ w:{w:FPlace L // w.below K=v},
    GalAbs w.val.Completion →ₜ* GalAbs v.Completion), ∃ t,
   IsCMackey (GalAbs.restrict i) v.loc (fun w => w.val.loc) r t ∧
   (∀ w,Topology.IsOpenEmbedding (r w)) ∧
   (∀ w a,localDegreeMap _ (r w a)=(localDegreeMap _ a)^(w.val.inertiaDeg K)):=by
 have h:=Above.fiberF L v
 refine ⟨_,_,h.mackey i (Ref.canon K) (Ref.canon L),
  fun w => localRestrict_isOpenEmbedding (h.below w), ?_⟩
 rintro ⟨w,hw⟩
 let:=w.completionAlg hw
 exact (w.isCompletionTower hw).localDegreeMap_restrict (GalAbs.lift _ _)
private lemma finiteIndex {G H:Type} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [CompactSpace G]
  {φ:H →ₜ* G} (h:Topology.IsOpenEmbedding φ):φ.toMonoidHom.range.FiniteIndex:=
 Subgroup.finiteIndex_iff_finite_quotient.mpr
  (Subgroup.quotient_finite_of_isOpen _ h.isOpen_range)
lemma frobPoly_coind:
  frobPoly geo (coind (GalAbs.restrict i).toMonoidHom ρ) v =
   ∏ w:{w:FPlace L // w.below K=v},
    (frobPoly geo ρ w.val).expand k (w.val.inertiaDeg K):=by
 obtain ⟨r,t,sq,hr,hd⟩:=localData i v
 have : ∀ w,(r w).toMonoidHom.range.FiniteIndex:=fun w => finiteIndex (hr w)
 have:=finiteIndex (GalAbs.restrict_isOpenEmbedding i)
 rw [← poly_loc,poly_equiv geo v (sq.repEquiv ρ),poly_pi]
 refine Finset.prod_congr rfl fun w _ => ?_
 rw [poly_coind geo v w.val (r w) (hd w),poly_loc]
end CurveBSD.BSD.Common.EulerImpl
end
section
open Representation
namespace CurveBSD.BSD.Common
open Representation Representation
instance {K L:Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  (GalAbs.restrict i).toMonoidHom.range.FiniteIndex:=by
 have:=(GalAbs.cosetEquiv i).finite_iff.mpr inferInstance
 exact Subgroup.finiteIndex_iff_finite_quotient.mpr this
instance {K L:Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  (GalAbs.restrict i:GalAbs L →* GalAbs K).range.FiniteIndex:=
 inferInstanceAs (GalAbs.restrict i).toMonoidHom.range.FiniteIndex
variable {K L:Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Places K] [Places L] [Algebra K L]
  {k V:Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]
  (geo:Bool) (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (ρ:Representation k (GalAbs L) V) (v:FPlace K)
lemma frobPoly_coind:
  frobPoly geo (coind (GalAbs.restrict i).toMonoidHom ρ) v =
   ∏ w:{w:FPlace L // w.below K=v},
    (frobPoly geo ρ w.val).expand k (w.val.inertiaDeg K):=by
 exact EulerImpl.frobPoly_coind geo i ρ v
end CurveBSD.BSD.Common
end
