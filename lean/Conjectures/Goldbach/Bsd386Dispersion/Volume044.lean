import Conjectures.Goldbach.Bsd386Dispersion.Volume043
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Localization.Linear
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
open Arena
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι}
structure Core (A:Arena K z) (c:ι → Base) extends Foundation K where
 proj:Page → Cell → X → X
 continuous (P U):Continuous (proj P U)
 Holds : ∀ s:A.State,X → s.R → Prop
 more {s:A.State} {x u}:Holds s x u →
  ∀ ⦃w⦄ (l:s.w≤w),Holds (s.up l) x u
 dense:Dense {x:X | ∀ᶠ s in A.gen, ∃ u,Holds s x u}
 scalar (s:A.State) k:Holds s (algebraMap K X k) (algebraMap K s.R k)
 add {s x y u v}:Holds s x u → Holds s y v → Holds s (x+y) (u+v)
 mul {s x y u v}:Holds s x u → Holds s y v → Holds s (x*y) (u*v)
 part {s x u P U v}:Holds s x u → Part s.w c P U u v → Holds s (proj P U x) v
 sound {s x u b}:Holds s x u → Deep b x → Val s.w c b u
 reflect {x b}:(∀ᶠ s in A.gen, ∃ u,Holds s x u∧Val s.w c b u) → Deep b x
 vanish {s:A.State} {u}:Like s.w c u 0 → Holds s 0 u
variable {A:Arena K z} {c:ι → Base}
lemma Focus.exists_core {α:Type} (F:Focus A c α):
  ∃ D:Core A c, ∀ i, ∃ x, ∀ s,D.Holds s x (F.atom s.j i):=by
 obtain ⟨D⟩:=F.stage
 choose proj cont pc using D.projection
 refine ⟨{
  toFoundation:=D.toFoundation
  proj:=proj
  continuous:=cont
  Holds:=fun s x u => ∃ t,D.den t=x∧F.In s t u
  more := ?_
  dense := ?_
  scalar:=fun _ _ => ⟨_,D.scalar _,.scalar _⟩
  add := ?_
  mul := ?_
  part := ?_
  sound := ?_
  reflect := ?_
  vanish := ?_ },fun i => ⟨D.den (.atom i),fun _ => ⟨_,rfl,.atom _⟩⟩⟩
 · rintro _ _ _ ⟨_,rfl,h⟩ _ l; exact ⟨_,rfl,h.mono l⟩
 · apply Dense.mono _ D.dense
   rintro _ ⟨t,rfl⟩
   filter_upwards [F.realized t] with _ ⟨_,h⟩ using ⟨_,_,rfl,h⟩
 · rintro _ _ _ _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩; exact ⟨_,D.add _ _,h.add k⟩
 · rintro _ _ _ _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩; exact ⟨_,D.mul _ _,h.mul k⟩
 · rintro _ _ _ _ _ _ ⟨_,rfl,h⟩ p
   exact ⟨_,(pc _ _ _).symm,h.proj p⟩
 · rintro _ _ _ _ ⟨_,rfl,h⟩ d
   exact (D.deep _ _).mp d _ _ h
 · intro x b h
   obtain ⟨_,_,⟨t,rfl,_⟩,_⟩:=h.exists
   rw [D.deep,F.level_iff]
   filter_upwards [h,F.realized t] with s ⟨u,⟨r,e,k⟩,v⟩ ⟨y,l⟩
   have eq:Like s.w c u y:=fun a =>
    (D.deep a (r.sub t)).mp (by rw [D.sub,e,sub_self]; exact .zero _)
     _ _ (Focus.Stage.render_sub k l)
   exact ⟨_,l,eq.val v⟩
 · intro s u h
   refine ⟨.const 0,by simp [D.scalar],?_⟩
   simpa [Focus.In,Render]
namespace Core
variable {D:Core A c} {x y:D.X} {s:A.State} {u v:s.R}
 {P Q:Page} {U V:Cell} {b h:ℝ} {α:Type}
lemma zero (D:Core A c) (s:A.State):D.Holds s 0 0:=by simpa using D.scalar s 0
lemma holds_one (D:Core A c) (s:A.State):D.Holds s 1 1:=by simpa using D.scalar s 1
namespace Holds
lemma add (a:D.Holds s x u) (e:D.Holds s y v):D.Holds s (x+y) (u+v):=D.add a e
lemma mul (a:D.Holds s x u) (e:D.Holds s y v):D.Holds s (x*y) (u*v):=D.mul a e
lemma smul (a:D.Holds s x u) (k:K):D.Holds s (k•x) (k•u):=by
 rw [Algebra.smul_def,Algebra.smul_def]
 exact (D.scalar s k).mul a
lemma neg (a:D.Holds s x u):D.Holds s (-x) (-u):=by
 simpa using a.smul (-1:K)
lemma sub (a:D.Holds s x u) (e:D.Holds s y v):D.Holds s (x-y) (u-v):=by
 simpa only [sub_eq_add_neg] using a.add e.neg
lemma part (a:D.Holds s x u) (p:Part s.w c P U u v):
  D.Holds s (D.proj P U x) v:=D.part a p
lemma val (a:D.Holds s x u) (dp:Deep b x):Val s.w c b u:=
 D.sound a dp
lemma bounded (a:D.Holds s x u):Bounded s.w c u:=
 (a.val (.of_log x)).bounded
lemma uniq (a:D.Holds s x u) (e:D.Holds s x v):
  Like s.w c u v:=
 fun _ => (a.sub e).val (by simp)
lemma like (a:D.Holds s x u) (l:Like s.w c u v):
  D.Holds s x v:=by
 have z:Like s.w c (v-u) 0:=by simpa using l.symm.sub (Like.refl (x:=u))
 simpa using (D.vanish z).add a
lemma congr (a:D.Holds s x u) (e : ∀ᶠ i in z.ul,u i=v i):
  D.Holds s x v:=
 a.like (.congr e)
lemma sum {t:Finset α} {x:α → D.X} {u:α → s.R}
  (h : ∀ i∈t,D.Holds s (x i) (u i)):
  D.Holds s (∑ i∈t,x i) (∑ i∈t,u i):=by
 classical
 induction t using Finset.induction_on with
 | empty => simpa using D.zero s
 | @insert _ _ hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   simp only [Finset.mem_insert,forall_eq_or_imp] at h
   exact h.1.add (ih h.2)
lemma prod {t:Finset α} {x:α → D.X} {u:α → s.R}
  (h : ∀ i∈t,D.Holds s (x i) (u i)):
  D.Holds s (∏ i∈t,x i) (∏ i∈t,u i):=by
 classical
 induction t using Finset.induction_on with
 | empty => simpa using D.holds_one s
 | @insert _ _ hi ih =>
   rw [Finset.prod_insert hi,Finset.prod_insert hi]
   simp only [Finset.mem_insert,forall_eq_or_imp] at h
   exact h.1.mul (ih h.2)
end Holds
lemma eq_zero (a : ∀ᶠ s in A.gen,D.Holds s x 0):x=0:=by
 refine Deep.eq_zero fun b => D.reflect ?_
 filter_upwards [a] with _ h using ⟨_,h,.zero⟩
lemma eq (a : ∀ᶠ s in A.gen, ∃ u,D.Holds s x u∧D.Holds s y u):x=y:=by
 refine sub_eq_zero.mp (eq_zero ?_)
 filter_upwards [a] with _ ⟨_,h,k⟩
 simpa using h.sub k
def Here (D:Core A c) (x:D.X):Prop:=
 ∀ᶠ s in A.gen, ∃ u,D.Holds s x u
lemma Here.split (a:D.Here x) (P:Page) (U:Cell):
  ∀ᶠ s in A.gen, ∃ u v,D.Holds s x u∧Piece s.w c P U u v:=by
 intro s _ f
 obtain ⟨_,p,u,h⟩:=Arena.peel a s f
 obtain ⟨_,v,k,g⟩:=BN.split P U f h.bounded
 exact ⟨_,p.trans k,fun _ l => ⟨u,v,D.more h (k.le.trans l),g.mono l⟩⟩
lemma Here.parts (a:D.Here x) (P:Page) (U:Cell):
  ∀ᶠ s in A.gen, ∀ u,D.Holds s x u → ∃ v,Part s.w c P U u v:=by
 filter_upwards [a.split P U] with _ ⟨_,v,h,p⟩ _ k
 exact ⟨v,p.part.congr (h.uniq k) .refl⟩
lemma Here.proj (a:D.Here x) (P:Page) (U:Cell):
  D.Here (D.proj P U x):=by
 filter_upwards [a.split P U] with _ ⟨_,v,h,p⟩ using ⟨v,h.part p.part⟩
variable (D)
lemma ind (x:D.X) {p:D.X → Prop}
  (closed:IsClosed {x | p x}) (here : ∀ x,D.Here x → p x):p x:=
 D.dense.denseRange_val.induction_on x closed (fun y => here _ y.property)
lemma ind₂ (x y:D.X) {p:D.X → D.X → Prop}
  (closed:IsClosed {z:D.X×D.X | p z.1 z.2})
  (here : ∀ x y,D.Here x → D.Here y → p x y):p x y:=
 D.dense.denseRange_val.induction_on₂ closed (fun x y => here _ _ x.property y.property) x y
lemma ind_pi (x:α → D.X) {p:(α → D.X) → Prop}
  (closed:IsClosed {x | p x}) (here : ∀ x,(∀ i,D.Here (x i)) → p x):p x:=
 (DenseRange.piMap fun _ => D.dense.denseRange_val).induction_on x closed
  (fun y => here _ fun i => (y i).property)
variable (P U)
lemma proj_add (x y:D.X):
  D.proj P U (x+y)=D.proj P U x+D.proj P U y:=by
 induction x,y using D.ind₂ with
 | closed => have := @Core.continuous; exact isClosed_eq (by fun_prop) (by fun_prop)
 | here x y a b =>
   apply eq
   filter_upwards [a.split P U,b.split P U] with _ ⟨_,_,g,p⟩ ⟨_,_,k,q⟩
   exact ⟨_,(g.add k).part (p.part.add q.part),(g.part p.part).add (k.part q.part)⟩
lemma proj_zero:D.proj P U 0=0:=by simpa using D.proj_add P U 0 0
lemma proj_smul (r:K) (x:D.X):
  D.proj P U (r•x)=r•D.proj P U x:=by
 induction x using D.ind with
 | closed => have := @Core.continuous; exact isClosed_eq (by fun_prop) (by fun_prop)
 | here _ a =>
   apply eq
   filter_upwards [a.split P U] with _ ⟨_,_,g,p⟩
   exact ⟨_,(g.smul r).part (p.part.smul r),(g.part p.part).smul r⟩
lemma proj_norm (x:D.X):
  ‖D.proj P U x‖ ≤ ‖x‖ := by
 induction x using D.ind with
 | closed => have := @Core.continuous; exact isClosed_le (by fun_prop) (by fun_prop)
 | here _ a =>
   refine Deep.norm_le_of_forall (fun _ d => D.reflect ?_) (norm_nonneg _)
   filter_upwards [a.split P U] with _ ⟨_,_,g,p⟩
   exact ⟨_,g.part p.part,p.part.val (g.val d)⟩
lemma proj_top (x:D.X):D.proj P ⊤ x=x:=by
 induction x using D.ind with
 | closed => have := @Core.continuous; exact isClosed_eq (by fun_prop) (by fun_prop)
 | here _ a =>
   apply eq
   filter_upwards [a] with _ ⟨_,g⟩ using ⟨_,g.part Patch.top,g⟩
lemma proj_proj (V) (x:D.X):
  D.proj P U (D.proj P V x)=D.proj P (U⊓V) x:=by
 induction x using D.ind with
 | closed => have := @Core.continuous; exact isClosed_eq (by fun_prop) (by fun_prop)
 | here _ a =>
   rw [inf_comm]
   apply eq
   filter_upwards [a.split P V,(a.proj P V).parts P U] with _ ⟨_,_,g,p⟩ k
   have a:=g.part p.part
   obtain ⟨_,q⟩:=k _ a
   exact ⟨_,a.part q,g.part (p.part.inf q)⟩
lemma proj_tiling {t:Finset α} {V:α → Cell} (l:Tiling U t V) (x:D.X):
  ∑ i∈t,D.proj P (V i) x=D.proj P U x:=by
 induction x using D.ind with
 | closed => have := @Core.continuous; exact isClosed_eq (by fun_prop) (by fun_prop)
 | here x a =>
   apply eq
   filter_upwards [a,(eventually_all_finset t).mpr (fun i _ => a.parts P (V i))]
    with _ ⟨_,g⟩ k
   choose! y p using fun i m => k i m _ g
   exact ⟨_,Holds.sum (fun i m => g.part (p i m)),g.part (Patch.tiling l p)⟩
lemma proj_absorb {d e:Plane} (l:P.place d=Q.place e) (b:ℝ) (x:D.X):
  D.proj Q (.cut e b) (D.proj P (.cut d b) x)=D.proj P (.cut d b) x:=by
 by_cases hb:b=0
 · simp [hb,D.proj_top]
 induction x using D.ind with
 | closed => have := @Core.continuous; exact isClosed_eq (by fun_prop) (by fun_prop)
 | here x a =>
   apply eq
   let U:=Cell.cut d b
   filter_upwards [a.split P U,(a.proj P U).parts Q (.cut e b)] with _ ⟨_,_,g,p⟩ k
   have r:=g.part p.part
   obtain ⟨_,q⟩:=k _ r
   have m:=p.weight r.bounded (fun _ m => ((Cell.mem_cut hb).mp m).le)
   exact ⟨_,(r.part q).like ((m.change_page l).absorb hb q),r⟩
variable {D}
lemma proj_of_weight {d:Plane} (pos : ∀ q∈U,h<⟪d,q⟫)
  (w : ∀ᶠ s in A.gen, ∃ u,D.Holds s x u∧Weight s.w c P d h u):
  D.proj P U x=0:=by
 have a:D.Here x:=by
  filter_upwards [w] with _ ⟨_,g,_⟩ using ⟨_,g⟩
 apply eq_zero
 filter_upwards [w,a.parts P U] with _ ⟨_,g,k⟩ r
 obtain ⟨_,p⟩:=r _ g
 exact (g.part p).like (k.separated p pos)
lemma proj_prod {t:Finset α} {V:α → Cell}
  (l : ¬ ∃ q:α → Plane,(∀ i∈t,q i∈V i) ∧ ∑ i∈t,q i∈U)
  (x:α → D.X):
  D.proj P U (∏ i∈t,D.proj P (V i) (x i))=0:=by
 induction x using D.ind_pi with
 | closed => have := @Core.continuous; exact isClosed_eq (by fun_prop) (by fun_prop)
 | here x a =>
   obtain ⟨_,_,v,pos⟩:=separate_sum l
   apply proj_of_weight _ _ pos
   filter_upwards [(eventually_all_finset t).mpr (fun i _ => (a i).split P (V i))] with _ k
   choose! x y g p using k
   have r:=fun i m => (g i m).part (p i m).part
   exact ⟨_,Holds.prod r,
    Weight.prod (fun i m => (p i m).weight (r i m).bounded (v i m))⟩
def prism (D:Core A c):Prism D.X where
 proj P U:=⟨⟨D.proj P U,D.proj_zero P U⟩,D.proj_add P U⟩
 proj_top:=D.proj_top
 proj_proj:=D.proj_proj
 proj_tiling _ _ _ _ _ k:=D.proj_tiling _ _ k
 prod_support P {U α s V x} hx n:=by
  by_contra no
  have:=D.proj_prod P U no x
  change ∀ i∈s,D.proj P (V i) (x i)=x i at hx
  rw [Finset.prod_congr rfl hx] at this
  exact n this
 proj_absorb h:=D.proj_absorb _ h
def band (D:Core A c):BandAlg K where
 carrier:=D.X
 norm_pow:=D.pow
 pr:=D.prism
 proj_norm_le:=D.proj_norm
 proj_smul:=D.proj_smul
end Core
end BSD.H.BN
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
 {f:R →+* S} {g:R →+* T} {X Y Z:Sch R}
namespace LineBundle
structure VecRaw {P:Type} (M:P → LineMod S) where
 point:P
 val:M point
abbrev Vec (L:LineBundle X) (f:R →+* S):=VecRaw (P:=X.pt f) L.fiber
def mapVec (L:LineBundle X) (i:S →+* T) (h:i.comp f=g) (z:L.Vec f):L.Vec g:=
 ⟨_,L.map i h rfl z.val⟩
lemma mapVec_mk (L:LineBundle X) {x:X.pt f} {y:X.pt g}
  (i:S →+* T) (h:i.comp f=g) (e:X.map i h x=y)
  (a:L.fiber x):
  L.mapVec i h ⟨x,a⟩=⟨y,L.map i h e a⟩:=by subst y; rfl
namespace VecRep
variable (L:LineBundle X)
private def F:X.RelFun where
 pt:=L.Vec
 map:=L.mapVec
 proj:=VecRaw.point
 naturality _ _ _:=rfl
variable (x:X.pt f)
private abbrev D:=(L⁻¹).fiber x
private abbrev Alg:=SymmetricAlgebra S (D L x)
private abbrev gen:=SymmetricAlgebra.ι S (D L x)
variable (i:S →+* T)
private abbrev Fiber (i:S →+* T):=(F L).fiberPt x i
private abbrev Probe (i:S →+* T):=
 (Sch.spec (algebraMap S (Alg L x))).pt i
private def eval (y:Fiber L x i) (d:D L x):T:=
 L.pair _ ((L⁻¹).map i rfl y.property.symm d) y.val.val
private lemma lift (y:Fiber L x i):
  ∃ p:Probe L x i, ∀ d,p.val (gen L x d)=eval L x i y d:=by
 let:=i.toAlgebra
 let g:D L x →ₗ[S] T:={
  toFun:=eval L x i y
  map_add':=by intros; simp [eval] <;> rfl
  map_smul':=by
   intros; rw [RingHom.id_apply,Algebra.smul_def]; simp [eval]; rfl }
 exact ⟨⟨_,(SymmetricAlgebra.lift g).comp_algebraMap⟩,
  fun d => SymmetricAlgebra.lift_ι_apply g d⟩
private def send (y:Fiber L x i):Probe L x i:=(lift L x i y).choose
private lemma formula (y d):(send L x i y).val (gen L x d)=eval L x i y d:=
 (lift L x i y).choose_spec d
private lemma ext {p q:Probe L x i}
  (h : ∀ d,p.val (gen L x d)=q.val (gen L x d)):p=q:=by
 let:=i.toAlgebra
 let b (p:Probe L x i):Alg L x →ₐ[S] T:=
  ⟨p.val,DFunLike.congr_fun p.property⟩
 have e:b p=b q:=SymmetricAlgebra.algHom_ext (LinearMap.ext h)
 exact Subtype.ext (congrArg AlgHom.toRingHom e)
private lemma bijective:Function.Bijective (send L x i):=by
 let t:=L.map i (g:=i.comp f) rfl (x:=x) rfl
 constructor
 · intro y z h
   have e d:eval L x i y d=eval L x i z d:=by rw [← formula,← formula,h]
   rcases y with ⟨⟨a,v⟩,ha⟩
   rcases z with ⟨⟨b,w⟩,hb⟩
   change a=_ at ha
   change b=_ at hb
   subst a b
   have:v=w:=t.ext_pair' e
   subst w; rfl
 · intro p
   let m:(D L x) →ₛₗ[i] T:={
    toFun:=fun d => p.val (gen L x d)
    map_add':=by intros; simp
    map_smul':=by
     intro r d; rw [map_smul,Algebra.smul_def,map_mul, ← DFunLike.congr_fun p.property r]; rfl }
   obtain ⟨v,e⟩:=t.exists_pair' m
   refine ⟨⟨⟨_,v⟩,rfl⟩,ext _ _ _ fun d => ?_⟩
   rw [formula]
   exact e d
private lemma naturality {U:Type} [CommRing U] {j:S →+* U}
  (k:T →+* U) (w:k.comp i=j) (y:Fiber L x i):
  send L x j ((F L).fiberMap x k w y) =
   (Sch.spec _).map k w (send L x i y):=by
 subst j
 refine ext _ _ _ fun d => ?_
 rw [formula]
 change _=k ((send L x i y).val _)
 erw [formula,eval,eval,← L.pair_map k rfl rfl,(L⁻¹).map_map]
 rfl
private lemma represents:(F L).Representable:=
 fun x => SchemeModel.of_bijective (Sch.spec _) (send L x)
  (fun k w y => naturality _ _ _ k w y) (bijective L x)
end VecRep
variable (L:LineBundle X)
lemma vectorsRepresentable:
  Nonempty (SchemeModel (fun f => L.Vec f) (fun i h => L.mapVec i h)):=
 (VecRep.F L).representable (VecRep.represents L)
abbrev vectors:Sch R where
 pt:=L.Vec
 map:=L.mapVec
 representable:=L.vectorsRepresentable
def vectorProj:L.vectors ⟶ X where
 app _:=VecRaw.point
 naturality _ _ _:=rfl
def taut:(L.pull L.vectorProj).Section where
 app:=VecRaw.val
 naturality:=by
  intro S T _ _ f g x y i h e
  subst y; rfl
def vectorPull (u:Y ⟶ X):(L.pull u).vectors ⟶ L.vectors where
 app _ z:=⟨u.app _ z.point,z.val⟩
 naturality i h z:=(L.mapVec_mk i h (point_naturality u rfl) z.val).symm
@[simp] lemma vectorPull_proj (u:Y ⟶ X):
  L.vectorPull u ≫ L.vectorProj=(L.pull u).vectorProj ≫ u:=rfl
def vectorLift (u:Y ⟶ X) (s:(L.pull u).Section):Y ⟶ L.vectors where
 app _ y:=⟨u.app _ y,s.app y⟩
 naturality i h y:=
  (congrArg (VecRaw.mk (M:=L.fiber) (u.app _ (Y.map i h y)))
   (s.naturality (x:=y) i h rfl).symm).trans
   (L.mapVec_mk i h (point_naturality u rfl) (s.app y)).symm
@[simp] lemma vectorLift_proj (u:Y ⟶ X) (s:(L.pull u).Section):
  L.vectorLift u s ≫ L.vectorProj=u:=rfl
lemma vectorLift_taut (j:Y ⟶ L.vectors):
  L.vectorLift (j ≫ L.vectorProj) (L.taut.pull j)=j:=rfl
lemma exists_vectorLift {j:Y ⟶ L.vectors} {u:Y ⟶ X}
  (h:j ≫ L.vectorProj=u) : ∃ s,L.vectorLift u s=j:=by
 subst u; exact ⟨_,L.vectorLift_taut j⟩
lemma vectorLift_injective (u:Y ⟶ X):Function.Injective (L.vectorLift u):=by
 intro s t e
 refine Section.ext fun y => ?_
 exact (VecRaw.mk.inj ((congrArg (fun φ:Sch.NatHom _ _ => φ.app _ y) e))).2.eq
variable {L} {M:LineBundle X}
def Section.hom (s:L.Section):X ⟶ L.vectors:=
 L.vectorLift (𝟙 X) s
@[simp] lemma Section.hom_proj (s:L.Section):
  s.hom ≫ L.vectorProj=𝟙 X:=rfl
lemma Section.hom_injective:Function.Injective (hom (L:=L)):=L.vectorLift_injective (𝟙 X)
end LineBundle
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory Limits
variable {R:Type} [CommRing R]
variable {X Y Z:Sch R}
namespace LineBundle
local instance:IsZariskiLocalAtTarget (@Smooth:MorphismProperty Scheme.{0}):=
 HasRingHomProperty.instIsZariskiLocalAtTarget (@Smooth:MorphismProperty Scheme.{0})
local instance:IsZariskiLocalAtTarget (@IsAffineHom:MorphismProperty Scheme.{0}):=
 @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
local instance:MorphismProperty.RespectsIso (@IsAffineHom:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
variable (L:LineBundle X)
lemma framesRepresentable_impl:
  Nonempty (SchemeModel (fun f => L.Total f) (fun i h => L.mapTotal i h)):=by
 refine SchemeModel.of_equiv L.taut.basicOpen.obj (fun f => ?_) ?_
 · exact {
    toFun:=fun z => ⟨⟨z.point,z.frame.val⟩,z.frame.spans⟩
    invFun:=fun z => ⟨z.val.point,⟨z.val.val,z.property⟩⟩
    left_inv:=fun _ => rfl
    right_inv:=fun _ => rfl }
 · intros; rfl
namespace Props
abbrev frames (L:LineBundle X):Sch R where
 pt:=L.Total
 map:=L.mapTotal
 representable:=L.framesRepresentable_impl
def proj:frames L ⟶ X where
 app _ z:=z.point
 naturality _ _ _:=rfl
def pullFrame (u:Y ⟶ X):frames (L.pull u) ⟶ frames L where
 app _ z:=⟨u.app _ z.point,z.frame⟩
 naturality i h z:=Total.mapTo_eq (L:=L) ⟨u.app _ z.point,z.frame⟩ i h (point_naturality u rfl)
lemma frame_pb (u:Y ⟶ X):
  Sch.PtPullback (pullFrame L u) (proj (L.pull u)) (proj L) u where
 w:=rfl
 ext:=by
  rintro _ _ _ ⟨x,a⟩ ⟨y,b⟩ e (rfl:x=y)
  exact congrArg _ ((TotalRaw.mk.inj e).2.eq)
 lift:=by
  rintro _ _ _ ⟨x,a⟩ y (rfl:x=_)
  exact ⟨⟨y,a⟩,rfl,rfl⟩
lemma vector_pb (u:Y ⟶ X):
  Sch.PtPullback (L.vectorPull u) (L.pull u).vectorProj L.vectorProj u where
 w:=rfl
 ext:=by
  rintro _ _ _ ⟨x,a⟩ ⟨y,b⟩ e (rfl:x=y)
  exact congrArg _ ((VecRaw.mk.inj e).2.eq)
 lift:=by
  rintro _ _ _ ⟨x,a⟩ y (rfl:x=_)
  exact ⟨⟨y,a⟩,rfl,rfl⟩
variable {S:Type} [CommRing S] {f:R →+* S}
def terminal:X ⟶ (GS.trivial R).space where
 app _ _:=⟨⟩
 naturality _ _ _:=rfl
variable {L} (e:L.Iso 1)
def vecCoord:L.vectors ⟶ (GS.Ga R).space where
 app _ z:=e.app z.point z.val
 naturality i h z:=(e.naturality i h rfl z.val).symm
lemma vec_prod:
  Sch.PtPullback (vecCoord e) L.vectorProj (0:GS.Ga R ⟶ GS.trivial R).space terminal where
 w:=rfl
 ext:=by
  rintro _ _ _ ⟨x,a⟩ ⟨y,b⟩ p (rfl:x=y)
  exact congrArg _ ((e.app x).injective p)
 lift a x _:=⟨⟨x,(e.app x).symm a⟩,(e.app x).apply_symm_apply a,rfl⟩
lemma coord_unit (z:L.Total f):IsUnit (e.app z.point z.frame.val:S):=
 (LineMod.isFrame_one _).mp (z.frame.map (e.app z.point)).spans
def frameCoord:frames L ⟶ (GS.Gm R).space where
 app _ z:=Additive.ofMul (coord_unit e z).unit
 naturality i h z:=
  Additive.toMul.injective (Units.ext (e.naturality i h rfl z.frame.val).symm)
lemma frame_prod:
  Sch.PtPullback (frameCoord e) (proj L) (0:GS.Gm R ⟶ GS.trivial R).space terminal where
 w:=rfl
 ext:=by
  rintro S _ _ ⟨x,a⟩ ⟨y,b⟩ p (rfl:x=y)
  refine congrArg _ (LineMod.Frame.ext ((e.app x).injective ?_))
  exact congrArg (fun z:Additive Sˣ => z.toMul.val) p
 lift:=by
  intro S _ f a x _
  change Additive Sˣ at a
  let w:(1:LineMod S).Frame:=⟨a.toMul.val,(LineMod.isFrame_one _).mpr a.toMul.isUnit⟩
  exact ⟨⟨x,w.map (e.app x).symm⟩,
   Additive.toMul.injective (Units.ext ((e.app x).apply_symm_apply w.val)),rfl⟩
variable (L) (P:MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
lemma of_trivializations (q:Y ⟶ X)
  (h : ∀ {Z:Sch R} (u:Z ⟶ X),(L.pull u).Iso 1 →
   ∃ (W:Sch R) (a:W ⟶ Y) (b:W ⟶ Z),Sch.PtPullback a b q u∧P b.scheme.left):
  P q.scheme.left:=by
 obtain ⟨I,c,hc,ec⟩:=L.exists_trivial_atlas
 let C:X.scheme.left.OpenCover:=
  Scheme.Cover.mkOfCovers I _ (fun i => (c i).hom.scheme.left)
   (fun p => by
    change ∃ j,p∈Set.range (c j).hom.scheme.left
    simp only [Sch.AffChart.range_hom]
    exact hc p)
 refine IsZariskiLocalAtTarget.of_openCover (P:=P) C fun i => ?_
 obtain ⟨W,a,b,s,hb⟩:=h (c i).hom (ec i).some
 change P (pullback.snd q.scheme.left (c i).hom.scheme.left)
 rw [← P.cancel_left_of_respectsIso s.scheme.isoPullback.hom,s.scheme.isoPullback_hom_snd]
 exact hb
variable [P.IsStableUnderBaseChange]
lemma vector_prop (h:P (0:GS.Ga R ⟶ GS.trivial R).scheme.left):
  P L.vectorProj.scheme.left:=
 of_trivializations L P L.vectorProj fun u e =>
  ⟨_,_,_,vector_pb L u,P.of_isPullback (vec_prod e).scheme h⟩
lemma frame_prop (h:P (0:GS.Gm R ⟶ GS.trivial R).scheme.left):
  P (proj L).scheme.left:=
 of_trivializations L P (proj L) fun u e =>
  ⟨_,_,_,frame_pb L u,P.of_isPullback (frame_prod e).scheme h⟩
lemma vector_properties:
  Smooth L.vectorProj.scheme.left ∧
  Surjective L.vectorProj.scheme.left ∧
  IsAffineHom L.vectorProj.scheme.left:=by
 have h:=GS.SmoothExact.left (GS.Ga R)
 refine ⟨vector_prop L _ h.smooth,vector_prop L _ h.surjective,vector_prop L _ ?_⟩
 apply (GS.prop_to_trivial _ _).mpr
 apply (Sch.prop_model_iff _ (GS.Ga.model R) _).mp
 change IsAffineHom (spMap _)
 infer_instance
end Props
lemma frames_properties_impl:
  Smooth (Props.proj L).scheme.left ∧
  Surjective (Props.proj L).scheme.left ∧
  IsAffineHom (Props.proj L).scheme.left:=by
 have h:=GS.SmoothExact.left (GS.Gm R)
 refine ⟨Props.frame_prop L _ h.smooth,Props.frame_prop L _ h.surjective,
  Props.frame_prop L _ ?_⟩
 apply (GS.prop_to_trivial _ _).mpr
 apply (Sch.prop_model_iff _ (GS.Gm.model R) _).mp
 change IsAffineHom (spMap _)
 infer_instance
end LineBundle
end CurveBSD.BSD.Common
end
section
open CurveBSD Representation
namespace CurveBSD
open CurveBSD
open Matrix
open scoped ComplexConjugate RepNotation BigOperators
namespace Representation
open Representation
variable {G H k V:Type*} [Monoid G] [Monoid H] [Field k]
  [AddCommGroup V] [Module k V] (ρ:Representation k G V)
  (φ:H →* G)
@[simp] lemma character_pull (x:H):
  (ρ.pull φ).character x=ρ.character (φ x):=rfl
def subrepresentationPull (hφ:Function.Surjective φ):
  Subrepresentation ρ ≃o Subrepresentation (ρ.pull φ) where
 toFun P:=⟨P.toSubmodule,fun g => P.apply_mem_toSubmodule (φ g)⟩
 invFun P:=⟨P.toSubmodule,fun g => by
  obtain ⟨x,rfl⟩:=hφ g
  exact P.apply_mem_toSubmodule x⟩
 left_inv _:=rfl
 right_inv _:=rfl
 map_rel_iff':=Iff.rfl
lemma irreducible_pull_iff (hφ:Function.Surjective φ):
  (ρ.pull φ).IsIrreducible ↔ ρ.IsIrreducible:=
 (subrepresentationPull ρ φ hφ).isSimpleOrder_iff.symm
end Representation
namespace BSD.Common
namespace Law
lemma expect_uniform_complex {α:Type*} [Fintype α] [Nonempty α] (f:α → ℂ):
  (uniform α).expect f=𝔼 a,f a:=by
 rw [expect_uniform,Nat.card_eq_fintype_card,Fintype.expect_eq_sum_div_card]
 simp [Complex.real_smul,div_eq_inv_mul]
end Law
lemma expect_surject_complex {G H:Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  (φ:H →* G) (hφ:Function.Surjective φ) (f:G → ℂ):
  𝔼 x,f (φ x)=𝔼 g,f g:=by
 rw [← Law.expect_uniform_complex, ← Law.expect_uniform_complex,
  ← Law.expect_map,Law.map_uniform_of_surjective _ hφ]
namespace Irr
variable {G H:Type} [Group G] [Group H] [Finite G]
  (φ:H →* G) (hφ:Function.Surjective φ)
def inflate (r:Irr G):Irr H:=
 of (r.rep.pull φ) ((Representation.irreducible_pull_iff _ _ hφ).mpr inferInstance)
@[simp] lemma char_inflate (r:Irr G) (x:H):
  (inflate φ hφ r).char x=r.char (φ x):=by simp [inflate]
@[simp] lemma d_inflate (r:Irr G):
  (inflate φ hφ r).d=r.d:=by
 apply Nat.cast_injective (R:=ℂ)
 rw [← char_one,char_inflate,map_one,char_one]
lemma inflate_injective:Function.Injective (inflate φ hφ):=by
 intro r s he
 apply Irr.ext
 funext g
 obtain ⟨x,rfl⟩:=hφ g
 rw [← char_inflate φ hφ,he,char_inflate]
@[simp] lemma inflate_one [Finite H]:inflate φ hφ 1=1:=by apply Irr.ext; funext x; simp
@[simp] lemma inflate_star [Finite H] (r:Irr G):
  inflate φ hφ (star r)=star (inflate φ hφ r):=by apply Irr.ext; funext x; simp
variable [Finite H] (r:Irr G)
lemma trace_inflate (f:G → ℂ) (x:H):
  ((inflate φ hφ r).fourier (f∘φ)*(inflate φ hφ r).matrix x).trace =
   (r.fourier f*r.matrix (φ x)).trace:=by
 let:=Fintype.ofFinite G
 let:=Fintype.ofFinite H
 simp_rw [trace_fourier_mul_matrix,Function.comp_apply,char_inflate,map_mul,map_inv]
 exact expect_surject_complex φ hφ (fun g => f g*r.char (g⁻¹*φ x))
lemma pairing_inflate (f h:G → ℂ):
  ((inflate φ hφ r).fourier (f∘φ)*((inflate φ hφ r).fourier (h∘φ))ᴴ).trace =
   (r.fourier f*(r.fourier h)ᴴ).trace:=by
 let:=Fintype.ofFinite G
 let:=Fintype.ofFinite H
 simp_rw [trace_mul_fourier_conjTranspose,trace_inflate,Function.comp_apply]
 exact expect_surject_complex φ hφ (fun g => (r.fourier f*r.matrix g).trace*conj (h g))
lemma fourier_new (f:G → ℂ) {s:Irr H} (hs:s∉Set.range (inflate φ hφ)):
  s.fourier (f∘φ)=0:=by
 classical
 let A (r:Irr H):=if r∈Set.range (inflate φ hφ) then r.fourier (f∘φ) else 0
 have h:fourierEquiv (f∘φ)=A:=by
  apply fourierEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext x
  rw [fourierEquiv_symm_apply,Function.comp_apply, ← inversion f]
  apply Fintype.sum_of_injective _ (inflate_injective φ hφ)
  · intro r hr
    simp [show A r=0 from ite_eq_right hr]
  · intro r
    simp [A,trace_inflate]
 rw [← fourierEquiv_apply,h]
 exact ite_eq_right hs
end Irr
end BSD.Common
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Gates
open Filter Topology Spectral
abbrev Cue:=ℕ×ℝ
def cues:Filter Cue:=(atTop:Filter ℕ).curry (𝓝[>] 0)
def Thin (h:ℝ) (I:Band):=I.b≤(1+h)*I.a
structure Knob where
 t:ℝ
 h:ℝ
 left:1/3≤t
 right:t≤4/5
 pos:0<h
 tiny:h≤1/10000
instance:cues.NeBot:=by
 constructor
 rw [Ne, ← empty_mem_iff_bot,cues,mem_curry_iff]
 intro h
 obtain ⟨_,h⟩:=h.exists
 obtain ⟨_,h⟩:=h.exists
 exact h
lemma cues_small {p:ℝ → Prop} (hp : ∀ᶠ δ in 𝓝[>] 0,p δ):
  ∀ᶠ c in cues,p c.2:=eventually_curry_iff.mpr (Eventually.of_forall fun _ => hp)
namespace Knob
variable (k:Knob)
def mid (I:Band):Band:=
 ⟨(k.t-10*k.h)*I.a,(k.t+10*k.h)*I.a,
  mul_pos (by linarith [k.tiny,k.left]) I.pos,
  mul_lt_mul_of_pos_right (by linarith [k.pos]) I.pos⟩
def other (I:Band):Band:=
 ⟨(1-k.t-20*k.h)*I.a,(1-k.t+20*k.h)*I.a,
  mul_pos (by linarith [k.tiny,k.right]) I.pos,
  mul_lt_mul_of_pos_right (by linarith [k.pos]) I.pos⟩
def plus (i:ℤ):=Real.exp (i*k.h)
def minus (i:ℤ) := -(k.plus (-i))
def slope (i j:ℤ):=k.t*k.plus i+(1-k.t)*k.minus j
def axis:Fin 7:=6
def first:Line:=⟨axis,default⟩
def next (p:Bool):Line:=(first.dir p).other
def both (p q:Bool):Line:=(first.dir p).paired q
variable {R:Type} [CommRing R] [Spectra R]
def core (l:Line) (c:Cue) (x y:R):=
 ∑ i∈bins c.1, ∑ j∈bins c.1,up l (k.slope i j) c.2
  (piece l k.plus c.1 c.2 i x*piece l k.minus c.1 c.2 j y)
def heart (c:Cue) (x y:R):=
 ∑ p:Bool, ∑ q:Bool,
  k.core (both p q) c (signCut first c.2 p x) (signCut (next p) c.2 q y)
def kernel (I:Band) (c:Cue) (x y:R):=
 upper (k.mid I).b x*y+k.heart c (listen (k.mid I) x) (listen (k.other I) y)
lemma core_lace (l:Line) (c) (hl:l.axis=axis):
  Lace {axis} (R:=R) (k.core l c):=
 .sum fun _ _ => .sum fun _ _ =>
  .basic (.piece _ _ _ _ _ hl) (.piece _ _ _ _ _ hl) (.up _ _ _ hl)
lemma heart_lace (c):Lace {axis} (R:=R) (k.heart c):=
 .sum fun p _ => .sum fun q _ =>
  (k.core_lace (both p q) c (by simp [both,first])).pre
   (.signCut _ _ _ rfl) (.signCut _ _ _ (by simp [next,first]))
lemma lace (I c):Lace {axis} (R:=R) (k.kernel I c):=
 (Lace.basic (.upper _) .id .id).add
  ((k.heart_lace c).pre (.listen _) (.listen _))
def Selects (x y z:R):=
 ∀ I,Thin k.h I → ∀ᶠ c in cues,listen I z=listen I (k.kernel I c x y)
variable [Spectral R]
lemma kernel_live {L} (hL:Free L {axis})
  {I c} {x y:R} {z} (v:Live L (k.kernel I c x y) z):
  ∃ u w,Live L x u∧Live L y w∧Sums L z u w∧(k.mid I).a≤u.r:=by
 rcases live_add v with a | b
 · obtain ⟨u,w,hx,hy,e⟩:=live_mul a
   obtain ⟨hx,r⟩:=live_upper hx
   exact ⟨_,_,hx,hy,e,(k.mid I).lt.le.trans r⟩
 · obtain ⟨u,w,hx,hy,e⟩:=(k.heart_lace c).live hL b
   obtain ⟨hx,r,-⟩:=live_listen hx
   exact ⟨_,_,hx,(live_listen hy).1,e,r⟩
lemma sub_kernel_live {L} (hL:Free L {axis})
  {I c} {x y:R} {z} (v:Live L (x*y-k.kernel I c x y) z):
  ∃ u w,Live L x u∧Live L y w∧Sums L z u w∧u.r≤(k.mid I).b:=by
 rw [kernel, ← sub_sub, ← sub_mul,upper_apply,sub_sub_cancel] at v
 rcases live_sub v with a | b
 · obtain ⟨u,w,hx,hy,e⟩:=live_mul a
   exact ⟨_,_,(live_lo hx).1,hy,e,(live_lo hx).2⟩
 · obtain ⟨u,w,hx,hy,e⟩:=(k.heart_lace c).live hL b
   obtain ⟨hx,-,r⟩:=live_listen hx
   exact ⟨_,_,hx,(live_listen hy).1,e,r⟩
end Knob
end CurveBSD.BSD.H.Gates
end
namespace CurveBSD.BSD.P1.LogShift
open MFunc Common Complex MeasureTheory Set
open scoped ComplexConjugate Real
def region:=Icc ((1:ℝ)/2) 2
structure Moderate (G:ℂ → ℂ):Prop where
 diff (z:ℂ):z.re∈region → DifferentiableAt ℂ G z
 bound : ∃ C:ℝ,0<C ∧ ∀ z,z.re∈region → ‖G z‖ ≤ C*Real.log (2+|z.im|)
lemma arch_mod (p q:ℕ) (c:ℝ):Moderate (archLD p q c) where
 diff z hz:=(archLD_analytic _ _ _ (by linarith [hz.1])).differentiableAt
 bound:=archLD_strip ..
variable {H G:ℂ → ℂ}
private lemma product_bound (h:Test H) (g:Moderate G):
  ∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈region →
   ‖H z*G z‖ ≤ C*(Real.log (2+|z.im|)/(1+|z.im|)^2):=by
 obtain ⟨C,hC,hb⟩:=h.bound
 obtain ⟨D,hD,gb⟩:=g.bound
 refine ⟨C*D,by positivity,fun z hz => ?_⟩
 rw [norm_mul]
 refine (mul_le_mul (hb z ⟨by linarith [hz.1],hz.2⟩) (gb z hz) (norm_nonneg _)
  (by positivity)).trans_eq ?_
 ring
private lemma int (h:Test H) (g:Moderate G) {z:ℝ → ℂ}
  (hc:Continuous z) (hr : ∀ y,(z y).re∈region) (hi : ∀ y,(z y).im=y):
  Integrable (fun y => H (z y)*G (z y)):=by
 obtain ⟨C,_,hb⟩:=product_bound h g
 have hg:Continuous (G∘z):=continuous_iff_continuousAt.mpr fun y =>
  (g.diff _ (hr y)).continuousAt.comp hc.continuousAt
 refine (integrable_log_weight.const_mul C).mono'
  (((h.diff.continuous.comp hc).mul hg).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
 simpa only [hi] using hb _ (hr y)
lemma int_center (h:Test H) (g:Moderate G):
  Integrable (fun y => H (center y)*G (center y)):=
 int h g (by unfold center; fun_prop) (fun _ => by norm_num [region]) center_im
lemma int_rt (h:Test H) (g:Moderate G):
  Integrable (fun y => H (rt y)*G (rt y)):=
 int h g (by unfold rt; fun_prop) (fun _ => by norm_num [region,rt]) (fun _ => by simp [rt])
lemma shift (h:Test H) (g:Moderate G):
  (∫ y,H (center y)*G (center y)) = ∫ y,H (rt y)*G (rt y):=by
 have h₁ (y):center y=((1/2:ℝ):ℂ)+I*y:=by simp [center]
 have h₂ (y):rt y=((2:ℝ):ℂ)+I*y:=by simp [rt]
 simp_rw [h₁,h₂]
 apply vertical_shift (f:=fun z => H z*G z)
 · rw [uIcc_of_le (by norm_num)]
   exact fun z hz => ((h.diff z).mul (g.diff _ hz)).differentiableWithinAt
 · simpa only [h₁] using int_center h g
 · simpa only [h₂] using int_rt h g
 rw [uIcc_of_le (by norm_num)]
 obtain ⟨C,hC,hb⟩:=product_bound h g
 intro ε hε
 refine ⟨C/ε,fun x hx y hy => (hb _ (by simpa [region] using hx)).trans ?_⟩
 have hi:(x+I*y).im=y:=by simp
 have hlog:=Real.log_le_sub_one_of_pos (by positivity:0<2 + |y|)
 rw [hi, ← mul_div_assoc,div_le_iff₀ (by positivity),sq, ← mul_assoc]
 rw [div_le_iff₀ hε] at hy
 calc
  _≤C*(1 + |y|):=mul_le_mul_of_nonneg_left (by linarith) hC.le
  _≤_:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
variable {ι:Type*} [Euler.Base ι] {E:Euler ι}
lemma negDerivTerm_mod (hE:E.Good 0) (v:ι) (n:ℕ):
  Moderate (E.negDerivTerm v n) where
 diff z _:=by
  unfold Euler.negDerivTerm
  simp_rw [Euler.q_cpow]
  fun_prop
 bound:=by
  obtain ⟨d,hd⟩:=hE.degree_bdd
  obtain ⟨C,hC,h⟩:=const_le_log (d*Euler.majorant (1/2) v n)
   (mul_nonneg (by positivity) (Euler.majorant_nonneg ..))
  exact ⟨C,hC,fun z hz => (hE.norm_negDerivTerm_le (by simpa using hz.1) v n (hd v)).trans (h _)⟩
lemma euler_sum (h:Test H) (hE:E.Good 0):
  Integrable (fun y => H (rt y)*(-logDeriv E.L (rt y))) ∧
  HasSum (fun j:ι×ℕ => ∫ y,H (center y)*E.negDerivTerm j.1 j.2 (center y))
   (∫ y,H (rt y)*(-logDeriv E.L (rt y))):=by
 simp_rw [fun v n => shift h (negDerivTerm_mod hE v n)]
 obtain ⟨d,hd⟩:=hE.degree_bdd
 obtain ⟨C,hC,hb⟩:=h.bound
 refine integrable_hasSum_integral
  (fun j => (int_rt h (negDerivTerm_mod hE j.1 j.2)).1) (ae_of_all _ fun y => ?_)
  ((Euler.summable_majorant (t:=2) (by norm_num)).mul_left (d:ℝ))
  (integrable_weight.const_mul C) (ae_of_all _ fun y j => ?_)
 · have hr:0+1<(rt y).re:=by norm_num [rt]
   rw [hE.logDeriv_L hr]
   exact (hE.hasSum_negDerivTerm hr).mul_left _
 · rw [norm_mul,mul_comm]
   have hy : ‖H (rt y)‖ ≤ C*(1/(1+|y|)^2):=by
    simpa [rt,div_eq_mul_inv] using hb (rt y) (by norm_num [rt])
   exact mul_le_mul (hE.norm_negDerivTerm_le (by norm_num [rt]) _ _ (hd _)) hy
    (norm_nonneg _) (mul_nonneg (by positivity) (Euler.majorant_nonneg ..))
lemma explicit {f:MFunc} {m:ℂ → ℕ} (n p q:ℕ) (c:ℝ)
  (hf:f.Had) (he:f.FE) (hE:E.Good 0)
  (hld : ∀ s,1<s.re →
   logDeriv (f/poleFactor n:MFunc) s=archLD p q c s+logDeriv E.L s)
  (hr:(f/poleFactor n).BoundRight)
  (hl : Light m) (hb : (f / poleFactor n).mass ≤ m)
  (h:Test H) (hs : ∀ z,H (1-conj z)=conj (H z)):
  HasSum (fun j:ι×ℕ => (∫ y,H (center y)*E.negDerivTerm j.1 j.2 (center y)).re/π)
   (n*(H 0+H 1).re +
    (∫ y,H (center y)*archLD p q c (center y)).re/π -
    (∑' a,(f.ord a:ℂ)*H a).re):=by
 have hm:=arch_mod p q c
 obtain ⟨ie,se⟩:=euler_sum h hE
 have eq (y:ℝ):
   H (rt y)*logDeriv (f/poleFactor n:MFunc) (rt y) =
   H (rt y)*archLD p q c (rt y)-H (rt y)*(-logDeriv E.L (rt y)):=by
  rw [hld _ (by norm_num)]
  simp [rt,mul_add]
 rw [shift h hm,hf.contour_clear n he hr hl hb h hs]
 · simp_rw [eq]
   rw [integral_sub (int_rt h hm) ie,sub_re,sub_div,add_sub_add_left_eq_sub,
    sub_sub_cancel]
   exact (hasSum_re se).div_const _
 · simp_rw [eq]
   exact (int_rt h hm).sub ie
end CurveBSD.BSD.P1.LogShift
end
section
open Filter
namespace CurveBSD
open Set Filter Topology MeasureTheory
open scoped Classical
namespace BSD.P2
namespace FreqBox
variable (B:FreqBox) (F:Level) (g:F.G)
noncomputable def pulse:Profile:=
 B.h•(⟨F,g,B.x,B.y,B.xy⟩:TimeCell).openProfile
lemma lsc_pulse:(B.pulse F g).Lsc:=
 Profile.Lsc.smul
  ⟨⟨TimeCell.openProfile_nonneg _,TimeCell.compact_openProfile _⟩,
   TimeCell.lowerSemicontinuous_openProfile _⟩ B.pos.le
lemma pulse_nonneg:0≤B.pulse F g:=(B.lsc_pulse F g).nonneg
lemma bv_pulse:(B.pulse F g).BV:=(TimeCell.bv_openProfile _).smul _
lemma atLevel_pulse:(B.pulse F g).AtLevel F:=(TimeCell.atLevel_openProfile _).smul _
lemma mu_pulse:(B.pulse F g).mu=B.μ/F.degree:=by
 rw [pulse,Profile.mu_smul,TimeCell.mu_openProfile]
 exact (mul_div_assoc _ _ _).symm
lemma nu_pulse:(B.pulse F g).nu=B.ν/F.degree:=by
 rw [pulse,Profile.nu_smul,TimeCell.nu_openProfile]
 exact (mul_div_assoc _ _ _).symm
lemma pulse_apply (z):B.pulse F g z =
  if z.t∈Ioo B.x B.y∧F.res z.g=g then B.h else 0:=by
 rw [pulse,Profile.smul_apply,TimeCell.openProfile_apply,TimeCell.interior_set]
 simp [TimeCell.band,Set.indicator]
lemma mu_pulse_pos:0<(B.pulse F g).mu:=by
 rw [mu_pulse]
 exact div_pos B.μ_pos (Nat.cast_pos.mpr F.degree_pos)
lemma nu_pulse_pos:0<(B.pulse F g).nu:=by
 rw [nu_pulse]
 exact div_pos B.ν_pos (Nat.cast_pos.mpr F.degree_pos)
lemma pulse_ne_iff (z):B.pulse F g z≠0 ↔ z.t∈Ioo B.x B.y∧F.res z.g=g:=by
 rw [pulse_apply]
 split_ifs <;> simp_all [B.pos.ne']
lemma pulse_le_h (z):B.pulse F g z≤B.h:=by
 rw [pulse_apply]
 split_ifs
 · exact le_rfl
 · exact B.pos.le
lemma right_pulse (z:TimeAxis):
  (B.pulse F g).right z=(B.trans z.t).pulse F (g*F.res z.g):=by
 apply Profile.ext; intro y
 rw [Profile.right_apply,pulse_apply,pulse_apply]
 apply if_congr _ rfl rfl
 simp [← sub_eq_add_neg,lt_sub_iff_add_lt,sub_lt_iff_lt_add,mul_inv_eq_iff_eq_mul]
lemma strictlyInside_pulse {B C:FreqBox} (hx:C.x<B.x) (hy:B.y<C.y) (hh:B.h<C.h):
  (B.pulse F g).StrictlyInside (C.pulse F g):=by
 refine ⟨C.h-B.h,sub_pos.mpr hh, ?_⟩
 have ht:Tendsto TimeType.t (𝓝 (1:TimeAxis)) (𝓝 0):=
  TimeType.continuous_t.continuousAt
 have hc:Tendsto (fun u:TimeAxis => F.res u.g) (𝓝 1) (𝓝 1):=by
  simpa only [ContinuousAt,Function.comp_apply,map_one] using!
   (TimeType.continuous_g.comp F.continuous_resTime).continuousAt (x:=1)
 have he : ∀ᶠ u:TimeAxis in 𝓝 1,F.res u.g=1:=by simpa using hc
 filter_upwards [ht.eventually (Ioo_mem_nhds (sub_neg.mpr hx) (sub_pos.mpr hy)),
  he] with u ht' he'
 intro z hz
 rcases (B.pulse_ne_iff F g z).mp hz.ne' with ⟨⟨l,r⟩,c⟩
 have ha:(z*u).t∈Ioo C.x C.y∧F.res (z*u).g=g:=by
  rw [TimeType.mul_t,TimeType.mul_g,map_mul,he',c,mul_one]
  exact ⟨⟨by linarith,by linarith⟩,rfl⟩
 rw [C.pulse_apply,ite_eq_left ha]
 linarith only [B.pulse_le_h F g z]
end FreqBox
namespace ThinBox
variable {x:ℝ} {B:ℕ → FreqBox}
lemma within_pulse {z:TimeAxis} (h:ThinBox z.t B) (F:Level)
  {δ:ℝ} (hδ:0<δ):
  ∀ᶠ n in atTop,((B n).pulse F (F.res z.g)).Within F z δ:=by
 filter_upwards [h.tendsto_h.eventually (gt_mem_nhds hδ),
  h.tendsto_x.eventually (lt_mem_nhds (sub_lt_self z.t hδ)),
  h.tendsto_y.eventually (gt_mem_nhds (lt_add_of_pos_right z.t hδ))]
  with n hh hx hy
 refine ⟨fun a => ((B n).pulse_le_h F _ a).trans hh.le, ?_, ?_⟩
 · intro a ha
   obtain ⟨⟨ha1,ha2⟩,_⟩:=((B n).pulse_ne_iff F _ _).mp ha
   exact abs_le.mpr ⟨by linarith,by linarith⟩
 · exact fun a ha => (((B n).pulse_ne_iff F _ a).mp ha).2
lemma tendsto_mu_pulse (h:ThinBox x B) (F:Level) (g:F.G):
  Tendsto (fun n => ((B n).pulse F g).mu) atTop (𝓝 0):=by
 simpa only [FreqBox.mu_pulse,zero_div] using h.tendsto_μ.div_const (F.degree:ℝ)
lemma tendsto_nu_pulse (h:ThinBox x B) (F:Level) (g:F.G):
  Tendsto (fun n => ((B n).pulse F g).nu) atTop (𝓝 0):=by
 simpa only [FreqBox.nu_pulse,zero_div] using h.tendsto_ν.div_const (F.degree:ℝ)
lemma tendsto_nu_div_mu_pulse (h:ThinBox x B) (F:Level) (g:F.G):
  Tendsto (fun n => ((B n).pulse F g).nu/((B n).pulse F g).mu) atTop (𝓝 (Real.exp x)):=by
 have hF:=(Nat.cast_pos (α:=ℝ).mpr F.degree_pos).ne'
 simpa only [FreqBox.nu_pulse,FreqBox.mu_pulse,div_div_div_cancel_right₀ hF] using
  h.tendsto_ν_div_μ
end ThinBox
end BSD.P2
end CurveBSD
end
noncomputable section
open Filter
namespace CurveBSD.BSD.P1
open Common Set Filter MeasureTheory
abbrev PrimeIndex:=Nat.Primes×ℕ+
def primeTime (j:PrimeIndex):ℝ:=j.2*Real.log j.1
def primeWeight (j:PrimeIndex):ℝ:=
 Real.log j.1*Real.exp (-primeTime j/2)
private lemma p_ge (p:Nat.Primes):2≤(p:ℝ):=by
 exact_mod_cast p.2.two_le
lemma log_two_le_log_prime (p:Nat.Primes):Real.log 2≤Real.log p:=
 Real.log_le_log (by norm_num) (p_ge p)
lemma log_prime_pos (p:Nat.Primes):0<Real.log p:=
 lt_of_lt_of_le (Real.log_pos (by norm_num:(1:ℝ)<2)) (log_two_le_log_prime p)
lemma log_le_primeTime (j:PrimeIndex):Real.log j.1≤primeTime j:=
 le_mul_of_one_le_left (log_prime_pos _).le (by exact_mod_cast (Nat.succ_le_of_lt j.2.pos))
lemma log_two_le_primeTime (j:PrimeIndex):Real.log 2≤primeTime j:=
 (log_two_le_log_prime _).trans (log_le_primeTime j)
lemma primeTime_pos (j:PrimeIndex):0<primeTime j:=
 (log_prime_pos _).trans_le (log_le_primeTime j)
lemma primeWeight_pos (j:PrimeIndex):0<primeWeight j:=
 mul_pos (log_prime_pos _) (Real.exp_pos _)
lemma finite_log_prime_le (R:ℝ):{p:Nat.Primes | Real.log p≤R}.Finite:=by
 apply ((finite_Iic ⌊Real.exp R⌋₊).preimage Subtype.val_injective.injOn).subset
 intro p h
 exact Nat.le_floor ((Real.log_le_iff_le_exp (by linarith [p_ge p]:0<(p:ℝ))).mp h)
lemma finite_primeTime_le (R:ℝ):{j | primeTime j≤R}.Finite:=by
 have hk:=(finite_Iic ⌊R/Real.log 2⌋₊).preimage
  (Subtype.val_injective (p:=fun k:ℕ ↦ 0<k)).injOn
 apply ((finite_log_prime_le R).prod hk).subset
 intro j h
 refine ⟨(log_le_primeTime j).trans h,Nat.le_floor ?_⟩
 refine (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (le_trans ?_ h)
 exact mul_le_mul_of_nonneg_left (log_two_le_log_prime _) (by positivity)
lemma summable_primeWeight {S:Set PrimeIndex}
  (h : ∀ᶠ j in cofinite,j∈S → 3≤(j.2:ℕ)):Summable (fun j:S ↦ primeWeight j):=by
 let a:=fun p:Nat.Primes ↦ Real.exp (Real.log p*(-5/4))
 let b:=fun k:ℕ+ ↦ Real.exp ((k:ℝ)*(-Real.log 2/24))
 have ha:Summable a:=by
  have h':Summable (fun p:Nat.Primes ↦ (p:ℝ)^(-5/4:ℝ)):=
   (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective Subtype.val_injective
  exact h'.congr (fun p ↦ Real.rpow_def_of_pos (by linarith [p_ge p]) _)
 have hb:Summable b:=by
  have e:Real.exp (-Real.log 2/24)<1:=by
   rw [Real.exp_lt_one_iff]
   linarith [Real.log_pos (by norm_num:(1:ℝ)<2)]
  have h':Summable (fun k:ℕ+ ↦ Real.exp (-Real.log 2/24)^(k:ℕ)):=
   (summable_geometric_of_lt_one (Real.exp_pos _).le e).comp_injective Subtype.val_injective
  exact h'.congr (fun k ↦ (Real.exp_nat_mul ..).symm)
 have hab:=ha.mul_of_nonneg hb (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
 apply ((hab.mul_left 8).subtype (fun i => i∈S)).of_norm_bounded_eventually
 filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with j hj
 have hj':(3:ℝ)≤(j.val.2:ℝ):=by exact_mod_cast hj j.prop
 rw [Real.norm_eq_abs,abs_of_pos (primeWeight_pos _)]
 have hlog:Real.log j.val.1≤8*Real.exp (Real.log j.val.1/8):=by
  linarith [Real.add_one_le_exp (Real.log j.val.1/8)]
 apply le_trans (mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le)
 change _≤8*(a j.val.1*b j.val.2)
 simp only [mul_assoc, ← Real.exp_add,a,b,primeTime]
 gcongr 2
 nlinarith [mul_nonneg (sub_nonneg.mpr hj') (log_prime_pos j.val.1).le,
  mul_le_mul_of_nonneg_left (log_two_le_log_prime j.val.1)
   (by positivity:0≤(j.val.2:ℝ))]
lemma summable_primeWeight_of_finite {S:Set PrimeIndex} {p:Set Nat.Primes} (hp:p.Finite)
  (h : ∀ j∈S,(j.2:ℕ)<3 → j.1∈p):Summable (fun j:S ↦ primeWeight j):=by
 apply summable_primeWeight
 have hk:=(finite_Iio (3:ℕ)).preimage
  (Subtype.val_injective (p:=fun k:ℕ ↦ 0<k)).injOn
 filter_upwards [(hp.prod hk).compl_mem_cofinite] with j hj
 exact fun hjS ↦ le_of_not_gt fun hlt ↦ hj ⟨h j hjS hlt,hlt⟩
variable (K:Type) [Field K] [NumberField K] [Places K] [IsGalois ℚ K]
def pCorr (j:PrimeIndex) (f h:Gal(K/ℚ) → ℝ → ℝ):ℝ:=
 primeWeight j*corr (frobLaw K j.1 j.2) f h (primeTime j)
def pTerm (f:Gal(K/ℚ) → ℝ → ℝ):ℝ:=
 ∑' j,pCorr K j f f
def pSum (S:Set PrimeIndex) (f h:Gal(K/ℚ) → ℝ → ℝ):ℝ:=
 ∑' j:S,pCorr K j f h
variable {K} {f h k:Gal(K/ℚ) → ℝ → ℝ}
lemma pCorr_nonneg (hf:0≤f) (hh:0≤h) (j:PrimeIndex):0≤pCorr K j f h:=
 mul_nonneg (primeWeight_pos j).le (corr_nonneg _ hf hh _)
lemma pSum_nonneg (hf:0≤f) (hh:0≤h) (S:Set PrimeIndex):0≤pSum K S f h:=
 tsum_nonneg fun _ ↦ pCorr_nonneg hf hh _
lemma pCorr_zero {j:PrimeIndex}
  (he : ∀ g g' x,f g x≠0 → h g' (x+primeTime j)=0):
  pCorr K j f h=0:=by
 rw [pCorr,corr_eq_zero _ he,mul_zero]
lemma pSum_zero {S:Set PrimeIndex}
  (he : ∀ j∈S, ∀ g g' x,f g x≠0 → h g' (x+primeTime j)=0):
  pSum K S f h=0:=by
 have hz (j:S):pCorr K j f h=0:=pCorr_zero (he _ j.prop)
 simp [pSum,hz]
lemma pSum_univ (f h:Gal(K/ℚ) → ℝ → ℝ):
  pSum K univ f h = ∑' j,pCorr K j f h:=by
 exact (Equiv.Set.univ PrimeIndex).tsum_eq (fun j ↦ pCorr K j f h)
namespace BVTest
lemma finite_pCorr_support (hf:BVTest f) (hh:BVTest h):
  (Function.support (fun j ↦ pCorr K j f h)).Finite:=by
 obtain ⟨R,hR⟩:=hf.corr_eq_zero_outside hh
 apply (finite_primeTime_le R).subset
 exact fun j hj ↦ le_of_not_gt fun ht ↦ hj (by
  change pCorr K j f h=0
  rw [pCorr,hR _ _ (ht.trans_le (le_abs_self _)),mul_zero])
lemma summable_pCorr (hf:BVTest f) (hh:BVTest h):Summable (fun j ↦ pCorr K j f h):=
 summable_of_hasFiniteSupport (hf.finite_pCorr_support hh)
lemma hasSum_pTerm (hf:BVTest f):HasSum (fun j ↦ pCorr K j f f) (pTerm K f):=
 (hf.summable_pCorr hf).hasSum
lemma hasSum_pSum (hf:BVTest f) (hh:BVTest h) (S:Set PrimeIndex):
  HasSum (fun j:S ↦ pCorr K j f h) (pSum K S f h):=
 ((hf.summable_pCorr hh).subtype (fun i => i∈S)).hasSum
lemma pSum_add_compl (hf:BVTest f) (hh:BVTest h) (S:Set PrimeIndex):
  pSum K S f h+pSum K Sᶜ f h = ∑' j,pCorr K j f h:=
 Summable.tsum_add_tsum_compl (s:=S) (f:=fun j => pCorr K j f h)
  ((hf.summable_pCorr hh).subtype (fun i => i∈S))
  ((hf.summable_pCorr hh).subtype (fun i => i∈Sᶜ))
lemma pSum_add_left (hf:BVTest f) (hh:BVTest h) (hk:BVTest k) (S:Set PrimeIndex):
  pSum K S (f+h) k=pSum K S f k+pSum K S h k:=by
 refine ((HasSum.congr_fun ((hf.hasSum_pSum hk S).add (hh.hasSum_pSum hk S)) ?_):
  HasSum (fun j:S ↦ pCorr K j (f+h) k) _).tsum_eq
 simp only [pCorr,hf.corr_add_left hh hk,mul_add,implies_true]
lemma pSum_add_right (hf:BVTest f) (hh:BVTest h) (hk:BVTest k) (S:Set PrimeIndex):
  pSum K S f (h+k)=pSum K S f h+pSum K S f k:=by
 refine ((HasSum.congr_fun ((hf.hasSum_pSum hh S).add (hf.hasSum_pSum hk S)) ?_):
  HasSum (fun j:S ↦ pCorr K j f (h+k)) _).tsum_eq
 simp only [pCorr,hf.corr_add_right hh hk,mul_add,implies_true]
lemma pSum_sum_right {ι:Type*} {s:Finset ι} {h:ι → Gal(K/ℚ) → ℝ → ℝ}
  (hf:BVTest f) (hh : ∀ i∈s,BVTest (h i)) (S:Set PrimeIndex):
  pSum K S f (∑ i∈s,h i) = ∑ i∈s,pSum K S f (h i):=by
 have ha:=hasSum_sum (fun i hi ↦ hf.hasSum_pSum (hh i hi) S)
 refine ((ha.congr_fun ?_):
  HasSum (fun j:S ↦ pCorr K j f (∑ i∈s,h i)) _).tsum_eq
 simp only [pCorr,hf.corr_sum_right hh,Finset.mul_sum,implies_true]
lemma abs_pCorr_le (hf:BVTest f) (hh:BVTest h) (j:PrimeIndex):
  |pCorr K j f h| ≤ primeWeight j*((l2Sq f+l2Sq h)/2):=by
 rw [pCorr,abs_mul,abs_of_pos (primeWeight_pos _)]
 gcongr
 · exact (primeWeight_pos _).le
 exact hf.abs_corr_le hh _ _
lemma abs_pSum_le (hf:BVTest f) (hh:BVTest h) {S:Set PrimeIndex}
  (hs:Summable (fun j:S ↦ primeWeight j)):
  |pSum K S f h| ≤ (∑' j:S,primeWeight j)*((l2Sq f+l2Sq h)/2):=by
 have hs':=hs.hasSum.mul_right ((l2Sq f+l2Sq h)/2)
 exact abs_le.mpr
  ⟨hasSum_le (fun j ↦ (abs_le.mp (hf.abs_pCorr_le hh _)).1) hs'.neg (hf.hasSum_pSum hh S),
   hasSum_le (fun j ↦ (abs_le.mp (hf.abs_pCorr_le hh _)).2) (hf.hasSum_pSum hh S) hs'⟩
lemma pTerm_le_pSum_add (hf:BVTest f) {S:Set PrimeIndex}
  (hs:Summable (fun j : ↥(Sᶜ) ↦ primeWeight j)):
  pTerm K f≤pSum K S f f+(∑' j : ↥(Sᶜ),primeWeight j)*l2Sq f:=by
 rw [pTerm, ← hf.pSum_add_compl hf S]
 gcongr
 simpa using (abs_le.mp (hf.abs_pSum_le hf hs)).2
end BVTest
section
variable {G:Type} [Group G] [Finite G]
lemma corr_shift_right (L:Law G) (f h:G → ℝ → ℝ) (t w:ℝ):
  corr L f (fun g x ↦ h g (x-t)) w=corr L f h (w-t):=by
 simp only [corr, ← add_sub_assoc]
lemma corr_shift_left (L:Law G) (f h:G → ℝ → ℝ) (t w:ℝ):
  corr L (fun g x ↦ f g (x-t)) h w=corr L f h (w+t):=by
 rw [corr_swap,corr_swap L,corr_shift_right]
 congr 1
 ring
end
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD
open MeasureTheory Filter Topology
namespace BSD.P2.Tape
open H SharedCat
variable {A:Arith} (T:Tape A) [T.Base] {p q:Profile}
lemma kernel_eq_cut (w:ℝ) (hp:0≤p) {P:Pole}
  (hP:0≤P) (ha:P.IsAnchor) (he:p.toFun =ᵐ[volume] fun z => P (.inr z)):
  T.kernel w p=T.cut w P:=by
 exact Extend.kernel_eq_cut T w hp hP ha he
@[simp] theorem kernel_zero (w:ℝ):T.kernel w 0=⊤:=by
 exact Extend.kernel_zero T w
lemma size_kernel (w:ℝ) (hp:0≤p):
  size (T.kernel w p)=(w-p.mu)⁺ := by
 exact Extend.size_kernel T w hp
lemma kernel_sup (w:ℝ) (hp:0≤p) (hq:0≤q):
  T.kernel w (p⊔q)=T.kernel w p⊓T.kernel w q:=by
 exact Extend.kernel_sup T w hp hq
lemma dist_kernel_le (w:ℝ) (hp:0≤p) (hq:0≤q):
  dist (T.kernel w p) (T.kernel w q) ≤ |p-q|.mu:=by
 exact Extend.dist_kernel_le T w hp hq
lemma kernel_inf {w:ℝ} (hp:0≤p) (hq:0≤q) (hw:(p⊔q).mu≤w):
  T.kernel w (p⊓q)=T.kernel w p⊔T.kernel w q:=by
 exact Extend.kernel_inf T hp hq hw
lemma pull_incl_kernel {w v:ℝ} {P:Pole} (hP:0≤P) (ha:P.IsPin)
  (hv:v=w+P.width) (hp:0≤p):
  pullCut (T.incl w v P) (T.kernel v p)=T.kernel w p:=by
 exact Extend.pull_incl_kernel T hP ha hv hp
lemma pull_radix_kernel {w v:ℝ} (r:Nat.Primes) (h:w≤v) (hp:0≤p):
  pullCut (T.radix r w v) (T.kernel v p)=T.kernel w p:=by
 exact Extend.pull_radix_kernel T r h hp
lemma kernel_eq_bot_iff (w:ℝ) (hp:0≤p):
  T.kernel w p=⊥ ↔ w≤p.mu:=by
 rw [← size_eq_zero,T.size_kernel w hp,posPart_eq_zero,sub_nonpos]
lemma kernel_antitone (w:ℝ) (hp:0≤p) (hle:p≤q):T.kernel w q≤T.kernel w p:=by
 simpa only [sup_eq_right.mpr hle] using
  (T.kernel_sup w hp (hp.trans hle)).trans_le inf_le_left
lemma kernel_congr (w:ℝ) (hp:0≤p) (hq:0≤q) (he:p =ᵐ[volume] q):
  T.kernel w p=T.kernel w q:=by
 rw [← dist_le_zero]
 refine (T.dist_kernel_le w hp hq).trans (integral_eq_zero_of_ae ?_).le
 filter_upwards [he] with z hz
 simp [hz]
lemma kernel_anti_ae (w:ℝ) (hp:0≤p) (hq:0≤q) (he:p ≤ᵐ[volume] q):
  T.kernel w q≤T.kernel w p:=by
 refine le_trans ?_ (T.kernel_antitone w hp (le_sup_left (b:=q)))
 refine (T.kernel_congr w hq (hp.trans le_sup_left) ?_).le
 filter_upwards [he] with z hz
 simp [hz]
lemma dirDist_kernel_le (w:ℝ) (hp:0≤p) (hq:0≤q):
  dirDist (T.kernel w p) (T.kernel w q)≤(q-p)⁺.mu:=by
 calc
  _≤dirDist (T.kernel w p) (T.kernel w (p⊔q)):=
   dirDist_mono le_rfl (T.kernel_antitone w hq le_sup_right)
  _≤dist (T.kernel w (p⊔q)) (T.kernel w p):=by
   rw [dist_comm]; exact dirDist_le_dist ..
  _≤_:=by
   refine (T.dist_kernel_le w (hp.trans le_sup_left) hp).trans_eq ?_
   rw [abs_of_nonneg (sub_nonneg.mpr le_sup_left),sup_sub,sub_self,sup_comm]
   rfl
lemma tendsto_kernel (w:ℝ) {ι:Type*} {l:Filter ι} {f:ι → Profile}
  (hp:0≤p) (hf : ∀ᶠ i in l,0≤f i)
  (h:Tendsto (fun i => |f i-p|.mu) l (𝓝 0)):
  Tendsto (fun i => T.kernel w (f i)) l (𝓝 (T.kernel w p)):=by
 rw [tendsto_iff_dist_tendsto_zero]
 exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
  (hf.mono fun _ hi => T.dist_kernel_le w hi hp) h
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
namespace CurveBSD
section
open Set MeasureTheory
namespace VariationBound
open BSD.P1
variable {f:ℝ → ℂ} {C:ℝ} {z:ℂ}
lemma laplace_le (hf:VariationBound f univ C) (hi:Integrable f) (hz:z.re=0):
  ‖z‖ * ‖laplace f z‖ ≤ C:=by
 have hd:HasDerivAt (fun t:ℝ ↦ Complex.exp (-z*t)*laplace f z)
   (-z*laplace f z) 0:=by
  have hd:HasDerivAt (fun t:ℝ ↦ (t:ℂ)) 1 0:=by
   simpa using! (Complex.ofRealCLM.hasDerivAt (x:=0))
  simpa using ((hd.const_mul (-z)).cexp.mul_const (laplace f z))
 rw [← norm_neg z, ← norm_mul]
 apply hd.le_of_lip' hf.nonneg
 refine Filter.Eventually.of_forall fun t ↦ ?_
 rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,sub_zero,Real.norm_eq_abs,
  ← laplace_comp_add, ← laplace_sub
   (integrable_laplace_of_re_zero (hi.comp_add_right _) hz)
   (integrable_laplace_of_re_zero hi hz),mul_comm C]
 apply le_trans (norm_laplace_le_of_re_zero _ hz)
 simpa [dist_eq_norm] using hf.integral_dist_add_le t
lemma norm_laplace_le_div (hf:VariationBound f univ C) (hi:Integrable f)
  (hz:z.re=0):
  ‖laplace f z‖ ≤ ((∫ x, ‖f x‖)+C)/(1 + ‖z‖):=by
 rw [le_div_iff₀' (by positivity),add_mul,one_mul]
 exact add_le_add (norm_laplace_le_of_re_zero _ hz) (hf.laplace_le hi hz)
lemma norm_laplace_le_div_of_exp_le {K:ℝ}
  (hf:VariationBound f univ C) (hi:Integrable f) (hK:0≤K)
  (hs : ∀ x,f x≠0 → Real.exp (z.re*x)≤K):
  ‖laplace f z‖ ≤ K * ((∫ x, ‖f x‖)+2*C)/(1 + |z.im|):=by
 let g:=fun x ↦ Real.exp (z.re*x)•f x
 have hv:VariationBound g univ (2*K * C):=hf.exp_smul hi hK hs
 have hle (x) : ‖g x‖ ≤ K * ‖f x‖ := by
  by_cases hx:f x=0
  · simp [g,hx]
  · simpa only [g,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
     mul_le_mul_of_nonneg_right (hs x hx) (norm_nonneg (f x))
 have hg:Integrable g:=(hi.norm.const_mul K).mono'
  (((continuous_const.mul continuous_id').rexp).aestronglyMeasurable.smul
   hi.aestronglyMeasurable) (Filter.Eventually.of_forall hle)
 have hm:(∫ x, ‖g x‖)≤K * ∫ x, ‖f x‖ := by
  rw [← integral_const_mul]
  exact integral_mono hg.norm (hi.norm.const_mul _) hle
 have hL:laplace f z=laplace g (z.im*Complex.I):=by
  simpa [g,Complex.real_smul,add_comm (_*Complex.I)] using
   (laplace_mul_exp f z.re (z.im*Complex.I)).symm
 rw [hL]
 apply le_trans (hv.norm_laplace_le_div hg (by simp))
 rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
 exact div_le_div_of_nonneg_right (by linarith) (by positivity)
end VariationBound
namespace BSD.P1
open Common
open scoped Matrix Matrix.Norms.Frobenius
variable {G:Type} [Group G] [Finite G]
lemma norm_matrix (r:Irr G) (a:G) : ‖r.matrix a‖ = Real.sqrt r.d:=by
 rw [← Real.sqrt_sq (norm_nonneg _),norm_sq_of_unitary,Fintype.card_fin]
 rw [← Irr.matrix_inv, ← map_mul,mul_inv_cancel,map_one]
lemma norm_finiteFourier_le_avg [Fintype G] (r:Irr G) (v:G → ℂ):
  ‖r.fourier v‖ ≤ Real.sqrt r.d*((Nat.card G:ℝ)⁻¹ * ∑ g, ‖v g‖):=by
 rw [Irr.fourier_apply,norm_smul,norm_inv,Complex.norm_natCast,
  mul_left_comm (Real.sqrt _)]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 apply le_trans (norm_sum_le _ _)
 simp [norm_smul,norm_matrix, ← Finset.sum_mul,mul_comm (Real.sqrt _)]
lemma norm_finiteFourier_le (r:Irr G) {v:G → ℂ} {C:ℝ} (h : ∀ g, ‖v g‖ ≤ C):
  ‖r.fourier v‖ ≤ Real.sqrt r.d*C:=by
 let:=Fintype.ofFinite G
 apply le_trans (norm_finiteFourier_le_avg r v)
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 rw [Nat.card_eq_fintype_card,inv_mul_le_iff₀ (by positivity)]
 simpa using Finset.sum_le_sum (s:=Finset.univ) fun g _ ↦ h g
lemma norm_fourierC_center_le [Fintype G] (r:Irr G) (f:G → ℝ → ℂ) (y:ℝ):
  ‖fourierC r f (center y)‖ ≤
   Real.sqrt r.d*((Nat.card G:ℝ)⁻¹ * ∑ g, ∫ x, ‖f g x‖):=by
 apply le_trans (norm_finiteFourier_le_avg r _)
 gcongr with g
 exact norm_laplace_le_of_re_zero _ (by simp)
lemma norm_fourier_center_le [Fintype G] (r:Irr G) (f:G → ℝ → ℝ) (y:ℝ):
  ‖fourier r f (center y)‖ ≤
   Real.sqrt r.d*((Nat.card G:ℝ)⁻¹ * ∑ g, ∫ x, ‖f g x‖):=by
 simpa [fourier] using norm_fourierC_center_le r (fun g x ↦ f g x) y
lemma mul_norm_fourierC_center_le (r:Irr G) {f:G → ℝ → ℂ} {C:ℝ}
  (hi : ∀ g,Integrable (f g)) (hv : ∀ g,VariationBound (f g) univ C) (y:ℝ):
  |y| * ‖fourierC r f (center y)‖ ≤ Real.sqrt r.d*C:=by
 rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul,fourierC, ← map_smul]
 apply norm_finiteFourier_le
 intro g
 rw [Pi.smul_apply,norm_smul,
  show ‖(y:ℂ)‖ = ‖center y-1/2‖ by simp [center]]
 exact (hv g).laplace_le (hi g) (by simp)
lemma mul_norm_fourier_center_le (r:Irr G) {f:G → ℝ → ℝ} {C:ℝ}
  (hi : ∀ g,Integrable (f g)) (hv : ∀ g,VariationBound (f g) univ C) (y:ℝ):
  |y| * ‖fourier r f (center y)‖ ≤ Real.sqrt r.d*C:=
 mul_norm_fourierC_center_le r (fun g ↦ (hi g).ofReal) (fun g ↦ (hv g).ofReal) y
lemma norm_fourier_center_le_div [Fintype G] (r:Irr G) {f:G → ℝ → ℝ} {C:ℝ}
  (hi : ∀ g,Integrable (f g)) (hv : ∀ g,VariationBound (f g) univ C) (y:ℝ):
  ‖fourier r f (center y)‖ ≤
   Real.sqrt r.d*(((Nat.card G:ℝ)⁻¹ * ∑ g, ∫ x, ‖f g x‖)+C)/(1 + |y|):=by
 rw [le_div_iff₀' (by positivity),add_mul,one_mul,mul_add]
 exact add_le_add (norm_fourier_center_le r f y)
  (mul_norm_fourier_center_le r hi hv y)
lemma BVTest.laplace_strip_bound {J:Type*} [Finite J] {f:J → ℝ → ℂ}
  (hf:BVTest f) (a b:ℝ):
  ∃ C>0, ∀ j (z:ℂ),z.re∈Icc a b →
   ‖laplace (f j) z‖ ≤ C/(1 + |z.im|):=by
 obtain ⟨V,hV,hv⟩:=hf.exists_variationBound
 obtain ⟨R,hR,hs⟩:=hf.exists_support
 obtain ⟨B,hb⟩:=(finite_range (fun j ↦ ∫ x, ‖f j x‖)).bddAbove
 let K:=Real.exp ((|a| + |b|)*R)
 have hK:0<K:=Real.exp_pos _
 refine ⟨K * (max B 1+2*V),by positivity, ?_⟩
 intro j z hz
 have he (x) (hx:f j x≠0):Real.exp (z.re*x)≤K:=by
  apply Real.exp_le_exp.mpr
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul
   (abs_le.mpr ⟨by linarith [hz.1,neg_abs_le a,abs_nonneg b],
    by linarith [hz.2,le_abs_self b,abs_nonneg a]⟩)
   (hs j x hx) (abs_nonneg _) (by positivity)
 apply le_trans ((hv j).norm_laplace_le_div_of_exp_le (hf.integrable j) hK.le he)
 gcongr
 exact le_trans (hb (mem_range_self j)) (le_max_left ..)
lemma BVTest.fourierC_strip_bound {f:G → ℝ → ℂ} (hf:BVTest f)
  (r:Irr G) (a b:ℝ):
  ∃ C>0, ∀ s:ℂ,s.re∈Icc a b →
   ‖fourierC r f s‖ ≤ C/(1 + |s.im|):=by
 obtain ⟨C,hC,h⟩:=hf.laplace_strip_bound (a-1/2) (b-1/2)
 have hd:=r.d_pos
 refine ⟨Real.sqrt r.d*C,by positivity, ?_⟩
 intro s hs
 rw [mul_div_assoc]
 apply norm_finiteFourier_le
 intro g
 simpa using h g (s-1/2) (by simpa using hs)
lemma BVTest.fourier_strip_bound {f:G → ℝ → ℝ} (hf:BVTest f)
  (r:Irr G) (a b:ℝ):
  ∃ C>0, ∀ s:ℂ,s.re∈Icc a b →
   ‖fourier r f s‖ ≤ C/(1 + |s.im|):=
 hf.ofReal.fourierC_strip_bound r a b
lemma BVTest.fourier_center_bound {f:G → ℝ → ℝ} (hf:BVTest f)
  (r:Irr G):
  ∃ C>0, ∀ y:ℝ, ‖fourier r f (center y)‖ ≤ C/(1 + |y|):=by
 obtain ⟨C,hC,h⟩:=hf.fourier_strip_bound r (1/2) (1/2)
 exact ⟨C,hC,fun y ↦ by simpa using h (center y) (by simp)⟩
end BSD.P1
end
namespace BSD.P1
open Common MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius BigOperators Real
variable {G:Type} [Group G]
variable [Finite G]
lemma central_plancherel {L:Law G} (hL:L.IsCentral) (F H:G → ℂ):
  L.expect (fun a ↦ (Law.uniform G).expect fun g ↦ H (a*g)*conj (F g)) =
   ∑ r:Irr G,L.expect r.char*(r.fourier H*(r.fourier F)ᴴ).trace:=by
 let:=Fintype.ofFinite G
 have h (a:G):(Law.uniform G).expect (fun g ↦ H (a*g)*conj (F g)) =
   ∑ r:Irr G, ↑r.d*(r.fourier H*r.matrix a*(r.fourier F)ᴴ).trace:=by
  simpa [Irr.fourier_mul_left,Law.expect_uniform,Nat.card_eq_fintype_card,
   Complex.real_smul,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
   using (Irr.plancherel (fun g ↦ H (a*g)) F).symm
 simp_rw [h]
 rw [Law.expect_sum]
 refine Finset.sum_congr rfl fun r _ ↦ ?_
 trans ↑r.d*(r.fourier H*L.expect r.matrix*(r.fourier F)ᴴ).trace
 · simp only [Law.expect_eq,Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,
    mul_left_comm (r.d:ℂ)]
 rw [r.expect_matrix hL,Matrix.mul_smul,mul_one,Matrix.smul_mul,Matrix.trace_smul,
  smul_eq_mul, ← mul_assoc,mul_div_cancel₀ _ (NeZero.ne _)]
private def HasLaplace (f:ℝ → ℝ) (z v:ℂ):Prop:=
 Integrable (fun x:ℝ ↦ Complex.exp (z*x) * ↑(f x))∧laplace (fun x ↦ f x) z=v
private lemma hasLaplace_expect {ι:Type} [Finite ι] (L:Law ι)
  {f:ι → ℝ → ℝ} {z:ℂ} {v:ι → ℂ} (h : ∀ i,HasLaplace (f i) z (v i)):
  HasLaplace (fun x ↦ L.expect (fun i ↦ f i x)) z (L.expect v):=by
 let:=Fintype.ofFinite ι
 have hi (i:ι) (_:i∈Finset.univ):
   Integrable (fun x:ℝ ↦ (L i:ℂ)*(Complex.exp (z*x)*f i x)):=
  (h i).1.const_mul _
 simp only [HasLaplace,laplace,Law.expect_eq,smul_eq_mul,Complex.real_smul,
  Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,
  mul_left_comm (Complex.exp _) (↑(L _):ℂ)]
 refine ⟨integrable_finsetSum _ hi, ?_⟩
 rw [integral_finsetSum _ hi]
 refine Finset.sum_congr rfl fun i _ ↦ ?_
 rw [integral_const_mul, ← (h i).2]
 rfl
private lemma hasLaplace_corr {f h:ℝ → ℝ} {z:ℂ}
  (hf:Integrable (fun x:ℝ ↦ Complex.exp (-z*x)*f x))
  (hh:Integrable (fun x:ℝ ↦ Complex.exp (z*x)*h x)):
  HasLaplace (fun w ↦ ∫ x,f x*h (x+w)) z
   (laplace (fun x ↦ h x) z*conj (laplace (fun x ↦ f x) (-conj z))):=by
 let F:=fun x:ℝ ↦ Complex.exp (-z*x)*f x
 let H:=fun x:ℝ ↦ Complex.exp (z*x)*h x
 have he:(fun w:ℝ ↦ Complex.exp (z*w)*(↑(∫ x,f x*h (x+w)):ℂ)) =
   convolution (fun x ↦ F (-x)) H (ContinuousLinearMap.mul ℝ ℂ) volume:=by
  funext w
  rw [← integral_complex_ofReal, ← integral_const_mul,convolution,
   ← integral_neg_eq_self]
  congr 1
  ext1 x
  rw [Complex.ofReal_mul,show -x+w=w-x by ring]
  change _=F (-x)*H (w-x)
  rw [show z * ↑w = -z * ↑(-x)+z * ↑(w-x) by push_cast; ring,Complex.exp_add]
  dsimp [F,H]
  ring
 rw [← laplace_ofReal_conj,map_neg,starRingEnd_self_apply]
 rw [HasLaplace,laplace,he]
 refine ⟨hf.comp_neg.integrable_convolution _ hh, ?_⟩
 rw [integral_convolution _ hf.comp_neg hh,integral_neg_eq_self F,mul_comm]
 rfl
namespace BVTest
variable {f h:G → ℝ → ℝ}
lemma laplace_corr (hf:BVTest f) (hh:BVTest h) {L:Law G}
  (hL:L.IsCentral) (s:ℂ):
  laplace (fun w ↦ corr L f h w) (s-1/2) =
   ∑ r:Irr G,L.expect r.char *
    (fourier r h s*(fourier r f (1-conj s))ᴴ).trace:=by
 unfold fourier fourierC
 rw [← central_plancherel hL,show 1-conj s-1/2 = -conj (s-1/2) by simp [map_ofNat]; ring]
 exact (hasLaplace_expect L fun a ↦ hasLaplace_expect (Law.uniform G) fun g ↦
  hasLaplace_corr ((hf.ofReal.cexp_mul _).integrable g)
   ((hh.ofReal.cexp_mul _).integrable (a*g))).2
lemma laplace_corr_center (hf:BVTest f) (hh:BVTest h) {L:Law G}
  (hL:L.IsCentral) (y:ℝ):
  laplace (fun w ↦ corr L f h w) (Complex.I*y) =
   ∑ r:Irr G,L.expect r.char *
    (fourier r h (center y)*(fourier r f (center y))ᴴ).trace:=by
 rw [show Complex.I*y=center y-1/2 by unfold center; ring,hf.laplace_corr hh hL,
  show 1-conj (center y)=center y by simp [center,map_ofNat]; ring]
lemma integrable_fourier_norm_sq (hf:BVTest f) (r:Irr G):
  Integrable (fun y ↦ ‖fourier r f (center y)‖ ^ 2):=by
 obtain ⟨C,_,hC⟩:=hf.fourier_center_bound r
 have b:Integrable (fun y:ℝ ↦ C^2*(1 + ‖y‖)^(- (2:ℝ))):=
  (integrable_one_add_norm (by simp)).const_mul _
 apply b.mono' ((hf.continuous_fourier_center r).norm.pow 2).aestronglyMeasurable
 filter_upwards with y
 rw [Real.rpow_neg (by positivity),Real.rpow_two, ← div_eq_mul_inv, ← div_pow,
  Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
 gcongr
 exact hC y
open scoped HilbertSchmidt in
lemma integrable_fourier_pair (hf:BVTest f) (hh:BVTest h) (r:Irr G):
  Integrable (fun y ↦ (fourier r h (center y)*(fourier r f (center y))ᴴ).trace):=by
 apply ((hf.integrable_fourier_norm_sq r).add (hh.integrable_fourier_norm_sq r)).mono'
 · exact ((hf.continuous_fourier_center r).inner
    (hh.continuous_fourier_center r)).aestronglyMeasurable
 · filter_upwards with y
   rw [Pi.add_apply]
   apply (norm_trace_mul_conjTranspose_le ..).trans
   nlinarith [sq_nonneg (‖fourier r f (center y)‖ - ‖fourier r h (center y)‖)]
lemma integrable_cexp_fourier_pair (hf:BVTest f) (hh:BVTest h) (r:Irr G) (w:ℝ):
  Integrable (fun y:ℝ ↦ Complex.exp (-Complex.I*y*w) *
   (fourier r h (center y)*(fourier r f (center y))ᴴ).trace):=by
 apply (hf.integrable_fourier_pair hh r).bdd_mul (c:=1) (by fun_prop)
 filter_upwards with y
 simp [Complex.norm_exp]
lemma corr_formula (hf:BVTest f) (hh:BVTest h) {L:Law G}
  (hL:L.IsCentral) (w:ℝ):
  (corr L f h w:ℂ) = ∑ r:Irr G,L.expect r.char *
   (∫ y:ℝ,Complex.exp (-Complex.I*y*w) *
    (fourier r h (center y)*(fourier r f (center y))ᴴ).trace)/(2*π):=by
 have hi:Integrable (fun y:ℝ ↦ laplace (fun x ↦ corr L f h x) (Complex.I*y)):=by
  simp_rw [hf.laplace_corr_center hh hL]
  exact integrable_finsetSum _ fun r _ ↦ (hf.integrable_fourier_pair hh r).const_mul _
 rw [← laplace_inversion (f:=fun x ↦ corr L f h x) (hf.integrable_corr hh L).ofReal hi
  (hf.continuous_corr hh L).continuousAt.ofReal]
 simp_rw [hf.laplace_corr_center hh hL,Finset.mul_sum,
  mul_left_comm (Complex.exp _) (L.expect _)]
 rw [integral_finsetSum,Finset.sum_div]
 · simp_rw [integral_const_mul]
 · exact fun r _ ↦ (hf.integrable_cexp_fourier_pair hh r w).const_mul _
lemma corr_formula_diag (hf:BVTest f) {L:Law G} (hL:L.IsCentral) (w:ℝ):
  (corr L f f w:ℂ) = ∑ r:Irr G,L.expect r.char *
   (∫ y:ℝ,Complex.exp (-Complex.I*y*w) *
    (‖fourier r f (center y)‖ ^ 2:ℝ))/(2*π):=by
 rw [hf.corr_formula hf hL]
 simp_rw [trace_mul_conjTranspose]
lemma plancherel (hf:BVTest f):
  l2Sq f = ∑ r:Irr G,r.d*(∫ y:ℝ, ‖fourier r f (center y)‖ ^ 2)/(2*π):=by
 classical
 have hL:(Law.point (1:G)).IsCentral:=fun x g ↦ by
  simp [Law.point_apply,mul_inv_eq_one]
 apply Complex.ofReal_injective
 rw [← corr_point_one,hf.corr_formula_diag hL]
 simp [← integral_complex_ofReal]
end BVTest
end CurveBSD.BSD.P1
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter
open scoped Topology
namespace BSD.P2.H
open SharedCat
variable {A:Arith}
structure Canopy (X:ℕ → A.C) (f : ∀ n,X n ⟶ X (n+1)) where
 obj:A.C
 bundle:Bundle obj
 ι (n):X n ⟶ obj
 comp (n):f n ≫ ι (n+1)=ι n
 large : ∀ᶠ n in atTop,IsIso (A.η.map (ι n))
 tight:Tendsto (fun n => deg (X n)) atTop (𝓝 (deg obj))
noncomputable instance projection1420L38p1:BsdAux.TypeOf (@Canopy.bundle) := @Canopy.bundle
lemma Canopy.comp_assoc {X:ℕ → A.C} {f : ∀ n,X n ⟶ X (n+1)}
  (c:Canopy X f) (n:ℕ) {BXZ:A.C} (BXw:c.obj ⟶ BXZ):
  f n ≫ c.ι (n+1) ≫ BXw=c.ι n ≫ BXw:=
 BX.Follow.one (c.comp n) BXw
namespace Canopy
variable {X:ℕ → A.C} {f : ∀ n,X n ⟶ X (n+1)} (c:Canopy X f)
 {Y:A.C} [Bundle Y]
lemma ext {g h:c.obj ⟶ Y} (he : ∀ n,c.ι n ≫ g=c.ι n ≫ h):g=h:=by
 obtain ⟨n,hn⟩:=c.large.exists
 apply generic_map_injective
 rw [← cancel_epi (A.η.map (c.ι n)), ← Functor.map_comp, ← Functor.map_comp,he]
lemma exists_desc [∀ n,Bundle (X n)] (g : ∀ n,X n ⟶ Y)
  (hg : ∀ n,f n ≫ g (n+1)=g n):
  ∃ t, ∀ n,c.ι n ≫ t=g n:=by
 let u (n):=biprod.lift (c.ι n) (g n)
 let S (n):=imageSubobject (u n)
 have mono:Monotone S:=monotone_nat_of_le_succ fun n => by
  have e:f n ≫ u (n+1)=u n:=by ext <;> simp [u,c.comp,hg]
  exact le_trans (le_of_eq ((congrArg (fun a => imageSubobject a) e.symm).trans
   (Subobject.image_comp ..))) (Subobject.push_le_image ..)
 obtain ⟨N,h⟩:=eventually_atTop.mp c.large
 have hi (n) (hn:N≤n):Mono (c.ι n):=by
  have:=h n hn
  exact Bundle.mono_of_map inferInstance inferInstance
 have m (n) (hn:N≤n):mass (X n)=mass c.obj:=by
  have:=h n hn
  exact len_iso (asIso (A.η.map (c.ι n)))
 have w (n) (hn:N≤n):size (liftCut (S n))=mass c.obj:=by
  have:Mono (u n ≫ biprod.fst):=by simpa [u] using hi n hn
  have:=mono_of_mono (u n) biprod.fst
  rw [size_liftCut]
  unfold S
  rw [imageSubobject_mono,mass_mk,m n hn]
 let T:=sat (liftCut (S N))
 have hr:=rational_liftCut (S N)
 have mt:mass (T:A.C)=mass c.obj:=hr.mass_sat.trans (w _ le_rfl)
 have ht (n):S n≤T:=hr.le_sat_iff.mpr (by
  rcases le_total n N with hn|hn
  · exact liftCut_mono (mono hn)
  · exact (eq_of_le_of_size_eq (liftCut_mono (mono hn))
     ((w N le_rfl).trans (w _ hn).symm)).ge)
 let t n:=T.factorThru (u n) (Subobject.image_le_iff.mp (ht n))
 let q:=T.arrow ≫ biprod.fst
 have tq (n):t n ≫ q=c.ι n:=by simp [t,q,u]
 have:IsIso q:=by
  have:=h N le_rfl
  have:Epi (A.η.map (t N) ≫ A.η.map q):=by
   rw [← Functor.map_comp,tq]; infer_instance
  have:=epi_of_epi (A.η.map (t N)) (A.η.map q)
  have:=isIso_of_epi_of_len_le (A.η.map q) mt.le
  have:Mono q:=Bundle.mono_of_map inferInstance inferInstance
  refine isIso_of_mono_of_deg_le _ mt (le_of_tendsto c.tight ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  have:Mono (t n ≫ q):=by rw [tq]; exact hi _ hn
  have:=mono_of_mono (t n) q
  exact deg_le_of_mono (t n) ((m n hn).trans mt.symm)
 exact ⟨inv q ≫ T.arrow ≫ biprod.snd,fun n => by
  rw [← tq,Category.assoc,IsIso.hom_inv_id_assoc]
  simp [t,u]⟩
omit [Bundle Y] in
noncomputable def desc (g : ∀ n,X n ⟶ Y):c.obj ⟶ Y:=
 Classical.epsilon fun t => ∀ n,c.ι n ≫ t=g n
lemma ι_desc [∀ n,Bundle (X n)] (g : ∀ n,X n ⟶ Y)
  (hg : ∀ n,f n ≫ g (n+1)=g n) (n):
  c.ι n ≫ c.desc g=g n:=
 Classical.epsilon_spec (c.exists_desc g hg) n
lemma ι_desc_assoc [∀ n,Bundle (X n)] (g : ∀ n,X n ⟶ Y) (hg : ∀ n,f n ≫ g (n+1)=g n) (n)
  {BXZ} (BXw:_ ⟶ BXZ):
  c.ι n ≫ c.desc g ≫ BXw=g n ≫ BXw:=by
 apply BX.Follow.one
 apply ι_desc <;> assumption
end Canopy
lemma exists_canopy [ChainComplete A] (X:ℕ → A.C) [∀ n,Bundle (X n)]
  (f : ∀ n,X n ⟶ X (n+1)) (h : ∀ᶠ n in atTop,IsIso (A.η.map (f n)))
  {d:ℝ} (hd:Tendsto (fun n => deg (X n)) atTop (𝓝 d)):
  Nonempty (Canopy X f):=by
 rw [eventually_atTop] at h
 obtain ⟨N,h⟩:=h
 induction N generalizing X with
 | zero =>
   obtain ⟨Y,hY,rfl,g,u,v⟩:=ChainComplete.increasing X f (fun n => h n n.zero_le) hd
   exact ⟨⟨Y,hY,g,u,Eventually.of_forall v,hd⟩⟩
 | succ N ih =>
   obtain ⟨c⟩:=ih (fun n => X (n+1)) (fun n => f (n+1))
    ((tendsto_add_atTop_iff_nat 1).mpr hd) (fun n hn => h _ (Nat.succ_le_succ hn))
   let g : ∀ n,X n ⟶ c.obj
    | 0 => f 0 ≫ c.ι 0
    | n+1 => c.ι n
   refine ⟨⟨c.obj,c.bundle,g,?_,?_,(tendsto_add_atTop_iff_nat 1).mp c.tight⟩⟩
   · rintro (_|n)
     · rfl
     · exact c.comp n
   · obtain ⟨n,hn⟩:=eventually_atTop.mp c.large
     filter_upwards [eventually_ge_atTop (n+1)]
     rintro (_|i) hi
     · omega
     · exact hn i (Nat.le_of_succ_le_succ hi)
end BSD.P2.H
end CurveBSD
end
noncomputable section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.H
open BSD.H.Bundles BSD.SharedCat CategoryTheory CategoryTheory MonoidalCategory
variable {A:Arith}
def cutD (X:A.C) [Bundle X]:Degree (Cut X) where
 toFun:=cutDegree
 bot:=by simp [cutDegree]
 top:=by simp [cutDegree]
 bounded:=by
  obtain ⟨b,h⟩:=cutDeg_bounded X
  refine ⟨b,fun x ↦ ?_⟩
  unfold cutDegree
  split
  · exact WithBot.coe_le_coe.mpr (h _ ‹_›)
  · exact bot_le
 supermodular x y:=by
  by_cases hx:Rational x
  · by_cases hy:Rational y
    · simp only [cutDegree,hx,hy,hx.inf hy,hx.sup hy,ite_true,
       ← WithBot.coe_add,WithBot.coe_le_coe]
      rw [add_comm (cutDeg (x⊓y))]
      exact hx.supermodular hy
    · rw [show cutDegree y=⊥ by simp [cutDegree,hy]]
      simp
  · rw [show cutDegree x=⊥ by simp [cutDegree,hx]]
    simp
 closed r:=by
  simp only [le_cutDegree]
  exact isClosed_cutDeg X r
class FrameCompat (A:Arith):Prop where
 frame (X Y:A.C) [Bundle X] [Bundle Y]:
  Frame (cutD X) (cutD Y) (cutD (X ⊗ Y)) (cylL · Y) (cylR X)
variable {X:A.C} [Bundle X] {x:Cut X}
lemma cutD_apply (x:Cut X):cutD X x=cutDegree x:=rfl
lemma Rational.cutD (hx:Rational x):cutD X x = ↑(cutDeg x):=by
 rw [cutD_apply,cutDegree,ite_eq_left hx]
@[simp] theorem cutD_rat (x:Cut X):(cutD X).Rat x ↔ Rational x:=by
 unfold Degree.Rat
 rw [cutD_apply,cutDegree]
 split <;> simp_all
lemma cutD_val (hx:Rational x):(cutD X).val x=cutDeg x:=by
 rw [← WithBot.coe_eq_coe,((cutD_rat x).mpr hx).coe,hx.cutD]
@[simp] theorem cutD_top (X:A.C) [Bundle X]:(cutD X).val ⊤=deg X:=by
 rw [cutD_val (rational_top _),cutDeg_top]
end CurveBSD.BSD.P2.H
end
section
universe u
namespace CurveBSD.BSD.P2.H
structure GoodImpl (A:Arith.{u}) [Shifts A]:Prop where
 slope:TensorSlope A
 deck:Nonempty (BitDeck A)
 frameCompat:FrameCompat A
 walk:ChainComplete A
end CurveBSD.BSD.P2.H
end
section
universe u
namespace CurveBSD.BSD.P2.H
def GoodBase (A:Arith.{u}) [Shifts A]:Prop:=by
 exact GoodImpl A
class Good (A:Arith.{u}) [Shifts A]:Prop where
 base:GoodBase A
end CurveBSD.BSD.P2.H
end
section
universe u
namespace CurveBSD.BSD.P2.H
lemma goodBase_iff (A:Arith.{u}) [Shifts A]:GoodBase A ↔ GoodImpl A:=by
 rfl
variable (A:Arith.{u}) [Shifts A] [h:Good A]
lemma Good.impl:GoodImpl A:=
 (goodBase_iff A).mp h.base
lemma Good.slope:TensorSlope A:=
 (Good.impl A).slope
lemma Good.frameCompat:FrameCompat A:=
 (Good.impl A).frameCompat
lemma Good.deck:Nonempty (BitDeck A):=
 (Good.impl A).deck
end CurveBSD.BSD.P2.H
end
namespace CurveBSD.BSD.P2.H
section
lemma Good.walk (A:Arith) [Shifts A] [Good A]:ChainComplete A:=by
 exact (Good.impl A).walk
end
section
lemma tensorSlope_good (A:Arith) [Shifts A] [Good A]:TensorSlope A:=
 Good.slope A
end
end CurveBSD.BSD.P2.H
noncomputable section
namespace CurveBSD.BSD.P2.H
def Arith.sector (A:Arith) [Shifts A]:Sector → Shift A
 | .whole p => A.shiftP p
 | .single F v => A.shiftAt F (.finite v)
def cutTests {A:Arith} [Shifts A] (X:A.C):LocTests (Cut X) where
 costLe S r:=Rational S ∧ -cutDeg S≤r
 span v K S T := ∀ d : ℝ, sat K ≤ sat S ⊔ sat T ⊔ (A.sector v d).down X
 le v d S T := sat S ≤ sat T ⊔ (A.sector v d).down X
end CurveBSD.BSD.P2.H
section
open Filter
namespace CurveBSD.BSD.H.Gates.Realize
open Filter Topology
open scoped RealInnerProductSpace
variable {A:Type} [CommRing A] {p:Prism A} {P Q:Page} {x y:A} {U V:Cell} {e:Axis}
def Hit (p:Prism A) (P:Page) (x:A) (u:Ultrafilter Plane):=
 ∀ U:Cell,(U:Set Plane)∈u → p.proj P U x≠0
namespace Hit
variable {u v:Ultrafilter Plane}
lemma ne (h:Hit p P x u):x≠0:=by
 simpa using h ⊤ (show Set.univ∈(u:Filter Plane) from univ_mem)
lemma of_neg (h:Hit p P (-x) u):Hit p P x u:=by
 intro U hU
 simpa using h U hU
lemma of_add (h:Hit p P (x+y) u):Hit p P x u∨Hit p P y u:=by
 by_contra! g
 unfold Hit at g
 push Not at g
 obtain ⟨⟨U,hU,z⟩,⟨V,hV,z'⟩⟩:=g
 apply h (U⊓V) (inter_mem hU hV)
 rw [map_add,p.proj_zero_mono inf_le_left z,p.proj_zero_mono inf_le_right z',add_zero]
lemma of_proj (h:Hit p P (p.proj P U x) u):Hit p P x u:=by
 intro V hV z
 apply h V hV
 rw [p.proj_proj,p.proj_zero_mono inf_le_left z]
private lemma compact {α ι:Type} (C:ι → α → Prop)
  (h : ∀ s:Finset ι, ∃ a, ∀ i∈s,C i a):
  ∃ v:Ultrafilter α, ∀ i,{a | C i a}∈v:=by
 classical
 choose f hf using h
 refine ⟨(Ultrafilter.of atTop).map f,fun i =>
  Ultrafilter.mem_map.mpr <| Ultrafilter.of_le _ ?_⟩
 filter_upwards [eventually_finset_atTop_subset {i}] with s hs
 exact hf _ _ (hs (by simp))
private lemma combine (C:Cell → Prop)
  (t : ∃ U,C U) (i : ∀ U V,C U → C V → C (U⊓V))
  (s:Finset Cell) : ∃ U,C U ∧ ∀ V∈s,C V → U≤V:=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa
 | @insert V s _ ih =>
   obtain ⟨U,hU,g⟩:=ih
   by_cases a:C V
   · refine ⟨_,i V U a hU,?_⟩
     simp only [Finset.forall_mem_insert]
     exact ⟨fun _ => inf_le_left,fun _ h k => inf_le_right.trans (g _ h k)⟩
   · exact ⟨_,hU,by simpa [a]⟩
private lemma decide_tile {q:Plane} (h:U≤V∨Disjoint U V)
  (hu:q∈U) (hn:p.proj P U x≠0) (hv:q∈V):p.proj P V x≠0:=by
 rcases h with h|h
 · exact fun z => hn (p.proj_zero_mono h z)
 · exact (Cell.disjoint_iff.mp h hu hv).elim
lemma extract (C:Cell → Prop)
  (t : ∃ U,C U) (i : ∀ U V,C U → C V → C (U⊓V))
  (nz : ∀ U,C U → p.proj P U x≠0):
  ∃ u,Hit p P x u ∧ ∀ U,C U → (U:Set Plane)∈u:=by
 obtain ⟨u,hu⟩:=compact (fun U q => (q∈U → p.proj P U x≠0)∧(C U → q∈U)) (by
  intro s
  obtain ⟨U,hU,g⟩:=combine C t i s
  obtain ⟨a,ha,dec⟩:=exists_tiles s
  have h : ∑ V∈a,p.proj P (V⊓U) x≠0:=by
   have eq:=p.proj_tiling P (ha.inter U) x
   simp only [id,top_inf_eq] at eq
   rw [eq]
   exact nz U hU
  obtain ⟨V,hV,r⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨q,qV,qU⟩:=(V⊓U).exists_mem (fun e => r (by simp [e]))
  exact ⟨q,fun W hW => ⟨decide_tile (dec V hV W hW) qV
   (fun z => r (p.proj_zero_mono inf_le_left z)),fun c => g _ hW c qU⟩⟩)
 refine ⟨u,fun U hU => ?_,fun U c => ?_⟩
 · obtain ⟨_,⟨r,-⟩,m⟩:=Filter.nonempty_of_mem (inter_mem (hu U) hU)
   exact r m
 · exact Filter.mem_of_superset (hu U) fun _ h => h.2 c
lemma extract_single (nz:p.proj P U x≠0):
  ∃ u,Hit p P x u∧(U:Set Plane)∈u:=by
 simpa using extract (· = U) ⟨_,rfl⟩ (by simp) (by simpa using nz)
lemma switch (h:Hit p P x u) (Q:Page):
  ∃ v,Hit p Q x v ∧ ∀ U:Cell,
   (U:Set Plane)∈u∧(∀ y,p.proj P U y=p.proj Q U y) →
   (U:Set Plane)∈v:=by
 apply extract
 · exact ⟨⊤,(Filter.univ_mem (f:=(u:Filter Plane))),by simp⟩
 · rintro U V ⟨a,b⟩ ⟨c,d⟩
   exact ⟨inter_mem a c,by simp [← p.proj_proj,b,d]⟩
 · rintro U ⟨a,b⟩; rw [← b]; exact h _ a
lemma of_mul (h:Hit p P (x*y) u):
  ∃ w:Ultrafilter (Plane×Plane),
   Hit p P x (w.map Prod.fst)∧Hit p P y (w.map Prod.snd) ∧
   ∀ U:Cell,(U:Set Plane)∈u → {q | q.1+q.2∈U}∈w:=by
 obtain ⟨w,hw⟩:=compact (fun U (q:Plane×Plane) =>
  (q.1∈U → p.proj P U x≠0)∧(q.2∈U → p.proj P U y≠0) ∧
  ((U:Set Plane)∈u → q.1+q.2∈U)) (by
   intro s
   obtain ⟨U,hU,g⟩:=combine (fun U => (U:Set Plane)∈u)
    ⟨⊤,Filter.univ_mem (f:=(u:Filter Plane))⟩ (fun _ _ => inter_mem) s
   obtain ⟨a,ha,dec⟩:=exists_tiles s
   have t (z) : ∑ V∈a,p.proj P V z=z:=by simpa using p.proj_tiling P ha z
   have b:=h U hU
   rw [← t x, ← t y,Finset.sum_mul,map_sum] at b
   obtain ⟨V,hV,b⟩:=Finset.exists_ne_zero_of_sum_ne_zero b
   rw [Finset.mul_sum,map_sum] at b
   obtain ⟨W,hW,b⟩:=Finset.exists_ne_zero_of_sum_ne_zero b
   obtain ⟨q,qV,r,rW,qr⟩:=p.mul_support (p.proj_idem ..) (p.proj_idem ..) b
   refine ⟨(q,r),fun T hT => ⟨?_,?_,fun e => g _ hT e qr⟩⟩
   · exact decide_tile (dec V hV T hT) qV fun z => b (by simp [z])
   · exact decide_tile (dec W hW T hT) rW fun z => b (by simp [z]))
 refine ⟨w,fun U hU => ?_,fun U hU => ?_,fun U hU => ?_⟩
 · obtain ⟨_,⟨r,-⟩,m⟩:=Filter.nonempty_of_mem (inter_mem (hw U) (Ultrafilter.mem_map.mp hU))
   exact r m
 · obtain ⟨_,⟨-,r,-⟩,m⟩:=Filter.nonempty_of_mem (inter_mem (hw U) (Ultrafilter.mem_map.mp hU))
   exact r m
 · exact Filter.mem_of_superset (hw U) fun _ h => h.2.2 hU
end Hit
def mark (u:Ultrafilter Plane) (d:Plane):EReal:=
 (u.map fun q => (⟪d,q⟫:EReal)).lim
namespace mark
lemma tendsto (u:Ultrafilter Plane) (d):
  Tendsto (fun q => (⟪d,q⟫:EReal)) u (𝓝 (mark u d)):=
 Ultrafilter.le_nhds_lim (u.map _)
@[simp] lemma neg (u:Ultrafilter Plane) (d):mark u (-d) = -mark u d:=by
 refine tendsto_nhds_unique (tendsto ..) ?_
 simpa only [inner_neg_left,EReal.coe_neg] using (tendsto u d).neg
variable {u v:Ultrafilter Plane} {d:Plane} {b:ℝ}
lemma cut_mem (hb:b≠0) (h:mark u d<b):
  (Cell.cut d b:Set Plane)∈u:=by
 have g:=(tendsto u d).eventually (gt_mem_nhds h)
 exact Filter.mem_of_superset g fun _ e =>
  (Cell.mem_cut hb).mpr (EReal.coe_lt_coe_iff.mp e)
lemma cut_bound (hb:b≠0) (h:(Cell.cut d b:Set Plane)∈u):
  mark u d≤b:=
 le_of_tendsto (tendsto ..) <| Filter.mem_of_superset h fun _ e =>
  EReal.coe_le_coe_iff.mpr ((Cell.mem_cut hb).mp e).le
lemma cut_eq
  (h : ∀ x:Plane,x=d∨x = -d → ∀ b:ℝ,
   (Cell.cut x b:Set Plane)∈u → (Cell.cut x b:Set Plane)∈v):
  mark v d=mark u d:=by
 have g (x : Plane) (hx : x = d ∨ x = -d) : mark v x ≤ mark u x := by
  by_contra! e
  obtain ⟨a,ha,ga⟩:=EReal.exists_between_coe_real e
  by_cases nz:a≠0
  · exact ga.not_ge (cut_bound nz (h x hx a (cut_mem nz ha)))
  · obtain ⟨b,hb,gb⟩:=EReal.exists_between_coe_real ga
    have b0:b≠0:=by simpa [not_ne_iff.mp nz] using (EReal.coe_lt_coe_iff.mp hb).ne'
    exact gb.not_ge (cut_bound b0 (h x hx b (cut_mem b0 (ha.trans hb))))
 exact le_antisymm (g d (.inl rfl)) (by simpa using g _ (.inr rfl))
private lemma add_tendsto {α:Type} {l:Filter α} {x y:EReal} {f g:α → EReal}
  (h:Tendsto f l (𝓝 x)) (k:Tendsto g l (𝓝 y))
  (e:x≠⊤∨y≠⊥) (d:x≠⊥∨y≠⊤):
  Tendsto (fun q => f q+g q) l (𝓝 (x+y)):=
 Tendsto.comp (EReal.continuousAt_add (p:=(x,y)) e d) (h.prodMk_nhds k)
private lemma map_tendsto {α:Type} (w:Ultrafilter α) (f:α → Plane) (d):
  Tendsto (fun q => (⟪d,f q⟫:EReal)) w (𝓝 (mark (w.map f) d)):=
 tendsto_map'_iff.mp (tendsto (w.map f) d)
lemma sum {w:Ultrafilter (Plane×Plane)}
  (h : ∀ U:Cell,(U:Set Plane)∈u → {q | q.1+q.2∈U}∈w)
  (a:mark (w.map Prod.fst) d≠⊥)
  (b:mark (w.map Prod.snd) d≠⊥):
  mark u d=mark (w.map Prod.fst) d+mark (w.map Prod.snd) d:=by
 have:mark (w.map fun q => q.1+q.2) d=mark u d:=
  cut_eq fun _ _ _ m => Ultrafilter.mem_map.mpr (h _ m)
 rw [← this]
 refine tendsto_nhds_unique (map_tendsto ..) ?_
 simp only [inner_add_right,EReal.coe_add]
 exact add_tendsto (map_tendsto ..) (map_tendsto ..) (.inr b) (.inl a)
lemma affine (e:Plane) (a:ℝ) (h:mark u d=b):
  mark u (a•d+e)=((a*b:ℝ):EReal)+mark u e:=by
 refine tendsto_nhds_unique (tendsto ..) ?_
 simp only [inner_add_left,real_inner_smul_left,EReal.coe_add]
 refine add_tendsto ?_ (tendsto ..) (by simp [-EReal.coe_mul]) (by simp [-EReal.coe_mul])
 exact EReal.tendsto_coe.mpr <| Tendsto.const_mul a <| EReal.tendsto_coe.mp (h ▸ tendsto ..)
end mark
namespace Hit
variable {u:Ultrafilter Plane} {d:Plane} {b:ℝ}
lemma cut_zero (h:Hit p P x u) (hb:b≠0) (z:p.proj P (.cut d b) x=0):
  (b : EReal) ≤ mark u d := by
 by_contra! e
 exact h _ (mark.cut_mem hb e) z
lemma cone_lower (h:Hit p P x u) (z : ∀ t<0,p.proj P (.cut d t) x=0):
  0 ≤ mark u d := by
 by_contra! e
 obtain ⟨a,ha,ga⟩:=EReal.exists_between_coe_real e
 have a0:a<0:=by exact_mod_cast ga
 exact ha.not_ge (h.cut_zero a0.ne (z a a0))
lemma of_cut (h:Hit p P (p.proj P (.cut d b) x) u) (hb:b≠0):
  mark u d≤b:=by
 simpa using h.cut_zero (neg_ne_zero.mpr hb)
  (p.proj_disjoint (Cell.disjoint_cut d hb).symm ..)
lemma of_one (h:Hit p P 1 u) (d):mark u d=0:=by
 have g (d) : 0 ≤ mark u d := h.cone_lower fun t ht =>
  p.proj_one_eq_zero (by rw [Cell.mem_cut ht.ne,inner_zero_right]; exact ht.not_gt) _
 exact le_antisymm (by simpa using g (-d)) (g d)
lemma turn (h:Hit p P x u) (Q:Page):
  ∃ v,Hit p Q x v ∧ ∀ d,P.place d=Q.place d → P.place (-d)=Q.place (-d) →
   mark v d=mark u d:=by
 obtain ⟨v,g,k⟩:=h.switch Q
 refine ⟨v,g,fun d a b => mark.cut_eq ?_⟩
 rintro _ (rfl|rfl) _ m
 · exact k _ ⟨m,p.proj_cut_eq a b _⟩
 · exact k _ ⟨m,p.proj_cut_eq b (by simpa) _⟩
end Hit
end CurveBSD.BSD.H.Gates.Realize
end
section
open Filter
namespace CurveBSD.BSD.H.Gates.Realize
open Filter Topology
open scoped RealInnerProductSpace
variable {A:Type} [CommRing A] {p:Prism A} {P Q:Page} {U V:Cell} {e:Axis}
variable {L M:Set Line} {l:Line}
def Fits (P:Page) (L:Set Line) := ∀ l∈L,P l.axis=l.line
lemma fits_of_sub (h:Fits P M) (g:L⊆M):Fits P L:=
 fun l hl => h l (g hl)
lemma exists_fits (h:Compat L) : ∃ P,Fits P L:=by
 classical
 choose P hP using (show ∀ i, ∃ l', ∀ l∈L,l.axis=i → l.line=l' from by
  intro i
  by_cases g : ∃ l∈L,l.axis=i
  · obtain ⟨l,hl,e⟩:=g
    exact ⟨l.line,fun _ hm a => congrArg _ (h hm hl (a.trans e.symm))⟩
  · exact ⟨default,fun l hl a => (g ⟨l,hl,a⟩).elim⟩)
 exact ⟨P,fun l hl => (hP _ _ hl rfl).symm⟩
def sheet (l:Line):Page:=fun _ => l.line
lemma fits_sheet (l:Line):Fits (sheet l) {l}:=by
 simp [Fits,sheet]
def axis (i:Fin 7):Plane:=WithLp.toLp 2 (0,PiLp.single 2 i 1)
def slope (e:Axis) (i:Fin 7) (a:ℝ):Plane:=
 (-a)•Base.plane e+axis i
variable {i:Fin 7}
lemma slope_place (h:(P i).pos=(Q i).pos) (e a):
  P.place (slope e i a)=Q.place (slope e i a):=by
 refine Space.ext rfl (PiLp.ext fun j => ?_)
 by_cases g:j=i <;> norm_num [slope,axis,g,TLine.place,h]
lemma neg_slope_place (h:(P i).neg=(Q i).neg) (e a):
  P.place (-slope e i a)=Q.place (-slope e i a):=by
 refine Space.ext rfl (PiLp.ext fun j => ?_)
 by_cases g:j=i <;> norm_num [slope,axis,g,TLine.place,h]
lemma rev_slope_place (h:(P i).neg=(Q i).pos) (e a):
  P.place (-slope e i (-a))=Q.place (slope e i a):=by
 refine Space.ext (by simp [slope,axis]) (PiLp.ext fun j => ?_)
 by_cases g:j=i <;> norm_num [slope,axis,g,TLine.place,h]
def pj (P:Page) (U:Cell):p.nonnegative e →+ p.nonnegative e where
 toFun x:=⟨p.proj P U x,Prism.Lower.horiz_proj x.2 P U⟩
 map_zero':=Subtype.ext (map_zero _)
 map_add' _ _:=Subtype.ext (map_add _ _ _)
structure Mode (L:Set Line) (x:p.nonnegative e) (z:Tone)
  (P:Page) (u:Ultrafilter Plane):Prop where
 compat:Compat L
 fits:Fits P L
 hit:Hit p P x u
 r:mark u (Base.plane e)=z.r
 s (l:Line) (hl:l∈L):mark u (axis l.axis)=z.s l
instance:Spectra (p.nonnegative e) where
 Live L x z := ∃ P u,Mode L x z P u
 lo t:=if 0<t then pj default (.cut (Base.plane e) t) else 0
 up l a δ:=pj (sheet l) (.cut (-slope e l.axis a) (-δ))
variable {x y:p.nonnegative e} {z:Tone} {u:Ultrafilter Plane}
lemma mode_on (h:Live L x z) (g:Fits Q L):
  ∃ v,Mode L x z Q v:=by
 obtain ⟨P,u,m⟩:=h
 obtain ⟨v,b,k⟩:=m.hit.turn Q
 refine ⟨v,m.compat,g,b, ?_,fun l hl => ?_⟩
 · rw [k _ (by simp) (by rw [← Base.plane.map_neg]; simp only [Pages.place_ofBase]),m.r]
 · have a:P l.axis=Q l.axis:=(m.fits _ hl).trans (g _ hl).symm
   have c:=slope_place (congrArg TLine.pos a) e 0
   have d:=neg_slope_place (congrArg TLine.neg a) e 0
   simp [slope] at c d
   rw [k _ c d,m.s l hl]
lemma Mode.slope_val (m:Mode L x z P u) (hl:l∈L) (a:ℝ):
  mark u (slope e l.axis a)=z.s l-((a*z.r:ℝ):EReal):=by
 rw [slope,mark.affine _ _ m.r,m.s l hl,neg_mul,EReal.coe_neg]
 exact add_comm _ _
lemma Mode.replace (m:Mode L x z P u) (h:Hit p P y u):Live L y z:=
 ⟨P,u,m.compat,m.fits,h,m.r,m.s⟩
lemma hit_nonneg (x:p.nonnegative e) (h:Hit p P x u):
  0 ≤ mark u (Base.plane e) :=
 h.cone_lower fun t ht => (p.lower_page e P).mp x.2 t ht ht.ne
lemma r_nonneg (h:Live L x z):0≤z.r:=by
 obtain ⟨P,u,m⟩:=h
 have g:=hit_nonneg x m.hit
 rw [m.r] at g
 exact_mod_cast g
lemma mode_of_hit (c:Compat L) (f:Fits P L)
  (h:Hit p P x u) (b:mark u (Base.plane e)<⊤):
  ∃ z,Mode L x z P u:=
 ⟨⟨_,fun l => mark u (axis l.axis)⟩,c,f,h,(EReal.coe_toReal b.ne
  ((EReal.bot_lt_coe 0).trans_le (hit_nonneg x h)).ne').symm,fun _ _ => rfl⟩
lemma live_extend (h:Live L x z) (s:L⊆M) (c:Compat M):
  ∃ w,w.r=z.r∧L.EqOn w.s z.s∧Live M x w:=by
 obtain ⟨P,f⟩:=exists_fits c
 obtain ⟨u,m⟩:=mode_on h (fits_of_sub f s)
 exact ⟨⟨z.r,fun l => mark u (axis l.axis)⟩,rfl,fun _ hl => m.s _ hl,
  P,u,c,f,m.hit,m.r,fun _ _ => rfl⟩
lemma live_mul (h:Live L (x*y) z):
  ∃ a b,Live L x a∧Live L y b∧Sums L z a b:=by
 obtain ⟨P,u,m⟩:=h
 obtain ⟨w,hx,hy,k⟩:=Hit.of_mul m.hit
 have nx:=hit_nonneg x hx
 have ny:=hit_nonneg y hy
 have e':=mark.sum k ((EReal.bot_lt_coe 0).trans_le nx).ne'
  ((EReal.bot_lt_coe 0).trans_le ny).ne'
 rw [m.r] at e'
 have lt:=e' ▸ EReal.coe_lt_top z.r
 obtain ⟨a,ma⟩:=mode_of_hit (x:=x) m.compat m.fits hx
  ((le_add_of_nonneg_right ny).trans_lt lt)
 obtain ⟨b,mb⟩:=mode_of_hit (x:=y) m.compat m.fits hy
  ((le_add_of_nonneg_left nx).trans_lt lt)
 refine ⟨a,b,⟨_,_,ma⟩,⟨_,_,mb⟩,?_,?_⟩
 · rw [ma.r,mb.r, ← EReal.coe_add] at e'
   exact_mod_cast e'
 · intro l hl i j hi hj
   rw [← m.s l hl,mark.sum k,ma.s l hl,mb.s l hl,hi,hj,EReal.coe_add]
   · simp [ma.s l hl,hi]
   · simp [mb.s l hl,hj]
variable {a b t δ:ℝ}
lemma lo_pos (x:p.nonnegative e) (P) (ht:0<t):
  (lo t x).val=p.proj P (.cut (Base.plane e) t) x:=by
 rw [p.proj_cut_base P default]
 simp only [Spectra.lo,ite_eq_left ht]
 rfl
lemma lo_nonpos (x:p.nonnegative e) (ht : ¬ 0<t):lo t x=0:=by
 simp [Spectra.lo,ht]
lemma upper_pos (x:p.nonnegative e) (P) (ht:0<t):
  (upper t x).val=p.proj P (.cut (-Base.plane e) (-t)) x:=by
 rw [upper_apply,AddSubgroupClass.coe_sub,lo_pos x P ht]
 exact sub_eq_iff_eq_add'.mpr (p.proj_cut_add _ _ _ ht.ne').symm
lemma listen_val (x:p.nonnegative e) (I:Band) (P):
  (listen I x).val=p.proj P (I.cell e) x:=by
 rw [listen_apply,AddSubgroupClass.coe_sub,lo_pos x P I.pos_b,lo_pos x P I.pos,p.proj_cell]
lemma up_val (x:p.nonnegative e) (a δ) (f:P l.axis=l.line):
  (up l a δ x).val=p.proj P (.cut (-slope e l.axis a) (-δ)) x:=by
 have e':sheet l l.axis=P l.axis:=f.symm
 exact p.proj_cut_eq (neg_slope_place (congrArg TLine.neg e') _ _)
  (by simpa using slope_place (congrArg TLine.pos e') e a) _ _
lemma down_val (x:p.nonnegative e) (a) (f:P l.axis=l.line) (h:δ≠0):
  (down l a δ x).val=p.proj P (.cut (slope e l.axis a) δ) x:=by
 rw [down_apply,AddSubgroupClass.coe_sub,up_val x a δ f]
 exact sub_eq_iff_eq_add.mpr (p.proj_cut_add _ _ _ h).symm
lemma lo_lo (a b) (x:p.nonnegative e):lo a (lo b x)=lo (min a b) x:=by
 by_cases ha:0<a
 · by_cases hb:0<b
   · apply Subtype.ext
     rw [lo_pos _ default ha,lo_pos _ default hb,lo_pos _ default (lt_min ha hb),p.proj_proj]
     congr 2
     apply Cell.ext; intro q
     rw [Cell.mem_inf,Cell.mem_cut ha.ne',Cell.mem_cut hb.ne',Cell.mem_cut (lt_min ha hb).ne',
      lt_min_iff]
   · rw [lo_nonpos _ hb,map_zero,lo_nonpos _ (by simp [hb])]
 · rw [lo_nonpos _ ha,lo_nonpos _ (by simp [ha])]
lemma lo_up (t l a δ) (x:p.nonnegative e):lo t (up l a δ x)=up l a δ (lo t x):=by
 by_cases ht:0<t
 · have f:=fits_sheet l l rfl
   apply Subtype.ext
   rw [lo_pos _ (sheet l) ht,up_val _ _ _ f,up_val _ _ _ f,lo_pos _ (sheet l) ht,
    p.proj_proj,p.proj_proj,inf_comm]
 · rw [lo_nonpos _ ht,lo_nonpos _ ht,map_zero]
lemma live_zero : ¬ Live L (0:p.nonnegative e) z:=by
 rintro ⟨_,_,m⟩
 exact m.hit.ne rfl
lemma live_lo (h:Live L (lo t x) z):Live L x z∧z.r≤t:=by
 by_cases ht:0<t
 · obtain ⟨P,u,m⟩:=h
   have b:=m.hit
   rw [lo_pos _ P ht] at b
   exact ⟨m.replace b.of_proj,EReal.coe_le_coe_iff.mp (m.r ▸ b.of_cut ht.ne')⟩
 · rw [lo_nonpos _ ht] at h
   exact (live_zero h).elim
lemma live_upper (h:Live L (upper t x) z):Live L x z∧t≤z.r:=by
 by_cases ht:0<t
 · obtain ⟨P,u,m⟩:=h
   have b:=m.hit
   rw [upper_pos _ P ht] at b
   exact ⟨m.replace b.of_proj,by simpa [m.r] using b.of_cut (neg_ne_zero.mpr ht.ne')⟩
 · rw [upper_apply,lo_nonpos _ ht,sub_zero] at h
   exact ⟨h,(not_lt.mp ht).trans (r_nonneg h)⟩
lemma lo_eq_zero (t) (x:p.nonnegative e) (h : ∀ z, ¬ Live ∅ x z):lo t x=0:=by
 by_cases ht:0<t
 · apply Subtype.ext
   rw [lo_pos _ default ht]
   by_contra nz
   obtain ⟨u,g,m⟩:=Hit.extract_single nz
   obtain ⟨z,b⟩:=mode_of_hit (x:=x) compat_empty (by simp [Fits]) g
    ((mark.cut_bound ht.ne' m).trans_lt (EReal.coe_lt_top _))
   exact h z ⟨_,_,b⟩
 · exact lo_nonpos _ ht
lemma live_of_up (h:Live L (up l a δ x) z) (c:Compat (insert l L)):
  Live L x z:=by
 obtain ⟨P,f⟩:=exists_fits c
 obtain ⟨u,m⟩:=mode_on h (fits_of_sub f (Set.subset_insert _ _))
 have b:=m.hit
 rw [up_val _ _ _ (f l (Set.mem_insert _ _))] at b
 exact m.replace b.of_proj
lemma live_up_bound (h:Live {l} (up l a δ x) z) (hp:0<δ):
  ((a*z.r+δ:ℝ):EReal)≤z.s l:=by
 obtain ⟨P,u,m⟩:=h
 have b:=m.hit
 rw [up_val _ _ _ (m.fits l rfl)] at b
 have g:=b.of_cut (neg_ne_zero.mpr hp.ne')
 rw [mark.neg,m.slope_val (l:=l) rfl,EReal.coe_neg,EReal.neg_le_neg_iff,EReal.le_sub_iff_add_le]
  at g
 · simpa only [add_comm (a*z.r) δ,EReal.coe_add] using g
 all_goals simp [-EReal.coe_mul]
lemma live_down_bound (h:Live {l} (down l a δ x) z) (hp:0<δ):
  z.s l≤((a*z.r+δ:ℝ):EReal):=by
 obtain ⟨P,u,m⟩:=h
 have b:=m.hit
 rw [down_val _ _ (m.fits l rfl) hp.ne'] at b
 have g:=b.of_cut hp.ne'
 rw [m.slope_val (l:=l) rfl,EReal.sub_le_iff_le_add] at g
 · simpa only [add_comm (a*z.r) δ,EReal.coe_add] using g
 all_goals simp [-EReal.coe_mul]
end CurveBSD.BSD.H.Gates.Realize
end
section
open Filter
namespace CurveBSD.BSD.H.Gates.Realize
open Filter Topology
open scoped RealInnerProductSpace
variable {A:Type} [CommRing A] {p:Prism A} {P Q:Page} {U V:Cell} {e:Axis}
def Cone (P:Page) (d:Plane) (x:p.nonnegative e):Prop:=
 ∀ u, Hit p P x u → mark u (Base.plane e) < ⊤ → 0 ≤ mark u d
variable {d d':Plane} {x:p.nonnegative e} {a t:ℝ} {l l':Line}
lemma Cone.lower (h:Cone P d x) (ht:0<t):p.Lower P d 0 (lo t x).val:=by
 rw [lo_pos x P ht]
 intro b hb _
 rw [p.proj_proj]
 by_contra nz
 obtain ⟨u,g,m⟩:=Hit.extract_single nz
 obtain ⟨m1,m2⟩:=Filter.inter_mem_iff.mp m
 have v:=h u g ((mark.cut_bound ht.ne' m2).trans_lt (EReal.coe_lt_top _))
 have v':=v.trans (mark.cut_bound hb.ne m1)
 exact hb.not_ge (by exact_mod_cast v')
lemma cone_of_lower (h : ∀ t:ℝ,0<t → p.Lower P d 0 (lo t x).val):
  Cone P d x:=by
 intro u hu hr
 obtain ⟨t,ht,-⟩:=EReal.exists_between_coe_real (max_lt (show (0:EReal)<⊤ by simp) hr)
 obtain ⟨t0,ht⟩:=max_lt_iff.mp ht
 have tp:0<t:=by exact_mod_cast t0
 specialize h t tp
 rw [lo_pos x P tp] at h
 by_contra! bad
 obtain ⟨b,hb,b0⟩:=EReal.exists_between_coe_real bad
 have bn:b<0:=by exact_mod_cast b0
 have z:=h b bn bn.ne
 rw [p.proj_proj] at z
 exact hu _ (inter_mem (mark.cut_mem bn.ne hb) (mark.cut_mem tp.ne' ht)) z
lemma Cone.transfer (h:Cone P d x) (eq:P.place (-d)=Q.place (-d')):
  Cone Q d' x:=cone_of_lower fun _ tp => (h.lower tp).transfer eq
lemma cone_iff (eq:P.place (-d)=Q.place (-d')):
  Cone P d x ↔ Cone Q d' x:=⟨(·.transfer eq),(·.transfer eq.symm)⟩
lemma lo_band (x:p.nonnegative e) (P) (ht:0<t):
  (lo t x).val=p.proj P (.band e (-t) t) x:=by
 have g:=((p.lower_page e P).mp x.2).full (neg_neg_of_pos ht) (neg_ne_zero.mpr ht.ne')
 rw [lo_pos x P ht,Cell.band,Cell.slab,inf_comm, ← p.proj_proj,g]
lemma cone_window:
  Cone P d x ↔ ∀ t:ℝ,0<t → ∀ b:ℝ,b<0 →
   p.proj P (.cut d b ⊓ .band e (-t) t) x=0:=by
 constructor
 · intro h t tp b bn
   rw [← p.proj_proj, ← lo_band x P tp]
   exact h.lower tp b bn bn.ne
 · intro h
   exact cone_of_lower fun t tp b bn _ => by rw [lo_band x P tp,p.proj_proj,h t tp b bn]
lemma cone_mode (f:Fits P {l}):
  Cone P d x ↔ ∀ (z) (u), Mode {l} x z P u → 0 ≤ mark u d := by
 constructor
 · exact fun h _ _ m => h _ m.hit (by rw [m.r]; exact EReal.coe_lt_top _)
 · intro h u g k
   obtain ⟨z,m⟩:=mode_of_hit (x:=x) (compat_singleton l) f g k
   exact h _ _ m
lemma below_iff (f:Fits P {l}):
  Below l x a ↔ Cone P (slope e l.axis a) x:=by
 rw [cone_mode f]
 have eq z u (m:Mode {l} x z P u):
   0 ≤ mark u (slope e l.axis a) ↔ ((a*z.r : ℝ) : EReal) ≤ z.s l := by
  rw [m.slope_val (l:=l) rfl,EReal.le_sub_iff_add_le,zero_add] <;> simp [-EReal.coe_mul]
 constructor
 · exact fun h _ _ m => (eq _ _ m).mpr (h _ ⟨_,_,m⟩)
 · intro h z hz
   obtain ⟨u,m⟩:=mode_on hz f
   exact (eq _ _ m).mp (h _ _ m)
lemma above_iff (f:Fits P {l}):
  Above l x a ↔ Cone P (-slope e l.axis a) x:=by
 rw [cone_mode f]
 have eq z u (m:Mode {l} x z P u):
   0 ≤ mark u (-slope e l.axis a) ↔ z.s l ≤ ((a*z.r : ℝ) : EReal) := by
  rw [mark.neg,m.slope_val (l:=l) rfl,EReal.neg_nonneg,EReal.sub_le_iff_le_add,zero_add]
   <;> simp [-EReal.coe_mul]
 constructor
 · exact fun h _ _ m => (eq _ _ m).mpr (h _ ⟨_,_,m⟩)
 · intro h z hz
   obtain ⟨u,m⟩:=mode_on hz f
   exact (eq _ _ m).mp (h _ _ m)
lemma below_rev:Below l.rev x (-a) ↔ Above l x a:=by
 rw [below_iff (fits_sheet l.rev),above_iff (fits_sheet l)]
 apply cone_iff
 rw [Line.rev_axis,neg_neg]
 exact rev_slope_place rfl _ _
lemma below_transfer (h:Below l x a) (i:l'.axis=l.axis)
  (n:l'.line.neg=l.line.neg):Below l' x a:=by
 rw [below_iff (fits_sheet l)] at h
 rw [below_iff (fits_sheet l'),i]
 exact h.transfer (neg_slope_place n.symm _ _)
instance:Spectral (p.nonnegative e) where
 live_compat:=by rintro _ _ _ ⟨_,_,m⟩; exact m.compat
 live_nonneg:=r_nonneg
 live_zero:=live_zero
 live_one:=by
  rintro _ _ ⟨_,_,m⟩
  exact_mod_cast m.r.symm.trans (Hit.of_one m.hit _)
 live_neg:=by
  rintro _ _ _ ⟨_,_,m⟩
  exact m.replace (Hit.of_neg m.hit)
 live_add:=by
  rintro _ _ _ _ ⟨_,_,m⟩
  exact (Hit.of_add m.hit).imp m.replace m.replace
 live_mul:=live_mul
 live_restrict:=by
  rintro _ _ _ _ s ⟨_,_,m⟩
  exact ⟨_,_,Set.InjOn.mono s m.compat,fits_of_sub m.fits s,m.hit,m.r,fun _ hl => m.s _ (s hl)⟩
 live_congr:=by
  rintro _ _ _ _ ⟨_,_,m⟩ r s
  exact ⟨_,_,m.compat,m.fits,m.hit,by rw [m.r,r],fun _ hl => (m.s _ hl).trans (s hl)⟩
 live_extend:=live_extend
 lo_lo:=lo_lo
 lo_up:=lo_up
 lo_eq_zero:=lo_eq_zero
 live_lo:=live_lo
 live_upper:=live_upper
 live_of_up:=live_of_up
 live_up_bound:=live_up_bound
 live_down_bound:=live_down_bound
 below_rev:=below_rev
 below_transfer:=below_transfer
end CurveBSD.BSD.H.Gates.Realize
end
namespace CurveBSD
open Set
namespace BSD.P2
open SharedCat
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
structure RoomLink (R:X → Y → Prop):Prop where
 bot:R ⊥ ⊥
 inf : ∀ {a b c d},R a b → R c d → R (a⊓c) (b⊓d)
 sup : ∀ {a b c d},R a b → R c d → R (a⊔c) (b⊔d)
 size_eq : ∀ {a b},R a b → size a=size b
namespace RoomLink
variable {R:X → Y → Prop} (h:RoomLink R) {a c:X} {b d:Y}
include h
lemma dist_eq (ha:R a b) (hc:R c d):dist a c=dist b d:=by
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq,h.size_eq (h.inf ha hc),h.size_eq (h.sup ha hc)]
lemma eq_iff (ha:R a b) (hc:R c d):a=c ↔ b=d:=by
 rw [← dist_eq_zero,h.dist_eq ha hc,dist_eq_zero]
lemma le_iff (ha:R a b) (hc:R c d):a≤c ↔ b≤d:=by
 rw [← inf_eq_left,h.eq_iff (h.inf ha hc) ha,inf_eq_left]
lemma initial (a:X) (b:Y):
  RoomLink (fun x:Iic a => fun y:Iic b => R x y) where
 bot:=h.bot
 inf:=h.inf
 sup:=h.sup
 size_eq:=h.size_eq
lemma closure_rel:RoomLink (fun x y => (x,y)∈closure {p:X×Y | R p.1 p.2}) where
 bot:=subset_closure h.bot
 inf {_ _ _ _} h₁ h₂:=by
  let s:={p:X×Y | R p.1 p.2}
  have hm:MapsTo (fun p => p.1⊓p.2) (s ×ˢ s) s:=
   fun _ h' => h.inf h'.1 h'.2
  have hh:=hm.closure ((continuous_fst.fst.inf continuous_snd.fst).prodMk
   (continuous_fst.snd.inf continuous_snd.snd))
  rw [closure_prod_eq] at hh
  exact hh (mk_mem_prod h₁ h₂)
 sup {_ _ _ _} h₁ h₂:=by
  let s:={p:X×Y | R p.1 p.2}
  have hm:MapsTo (fun p => p.1⊔p.2) (s ×ˢ s) s:=
   fun _ h' => h.sup h'.1 h'.2
  have hh:=hm.closure ((continuous_fst.fst.sup continuous_snd.fst).prodMk
   (continuous_fst.snd.sup continuous_snd.snd))
  rw [closure_prod_eq] at hh
  exact hh (mk_mem_prod h₁ h₂)
 size_eq {x y} ha:=
  have hc:IsClosed {p:X×Y | size p.1=size p.2}:=
   isClosed_eq (continuous_size.comp continuous_fst) (continuous_size.comp continuous_snd)
  closure_minimal (fun _ => h.size_eq) hc ha
lemma finset_inf {ι:Type*} (ht:R ⊤ ⊤) (s:Finset ι) {f:ι → X} {g:ι → Y}
  (hr : ∀ i,R (f i) (g i)):R (s.inf f) (s.inf g):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa
 | insert i s _ ih => simp only [Finset.inf_insert]; exact h.inf (hr i) ih
variable [CompleteSpace X] [CompleteSpace Y]
lemma iInf {ι:Type*} (hc:IsClosed {p:X×Y | R p.1 p.2}) (ht:R ⊤ ⊤)
  {f:ι → X} {g:ι → Y} (hr : ∀ i,R (f i) (g i)):R (⨅ i,f i) (⨅ i,g i):=
 hc.mem_of_tendsto ((tendsto_finset_inf f).prodMk_nhds (tendsto_finset_inf g))
  (Filter.Eventually.of_forall fun s => h.finset_inf ht s hr)
end RoomLink
end BSD.P2
end CurveBSD
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter BSD.Common
namespace BSD.P4.Slicing
variable {k I A:Type} [CommRing k] [CommRing A]
structure Control (F:Filter I) (η:k →+* A) where
 Good (a:A) (x:I → A):Prop
 congr' {a:A} {x y:I → A}:Good a x → x =ᶠ[F] y → Good a y
 const (c:k):Good (η c) (fun _ => η c)
 add' {a b:A} {x y:I → A}:Good a x → Good b y → Good (a+b) (fun i => x i+y i)
 mul' {a b:A} {x y:I → A}:Good a x → Good b y → Good (a*b) (fun i => x i*y i)
 inv' {a:A} {x:I → A}:Good a x → IsUnit a →
  (∀ᶠ i in F,IsUnit (x i))∧Good (Ring.inverse a) (fun i => Ring.inverse (x i))
namespace Control
variable {F:Filter I} {η:k →+* A} (C:Control F η)
lemma zero:C.Good 0 (fun _ => 0):=by simpa using C.const 0
lemma one:C.Good 1 (fun _ => 1):=by simpa using C.const 1
namespace Good
variable {C} {a b:A} {x y:I → A}
lemma congr (h:C.Good a x) (e:x =ᶠ[F] y):C.Good a y:=C.congr' h e
lemma mul (h:C.Good a x) (k:C.Good b y):C.Good (a*b) (fun i => x i*y i):=
 C.mul' h k
lemma neg (h:C.Good a x):C.Good (-a) (fun i => -x i):=by
 simpa using (C.const (-1)).mul h
lemma eventually_isUnit (h:C.Good a x) (ha:IsUnit a) : ∀ᶠ i in F,IsUnit (x i):=
 (C.inv' h ha).1
lemma inverse (h:C.Good a x) (ha:IsUnit a):
  C.Good (Ring.inverse a) (fun i => Ring.inverse (x i)):=
 (C.inv' h ha).2
end Good
variable {J:Type*} {C}
variable (C)
def run:Subring (A×(I → A)) :=
 { carrier:={z | C.Good z.1 z.2}
 , zero_mem':=C.zero
 , one_mem':=C.one
 , add_mem':=C.add'
 , mul_mem':=C.mul'
 , neg_mem':=Good.neg }
def anchor:C.run →+* A:=(RingHom.fst ..).comp C.run.subtype
def read (i:I):C.run →+* A:=
 (Pi.evalRingHom _ i).comp ((RingHom.snd ..).comp C.run.subtype)
variable {B:Type} [CommRing B]
def lift (a:B →+* A) (x:I → B →+* A) (h : ∀ b,C.Good (a b) (fun i => x i b)):
  B →+* C.run:=
 (a.prod (RingHom.pi x)).codRestrict C.run h
def base:k →+* C.run:=C.lift η (fun _ => η) C.const
lemma good (z:C.run):C.Good (C.anchor z) (fun i => C.read i z):=z.2
lemma ext {z w:C.run} (h:C.anchor z=C.anchor w)
  (k : ∀ i,C.read i z=C.read i w):z=w:=
 Subtype.ext (Prod.ext h (funext k))
lemma anchor_base:C.anchor.comp C.base=η:=rfl
lemma read_base (i:I):(C.read i).comp C.base=η:=rfl
lemma isUnit {z:C.run} (h:IsUnit (C.anchor z)) (k : ∀ i,IsUnit (C.read i z)):
  IsUnit z:=by
 refine isUnit_iff_exists_inv.mpr ⟨⟨⟨_,_⟩,(C.good z).inverse h⟩,C.ext ?_ ?_⟩
 · exact Ring.mul_inverse_cancel _ h
 · exact fun i => Ring.mul_inverse_cancel _ (k i)
lemma exists_patch {s:Set I} (hs:s∈F):
  ∃ φ:C.run →+* C.run,
   φ.comp C.base=C.base∧C.anchor.comp φ=C.anchor ∧
   (∀ i∈s,(C.read i).comp φ=C.read i) ∧
   (∀ i∉s,(C.read i).comp φ=C.anchor):=by
 classical
 let r i:=if i∈s then C.read i else C.anchor
 let φ:=C.lift C.anchor r fun z => (C.good z).congr (by
  filter_upwards [hs] with i hi
  simp [r,hi])
 refine ⟨φ, ?_,rfl,fun i hi => ite_eq_left hi,fun i hi => ite_eq_right hi⟩
 apply RingHom.ext; intro x
 refine C.ext rfl fun i => ?_
 change r i (C.base x)=_
 unfold r
 split <;> rfl
def Tracks (X:Sch k) (x:X.pt η) (y:I → X.pt η):Prop:=
 ∃ z:X.pt C.base,X.map _ C.anchor_base z=x ∧
  (fun i => X.map _ (C.read_base i) z) =ᶠ[F] y
variable {X Y:Sch k} {C}
variable [IsLocalRing A]
end Control
end BSD.P4.Slicing
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter BSD.Common
namespace BSD.P4.Slicing
open Polynomial
namespace Control
variable {k I A:Type} [CommRing k] [CommRing A]
variable {F:Filter I} {η:k →+* A} (C:Control F η)
def HasLift:Prop:=
 ∀ (p:Polynomial C.run),p.Monic → ∀ u,
  p.eval₂ C.anchor u=0 → IsUnit ((derivative p).eval₂ C.anchor u) →
  ∃ w:I → A,C.Good u w ∧ ∀ᶠ i in F,p.eval₂ (C.read i) (w i)=0
def Patch (φ:C.run →+* C.run):Prop:=
 φ.comp C.base=C.base∧C.anchor.comp φ=C.anchor ∧
  ∀ᶠ i in F,(C.read i).comp φ=C.read i
variable {C}
namespace HasLift
lemma patch_root (h:C.HasLift) (p q:Polynomial C.run) (mon:p.Monic) (u:A)
  (h₁:p.eval₂ C.anchor u=0)
  (h₂:IsUnit ((derivative p).eval₂ C.anchor u))
  (h₃:IsUnit (q.eval₂ C.anchor u)):
  ∃ φ,C.Patch φ ∧ ∃ v:C.run,C.anchor v=u ∧
   p.eval₂ φ v=0∧IsUnit (q.eval₂ φ v):=by
 obtain ⟨w,hw,e⟩:=h p mon u h₁ h₂
 let x:C.run:=⟨⟨u,w⟩,hw⟩
 have h1:C.anchor (p.eval x)=0:=by rw [← eval₂_at_apply]; exact h₁
 have h2:IsUnit (C.anchor (q.eval x)):=by rw [← eval₂_at_apply]; exact h₃
 have hs:{i | C.read i (p.eval x)=0∧IsUnit (C.read i (q.eval x))}∈F:=by
  apply Eventually.and _ ((C.good _).eventually_isUnit h2)
  filter_upwards [e] with i hi
  rw [← eval₂_at_apply]; exact hi
 obtain ⟨φ,b,a,y,n⟩:=C.exists_patch hs
 have ok (i:I):C.read i (φ (p.eval x))=0∧IsUnit (C.read i (φ (q.eval x))):=by
  rw [← RingHom.comp_apply, ← RingHom.comp_apply]
  by_cases hi:C.read i (p.eval x)=0∧IsUnit (C.read i (q.eval x))
  · rw [y i hi]; exact hi
  · rw [n i hi]; exact ⟨h1,h2⟩
 refine ⟨φ,⟨b,a,eventually_of_mem hs y⟩,φ x,RingHom.congr_fun a x, ?_⟩
 rw [eval₂_at_apply,eval₂_at_apply]
 exact ⟨C.ext (by rw [← RingHom.comp_apply,a,map_zero]; exact h1)
   (fun i => by rw [map_zero]; exact (ok i).1),
  C.isUnit (by rw [← RingHom.comp_apply,a]; exact h2) (fun i => (ok i).2)⟩
section
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
private lemma std_lift (P:StandardEtalePresentation R S) (φ:R →+* T) (v:T)
  (h₁:P.f.eval₂ φ v=0) (h₂:IsUnit (P.g.eval₂ φ v)):
  ∃ ψ:S →+* T,ψ.comp (algebraMap R S)=φ∧ψ P.x=v:=by
 let:=φ.toAlgebra
 let l:=P.lift v ⟨h₁,h₂⟩
 let ψ:=l.comp P.equivRing.toAlgHom
 refine ⟨ψ.toRingHom,RingHom.ext ψ.commutes, ?_⟩
 change l (P.equivRing _)=v
 rw [P.equivRing_x]
 exact P.lift_X ..
end
variable {S:Type} [CommRing S]
lemma patch_standard (h:C.HasLift) [Algebra C.run S]
  [he:Algebra.IsStandardEtale C.run S] (x:S →+* A)
  (hx:x.comp (algebraMap C.run S)=C.anchor):
  ∃ ψ:S →+* C.run,C.anchor.comp ψ=x∧C.Patch (ψ.comp (algebraMap C.run S)):=by
 obtain ⟨P⟩:=he.nonempty_standardEtalePresentation
 let:=C.anchor.toAlgebra
 let a:S →ₐ[C.run] A:=⟨x,RingHom.congr_fun hx⟩
 have ha:=P.hasMap.map a
 obtain ⟨φ,patch,v,hv,v₁,v₂⟩:=h.patch_root P.f P.g P.monic_f (a P.x)
  ha.1 ha.isUnit_derivative_f ha.2
 obtain ⟨ψ,hψ,e⟩:=std_lift P φ v v₁ v₂
 subst φ
 refine ⟨ψ, ?_,patch⟩
 let b:S →ₐ[C.run] A:=⟨C.anchor.comp ψ,RingHom.congr_fun patch.2.1⟩
 suffices b=a from congrArg AlgHom.toRingHom this
 apply P.hom_ext
 exact (congrArg C.anchor e).trans hv
variable [IsLocalRing A]
lemma patch_etale (h:C.HasLift) (q:C.run →+* S) (he:q.Etale) (x:S →+* A)
  (hx:x.comp q=C.anchor):
  ∃ ψ:S →+* C.run,C.anchor.comp ψ=x∧C.Patch (ψ.comp q):=by
 let:=q.toAlgebra
 have:Algebra.Etale C.run S:=he
 obtain ⟨d,hd,std⟩:=Algebra.IsEtaleAt.exists_isStandardEtale (R:=C.run)
  (Ideal.comap x (IsLocalRing.maximalIdeal A))
 let T:=Localization.Away d
 let y:T →+* A:=IsLocalization.Away.lift d (g:=x)
  (IsLocalRing.notMem_maximalIdeal.mp hd)
 have ey:y.comp (algebraMap S T)=x:=
  RingHom.ext (IsLocalization.Away.lift_eq d (IsLocalRing.notMem_maximalIdeal.mp hd))
 have eq:algebraMap C.run T=(algebraMap S T).comp q:=
  IsScalarTower.algebraMap_eq C.run S T
 have hy:y.comp (algebraMap C.run T)=C.anchor:=by
  rw [eq, ← RingHom.comp_assoc,ey,hx]
 obtain ⟨ψ,a,b⟩:=h.patch_standard y hy
 refine ⟨ψ.comp (algebraMap S T), ?_, ?_⟩
 · rw [← RingHom.comp_assoc,a,ey]
 · rw [RingHom.comp_assoc, ← eq]; exact b
variable {X Y:Sch k}
lemma patch_spec (h:C.HasLift) (p:X ⟶ Sch.spec C.base) [Etale p.scheme.left]
  (x:X.pt η) (hx:(p.app η x).1=C.anchor):
  ∃ z:X.pt C.base,X.map _ C.anchor_base z=x∧C.Patch (p.app _ z).1:=by
 obtain ⟨c,hc⟩:=X.exists_affChart_contains x
 obtain ⟨u,hu,rfl⟩:=c.exists_lift hc
 rw [p.naturality] at hx
 let q:=p.app c.a c.pt
 have he:Etale (spMap q.1):=by
  refine MorphismProperty.of_postcomp (@Etale) (W' := @Etale) (spMap q.1)
   ((Sch.spec C.base).probe (Sch.specId C.base)) inferInstance ?_
  rw [← Sch.probe_map q.1 q.2]
  change Etale ((Sch.spec C.base).probe (p.app c.a c.pt))
  rw [Sch.probe_app]
  infer_instance
 obtain ⟨ψ,e,patch⟩:=h.patch_etale q.1
  ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he) u hx
 have eψ:ψ.comp c.a=C.base:=
  (congrArg ψ.comp q.2.symm).trans patch.1
 refine ⟨X.map ψ eψ c.pt, ?_, ?_⟩
 · rw [X.map_map]
   exact X.map_congr e _
 · rw [p.naturality]
   exact patch
lemma etale (h:C.HasLift) (f:X ⟶ Y) [hf:Etale f.scheme.left]
  {x:X.pt η} {y:I → Y.pt η} (hy:C.Tracks Y (f.app _ x) y):
  ∃ t,C.Tracks X x t∧(fun i => f.app η (t i)) =ᶠ[F] y:=by
 obtain ⟨w,a,e⟩:=hy
 let g:=Y.ofPt w
 let p:=Sch.fiberSnd f g
 have:Etale p.scheme.left:=
  MorphismProperty.of_isPullback (P := @Etale) (Sch.fiberSquare f g).scheme hf
 let z:(Sch.fiberProd f g).pt η:=⟨⟨x,⟨_,C.anchor_base⟩⟩,a.symm⟩
 obtain ⟨v,b,patch⟩:=h.patch_spec p z rfl
 let t:=v.1.1
 refine ⟨(fun i => X.map _ (C.read_base i) t),⟨t,congrArg (fun z => z.1.1) b,
  EventuallyEq.rfl⟩, .trans ?_ e⟩
 have hv:f.app _ t=Y.map _ v.1.2.2 w:=v.2
 filter_upwards [patch.2.2] with i hi
 rw [f.naturality,hv,Y.map_map]
 exact Y.map_congr hi w
end HasLift
open Limits
private lemma diag_aux {X Y Z:Scheme.{0}} (f:X ⟶ Y) [Etale f]
  (g h:Z ⟶ X):
  ∃ U:Z.Opens, ∀ {S:Scheme} (z:S ⟶ Z),
   z ≫ g ≫ f=z ≫ h ≫ f → (Set.range z⊆U ↔ z ≫ g=z ≫ h):=by
 let i:=equalizer.ι (g ≫ f) (h ≫ f)
 let p:=pullback.lift (i ≫ g) (i ≫ h) (show _ ≫ f=_ ≫ f by
  rw [Category.assoc,Category.assoc]; exact equalizer.condition ..)
 let d:=pullback.diagonal f
 obtain ⟨U,hu,e⟩:=i.isEmbedding.isInducing.isOpen_iff.mp
  (d.opensRange.isOpen.preimage p.continuous)
 refine ⟨⟨U,hu⟩,fun {S} z hz => ?_⟩
 let l:=equalizer.lift z hz
 let m:=l ≫ p
 have li:l ≫ i=z:=equalizer.lift_ι ..
 have norm:Set.range z⊆U ↔ Set.range m⊆Set.range d:=by
  rw [← li,Set.range_subset_iff,Set.range_subset_iff]
  change (∀ s,l s∈i ⁻¹' U) ↔ _
  rw [e]; rfl
 have fst:m ≫ pullback.fst f f=z ≫ g:=by
  rw [show m=l ≫ p from rfl,Category.assoc]
  unfold p
  rw [pullback.lift_fst, ← Category.assoc,li]
 have snd:m ≫ pullback.snd f f=z ≫ h:=by
  rw [show m=l ≫ p from rfl,Category.assoc]
  unfold p
  rw [pullback.lift_snd, ← Category.assoc,li]
 refine norm.trans ⟨fun a => ?_,fun a => ?_⟩
 · rw [← fst, ← snd, ← IsOpenImmersion.lift_fac d m a,
    Category.assoc,Category.assoc]
   simp [d]
 · have eq:m=(z ≫ g) ≫ d:=by
    apply pullback.hom_ext
    · rw [fst,Category.assoc,pullback.diagonal_fst,Category.comp_id]
    · rw [snd,Category.assoc,pullback.diagonal_snd,Category.comp_id,a]
   rw [eq]
   rintro _ ⟨s,rfl⟩
   exact ⟨_,rfl⟩
variable {X Y Z:Sch k}
lemma exists_eq_open (f:X ⟶ Y) [Etale f.scheme.left] (g h:Z ⟶ X):
  ∃ U:Z.OpenSub, ∀ {S:Type} [CommRing S] {a:k →+* S} (z:Z.pt a),
   f.app a (g.app _ z)=f.app a (h.app _ z) →
    (U.contains z ↔ g.app _ z=h.app _ z):=by
 obtain ⟨U,hu⟩:=diag_aux f.scheme.left g.scheme.left h.scheme.left
 refine ⟨.ofOpens U, ?_⟩
 intro S _ a z hz
 rw [← Y.probe_injective.eq_iff,Sch.probe_app,Sch.probe_app,
  Sch.probe_app,Sch.probe_app,Category.assoc,Category.assoc] at hz
 rw [← X.probe_injective.eq_iff,Sch.probe_app,Sch.probe_app]
 exact hu _ hz
end Control
end BSD.P4.Slicing
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Functor CategoryTheory.ObjectProperty CategoryTheory.Functor.Monoidal
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Category MonoidalCategory
open CategoryTheory.Functor CategoryTheory.Functor
open BSD.SharedCat
variable {C D:Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
namespace CategoryTheory.ObjectProperty
open CategoryTheory.ObjectProperty
variable (P:ObjectProperty C)
instance [P.IsMonoidal] (F:D ⥤ C) [F.Monoidal] (h : ∀ X,P (F.obj X)):
  (P.lift F h).Monoidal:=
 CoreMonoidal.toMonoidal {
  εIso:=P.isoMk (Monoidal.εIso F)
  μIso X Y:=P.isoMk (Monoidal.μIso F X Y)
  μIso_hom_natural_left f Y:=P.ι.map_injective (LaxMonoidal.μ_natural_left F f Y)
  μIso_hom_natural_right X f:=P.ι.map_injective (LaxMonoidal.μ_natural_right F X f)
  associativity X Y Z:=P.ι.map_injective (LaxMonoidal.associativity F X Y Z)
  left_unitality X:=P.ι.map_injective (LaxMonoidal.left_unitality F X)
  right_unitality X:=P.ι.map_injective (LaxMonoidal.right_unitality F X)
 }
instance [P.IsMonoidal] [BraidedCategory C] [BraidedCategory D]
  (F:D ⥤ C) [F.Braided] (h : ∀ X,P (F.obj X)):
  (P.lift F h).Braided where
 braided X Y:=P.ι.map_injective (F.braidedLaw X Y)
class TensorIdeal:Prop where
 left (X Y:C) (h:P Y):P (X ⊗ Y)
 right (X Y:C) (h:P X):P (X ⊗ Y)
variable [Abelian C] [P.IsSerreClass]
open BSD.SharedCat.Serre
instance [TensorExact C] [P.TensorIdeal]:P.isoModSerre.IsMonoidal where
 whiskerLeft X _ _ f hf:=
  (descends_iff ..).mp (descends_of_exact P P (tensorLeft X) (TensorIdeal.left X)) f hf
 whiskerRight f hf Y:=
  (descends_iff ..).mp
   (descends_of_exact P P (tensorRight Y) (fun X => TensorIdeal.right X Y)) f hf
end CategoryTheory.ObjectProperty
namespace BSD.SharedCat
open CategoryTheory.Functor.Monoidal CategoryTheory.Functor.Monoidal
noncomputable local instance projection1631L73p1:BsdAux.TypeOf (@comp_preservesFiniteLimits) := @comp_preservesFiniteLimits
noncomputable local instance projection1631L73p2:BsdAux.TypeOf (@comp_preservesFiniteColimits) := @comp_preservesFiniteColimits
section Reflect
variable (F:C ⥤ D) [F.Monoidal]
lemma TensorFlat.reflect [PreservesFiniteLimits F] [ReflectsFiniteLimits F]
  (X:C) [TensorFlat (F.obj X)]:TensorFlat X where
 leftLim:=
  letI:=preservesFiniteLimits_of_natIso (commTensorLeft F X)
  preservesFiniteLimits_of_reflects_of_preserves _ F
 rightLim:=
  letI:=preservesFiniteLimits_of_natIso (commTensorRight F X)
  preservesFiniteLimits_of_reflects_of_preserves _ F
lemma TensorRightExact.reflect [PreservesFiniteColimits F] [ReflectsFiniteColimits F]
  [TensorRightExact D]:TensorRightExact C where
 leftColim X:=
  letI:=preservesFiniteColimits_of_natIso (commTensorLeft F X)
  preservesFiniteColimits_of_reflects_of_preserves _ F
 rightColim X:=
  letI:=preservesFiniteColimits_of_natIso (commTensorRight F X)
  preservesFiniteColimits_of_reflects_of_preserves _ F
lemma TensorExact.reflect [PreservesFiniteLimits F] [ReflectsFiniteLimits F]
  [PreservesFiniteColimits F] [ReflectsFiniteColimits F]
  [TensorExact D]:TensorExact C where
 toTensorRightExact:=TensorRightExact.reflect F
 flat:=fun _ => TensorFlat.reflect F _
end Reflect
section
variable (P:ObjectProperty C) [P.IsMonoidal]
instance [PreservesFiniteColimits P.ι] [TensorRightExact C]:
  TensorRightExact P.FullSubcategory:=
 TensorRightExact.reflect P.ι
instance [PreservesFiniteLimits P.ι] [PreservesFiniteColimits P.ι] [TensorExact C]:
  TensorExact P.FullSubcategory:=
 TensorExact.reflect P.ι
end
def tensorLeftIso {X Y:C} (e:X ≅ Y):tensorLeft X ≅ tensorLeft Y:=
 (curriedTensor C).mapIso e
def tensorRightIso {X Y:C} (e:X ≅ Y):tensorRight X ≅ tensorRight Y:=
 (curriedTensor C).flip.mapIso e
lemma TensorFlat.of_iso {X Y:C} (e:X ≅ Y) [TensorFlat X]:TensorFlat Y:=
 ⟨preservesFiniteLimits_of_natIso (tensorLeftIso e),
  preservesFiniteLimits_of_natIso (tensorRightIso e)⟩
variable [Abelian C] (P:ObjectProperty C) [P.IsSerreClass]
section
open ObjectProperty.SerreClassLocalization
variable [Abelian D] (Q:C ⥤ D) [Q.IsLocalization P.isoModSerre] [Q.Additive] [Q.Monoidal]
include P Q
lemma TensorFlat.descend (X:C) [TensorFlat X]:TensorFlat (Q.obj X):=
 letI:=preservesFiniteLimits Q P
 ⟨(preservesFiniteLimits_comp_iff Q P _).mp
  (preservesFiniteLimits_of_natIso (commTensorLeft Q X).symm),
  (preservesFiniteLimits_comp_iff Q P _).mp
   (preservesFiniteLimits_of_natIso (commTensorRight Q X).symm)⟩
lemma TensorRightExact.descend [TensorRightExact C]:TensorRightExact D:=
 letI:=preservesFiniteColimits Q P
 letI:=Localization.essSurj Q P.isoModSerre
 { leftColim:=fun X =>
    letI:=(preservesFiniteColimits_comp_iff Q P _).mp
     (preservesFiniteColimits_of_natIso (commTensorLeft Q (Q.objPreimage X)).symm)
    preservesFiniteColimits_of_natIso (tensorLeftIso (Q.objObjPreimageIso X))
   rightColim:=fun X =>
    letI:=(preservesFiniteColimits_comp_iff Q P _).mp
     (preservesFiniteColimits_of_natIso (commTensorRight Q (Q.objPreimage X)).symm)
    preservesFiniteColimits_of_natIso (tensorRightIso (Q.objObjPreimageIso X)) }
lemma TensorExact.descend [TensorExact C]:TensorExact D where
 toTensorRightExact:=TensorRightExact.descend P Q
 flat X:=
  letI:=Localization.essSurj Q P.isoModSerre
  letI:=TensorFlat.descend P Q (Q.objPreimage X)
  TensorFlat.of_iso (Q.objObjPreimageIso X)
end
instance [P.isoModSerre.IsMonoidal] [TensorRightExact C]:
  TensorRightExact P.isoModSerre.Localization:=
 TensorRightExact.descend P P.isoModSerre.Q
instance [P.isoModSerre.IsMonoidal] [TensorExact C]:
  TensorExact P.isoModSerre.Localization:=
 TensorExact.descend P P.isoModSerre.Q
end BSD.SharedCat
namespace CategoryTheory
open Functor.Monoidal
variable [Preadditive C] [Preadditive D]
 (Q:C ⥤ D) (W:MorphismProperty C) [Q.IsLocalization W]
 [MonoidalPreadditive C] [Q.Monoidal]
include Q W in
lemma MonoidalPreadditive.of_isLocalization [W.HasLeftCalculusOfFractions] [Q.Additive]:
  MonoidalPreadditive D:=by
 let:=Localization.essSurj Q W
 have (X:D):(tensorLeft X).Additive:=by
  have:(tensorLeft (Q.obj (Q.objPreimage X))).Additive:=
   (Localization.functor_additive_iff Q W _).mpr (additive_of_iso (commTensorLeft Q _).symm)
  exact additive_of_iso (tensorLeftIso (Q.objObjPreimageIso X))
 have (X:D):(tensorRight X).Additive:=by
  have:(tensorRight (Q.obj (Q.objPreimage X))).Additive:=
   (Localization.functor_additive_iff Q W _).mpr (additive_of_iso (commTensorRight Q _).symm)
  exact additive_of_iso (tensorRightIso (Q.objObjPreimageIso X))
 exact {
    whiskerLeft_zero:=fun {X _ _} => (tensorLeft X).map_zero _ _
  , zero_whiskerRight:=fun {X _ _} => (tensorRight X).map_zero _ _
  , whiskerLeft_add:=fun {X _ _} _ _ => (tensorLeft X).map_add
  , add_whiskerRight:=fun {X _ _} _ _ => (tensorRight X).map_add }
instance [Preadditive W.Localization] [W.Q.Additive] [W.IsMonoidal]
  [W.HasLeftCalculusOfFractions]:MonoidalPreadditive W.Localization:=
 .of_isLocalization W.Q W
variable (R:Type*) [Ring R] [Linear R C] [Linear R D] [MonoidalPreadditive D]
 [MonoidalLinear R C] [Q.Linear R]
include Q W in
lemma MonoidalLinear.of_isLocalization:MonoidalLinear R D:=by
 let:=Localization.essSurj Q W
 have (X:D):(tensorLeft X).Linear R:=by
  have:(tensorLeft (Q.obj (Q.objPreimage X))).Linear R:=
   (Localization.functor_linear_iff Q W R (Q ⋙ _) _).mp
    (linear_of_iso R (commTensorLeft Q (Q.objPreimage X)).symm)
  exact linear_of_iso R (tensorLeftIso (Q.objObjPreimageIso X))
 have (X:D):(tensorRight X).Linear R:=by
  have:(tensorRight (Q.obj (Q.objPreimage X))).Linear R:=
   (Localization.functor_linear_iff Q W R (Q ⋙ _) _).mp
    (linear_of_iso R (commTensorRight Q (Q.objPreimage X)).symm)
  exact linear_of_iso R (tensorRightIso (Q.objObjPreimageIso X))
 exact ⟨fun X _ _ r f => (tensorLeft X).map_smul r f,
  fun r _ _ f X => (tensorRight X).map_smul r f⟩
instance [Preadditive W.Localization] [W.Q.Additive] [W.IsMonoidal]
  [MonoidalPreadditive W.Localization]:MonoidalLinear R W.Localization:=
 .of_isLocalization W.Q W R
end CategoryTheory
namespace BSD.SharedCat.Serre
variable [Abelian C] (P:ObjectProperty C) [P.IsSerreClass]
 [P.isoModSerre.IsMonoidal]
variable {F G:C ⥤ D} [F.Monoidal] [G.Monoidal]
instance (hF:P.isoModSerre.IsInvertedBy F) (hG:P.isoModSerre.IsInvertedBy G)
  (α:F ⟶ G) [α.IsMonoidal]:(liftNatTrans P hF hG α).IsMonoidal where
 unit:=NatTrans.IsMonoidal.unit (τ:=α)
 tensor X Y:=NatTrans.IsMonoidal.tensor (τ:=α) X.as.obj Y.as.obj
instance (hF:P.isoModSerre.IsInvertedBy F) (hG:P.isoModSerre.IsInvertedBy G)
  (α:F ≅ G) [α.hom.IsMonoidal]:(liftNatIso P hF hG α).hom.IsMonoidal:=
 inferInstanceAs (liftNatTrans P hF hG α.hom).IsMonoidal
instance (hF:P.isoModSerre.IsInvertedBy F):(facIso P hF).hom.IsMonoidal:=
 inferInstanceAs (Localization.Construction.liftIso F hF).hom.IsMonoidal
namespace Descends
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open Localization.Construction
variable {P} [Abelian D] {P':ObjectProperty D} [P'.IsSerreClass]
 [P'.isoModSerre.IsMonoidal] (h:Descends P P' F)
end Descends
end BSD.SharedCat.Serre
end CurveBSD
end
namespace CurveBSD
open MeasureTheory ProbabilityTheory Real Set
namespace BSD.H.Restrict.Prob
namespace Conditioning
section
variable {Ω E F:Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
variable (μ:Measure Ω) [IsFiniteMeasure μ]
private lemma iter {x:Ω → E} {y:Ω → F} (hind:IndepFun x y μ)
  (hx:Measurable x) (hy:Measurable y) {A:Set (E×F)} (ha:MeasurableSet A):
  Integrable (fun u => μ.real {v | (x u,y v)∈A}) μ ∧
  μ.real {u | (x u,y u)∈A} = ∫ u,μ.real {v | (x u,y v)∈A} ∂μ:=by
 have eq (u):μ {v | (x u,y v)∈A}=(μ.map y) (Prod.mk (x u) ⁻¹' A):=
  (Measure.map_apply hy (ha.preimage (by fun_prop))).symm
 have meas:Measurable fun u => μ {v | (x u,y v)∈A}:=by
  simp only [eq]
  exact (measurable_measure_prodMk_left ha).comp hx
 constructor
 · refine Integrable.of_bound meas.ennreal_toReal.aestronglyMeasurable (μ.real univ)
    (.of_forall fun _ => ?_)
   rw [Real.norm_of_nonneg measureReal_nonneg]
   exact measureReal_mono (subset_univ _)
 · change μ.real ((fun u => (x u,y u)) ⁻¹' A)=_
   unfold Measure.real
   rw [← Measure.map_apply (by fun_prop) ha,
    hind.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,
    Measure.prod_apply ha,
    lintegral_map (measurable_measure_prodMk_left ha) hx,
    integral_toReal meas.aemeasurable (.of_forall fun _ => measure_lt_top ..)]
   simp only [eq]
end
section
variable {T N v β y:ℝ} (hN:10≤N) (hv:v∈Icc (1/2) 1)
 (hp:0≤β) (hb:β≤1/N^5) (hy : |y-T*β| ≤ 1/N^5)
private lemma pdf (m:ℝ) {w:ℝ} (hw:0<w) (A):
  (gaussianReal m w.toNNReal).real A = ∫ z in A,gaussianPDFReal m w.toNNReal z:=by
 rw [Measure.real,gaussianReal_apply_eq_integral m (toNNReal_pos.mpr hw).ne',
  ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg ..))]
include hN
private lemma room:100≤N^2∧1/N^5≤1/4:=by
 have p:0<N:=by linarith
 exact ⟨by nlinarith,one_div_le_one_div_of_le (by norm_num)
  ((by norm_num:(4:ℝ)≤10^5).trans (by gcongr))⟩
include hv hb
private lemma positive:1/4≤v-β:=by linarith only [hv.1,hb,room hN]
private lemma error {a d:ℝ} (ha : |a| ≤ N) (hd : |d| ≤ 1/N^5):
  (v*(a-d)^2-(v-β)*a^2)/(2*v*(v-β))≤1/N:=by
 have den:1/4≤2*v*(v-β):=calc
  _=2*(1/2)*(1/4:ℝ):=by norm_num
  _≤_:=by
   have:=hv.1
   have:=positive hN hv hb
   gcongr
 have pn:1<N:=by linarith only [hN]
 have pv:0<v:=by linarith only [hv.1]
 have hd' : |-2*a+d| ≤ 3*N:=by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hd,(room hN).2,hN]
 rw [div_le_iff₀ (by linarith only [den])]
 calc
  _=β*|a|^2+v*((-2*a+d)*d):=by rw [sq_abs]; ring
  _≤1/N^5*N^2+v*(|-2*a+d| * |d|):=by
   apply add_le_add
   · gcongr
   · rw [← abs_mul]
     exact mul_le_mul_of_nonneg_left (le_abs_self _) pv.le
  _≤1/N^5*N^2+1*(3*N^2*(1/N^5)):=by
   have hd'' : |-2*a+d| ≤ 3*N^2:=by nlinarith only [hd',pn]
   have:=hv.2
   gcongr
  _≤1/N*(1/4):=by
   have p:0<N:=by linarith only [pn]
   field_simp
   linarith only [(room hN).1]
  _≤_:=by gcongr
include hp hy
private lemma density (z:ℝ) (hz : |z-v*T| ≤ N):
  gaussianPDFReal 0 v.toNNReal z*exp (T*y-T^2*β/2-1/N) ≤
   gaussianPDFReal y (v-β).toNNReal z:=by
 have pv:0<v:=by linarith only [hv.1]
 have pw:0<v-β:=by linarith only [positive hN hv hb]
 rw [gaussianPDFReal,gaussianPDFReal,coe_toNNReal _ pv.le,
  coe_toNNReal _ pw.le,sub_zero,mul_assoc, ← exp_add]
 have ident:
   -(z^2)/(2*v)+(T*y-T^2*β/2)-(-(z-y)^2/(2*(v-β))) =
    (v*((z-v*T)-(y-T*β))^2-(v-β)*(z-v*T)^2)/(2*v*(v-β)):=by
  field_simp
  ring
 apply mul_le_mul _ _ (by positivity) (by positivity)
 · have:=sub_le_self v hp
   gcongr
 · apply exp_le_exp.mpr
   rw [← add_sub_assoc,sub_le_comm,ident]
   exact error hN hv hb hz hy
private lemma minor {A} (ha:MeasurableSet A):
  (gaussianReal 0 v.toNNReal).real (A∩{z | |z-v*T| ≤ N})*exp (T*y-T^2*β/2-1/N) ≤
   (gaussianReal y (v-β).toNNReal).real A:=by
 refine le_trans ?_ (measureReal_mono (inter_subset_left (t:={z | |z-v*T| ≤ N})))
 have core:MeasurableSet {z | |z-v*T| ≤ N}:=
  measurableSet_le (by fun_prop) measurable_const
 rw [pdf _ (by linarith only [hv.1]),pdf _ (by linarith only [positive hN hv hb]),
  ← integral_mul_const]
 exact setIntegral_mono_on ((integrable_gaussianPDFReal ..).mul_const _).integrableOn
  (integrable_gaussianPDFReal ..).integrableOn (ha.inter core)
  fun z hz => density hN hv hp hb hy z hz.2
end
variable {E I J:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
 [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable [Fintype I] [Fintype J]
variable (μ:Measure E) [IsGaussian μ]
private lemma independent (X:I → StrongDual ℝ E) (Y:J → StrongDual ℝ E)
  (h : ∀ i j,cvs μ (X i) (Y j)=0):
  IndepFun (listen X) (listen Y) μ:=by
 refine HasGaussianLaw.indepFun_of_covariance_eval
  (X:=fun i => X i) (Y:=fun j => Y j) ?_ ?_
 · exact IsGaussian.hasGaussianLaw_id.map_of_measurable
    ((listen X).prod (listen Y)) (by fun_prop)
 · intro i j
   rw [← cvs_eq,h]
private lemma scalar (X:I → StrongDual ℝ E) (Z:StrongDual ℝ E)
  (h : ∀ i,cvs μ (X i) Z=0):
  IndepFun (listen X) Z μ:=
 (independent μ X (fun _:Unit => Z) (fun i _ => h i)).comp
  measurable_id (measurable_pi_apply ())
variable {μ} {X:I → StrongDual ℝ E} {Y Z:StrongDual ℝ E} {T N v β:ℝ}
private lemma compare
  (hc : ∀ s,avg μ s=0)
  (hX : ∀ i,cvs μ (X i) Z=v)
  (hz:cvs μ Z Z=v)
  (hy:cvs μ Z Y=β)
  (hx : ∀ i,cvs μ (X i) Y=β)
  (hb:cvs μ Y Y=β)
  (hv:v∈Icc (1/2) 1) (hN:10≤N)
  (small:β≤1/N^5)
  {H} (meas:MeasurableSet H)
  {y:ℝ} (good : |y-T*β| ≤ 1/N^5):
  μ.real {x | listen X x∈H ∧ |Z x-v*T| ≤ N}*exp (T*y-T^2*β/2-1/N) ≤
   μ.real {x | (fun i => (X i-Y) x+y)∈H}:=by
 let R:=listen fun i => X i-Z
 have core:MeasurableSet {z | |z-v*T| ≤ N}:=
  measurableSet_le (by fun_prop) measurable_const
 let A:={p:(I → ℝ)×ℝ | (fun i => p.1 i+p.2)∈H}
 have ma:MeasurableSet A:=meas.preimage (by fun_prop)
 let W:=Z-Y
 have indep₁:IndepFun R Z μ:=scalar μ _ Z (fun i => by
  rw [map_sub,sub_apply,hX,hz,sub_self])
 have indep₂:IndepFun R (fun x => W x+y) μ:=by
  have h:IndepFun R W μ:=scalar μ _ W (fun i => by
   simp [W,hX,hz,hx,hy])
  exact h.comp measurable_id (measurable_id.add_const y)
 obtain ⟨int₁,eq₁⟩:=iter μ indep₁ (by fun_prop) (by fun_prop)
  (ma.inter (core.preimage measurable_snd))
 obtain ⟨int₂,eq₂⟩:=iter μ indep₂ (by fun_prop) (by fun_prop) ma
 let B:=A∩Prod.snd ⁻¹' {z | |z-v*T| ≤ N}
 have e₁:{x | listen X x∈H ∧ |Z x-v*T| ≤ N}={x | (R x,Z x)∈B}:=by
  ext x
  change listen X x∈H∧_ ↔ (fun i => X i x-Z x+Z x)∈H∧_
  simp only [sub_add_cancel]; rfl
 have e₂:{x | (fun i => (X i-Y) x+y)∈H}={x | (R x,W x+y)∈A}:=by
  ext x
  have:(fun i => (X i-Y) x+y)=fun i => R x i+(W x+y):=by
   funext i
   change X i x-Y x+y=X i x-Z x+(Z x-Y x+y)
   ring
  simp only [Set.mem_ofPred,this]
  rfl
 rw [e₁,e₂,eq₁,eq₂,← integral_mul_const]
 refine integral_mono (int₁.mul_const _) int₂ fun x => ?_
 have var:cvs μ W W=v-β:=by
  have yy:cvs μ Y Z=β:=(cvs_comm ..).trans hy
  simp [W,hz,hb,hy,yy]
 have mw:μ.map (fun x => W x+y)=gaussianReal y (v-β).toNNReal:=by
  rw [← Function.comp_def (f:=(· + y)), ← Measure.map_map (by fun_prop) (by fun_prop),
   map_normal,hc,var,gaussianReal_map_add_const,zero_add]
 have mz:μ.map Z=gaussianReal 0 v.toNNReal:=by rw [map_normal,hc,hz]
 have mp:MeasurableSet (Prod.mk (R x) ⁻¹' A):=ma.preimage (by fun_prop)
 have h:=minor hN hv (hb ▸ cvs_nonneg μ Y) small good mp
 rw [← mw,← mz,map_measureReal_apply (by fun_prop) (mp.inter core),
  map_measureReal_apply (by fun_prop) mp] at h
 exact h
lemma probe
  {U:J → StrongDual ℝ E} {j:J}
  (hc : ∀ s,avg μ s=0)
  (hX : ∀ i,cvs μ (X i) Z=v)
  (hz:cvs μ Z Z=v)
  (read:U j=Y)
  (proj : ∀ k i,cvs μ (U k) (X i)=cvs μ (U k) Y)
  (hy:cvs μ Z Y=β)
  (hb:cvs μ Y Y=β)
  (hv:v∈Icc (1/2) 1) (hN:10≤N)
  {H} (mh:MeasurableSet H) {A} (ma:MeasurableSet A)
  (good : ∀ x,listen U x∈A → β≤1/N^5 ∧ |Y x-T*β| ≤ 1/N^5):
  μ.real {x | listen X x∈H ∧ |Z x-v*T| ≤ N}*exp (-(1/N)) *
   (shift μ (T•Y)).real (listen U ⁻¹' A) ≤
    μ.real ((listen X ⁻¹' H)∩(listen U ⁻¹' A)):=by
 have hx (i):cvs μ (X i) Y=β:=by
  have:=proj j i
  rw [read,hb] at this
  exact (cvs_comm ..).trans this
 let D:=listen fun i => X i-Y
 have ind:IndepFun (listen U) D μ:=
  independent μ _ _ (fun k i => by rw [map_sub,proj,sub_self])
 let B:={p:(J → ℝ)×(I → ℝ) | (fun i => p.2 i+p.1 j)∈H∧p.1∈A}
 have mb:MeasurableSet B:=
  (mh.preimage (by fun_prop)).inter (ma.preimage measurable_fst)
 obtain ⟨int,eq⟩:=iter μ ind (by fun_prop) (by fun_prop) mb
 have e:(listen X ⁻¹' H)∩(listen U ⁻¹' A)={x | (listen U x,D x)∈B}:=by
  ext x
  change listen X x∈H∧_ ↔ (fun i => X i x-Y x+U j x)∈H∧_
  simp only [read,sub_add_cancel]; rfl
 have meas:=ma.preimage (listen U).continuous.measurable
 rw [e,eq,real_shift _ _ meas,← integral_const_mul,← integral_indicator meas]
 refine integral_mono (((integrable_density μ _).const_mul _).indicator meas) int fun x => ?_
 by_cases ha:x∈listen U ⁻¹' A
 · rw [indicator_of_mem ha,mul_assoc,← exp_add]
   have f : -(1/N)+((T•Y) x-cg μ (T•Y)) =
     T*Y x-T^2*β/2-1/N:=by
    simp [cg,hc,hb]
    ring
   rw [f]
   obtain ⟨small,near⟩:=good x ha
   refine (compare hc hX hz hy hx hb hv hN small mh near).trans ?_
   refine measureReal_mono fun u hu => ⟨?_,ha⟩
   change (fun i => D u i+U j x)∈H
   rw [read]
   exact hu
 · rw [indicator_of_notMem ha]
   exact measureReal_nonneg
end Conditioning
end BSD.H.Restrict.Prob
end CurveBSD
end
