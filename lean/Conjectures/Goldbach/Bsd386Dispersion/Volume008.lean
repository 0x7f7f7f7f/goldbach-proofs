import Conjectures.Goldbach.Bsd386Dispersion.Volume003
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Exact.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD
section
open NumberField
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma FPlace.localDegree_pos (v:FPlace K):0<v.localDegree:=
 Module.finrank_pos
lemma IPlace.localDegree_pos (v:IPlace K):0<v.localDegree:=
 Module.finrank_pos
lemma Place.localDegree_pos (v:Place K):0<v.localDegree:=by
 cases v with
 | finite w => exact w.localDegree_pos
 | infinite w => exact w.localDegree_pos
instance (v:FPlace K):NeZero v.localDegree:=⟨v.localDegree_pos.ne'⟩
instance (v:IPlace K):NeZero v.localDegree:=⟨v.localDegree_pos.ne'⟩
instance (v:Place K):NeZero v.localDegree:=⟨v.localDegree_pos.ne'⟩
lemma FPlace.localDegree_rat (v:FPlace ℚ):v.localDegree=1:=
 Module.finrank_self _
lemma IPlace.localDegree_rat (v:IPlace ℚ):v.localDegree=1:=
 Module.finrank_self _
lemma Place.localDegree_rat (v:Place ℚ):v.localDegree=1:=by
 cases v with
 | finite w => exact w.localDegree_rat
 | infinite w => exact w.localDegree_rat
namespace IPlace
variable (v:IPlace K)
lemma isometry_complexCompletion:Isometry v.complexCompletion:=
 AddMonoidHomClass.isometry_of_norm _ v.norm_complexCompletion
lemma isReal_iff_complexCompletion:
  v.IsReal ↔ ComplexEmbedding.IsReal v.complexCompletion.toRingHom:=by
 rw [isReal_iff,ComplexEmbedding.isReal_iff,ComplexEmbedding.isReal_iff]
 constructor
 · intro h
   ext x
   change star (v.complexCompletion x)=v.complexCompletion x
   exact congrFun (v.dense.equalizer v.isometry_complexCompletion.continuous.star
    v.isometry_complexCompletion.continuous
    (funext fun y => RingHom.congr_fun h y)) x
 · exact fun h => RingHom.ext fun x => RingHom.congr_fun h _
lemma isReal_iff_bijective:
  v.IsReal ↔ Function.Bijective (algebraMap ℝ v.Completion):=by
 rw [isReal_iff_complexCompletion,ComplexEmbedding.isReal_iff]
 constructor
 · intro h
   refine ⟨RingHom.injective _,fun x => ?_⟩
   obtain ⟨y,hy⟩:=Complex.conj_eq_iff_real.mp (RingHom.congr_fun h x)
   exact ⟨y,v.complexCompletion.injective
    ((v.complexCompletion.commutes y).trans hy.symm)⟩
 · intro h
   ext x
   obtain ⟨y,rfl⟩:=h.2 x
   change star (v.complexCompletion _)=v.complexCompletion _
   rw [AlgHom.commutes]
   exact Complex.conj_ofReal _
lemma localDegree_eq_one_iff:v.localDegree=1 ↔ v.IsReal:=
 Algebra.finrank_eq_one_iff_bijective_algebraMap.trans v.isReal_iff_bijective.symm
lemma localDegree_le_two:v.localDegree≤2:=by
 rw [← Complex.finrank_real_complex]
 exact LinearMap.finrank_le_finrank_of_injective
  (f:=v.complexCompletion.toLinearMap) v.complexCompletion.injective
lemma localDegree_eq_two_iff:v.localDegree=2 ↔ ¬v.IsReal:=by
 rw [← localDegree_eq_one_iff]
 have:=v.localDegree_pos
 have:=v.localDegree_le_two
 omega
lemma localDegree_eq_mult:v.localDegree=v.toInfinite.mult:=by
 by_cases h:v.IsReal
 · exact (v.localDegree_eq_one_iff.mpr h).trans
    (InfinitePlace.mult_isReal ⟨_,h⟩).symm
 · exact (v.localDegree_eq_two_iff.mpr h).trans
    (InfinitePlace.mult_isComplex ⟨_,InfinitePlace.not_isReal_iff_isComplex.mp h⟩).symm
def equivReal (h:v.IsReal):v.Completion ≃ₐ[ℝ] ℝ:=
 (AlgEquiv.ofBijective (Algebra.ofId _ _) (v.isReal_iff_bijective.mp h)).symm
def equivComplex (h : ¬v.IsReal):v.Completion ≃ₐ[ℝ] ℂ:=
 AlgEquiv.ofBijective v.complexCompletion ⟨v.complexCompletion.injective,
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
   (f:=v.complexCompletion.toLinearMap)
   ((v.localDegree_eq_two_iff.mpr h).trans Complex.finrank_real_complex.symm)).mp
    v.complexCompletion.injective⟩
lemma equivReal_symm_apply (h:v.IsReal) (x:ℝ):
  (v.equivReal h).symm x=algebraMap _ _ x:=rfl
lemma ofReal_equivReal (h:v.IsReal) (x:v.Completion):
  (v.equivReal h x:ℂ)=v.complexCompletion x:=by
 obtain ⟨x,rfl⟩:=(v.equivReal h).symm.surjective x
 rw [AlgEquiv.apply_symm_apply,equivReal_symm_apply,AlgHom.commutes]
 rfl
lemma equivComplex_apply (h : ¬v.IsReal) (x:v.Completion):
  v.equivComplex h x=v.complexCompletion x:=rfl
end IPlace
namespace Place
variable (v:Place K)
lemma modulus_pos {x:v.Completion} (hx:x≠0):0<v.modulus x:=
 pow_pos (norm_pos_iff.mpr hx) _
lemma modulus_zero:v.modulus 0=0:=by
 rw [modulus,norm_zero,zero_pow v.localDegree_pos.ne']
lemma modulus_mul (x y:v.Completion):
  v.modulus (x*y)=v.modulus x*v.modulus y:=by
 rw [modulus,norm_mul,mul_pow]
 rfl
end Place
end
section
open LocalFld NumberField WithZero
variable {K:Type} [Field K] [NumberField K] [Places K] (v:FPlace K)
lemma FPlace.modulus_eq (x:v.Completionˣ):
  (Place.finite v).modulus x=(v.q:ℝ)^(-(ord v.Completion x).toAdd):=by
 rw [← v.card_localRes]
 exact norm_pow_finrank v.Completion v.p x
lemma FPlace.modulus_eq_toNNReal (x:v.Completion) {b:NNReal}
  (h:(v.q:NNReal)=b) (hb:b≠0):
  (Place.finite v).modulus x =
   WithZeroMulInt.toNNReal hb (val v.Completion x):=by
 subst b
 by_cases hx:x=0
 · subst x
   rw [(Place.finite v).modulus_zero,map_zero,map_zero,NNReal.coe_zero]
 lift x to v.Completionˣ using (isUnit_iff_ne_zero.mpr hx)
 rw [v.modulus_eq,val_eq_exp_neg_ord,WithZeroMulInt.toNNReal_neg_apply hb exp_ne_zero,
  NNReal.coe_zpow,NNReal.coe_natCast]
 rfl
lemma ProductImpl.norm_pow_localDegree (x:K):
  ‖algebraMap K v.Completion x‖ ^ v.localDegree=FinitePlace.mk v.toPrime x:=by
 rw [FinitePlace.mk_apply,FinitePlace.norm_embedding,
  HeightOneSpectrum.adicAbv_def, ← v.val_algebraMap]
 exact v.modulus_eq_toNNReal _ (congrArg Nat.cast v.q_eq) _
end
namespace H
variable {F:Type} [Field F] [NumberField F] [Places F]
def wf (v:FPlace F):ℝ:=(v.localDegree:ℝ)/Module.finrank ℚ F
def wi (v:IPlace F):ℝ:=(v.localDegree:ℝ)/Module.finrank ℚ F
def arch:(IPlace F → ℝ) →ₗ[ℝ] ℝ := ∑ᶠ v,wi v•LinearMap.proj v
lemma wf_pos (v:FPlace F):0<wf v:=
 div_pos (by exact_mod_cast v.localDegree_pos)
  (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=F))
lemma wi_pos (v:IPlace F):0<wi v:=
 div_pos (by exact_mod_cast v.localDegree_pos)
  (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=F))
lemma arch_eq [Fintype (IPlace F)] (f:IPlace F → ℝ):
  arch f = ∑ v,wi v*f v:=by
 simp [arch,finsum_eq_sum_of_fintype,LinearMap.sum_apply]
lemma arch_mono:Monotone (arch (F:=F)):=by
 cases nonempty_fintype (IPlace F)
 intro f g h
 rw [arch_eq,arch_eq]
 exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (wi_pos _).le
lemma sum_wi [Fintype (IPlace F)] : ∑ v:IPlace F,wi v=1:=by
 unfold wi
 have hn:0<(Module.finrank ℚ F:ℝ):=by
  exact_mod_cast Module.finrank_pos
 rw [← Finset.sum_div, ← Nat.cast_sum]
 simp_rw [IPlace.localDegree_eq_mult,IPlace.toInfinite]
 rw [Equiv.sum_comp,NumberField.InfinitePlace.sum_mult_eq,div_self hn.ne']
@[simp] lemma arch_const (c:ℝ):arch (F:=F) (fun _ => c)=c:=by
 cases nonempty_fintype (IPlace F)
 rw [arch_eq, ← Finset.sum_mul,sum_wi,one_mul]
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
def TriStep {I J:Type} (L:ℝ) (g:I → ℝ) (x y:I → J → F):Prop:=
 ∀ i:I, ∃ (s:Finset I) (c:I → F),
  (∀ k∈s,g k<g i ∧ ∀ w:FPlace F,w.abs (c k)≤Real.exp (L*(g i-g k))) ∧
  ∀ j,y i j=x i j + ∑ k∈s,c k*x k j
namespace Sensor
variable {I A:Type} [Fintype I]
structure Cert (z:I → A → F) (band:I → Band) where
 u:I → IPlace F → ℝ
 v:I → IPlace F → ℝ
 nonneg : ∀ i σ,0≤v i σ
 gauge:
  ∃ (q:I → I → F) (B:I → F),
   (∀ i j,q i j≠0 → (band j).a<(band i).a) ∧
   ∀ i x (σ:IPlace F),
    let y:=z i x - ∑ j,q i j*z j x
    let r:=Real.exp (u i σ) + ∑ j,σ.abs (q i j)*Real.exp (u j σ)
    (σ.abs y+r)*(σ.abs (y-B i)+r)≤Real.exp (2*(u i σ+v i σ))
def vanilla {z:I → A → F} (band:I → Band)
  (w:I → IPlace F → ℝ) (hw : ∀ i x (σ:IPlace F),σ.abs (z i x)≤Real.exp (w i σ))
  (δ:I → ℝ):Cert z band where
 u i σ:=w i σ+δ i
 v i _:=Real.exp (-δ i)
 nonneg _ _:=(Real.exp_pos _).le
 gauge:=by
  refine ⟨fun _ _ => 0,fun _ => 0,fun _ _ h => (h rfl).elim, ?_⟩
  intro i x σ
  simp only [zero_mul,Finset.sum_const_zero,sub_zero,map_zero,add_zero]
  rw [two_mul,Real.exp_add (w i σ+δ i+Real.exp (-δ i))]
  have h:σ.abs (z i x)+Real.exp (w i σ+δ i) ≤
    Real.exp (w i σ+δ i+Real.exp (-δ i)):=by
   rw [Real.exp_add (w i σ+δ i)]
   calc
    _≤Real.exp (w i σ)+Real.exp (w i σ+δ i):=add_le_add_left (hw _ _ _) _
    _=Real.exp (w i σ+δ i)*(Real.exp (-δ i)+1):=by
     rw [mul_add, ← Real.exp_add,add_neg_cancel_right,mul_one]
    _≤_:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
  exact mul_self_le_mul_self (add_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le) h
end Sensor
structure Sensor (F:Type) [Field F] [NumberField F] [Places F] (A:Type) where
 I:Type
 [finite:Fintype I]
 z:I → A → F
 integral : ∀ i x (w:FPlace F),w.abs (z i x)≤1
 axis:Axis
 certs : ∀ band,Sensor.Cert z band
 band:I → Band
noncomputable instance projection718L84p1:BsdAux.TypeOf (@Sensor.finite) := @Sensor.finite
namespace Sensor
variable {A:Type} (d:Sensor F A)
abbrev cert:=d.certs d.band
def grow (i:d.I) (x:ℝ):Sensor F A:=by
 classical
 exact {d with band:=Function.update d.band i ((d.band i).grow x)}
@[simp] lemma grow_zero (i:d.I):d.grow i 0=d:=by simp [grow]
def bare:Sensor F A where
 I:=Empty
 z:=Empty.elim
 integral i:=i.elim
 axis:=⟨EuclideanSpace.single 0 1,by simp⟩
 certs θ:=vanilla θ Empty.elim (fun i => i.elim) Empty.elim
 band:=Empty.elim
end Sensor
namespace Table
structure Device (F:Type) [Field F] [NumberField F] [Places F] (A:Type) where
 Col:Type
 Row:Type
 [cols:Fintype Col]
 [rows:Fintype Row]
 [nonempty:Nonempty Col]
 value:A → Col → Row → F
 integral : ∀ a i j (w:FPlace F),w.abs (value a i j)≤1
 split : ∀ a i, ∃ f:Row → F,(∀ j (w:FPlace F),w.abs (f j)≤1) ∧
  (∑ j,f j*value a i j)=1 ∧
  ∀ b k, ¬ (b=a∧k=i) → (∑ j,f j*value b k j)=0
 p:Col → ℝ
 m:Row → ℝ
noncomputable instance projection718L130p1:BsdAux.TypeOf (@Device.cols) := @Device.cols
noncomputable instance projection718L130p2:BsdAux.TypeOf (@Device.rows) := @Device.rows
noncomputable instance projection718L130p3:BsdAux.TypeOf (@Device.nonempty) := @Device.nonempty
namespace Device
variable {A:Type} (d:Device F A)
def partition (_d:Device F A) (H:ℝ) (q:_d.Col → ℝ):ℝ:=
 H*Real.log (∑ i,Real.exp (q i/H))
def vectors (i:d.Col) (x:A×d.Row):=d.value x.1 i x.2
def Test (H K t ε B:ℝ):Prop:=
 ∃ (q:d.Col → ℝ) (x:d.Col → A×d.Row → F)
  (L:d.Col → IPlace F → ℝ) (Δ τ:ℝ),
 (∀ i, |q i-d.p i| ≤ ε) ∧
 Relation.ReflTransGen (TriStep (K * t) (fun i => -q i)) d.vectors x ∧
 (∀ i r (σ:IPlace F),σ.abs (x i r)≤Real.exp (t*L i σ)) ∧
 (∀ r r',d.m r-d.m r'≤Δ) ∧
 0<τ ∧
 Δ+d.partition H (fun i => q i+τ*arch (L i))-d.partition H q≤τ*B
def size:=Real.log (Fintype.card d.Col)+Real.log (Fintype.card d.Row)
end Device
end Table
structure Table (F:Type) [Field F] [NumberField F] [Places F] (A:Type) where
 side:Base
 pos:0 < ‖side‖
 data:Temp → Table.Device F A
 bounded : ∃ K, ∀ᶠ t in (uTemp:Filter Temp),
  ∀ j, |(data t).m j| ≤ K
 small:Tendsto (fun t => (data t).size/(t:ℝ)) uTemp (𝓝 0)
 charge:ℝ
 certified : ∀ ε,0<ε → ∃ K:ℝ, ∀ᶠ t in (uTemp:Filter Temp),
  (data t).Test ‖side‖ K t ε (charge+ε)
inductive Scheme (F:Type) [Field F] [NumberField F] [Places F] (A:Type)
 | ink (s:Sensor F A)
 | tab (d:Table F A)
structure Look (F:Type) [Field F] [NumberField F] [Places F] (Λ:Type) where
 A:Type
 sym:Λ → A
 kind:Scheme F A
structure Pose where
 center:Point
 size:ℝ≥0
lemma Pose.ext {a₁ a₂:Pose}
  (h1:a₁.center=a₂.center) (h2:a₁.size=a₂.size):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Pose.mk.injEq]
 exact ⟨h1,h2⟩
variable {Λ Λ' Λ'' A:Type}
abbrev Obs (F:Type) [Field F] [NumberField F] [Places F] (Λ:Type):=
 Look F Λ×Pose
abbrev Config (F:Type) [Field F] [NumberField F] [Places F] (Λ:Type):=
 Multiset (Obs F Λ)
namespace Look
def record (f:Λ → A):Look F Λ:=⟨A,f, .ink .bare⟩
def recorded (k:Look F Λ):Prop:=match k.kind with
 | .ink _ => True
 | .tab _ => False
def pull (p:Λ' → Λ) (k:Look F Λ):Look F Λ':=
 ⟨k.A,k.sym∘p,k.kind⟩
@[simp] lemma pull_record (p:Λ' → Λ) (f:Λ → A):
  pull p (record f)=(record (f∘p):Look F Λ'):=rfl
@[simp] lemma pull_id (k:Look F Λ):pull id k=k:=rfl
@[simp] lemma pull_pull (p:Λ' → Λ) (q:Λ'' → Λ') (k:Look F Λ):
  pull q (pull p k)=pull (p∘q) k:=rfl
end Look
def Obs.record (x:Point) (f:Λ → A):Obs F Λ:=
 (.record f,⟨x,0⟩)
def Config.pull (p:Λ' → Λ) (W:Config F Λ):Config F Λ':=
 W.map (Prod.map (Look.pull p) id)
def Config.Holds (W:Config F Λ) (x:Point) (f:Λ → A):Prop:=
 ∀ l l',(∀ o∈W,o.1.recorded → o.2.center=x → o.1.sym l=o.1.sym l') →
  f l=f l'
namespace Sensor
variable (s:Sensor F A) (d:Scheme F A → ℝ)
def resp (i:s.I) (x:ℝ):=d (.ink (s.grow i x))
def Admissible:Prop:=
 ∀ i,ConvexOn ℝ (s.band i).interval (s.resp d i) ∧
  ∀ x∈(s.band i).interval, ∀ y∈(s.band i).interval,x≤y →
   s.resp d i y-s.resp d i x∈Set.Icc 0 ((y-x)*((s.band i).grow y).mass)
def actPlus (i:s.I):ℝ:=derivWithin (s.resp d i) (Set.Ioi 0) 0
def actMinus (i:s.I):ℝ:=derivWithin (s.resp d i) (Set.Iio 0) 0
def fee (i:s.I):ℝ:=arch (s.cert.u i)
def slack (i:s.I):ℝ:=arch (s.cert.v i)/(s.band i).a
def charge:ℝ:=
 ∑ i, (s.fee i * (if 0 ≤ s.fee i then s.actPlus d i else s.actMinus d i) + s.slack i)
def ceiling:ℝ := ∑ i,(|s.fee i| * (s.band i).mass+s.slack i)
end Sensor
def IsTariff (d:Scheme F A → ℝ):Prop := ∀ s:Sensor F A,s.Admissible d
namespace Scheme
variable (k:Scheme F A) (d:Scheme F A → ℝ)
def charge:ℝ:=match k with
 | .ink s => s.charge d
 | .tab t => t.charge
def ceiling:ℝ:=match k with
 | .ink s => s.ceiling
 | .tab t => |t.charge|
@[simp] lemma charge_bare:charge (.ink .bare) d=0:=by
 change Sensor.bare.charge d=0
 unfold Sensor.charge
 have:IsEmpty (Sensor.bare:Sensor F A).I:=inferInstanceAs (IsEmpty Empty)
 simp
end Scheme
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
abbrev Scales:=ℕ → ℝ≥0
abbrev Coeff (V:Type*) [Zero V]:=ℕ →₀ V
namespace Coeff
variable {V:Type*}
def eval [AddCommMonoid V] [SMul ℝ≥0 V] (u:Coeff V) (s:Scales):V:=
 u.sum fun n x => s n•x
def Supp [Zero V] (u:Coeff V) (J:Set ℕ):Prop:=
 ∀ i∉J,u i=0
def delay [Zero V] (d:ℕ) (u:Coeff V):Coeff V:=
 u.embDomain ⟨fun i => d+i,add_right_injective d⟩
def plane (u:Coeff Base):Coeff Plane:=
 u.mapRange Base.plane (map_zero _)
end Coeff
structure DynPose where
 page:Page
 center:Coeff Plane
 size:Coeff ℝ≥0
lemma DynPose.ext {a₁ a₂:DynPose}
  (h1:a₁.page=a₂.page) (h2:a₁.center=a₂.center) (h3:a₁.size=a₂.size):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [DynPose.mk.injEq]
 exact ⟨h1,h2,h3⟩
namespace DynPose
variable (p:DynPose)
def eval (s:Scales):Pose:=
 ⟨p.page.place (p.center.eval s),p.size.eval s⟩
def Supp (J:Set ℕ):Prop:=p.center.Supp J∧p.size.Supp J
def delay (d:ℕ):DynPose:=
 ⟨p.page,p.center.delay d,p.size.delay d⟩
def shift (u:Coeff Base):DynPose:=
 ⟨p.page,p.center+u.plane,p.size⟩
end DynPose
abbrev DynObs (F:Type) [Field F] [NumberField F] [Places F] (Λ:Type):=
 Look F Λ×DynPose
def DynObs.record (u:Coeff Base) (f:Λ → A):DynObs F Λ:=
 (.record f,⟨default,u.plane,0⟩)
abbrev PState (F:Type) [Field F] [NumberField F] [Places F] (Λ:Type):=
 Multiset (DynObs F Λ)
namespace PState
variable (S T:PState F Λ)
def eval (s:Scales):Config F Λ:=
 S.map (Prod.map id (fun p => p.eval s))
def Supp (J:Set ℕ):Prop:=
 ∀ o∈S,o.2.Supp J
def delay (d:ℕ):PState F Λ:=
 S.map (Prod.map id (fun p => p.delay d))
def shift (u:Coeff Base):PState F Λ:=
 S.map (Prod.map id (fun p => p.shift u))
def pull (f:Λ' → Λ):PState F Λ':=
 S.map (Prod.map (Look.pull f) id)
@[simp] lemma eval_add (s):eval (S+T) s=S.eval s+T.eval s:=Multiset.map_add ..
lemma Supp.mono {S:PState F Λ} {J J':Set ℕ} (h:S.Supp J) (hj:J⊆J'):
  S.Supp J':=
 fun o ho => ⟨fun i hi => (h o ho).1 i (mt (@hj i) hi),fun i hi => (h o ho).2 i (mt (@hj i) hi)⟩
@[simp] lemma supp_add (J):Supp (S+T) J ↔ S.Supp J∧T.Supp J:=by
 simp [Supp,or_imp,forall_and]
lemma supp_pull (f:Λ' → Λ) (J):(S.pull f).Supp J ↔ S.Supp J:=by
 simp [Supp,pull, -Prod.forall, -Prod.exists]
lemma eval_pull (f:Λ' → Λ) (s):(S.pull f).eval s=Config.pull f (S.eval s):=by
 simp only [eval,pull,Config.pull,Multiset.map_map]; rfl
lemma eval_mono {S T:PState F Λ} (h:S≤T) (s):S.eval s≤T.eval s:=by
 obtain ⟨_,rfl⟩:=exists_add_of_le h
 rw [eval_add]; exact Multiset.le_add_right ..
lemma holds_of_pull (s:Scales) (x:Point) (f:Λ → A) (h:(S.eval s).Holds x f)
  (p:Λ' → Λ) (T:PState F Λ') (hT:S.pull p≤T):
  (T.eval s).Holds x (f∘p):=by
 intro l l' g
 apply h
 rintro ⟨k,r⟩ hk hrec hh
 exact g (k.pull p,r) (Multiset.mem_of_le (eval_mono hT s) (by
  rw [eval_pull]; exact Multiset.mem_map.mpr ⟨_,hk,rfl⟩)) (by
   rcases k with ⟨_,_,_ | _⟩ <;> exact hrec) hh
lemma Supp.shift {S:PState F Λ} {J:Set ℕ} {u:Coeff Base}
  (h:S.Supp J) (hu:u.Supp J):(S.shift u).Supp J:=by
 intro _ hmem
 obtain ⟨o,ho,rfl⟩:=Multiset.mem_map.mp hmem
 refine ⟨?_,(h o ho).2⟩
 intro i hi
 simpa [DynPose.shift,Coeff.plane,hu i hi] using (h o ho).1 i hi
@[simp] lemma supp_singleton (o:DynObs F Λ) (J):Supp {o} J ↔ o.2.Supp J:=by
 simp [Supp, -Prod.forall]
lemma supp_record_zero (f:Λ → A) (J):Supp {(DynObs.record 0 f:DynObs F Λ)} J:=by
 simp [DynObs.record,DynPose.Supp,Coeff.Supp,Coeff.plane]
lemma holds_record_zero (f:Λ → A) (h:DynObs.record 0 f∈S) (s):
  (S.eval s).Holds 0 f:=by
 intro l l' g
 have:(Obs.record 0 f:Obs F Λ)∈S.eval s:=Multiset.mem_map.mpr ⟨_,h,by
  simp [Obs.record,DynObs.record,DynPose.eval,Coeff.plane,Coeff.eval]⟩
 exact g _ this trivial rfl
@[simp] lemma supp_sum {ι:Type*} (s:Finset ι) (f:ι → PState F Λ) (J):
  Supp (∑ i∈s,f i) J ↔ ∀ i∈s,(f i).Supp J:=
 ⟨fun h i hi o ho => h o (Multiset.mem_sum.mpr ⟨i,hi,ho⟩),fun g o h => by
  obtain ⟨i,hi,ho⟩:=Multiset.mem_sum.mp h
  exact g i hi o ho⟩
end PState
structure Stock (F:Type) [Field F] [NumberField F] [Places F] (A:Type) where
 Label:Type
 [finite:Finite Label]
 [nonempty:Nonempty Label]
 state:PState F Label
 bound:ℕ
 supp:state.Supp (Set.Iio bound)
 sym:Label → A
 holds : ∀ s,(state.eval s).Holds 0 sym
noncomputable instance projection719L161p1:BsdAux.TypeOf (@Stock.finite) := @Stock.finite
noncomputable instance projection719L161p2:BsdAux.TypeOf (@Stock.nonempty) := @Stock.nonempty
namespace Stock
variable (X:Stock F A)
def values:Set A:=Set.range X.sym
instance:Finite X.values:=inferInstanceAs (Finite (Set.range X.sym))
instance:Nonempty X.values:=(Set.range_nonempty _).to_subtype
lemma finite_values:X.values.Finite:=Set.finite_range _
lemma nonempty_values:X.values.Nonempty:=Set.range_nonempty _
@[simp] lemma sym_mem (l):X.sym l∈X.values:=⟨l,rfl⟩
abbrev map (f:A → B):Stock F B where
 Label:=X.Label
 state:=X.state
 bound:=X.bound
 supp:=X.supp
 sym:=f∘X.sym
 holds s l l' h:=congrArg f (X.holds s l l' h)
@[simp] lemma map_id:X.map id=X:=rfl
lemma map_map (f:A → B) (g:B → C):(X.map f).map g=X.map (g∘f):=rfl
lemma map_congr {f g:A → B} (h:X.values.EqOn f g):X.map f=X.map g:=by
 have:f∘X.sym=g∘X.sym:=funext fun l => h (X.sym_mem l)
 simp only [map,this]
@[simp] lemma values_map (f:A → B):(X.map f).values=f '' X.values:=
 Set.range_comp f X.sym
abbrev full (F:Type) [Field F] [NumberField F] [Places F] (A:Type)
  [Finite A] [Nonempty A]:Stock F A where
 Label:=A
 state:={DynObs.record 0 id}
 bound:=0
 supp:=PState.supp_record_zero _ _
 sym:=id
 holds:=PState.holds_record_zero _ _ (by simp)
@[simp] lemma values_full [Finite A] [Nonempty A]:(full F A).values=Set.univ:=
 Set.range_id
abbrev prod (Y:Stock F B):Stock F (A×B) where
 Label:=X.Label×Y.Label
 state:=X.state.pull Prod.fst+Y.state.pull Prod.snd
 bound:=max X.bound Y.bound
 supp:=by
  rw [PState.supp_add,PState.supp_pull,PState.supp_pull]
  exact ⟨X.supp.mono (Set.Iio_subset_Iio (le_max_left ..)),
   Y.supp.mono (Set.Iio_subset_Iio (le_max_right ..))⟩
 sym:=Prod.map X.sym Y.sym
 holds:=by
  intro s l l' h
  exact Prod.ext
   (X.state.holds_of_pull s 0 X.sym (X.holds _) Prod.fst _ (Multiset.le_add_right ..) l l' h)
   (Y.state.holds_of_pull s 0 Y.sym (Y.holds _) Prod.snd _ (Multiset.le_add_left ..) l l' h)
@[simp] lemma values_prod (Y:Stock F B):(X.prod Y).values=X.values ×ˢ Y.values:=by
 exact Set.range_prodMap (m₁:=X.sym) (m₂:=Y.sym)
section
variable [Fintype I] {D:I → Type} (Y:(i:I) → Stock F (D i))
abbrev pi:Stock F ((i:I) → D i) where
 Label:=(i:I) → (Y i).Label
 state := ∑ i,(Y i).state.pull (fun l => l i)
 bound:=Finset.univ.sup (fun i => (Y i).bound)
 supp:=by
  rw [PState.supp_sum]
  intro i hi
  rw [PState.supp_pull]
  exact (Y i).supp.mono (Set.Iio_subset_Iio (Finset.le_sup (f:=fun i => (Y i).bound) hi))
 sym:=Pi.map fun i => (Y i).sym
 holds:=by
  intro s l l' h
  funext i
  refine (Y i).state.holds_of_pull s 0 (Y i).sym ((Y i).holds _) (fun l => l i) _ ?_ l l' h
  exact Finset.single_le_sum (f:=fun i => (Y i).state.pull (fun l : ∀ j,(Y j).Label => l i))
   (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)
@[simp] lemma values_pi:(pi Y).values=Set.univ.pi (fun i => (Y i).values):=
 Set.range_piMap fun i => (Y i).sym
end
abbrev promote (e:Axis):Stock F A where
 Label:=X.Label
 state:=X.state.shift (-(Finsupp.single X.bound e.val))+{DynObs.record 0 X.sym}
 bound:=X.bound+1
 supp:=by
  rw [PState.supp_add]
  refine ⟨(X.supp.mono (Set.Iio_subset_Iio (Nat.le_succ _))).shift ?_,
   PState.supp_record_zero _ _⟩
  intro i hi
  have h:X.bound≠i:=by rintro rfl; exact hi (Nat.lt_succ_self _)
  simp [h]
 sym:=X.sym
 holds:=PState.holds_record_zero _ _ (by simp)
@[simp] lemma values_promote (e):(X.promote e).values=X.values:=rfl
end Stock
noncomputable def Pose.ray (p:Pose) (n:ℕ):DynPose:=
 let h:=Pages.two p.center p.center
 ⟨h.choose,Finsupp.single n h.choose_spec.1.choose,Finsupp.single n p.size⟩
def PState.ray (n:ℕ) (W:Config F Λ):PState F Λ:=
 W.map <| Prod.map id (fun p => p.ray n)
lemma PState.supp_ray (n:ℕ) (W:Config F Λ) {J:Set ℕ} (h:n∈J):
  (PState.ray n W).Supp J:=by
 intro o ho
 obtain ⟨_,_,rfl⟩:=Multiset.mem_map.mp ho
 constructor <;> intro i hi <;> have h':n≠i:=by rintro rfl; contradiction
 all_goals simp [Pose.ray,h']
namespace Stock
variable (X:Stock F A)
abbrev adjoin (W:Config F A):Stock F A where
 Label:=X.Label
 state:=X.state+(PState.ray X.bound W).pull X.sym
 bound:=X.bound+1
 supp:=by
  rw [PState.supp_add,PState.supp_pull]
  exact ⟨X.supp.mono (Set.Iio_subset_Iio (Nat.le_succ _)),
   PState.supp_ray _ _ (Nat.lt_succ_self _)⟩
 sym:=X.sym
 holds s l l' h:=X.holds s l l' fun o ho => h o (by rw [PState.eval_add]; simp [ho])
@[simp] lemma values_adjoin (W):(X.adjoin W).values=X.values:=rfl
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Row Filter
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [Places F]
namespace TriStep
abbrev Chain {I R:Type} (K:ℝ) (w:I → ℝ):=
 Relation.ReflTransGen (TriStep (J:=R) (F:=F) K w)
variable {I R I' R' D:Type} {K:ℝ} {w:I → ℝ} {x y:I → R → F}
lemma mono (h:TriStep K w x y) {L} (le:K≤L):TriStep L w x y:=by
 intro i
 obtain ⟨s,c,a,b⟩:=h i
 refine ⟨s,c,fun k hk => ?_,b⟩
 obtain ⟨h₁,h₂⟩:=a k hk
 exact ⟨h₁,fun v => (h₂ v).trans <| Real.exp_le_exp.mpr
  (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr h₁.le))⟩
lemma chain_mono (h:Chain K w x y) {L} (le:K≤L):Chain L w x y:=
 Relation.ReflTransGen.mono (r:=TriStep K w) (p:=TriStep L w)
  (fun _ _ g => mono g le) _ _ h
lemma lift (e:I' ≃ I×D) (A:D → (R → F) →ₗ[F] (R' → F))
  {w':I' → ℝ} (v:D → ℝ)
  (hw : ∀ i,w' i=w (e i).1+v (e i).2)
  (h:TriStep K w x y):
  TriStep K w' (fun i => A (e i).2 (x (e i).1)) (fun i => A (e i).2 (y (e i).1)):=by
 intro i
 obtain ⟨s,c,a,b⟩:=h (e i).1
 let u:I ↪ I':=⟨fun j => e.symm (j,(e i).2),fun j k h => congrArg Prod.fst (e.symm.injective h)⟩
 have hu (k):e (u k)=(k,(e i).2):=e.apply_symm_apply _
 refine ⟨s.map u,fun j => c (e j).1, ?_, ?_⟩
 · intro l hl
   obtain ⟨k,hk,rfl⟩:=Finset.mem_map.mp hl
   simpa [hw,hu] using a k hk
 · have b':y (e i).1=x (e i).1 + ∑ k∈s,c k•x k:=by
    ext j; simp [b]
   intro j
   simp only [b',map_add,map_sum,map_smul,Finset.sum_map,hu]
   simp
lemma chain_lift (e:I' ≃ I×D) (A:D → (R → F) →ₗ[F] (R' → F))
  {w':I' → ℝ} (v:D → ℝ)
  (hw : ∀ i,w' i=w (e i).1+v (e i).2)
  (h:Chain K w x y):
  Chain K w' (fun i => A (e i).2 (x (e i).1)) (fun i => A (e i).2 (y (e i).1)):=
 Relation.ReflTransGen.lift (r:=TriStep K w) (p:=TriStep K w')
  (fun z i => A (e i).2 (z (e i).1)) (fun _ _ => lift e A v hw) _ _ h
end TriStep
namespace Gauge
def OK {I R:Type} [Fintype I] (t K H τ ε:ℝ) (x:I → R → F) (w:I → ℝ) (z:ℝ):Prop:=
 ∃ (q:I → ℝ) (y:I → R → F) (L:I → IPlace F → ℝ),
  (∀ i, |q i-w i| ≤ ε) ∧
  TriStep.Chain (K*t) (fun i => -q i) x y ∧
  (∀ i r (σ:IPlace F),σ.abs (y i r)≤Real.exp (t*L i σ)) ∧
  (∑ i,Real.exp ((q i+τ*arch (L i))/H)) ≤
   (∑ i,Real.exp (q i/H))*Real.exp (τ*z/H)
variable {I R I' R':Type} [Fintype I] [Fintype I']
variable {t K H τ ε z:ℝ} {x:I → R → F} {w:I → ℝ}
lemma OK.mono (h:OK t K H τ ε x w z) (ht:0≤t) {K' ε'} (hk:K≤K') (he:ε≤ε'):
  OK t K' H τ ε' x w z:=by
 obtain ⟨q,y,L,a,b,c⟩:=h
 exact ⟨q,y,L,fun i => (a i).trans he,
  TriStep.chain_mono b (mul_le_mul_of_nonneg_right hk ht),c⟩
lemma cheap (he:0≤ε)
  (hx : ∀ i r (σ:IPlace F),σ.abs (x i r)≤Real.exp (t*z)):
  OK t K H τ ε x w z:=by
 refine ⟨w,x,fun _ _ => z,by simp [he], .refl,hx, ?_⟩
 simp only [arch_const,add_div,Real.exp_add, ← Finset.sum_mul]
 exact le_rfl
lemma OK.post (h:OK t K H τ ε x w z) (T:(R → F) →ₗ[F] (R' → F)) (c:ℝ)
  (hT : ∀ x (σ:IPlace F) b,0≤b → (∀ r,σ.abs (x r)≤b) →
   ∀ r',σ.abs (T x r')≤b*Real.exp (t*c)):
  OK t K H τ ε (fun i => T (x i)) w (z+c):=by
 obtain ⟨q,y,L,a,g,b,m⟩:=h
 refine ⟨q,fun i => T (y i),fun i => L i+(fun _ => c),a,?_,?_,?_⟩
 · exact TriStep.chain_lift (Equiv.prodPUnit I).symm (fun _ => T) (fun _ => 0)
    (fun _ => (add_zero _).symm) g
 · intro i r' σ
   simp only [Pi.add_apply,mul_add,Real.exp_add]
   exact hT _ _ _ (Real.exp_pos _).le (fun r => b _ r _) _
 · simp_rw [map_add,arch_const,mul_add, ← add_assoc]
   rw [add_div (τ*z),Real.exp_add, ← mul_assoc]
   simp_rw [add_div _ (τ*c),Real.exp_add, ← Finset.sum_mul]
   exact mul_le_mul_of_nonneg_right m (Real.exp_pos _).le
lemma OK.tensor (h:OK t K H τ ε x w z)
  {ε' z':ℝ} {x':I' → R' → F} {w':I' → ℝ} (h':OK t K H τ ε' x' w' z')
  {D:Type} (u:D → R) (v:D → R'):
  OK t K H τ (ε+ε')
   (fun (i:I×I') d => x i.1 (u d)*x' i.2 (v d))
   (fun i => w i.1+w' i.2) (z+z'):=by
 obtain ⟨q,y,L,a,g,b,m⟩:=h
 obtain ⟨q',y',L',a',g',b',m'⟩:=h'
 refine ⟨fun i => q i.1+q' i.2,fun i d => y i.1 (u d)*y' i.2 (v d),
  fun i => L i.1+L' i.2, ?_, ?_, ?_, ?_⟩
 · intro i
   dsimp only
   rw [add_sub_add_comm]
   exact (abs_add_le ..).trans (add_le_add (a _) (a' _))
 · let A (i:I'):(R → F) →ₗ[F] (D → F):=
    { toFun z d:=z (u d)*x' i (v d)
      map_add':=fun _ _ => funext fun _ => add_mul ..
      map_smul':=fun _ _ => funext fun _ => mul_assoc .. }
   let B (i:I):(R' → F) →ₗ[F] (D → F):=
    { toFun z d:=y i (u d)*z (v d)
      map_add':=fun _ _ => funext fun _ => mul_add ..
      map_smul':=fun _ _ => funext fun _ => mul_left_comm .. }
   refine Relation.ReflTransGen.trans
    (TriStep.chain_lift (Equiv.refl _) A (fun i => -q' i) ?_ g)
    (TriStep.chain_lift (Equiv.prodComm ..) B (fun i => -q i) ?_ g') <;>
    intro <;> simp [add_comm]
 · intro i d σ
   simp only [map_mul,Pi.add_apply,mul_add,Real.exp_add]
   exact mul_le_mul (b ..) (b' ..) (σ.abs.nonneg _) (Real.exp_pos _).le
 · rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
   simp_rw [map_add,mul_add,add_add_add_comm (q _) (q' _) (τ*_), add_div,Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]

   rw [mul_mul_mul_comm (∑ _,Real.exp (q _/H)) _ (Real.exp (τ*z/H))]
   simp_rw [add_div,Real.exp_add] at m m'
   exact mul_le_mul m m' (by positivity) (by positivity)
lemma test {Λ:Type} (d:Table.Device F Λ) (hH:0<H) (hτ:0<τ)
  (h:OK t K H τ ε d.vectors d.p z) {Δ:ℝ}
  (hm : ∀ r r',d.m r-d.m r'≤Δ):
  d.Test H K t ε (z+Δ/τ):=by
 obtain ⟨q,y,L,a,g,b,m⟩:=h
 refine ⟨q,y,L,Δ,τ,a,g,b,hm,hτ,?_⟩
 have hm:=Real.log_le_log (by positivity) m
 rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hm
 rw [mul_add,mul_div_cancel₀ _ hτ.ne']
 have ht:=mul_le_mul_of_nonneg_left hm hH.le
 rw [mul_add,mul_div_cancel₀ _ hH.ne'] at ht
 unfold Table.Device.partition
 linarith
end Gauge
variable {Λ Λ':Type} [Fintype Λ] [Fintype Λ']
variable {C C' R R':Shape Temp}
def GCap (U J:ℝ) (g:Mat R (Shape.const Λ*C) (𝓞 F)) (p : ∀ t,C t → ℝ) (z:ℝ):Prop:=
 ∀ ε:ℝ,0<ε → ∃ K, ∀ᶠ t:Temp in (uTemp:Filter Temp),
  Gauge.OK t K (U*J^4) (J^2) ε (fun i (x:Λ×R t) => (g t x.2 (x.1,i):F))
   (fun i => U*J^3*p t i) (z+ε)
namespace GCap
private lemma ev (B:ℝ) {ε:ℝ} (he:0<ε):
  ∀ᶠ t:Temp in (uTemp:Filter Temp),B≤Real.exp ((t:ℝ)*ε):=
 (Real.tendsto_exp_atTop.comp (uTemp_real.atTop_mul_const he)).eventually (eventually_ge_atTop B)
lemma cheap (U J:ℝ) {g:Mat R (Shape.const Λ*C) (𝓞 F)} (p : ∀ t,C t → ℝ)
  (h : ∃ B, ∀ t r i (σ:IPlace F),σ.abs (g t r i)≤B):
  GCap U J g p 0:=by
 obtain ⟨B,h⟩:=h
 intro ε he
 refine ⟨0, ?_⟩
 filter_upwards [ev B he] with t ht
 rw [zero_add]
 exact Gauge.cheap he.le (fun i r σ => (h ..).trans ht)
variable {U J z:ℝ} {g:Mat R (Shape.const Λ*C) (𝓞 F)} {p : ∀ t,C t → ℝ}
lemma post (h:GCap U J g p z) {f:Mat R' R (𝓞 F)}
  (hf : ∃ B, ∀ t s (σ:IPlace F), ∑ r,σ.abs (f t s r)≤B):
  GCap U J ((BSD.H.Row.Mat.mm f g)) p z:=by
 obtain ⟨B,hf⟩:=hf
 intro ε he
 obtain ⟨K,h⟩:=h _ (half_pos he)
 refine ⟨K, ?_⟩
 filter_upwards [h,ev B (half_pos he)] with t ht hb
 let T:(Λ×R t → F) →ₗ[F] (Λ×R' t → F):=
  { toFun:=fun x s => ∑ r,(f t s.2 r:F)*x (s.1,r)
    map_add':=by intros; ext; simp [mul_add,Finset.sum_add_distrib]
    map_smul':=by intros; ext; simp [Finset.mul_sum,mul_left_comm] }
 have hT:(fun i (s:Λ×R' t) => (((BSD.H.Row.Mat.mm f g)) t s.2 (s.1,i):F)) =
   fun i => T (fun r => g t r.2 (r.1,i)):=by
  ext; simp [T,Matrix.mul_apply]
 rw [hT,show z+ε=z+ε/2+ε/2 by ring]
 refine (ht.mono (by positivity) le_rfl (half_le_self he.le)).post T _ ?_
 intro x σ b h0 hx s
 calc
  _ ≤ ∑ r,σ.abs ((f t s.2 r:F)*x (s.1,r)):=σ.abs.sum_le ..
  _ ≤ ∑ r,σ.abs (f t s.2 r)*b:=Finset.sum_le_sum fun _ _ => by
   rw [map_mul]; exact mul_le_mul_of_nonneg_left (hx _) (σ.abs.nonneg _)
  _≤_:=by
   rw [← Finset.sum_mul,mul_comm]
   exact mul_le_mul_of_nonneg_left ((hf ..).trans hb) h0
lemma tensor (h:GCap U J g p z)
  {g':Mat R' (Shape.const Λ'*C') (𝓞 F)} {p' : ∀ t,C' t → ℝ} {z'}
  (h':GCap U J g' p' z')
  {q:Mat (R*R') (Shape.const (Λ×Λ')*(C*C')) (𝓞 F)}
  (hq : ∀ t r a i,q t r (a,i)=g t r.1 (a.1,i.1)*g' t r.2 (a.2,i.2)):
  GCap U J q (fun t i => p t i.1+p' t i.2) (z+z'):=by
 intro ε he
 obtain ⟨K,h⟩:=h _ (half_pos he)
 obtain ⟨K',h'⟩:=h' _ (half_pos he)
 refine ⟨max K K', ?_⟩
 filter_upwards [h,h'] with t ht ht'
 have tpos:0≤(t:ℝ):=by positivity
 simp only [hq,mul_add]
 rw [← add_halves ε,add_add_add_comm z z' _ _]
 exact (ht.mono tpos (le_max_left ..) le_rfl).tensor
  (ht'.mono tpos (le_max_right ..) le_rfl)
  (fun s:(Λ×Λ')×(R t×R' t) => (s.1.1,s.2.1))
  (fun s => (s.1.2,s.2.2))
end GCap
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology
structure CPlusModel (p:Nat.Primes) where
 K:Type
 [field:NontriviallyNormedField K]
 [ultra:IsUltrametricDist K]
 [alg:NormedAlgebra ℚ_[p] K]
 [char:CharZero K]
 [complete:CompleteSpace K]
 [algClosed:IsAlgClosed K]
 norm_surj : ∀ {r:ℝ},0≤r → ∃ x:K, ‖x‖ = r
 sphere : ∀ (x:ℕ → K) (r:ℕ → ℝ),(∀ n,0≤r n) →
  (∀ n m, n ≤ m → dist (x n) (x m) ≤ r n) → ∃ a : K, ∀ n, dist (x n) a ≤ r n
 realize : ∃ (u:Ultrafilter ℕ) (ρ:ℕ → K → K),
  (∀ x,IsAlgebraic ℚ x → ∀ n,ρ n x=x) ∧
  (∀ n x,IsAlgebraic ℚ (ρ n x)) ∧
  (∀ x y, ∀ᶠ n in u,ρ n (x+y)=ρ n x+ρ n y) ∧
  (∀ x y, ∀ᶠ n in u,ρ n (x*y)=ρ n x*ρ n y) ∧
  (∀ x,Tendsto (fun n => ‖ρ n x‖) u (𝓝 ‖x‖))
noncomputable instance projection729L37p1:BsdAux.TypeOf (@CPlusModel.field) := @CPlusModel.field
noncomputable instance projection729L37p2:BsdAux.TypeOf (@CPlusModel.ultra) := @CPlusModel.ultra
noncomputable instance projection729L37p3:BsdAux.TypeOf (@CPlusModel.alg) := @CPlusModel.alg
noncomputable instance projection729L37p4:BsdAux.TypeOf (@CPlusModel.char) := @CPlusModel.char
noncomputable instance projection729L37p5:BsdAux.TypeOf (@CPlusModel.complete) := @CPlusModel.complete
noncomputable instance projection729L37p6:BsdAux.TypeOf (@CPlusModel.algClosed) := @CPlusModel.algClosed
lemma norm_eq_of_algHom {𝕜 E F:Type*}
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedField E] [NormedField F]
  [NormedAlgebra 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAlgebra 𝕜 F]
  (f:E →ₐ[𝕜] F) (x:E) : ‖f x‖ = ‖x‖ := by
 by_cases hx:x=0
 · simp [hx]
 have le_aux (y:E) (hy:y≠0) : ‖f y‖ ≤ ‖y‖ := by
  by_contra! lt
  have hpos:=norm_pos_iff.mpr hy
  let L:=LinearMap.toContinuousLinearMap f.toLinearMap
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt ‖L‖ ((one_lt_div hpos).mpr lt)
  rw [div_pow,lt_div_iff₀ (pow_pos hpos _), ←norm_pow, ←norm_pow, ←map_pow] at hn
  exact hn.not_ge (L.le_opNorm _)
 apply le_antisymm (le_aux x hx)
 have h:=le_aux _ (inv_ne_zero hx)
 rwa [map_inv₀,norm_inv,norm_inv,inv_le_inv₀
  (norm_pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr hx)) (norm_pos_iff.mpr hx)] at h
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD
namespace BSD.H.Plus
open Polynomial
section
variable {K:Type} [Field K] [IsAlgClosed K]
open IntermediateField
lemma section_field (R:ValuationSubring K)
  (B:Subfield K) (hb:(B:Set K)⊆R):
  ∃ F:Subfield K,B≤F∧(F:Set K)⊆R∧IsAlgClosed F ∧
   ∀ x∈R, ∃ y:F,x-y=0∨(x-y)⁻¹∉R:=by
 let s:={F:Subfield K | (F:Set K)⊆R}
 have chain (c) (hc:c⊆s) (hc':IsChain (· ≤ ·) c) (y) (hy:y∈c):
   ∃ u∈s, ∀ z∈c,z≤u:=by
  have:Nonempty c:=⟨⟨_,hy⟩⟩
  refine ⟨⨆ i:c,i.val, ?_,fun z hz => le_iSup (fun i:c => i.val) ⟨_,hz⟩⟩
  intro x hx
  obtain ⟨i,h⟩:=(Subfield.mem_iSup_of_directed hc'.directedOn.directed_val).mp hx
  exact hc i.property h
 obtain ⟨F,hB,inF,m⟩:=zorn_le_nonempty₀ s chain B hb
 change (F:Set K)⊆R at inF
 have max (G:IntermediateField F K) (hg:(G:Set K)⊆R):
   G.toSubfield≤F:=m hg (fun x h => G.algebraMap_mem ⟨x,h⟩)
 have alg:IsAlgClosed F:=by
  have ok:(algebraicClosure F K:Set K)⊆R:=by
   let:=((algebraMap F K).codRestrict R (fun x => inF x.property)).toAlgebra
   have:IsScalarTower F R K:=IsScalarTower.of_algebraMap_eq (by intro; rfl)
   intro x hx
   have i:IsIntegral R x:=(mem_algebraicClosure_iff.mp hx).isIntegral.tower_top
   obtain ⟨a,rfl⟩:=IsIntegrallyClosed.isIntegral_iff.mp i
   exact a.property
  refine IsAlgClosed.of_exists_root _ (fun p mp ip => ?_)
  obtain ⟨x,e⟩:=IsAlgClosed.exists_aeval_eq_zero K p ip.degree_pos.ne'
  have g:x∈algebraicClosure F K:=
   mem_algebraicClosure_iff.mpr ⟨p,mp.ne_zero,e⟩
  let y:F:=⟨x,max _ ok g⟩
  change aeval (algebraMap F K y) p=0 at e
  rw [aeval_algebraMap_apply] at e
  exact ⟨y,by simpa using e⟩
 refine ⟨F,hB,inF,alg,fun x hx => ?_⟩
 by_contra! g
 let ok (a:K):=a∈R∧a⁻¹∈R
 have mul {a b} (h:ok a) (h':ok b):ok (a*b):=
  ⟨mul_mem h.1 h'.1,by rw [mul_inv]; exact mul_mem h.2 h'.2⟩
 have eval (p:F[X]):ok (aeval x p):=by
  rw [(IsAlgClosed.splits p).eq_prod_roots,map_mul,aeval_C]
  apply mul
  · exact ⟨inF p.leadingCoeff.property,inF p.leadingCoeff⁻¹.property⟩
  · generalize p.roots=d
    induction d using Multiset.induction_on with
    | empty => simp [ok]
    | cons y d ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_sub,aeval_X,aeval_C]
      exact mul ⟨sub_mem hx (inF y.property),(g y).2⟩ ih
 have good:(F⟮x⟯ : Set K)⊆R:=by
  intro y hy
  obtain ⟨p,q,rfl⟩:=(mem_adjoin_simple_iff _ _).mp hy
  rw [div_eq_mul_inv]
  exact mul_mem (eval p).1 (eval q).2
 exact (g ⟨x,max _ good (mem_adjoin_simple_self _ _)⟩).1 (sub_self _)
open Filter
abbrev u:=Ultrafilter.of (atTop:Filter ℕ)
abbrev U (K:Type):=Germ (u:Filter ℕ) K
abbrev germ {K:Type} [CommRing K]:(ℕ → K) →+* U K:=
 Germ.coeRingHom _
lemma algClosed:IsAlgClosed (U K):=by
 refine IsAlgClosed.of_exists_root _ (fun p mp ip => ?_)
 let d:=p.natDegree
 have hd:(0:WithBot ℕ)<d:=by
  simpa only [d,←degree_eq_natDegree mp.ne_zero] using ip.degree_pos
 have cd:p.coeff d=1:=mp
 obtain ⟨q,hq⟩:=Polynomial.map_surjective (@germ K _) (fun z => ⟨_,Quotient.out_eq z⟩) p
 rw [←hq,coeff_map] at cd
 have ok : ∀ᶠ n in u,q.coeff d n=1:=Germ.coe_eq.mp cd
 let e n:=Pi.evalRingHom (fun _:ℕ => K) n
 have g : ∀ᶠ n in u, ∃ x,(q.map (e n)).eval x=0:=by
  filter_upwards [ok] with n hn
  exact IsAlgClosed.exists_root _ (hd.trans_le (le_degree_of_ne_zero
   (by rw [coeff_map]; exact hn.trans_ne one_ne_zero))).ne'
 obtain ⟨s,hs,h⟩:=eventually_iff_exists_mem.mp g
 choose! x hx using h
 refine ⟨germ x,?_⟩
 rw [←hq,eval_map_apply]
 apply Germ.coe_eq.mpr
 filter_upwards [hs] with n hn
 exact (eval_map_apply (e n) x).symm.trans (hx _ hn)
end
open Filter Topology
variable {K:Type} [NormedField K]
def diagonal:K →+* U K:=
 germ.comp (RingHom.pi (fun _ => RingHom.id K))
def bounded (f:ℕ → K):Prop := ∃ C:ℝ, ∀ᶠ i in u, ‖f i‖ ≤ C
def O (K:Type) [NormedField K]:ValuationSubring (U K) :=
 { carrier:=germ '' {f | bounded f}
 , zero_mem':=⟨0,⟨0,by simp⟩,map_zero _⟩
 , one_mem':=⟨1,⟨1,by simp⟩,map_one _⟩
 , add_mem':=by
    rintro _ _ ⟨f,⟨c,h⟩,rfl⟩ ⟨g,⟨d,j⟩,rfl⟩
    exact ⟨_,⟨c+d,(h.and j).mono fun _ p => (norm_add_le ..).trans
     (add_le_add p.1 p.2)⟩,map_add _ f g⟩
 , neg_mem':=by
    rintro _ ⟨f,⟨c,h⟩,rfl⟩
    exact ⟨-f,⟨c,by simpa⟩,map_neg ..⟩
 , mul_mem':=by
    rintro _ _ ⟨f,⟨c,h⟩,rfl⟩ ⟨g,⟨d,j⟩,rfl⟩
    refine ⟨f*g,⟨c*d,(h.and j).mono ?_⟩,map_mul ..⟩
    rintro i ⟨a,b⟩
    simp; gcongr
    exact (norm_nonneg _).trans a
 , mem_or_inv_mem':=by
    intro x
    obtain ⟨f,rfl⟩ : ∃ f,germ f=x:=⟨_,Quotient.out_eq x⟩
    by_cases h : ∀ᶠ i in u, ‖f i‖ ≤ 1
    · exact Or.inl ⟨f,⟨1,h⟩,rfl⟩
    · have g : ∀ᶠ i in u, ¬‖f i‖ ≤ 1:=u.compl_mem_iff_notMem.mpr h
      right
      refine ⟨f⁻¹,⟨1,g.mono ?_⟩,rfl⟩
      intro i hi
      simpa using inv_le_one_of_one_le₀ (not_le.mp hi).le }
lemma bounded.limit {f:ℕ → K} (h:bounded f):
  ∃ r,Tendsto (fun i => ‖f i‖) u (𝓝 r):=by
 obtain ⟨c,h⟩:=h
 obtain ⟨r,_,t⟩:=(isCompact_Icc (a:=0) (b:=c)).ultrafilter_le_nhds'
  (u.map fun i => ‖f i‖) (h.mono fun _ g => ⟨norm_nonneg _,g⟩)
 exact ⟨r,t⟩
lemma bounded_of_limit {f:ℕ → K} {r} (h:Tendsto (fun i => ‖f i‖) u (𝓝 r)):
  bounded f:=
 ⟨r+1,h.eventually (ge_mem_nhds (by linarith))⟩
lemma o_iff (f:ℕ → K):germ f∈O K ↔ bounded f:=by
 refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
 rintro ⟨g,⟨c,h⟩,e⟩
 exact ⟨c,(h.and (Germ.coe_eq.mp e)).mono fun _ p => p.2 ▸ p.1⟩
lemma residue_zero (f:ℕ → K) (h:germ f∈O K)
  (g:germ f=0∨(germ f)⁻¹∉O K):
  Tendsto (fun i => ‖f i‖) u (𝓝 0):=by
 rcases g with e|n
 · refine tendsto_const_nhds.congr' ?_
   filter_upwards [show f =ᶠ[(u:Filter ℕ)] 0 from Germ.coe_eq.mp e] with i hi
   simp [hi]
 obtain ⟨r,t⟩:=((o_iff f).mp h).limit
 by_cases e:r=0
 · rwa [←e]
 exact (n ((o_iff f⁻¹).mpr (bounded_of_limit (r:=r⁻¹) (by simpa using t.inv₀ e)))).elim
structure Lift (K:Type) [NormedField K] where
 L:Type
 [field:NormedField L]
 [closed:IsAlgClosed L]
 emb:K →+* L
 inc:L →+* U K
 diag x:inc (emb x)=diagonal x
 norm (x:L) (f:ℕ → K):germ f=inc x →
  Tendsto (fun i => ‖f i‖) u (𝓝 ‖x‖)
 realize (f:ℕ → K):bounded f → ∃ x:L, ∃ g:ℕ → K,
  germ g=inc x∧Tendsto (fun i => dist (f i) (g i)) u (𝓝 0)
noncomputable instance projection730L199p1:BsdAux.TypeOf (@Lift.field) := @Lift.field
noncomputable instance projection730L199p2:BsdAux.TypeOf (@Lift.closed) := @Lift.closed
lemma lift [IsAlgClosed K]:Nonempty (Lift K):=by
 have:IsAlgClosed (U K):=algClosed
 let B:=(diagonal (K:=K)).fieldRange
 have hb:(B:Set (U K))⊆O K:=by
  rintro _ ⟨x,rfl⟩
  exact (o_iff (fun _ => x)).mpr ⟨_,Eventually.of_forall fun _ => le_rfl⟩
 obtain ⟨F,i,inF,alg,approx⟩:=section_field _ _ hb
 let r (x:F):ℕ → K:=Quotient.out x.val
 have e x:germ (r x)=x.val:=Quotient.out_eq _
 choose v hv using fun x:F => ((o_iff (r x)).mp (by rw [e]; exact inF x.property)).limit
 have t (x:F) f (hf:germ f=x.val):Tendsto (fun i => ‖f i‖) u (𝓝 (v x)):=
  (hv x).congr' ((Germ.coe_eq.mp ((e x).trans hf.symm)).mono fun _ h => congrArg norm h)
 have one:v 1=1:=tendsto_nhds_unique (t 1 1 (map_one _)) (by simp)
 have mul x y:v (x*y)=v x*v y:=tendsto_nhds_unique
  (t (x*y) (r x*r y) (by rw [map_mul,e,e]; rfl)) (by simpa using (hv x).mul (hv y))
 let abs:AbsoluteValue F ℝ:={
    toFun:=v
  , map_mul':=mul
  , nonneg' x:=ge_of_tendsto' (hv x) (fun _ => norm_nonneg _)
  , add_le' x y:=le_of_tendsto_of_tendsto' (t (x+y) (r x+r y) (by rw [map_add,e,e]; rfl))
     ((hv x).add (hv y)) (fun _ => norm_add_le ..)
  , eq_zero' x:=by
     refine ⟨fun z => ?_,by rintro rfl; exact tendsto_nhds_unique (t 0 0 (map_zero _)) (by simp)⟩
     by_contra ne
     have h:=mul x x⁻¹
     simp [ne,one,z] at h }
 let:=abs.toNormedField
 refine ⟨⟨F,diagonal.codRestrict F (fun x => i ⟨_,rfl⟩),F.subtype,fun _ => rfl,t,?_⟩⟩
 intro f hf
 have of':=(o_iff f).mpr hf
 obtain ⟨x,h⟩:=approx _ of'
 refine ⟨x,r x,e x,?_⟩
 simp only [dist_eq_norm]
 refine residue_zero (f-r x) ?_ ?_
 · rw [map_sub,e]; exact sub_mem of' (inF x.property)
 · rw [map_sub,e]; exact h
end BSD.H.Plus
namespace BSD.H.Plus
open Filter Topology
variable {K:Type} [NormedField K]
namespace Lift
variable (A:Lift K)
def rep (x:A.L):ℕ → K:=Quotient.out (A.inc x)
lemma e (x):germ (A.rep x)=A.inc x:=Quotient.out_eq _
lemma norm_emb (x:K) : ‖A.emb x‖ = ‖x‖ :=
 tendsto_nhds_unique (A.norm _ (fun _ => x) (A.diag x).symm) tendsto_const_nhds
lemma td (x y:A.L) {f g:ℕ → K} (hf:germ f=A.inc x) (hg:germ g=A.inc y):
  Tendsto (fun i => dist (f i) (g i)) u (𝓝 (dist x y)):=by
 simp only [dist_eq_norm]; exact A.norm _ (f-g) (by rw [map_sub,hf,hg,map_sub])
lemma ultra [IsUltrametricDist K]:IsUltrametricDist A.L where
 dist_triangle_max x y z:=le_of_tendsto_of_tendsto'
  (A.td _ _ (A.e x) (A.e z)) ((A.td _ _ (A.e x) (A.e y)).max (A.td _ _ (A.e y) (A.e z)))
   (fun _ => IsUltrametricDist.dist_triangle_max ..)
lemma sphere (x:ℕ → A.L) (r:ℕ → ℝ)
  (h : ∀ k n,k≤n → dist (x k) (x n)≤r k):
  ∃ a, ∀ k,dist (x k) a≤r k:=by
 classical
 let z k:=A.rep (x k)
 let ok i n := ∀ k∈Finset.Iic n,dist (z k i) (z n i)≤r k+1/(n+1:ℝ)
 let m i:=Nat.findGreatest (ok i) i
 have P n : ∀ᶠ i in u, n ≤ m i ∧ ok i (m i) := by
  have g : ∀ᶠ i in u,ok i n:=by
   unfold ok
   refine (eventually_all_finset _).mpr (fun k hk => ?_)
   exact (A.td _ _ (A.e (x k)) (A.e (x n))).eventually (ge_mem_nhds
    ((h _ _ (Finset.mem_Iic.mp hk)).trans_lt (lt_add_of_pos_right _ (by positivity))))
  filter_upwards [g,(eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)] with i gi hi
  exact ⟨Nat.le_findGreatest hi gi,Nat.findGreatest_spec hi gi⟩
 let f i:=z (m i) i
 have b k : ∀ᶠ i in u,dist (z k i) (f i)≤r k+1/(m i+1:ℝ):=
  (P k).mono fun _ g => g.2 k (Finset.mem_Iic.mpr g.1)
 have t:Tendsto (fun i => 1/(m i+1:ℝ)) u (𝓝 0):=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp
   (tendsto_atTop.2 (fun k => (P k).mono (fun _ => And.left)))
 have bf:bounded f:=by
  obtain ⟨C,hC⟩:bounded (z 0):=bounded_of_limit (A.norm _ _ (A.e (x 0)))
  refine ⟨C+r 0+1,?_⟩
  filter_upwards [b 0,hC,t.eventually (ge_mem_nhds one_pos)] with i bi ci ti
  change 1/(_+1:ℝ)≤1 at ti
  rw [dist_comm,dist_eq_norm] at bi
  linarith [norm_sub_norm_le (f i) (z 0 i)]
 obtain ⟨a,g,e,d⟩:=A.realize _ bf
 refine ⟨a,fun k => ?_⟩
 have v:=le_of_tendsto_of_tendsto (A.td _ _ (A.e (x k)) e)
  ((t.const_add (r k)).add d) ((b k).mono fun i hi =>
   (dist_triangle (z k i) (f i) (g i)).trans (add_le_add_left hi _))
 simpa using v
lemma complete:CompleteSpace A.L:=Metric.complete_of_cauchySeq_tendsto (by
 intro x hx
 obtain ⟨r,_,h,t⟩:=cauchySeq_iff_le_tendsto_0.mp hx
 obtain ⟨a,ha⟩:=A.sphere x r (fun k n => h k n k le_rfl)
 exact ⟨a,tendsto_iff_dist_tendsto_zero.mpr
  (squeeze_zero (fun _ => dist_nonneg) ha t)⟩)
lemma surj [IsAlgClosed K] (x:K) (hx:1 < ‖x‖)
  {r:ℝ} (hr:0≤r) : ∃ y:A.L, ‖y‖ = r:=by
 rcases hr.eq_or_lt with e|hr
 · exact ⟨0,by simp [←e]⟩
 have near (b:ℝ) (hb:r<b) : ∃ y:K,r ≤ ‖y‖ ∧ ‖y‖ ≤ b:=by
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt ‖x‖ ((one_lt_div hr).mpr hb)
  have np:0<n:=Nat.pos_of_ne_zero (by rintro rfl; simp at hn; linarith)
  obtain ⟨z,rfl⟩:=IsAlgClosed.exists_pow_nat_eq x np
  rw [norm_pow] at hx hn
  have hz:1 < ‖z‖ := lt_of_not_ge (fun g => hx.not_ge
   (pow_le_one₀ (norm_nonneg _) g))
  obtain ⟨m,h,g⟩:=exists_mem_Ico_zpow hr hz
  refine ⟨z^(m+1), ?_⟩
  rw [norm_zpow]
  refine ⟨g.le,?_⟩
  rw [zpow_add_one₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
   ((le_div_iff₀' hr).mp (le_of_not_ge fun q => hn.not_ge
    (pow_le_pow_left₀ (div_nonneg (by linarith) hr.le) q _)))
 choose f lf hf using fun n:ℕ => near (r+1/(n+1:ℝ)) (lt_add_of_pos_right _ (by positivity))
 have t:Tendsto (fun n => ‖f n‖) u (𝓝 r):=Tendsto.mono_left
  (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
   (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add r)
   lf hf) (Ultrafilter.of_le _)
 obtain ⟨a,g,e,d⟩:=A.realize _ (bounded_of_limit t)
 have:=le_of_tendsto_of_tendsto' (t.sub (A.norm a _ e)).abs d
  (fun _ => by rw [dist_eq_norm]; exact abs_norm_sub_norm_le ..)
 exact ⟨a,(sub_eq_zero.mp (abs_nonpos_iff.mp this)).symm⟩
lemma graph_alg [CharZero K] [CompleteSpace K] (p:Nat.Primes)
  (h : ∀ x:ℚ, ‖(x:K)‖ = ‖(x:ℚ_[p])‖):
  Nonempty (NormedAlgebra ℚ_[p] K):=by
 let S:=((Rat.castHom ℚ_[p]).prod (Rat.castHom K)).range
 let R:=S.topologicalClosure
 have:CompleteSpace R:=S.isClosed_topologicalClosure.completeSpace_coe
 let f:=(RingHom.fst _ _).comp R.subtype
 let g:=(RingHom.snd _ _).comp R.subtype
 have e (x:R) : ‖g x‖ = ‖f x‖ := closure_minimal
  (s:=(S:Set (ℚ_[p]×K))) (t:={z | ‖z.2‖ = ‖z.1‖})
  (by rintro _ ⟨x,rfl⟩; exact h x)
  (isClosed_eq (by fun_prop) (by fun_prop)) x.property
 have i:Isometry f:=AddMonoidHomClass.isometry_of_norm f <| by
  intro x; change ‖f x‖ = max ‖f x‖ ‖g x‖; rw [e,max_self]
 have j:Function.Surjective f:=by
  intro y
  refine closure_minimal ?_ i.isClosedEmbedding.isClosed_range (Padic.denseRange_ratCast p y)
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨(x,x),S.le_topologicalClosure ⟨x,rfl⟩⟩,rfl⟩
 let l:=RingEquiv.ofBijective f ⟨i.injective,j⟩
 let:=(g.comp l.symm.toRingHom).toAlgebra
 refine ⟨⟨fun r x => ?_⟩⟩
 change ‖g (l.symm r)*x‖ ≤ _
 rw [norm_mul,e,show f (l.symm r)=r from l.apply_symm_apply _]
include A in
lemma model [IsUltrametricDist K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [IsAlgClosed K] (p:Nat.Primes)
  (h : ∀ x:ℚ, ‖(x:K)‖ = ‖(x:ℚ_[p])‖):
  Nonempty (CPlusModel p):=by
 have:CharZero A.L:=
  ⟨fun m n e => Nat.cast_injective (R:=K) (A.emb.injective (by simpa))⟩
 have:=A.ultra
 have:=A.complete
 obtain ⟨alg⟩:=graph_alg (K:=A.L) p (fun x => by
  rw [←map_ratCast A.emb,A.norm_emb,h])
 let z:=((p.val:ℚ)⁻¹:ℚ)
 have hz:1 < ‖(z:K)‖ := by
  rw [h]
  simpa [z] using (one_lt_inv₀ (norm_pos_iff.mpr (show (p.val:ℚ_[p])≠0 by
   exact_mod_cast p.property.ne_zero))).mpr Padic.norm_p_lt_one
 let:NontriviallyNormedField A.L:=
  { A.field with non_trivial:=⟨A.emb z,by rw [A.norm_emb]; exact hz⟩ }
 refine ⟨⟨A.L,A.surj _ hz,fun x r _ => A.sphere x r, ?_⟩⟩
 have sel (x:A.L) : ∃ f,germ f=A.inc x ∧
   (IsAlgebraic ℚ x → ∀ n,A.emb (f n)=x):=by
  by_cases g:IsAlgebraic ℚ x
  · let:=A.emb.toAlgebra
    have m:x∈algebraicClosure K A.L:=
     mem_algebraicClosure_iff.mpr (g.extendScalars (algebraMap ℚ K).injective)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K A.L),
      IntermediateField.mem_bot] at m
    obtain ⟨y,rfl⟩:=m
    exact ⟨fun _ => y,(A.diag y).symm,fun _ _ => rfl⟩
  · exact ⟨_,A.e x,fun j => (g j).elim⟩
 choose f ef sf using sel
 refine ⟨u,fun n x => A.emb (f x n),sf,?_,?_,?_,?_⟩
 · exact fun n x => (Algebra.IsAlgebraic.isAlgebraic (f x n)).algHom A.emb.toRatAlgHom
 · intro x y
   filter_upwards [Germ.coe_eq.mp (show germ (f (x+y))=germ (f x+f y) by
    rw [map_add,ef,ef,ef,map_add])] with i hi
   rw [hi,Pi.add_apply,map_add]
 · intro x y
   filter_upwards [Germ.coe_eq.mp (show germ (f (x*y))=germ (f x*f y) by
    rw [map_mul,ef,ef,ef,map_mul])] with i hi
   rw [hi,Pi.mul_apply,map_mul]
 · intro x
   simp only [A.norm_emb]
   exact A.norm _ _ (ef x)
end Lift
lemma model (p:Nat.Primes):Nonempty (CPlusModel p):=by
 let E:=algebraicClosure ℚ (PadicAlgCl p)
 have:IsAlgClosure ℚ E:=algebraicClosure.isAlgClosure _ _
 have:IsAlgClosed E:=IsAlgClosure.isAlgClosed ℚ
 obtain ⟨A⟩:=lift (K:=E)
 apply A.model p
 intro x
 change ‖E.val (x:E)‖ = _
 rw [map_ratCast, ←map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p))]
 exact PadicAlgCl.norm_extends ..
end BSD.H.Plus
end CurveBSD
end
section
namespace CurveBSD.BSD.H
lemma cplus_exists (p:Nat.Primes):Nonempty (CPlusModel p):=by
 exact Plus.model p
def CPlus.model (p:Nat.Primes):CPlusModel p:=
 (cplus_exists p).some
abbrev CPlus (p:Nat.Primes):Type:=(CPlus.model p).K
namespace CPlus
lemma exists_norm_eq (p:Nat.Primes) {r:ℝ} (hr:0≤r):
  ∃ x:CPlus p, ‖x‖ = r:=
 (model p).norm_surj hr
variable {F:Type} [Field F] [NumberField F] [Places F]
def base (v:FPlace F):v.Completion →ₐ[ℚ_[v.p]] CPlus v.p:=
 IsAlgClosed.lift
@[simp] lemma norm_base (v:FPlace F) (x:v.Completion):
  ‖base v x‖ = ‖x‖ :=
 norm_eq_of_algHom _ _
def embed (v:FPlace F):F →+* CPlus v.p:=
 (base v).toRingHom.comp (algebraMap F v.Completion)
@[simp] lemma base_algebraMap (v:FPlace F) (x:F):
  base v (algebraMap F v.Completion x)=embed v x:=rfl
lemma norm_embed (v:FPlace F) (x:F):
  ‖embed v x‖ = ‖algebraMap F v.Completion x‖ :=
 norm_base v _
end CurveBSD.BSD.H.CPlus
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
structure Zoom (ι:Type) where
 u:Ultrafilter ι
 t:ι → Temp
 grow:Tendsto (fun i ↦ (t i:ℝ)) u atTop
variable {ι κ K L M N D:Type}
abbrev Zoom.ul (z:Zoom ι):Filter ι:=z.u
def uZoom:Zoom Temp:=⟨uTemp,id,uTemp_real⟩
abbrev Reel (ι K L:Type) [Zero K]:=ι → Factor Point K L
def locs (c:ι → Base):ι → Point:=fun i ↦ (c i).place
@[simp] lemma locs_apply (c:ι → Base) (i:ι):
  locs c i=(c i).place:=rfl
@[simp] lemma locs_zero:locs (0:ι → Base)=0:=rfl
namespace Reel
variable [CommMonoidWithZero K]
def cash (a:ι → ℝ):Reel ι K L:=fun i ↦ Factor.cash (a i)
def record (c:ι → Point) (s:L → D):Reel ι K L:=fun i ↦ Factor.record (c i) s
def pull (f:M → L):Reel ι K L →* Reel ι K M where
 toFun F:=fun i ↦ Factor.pull f (F i)
 map_one':=funext fun _ ↦ map_one _
 map_mul' _ _:=funext fun _ ↦ map_mul _ _ _
def map (g:ι → Point → Point):Reel ι K L →* Reel ι K L where
 toFun F:=fun i ↦ Factor.map (g i) (F i)
 map_one':=funext fun _ ↦ map_one _
 map_mul' _ _:=funext fun _ ↦ map_mul _ _ _
def reindex (r:κ → ι):Reel ι K L →* Reel κ K L where
 toFun F:=fun i ↦ F (r i)
 map_one':=rfl
 map_mul' _ _:=rfl
def shift (d:ι → Base):Reel ι K L →* Reel ι K L:=
 map fun i ↦ Space.map (· + d i)
variable (F:Reel ι K L) (f:M → L) (g:ι → Point → Point) (d:ι → Base)
 (a:ι → ℝ) (x:ι → Point) (s:L → D) (r:κ → ι) (i:ι)
@[simp] lemma cash_apply:
  (cash a:Reel ι K L) i=Factor.cash (a i):=rfl
@[simp] lemma record_apply:
  (record x s:Reel ι K L) i=Factor.record (x i) s:=rfl
@[simp] lemma pull_apply:pull f F i=Factor.pull f (F i):=rfl
@[simp] lemma map_apply:map g F i=Factor.map (g i) (F i):=rfl
@[simp] lemma shift_apply:
  shift d F i=Factor.map (Space.map (· + d i)) (F i):=rfl
@[simp] lemma reindex_apply (j):reindex r F j=F (r j):=rfl
@[simp] lemma cash_zero:(cash 0:Reel ι K L)=1:=by ext; simp
lemma cash_add (b):(cash (a+b):Reel ι K L)=cash a*cash b:=by
 ext; simp [Factor.cash_add]
@[simp] lemma record_const (v:D):
  (record x (fun _ ↦ v):Reel ι K L)=1:=by ext; simp
lemma record_congr {D':Type} {s:L → D} {t:L → D'}
  (h : ∀ l m,s l=s m ↔ t l=t m):
  (record x s:Reel ι K L)=record x t:=
 funext fun _ ↦ Factor.record_congr _ h
@[simp] lemma pull_cash:pull f (cash a:Reel ι K L)=cash a:=by ext; simp
@[simp] lemma pull_record:
  pull f (record x s:Reel ι K L)=record x (fun m ↦ s (f m)):=by ext; simp
@[simp] lemma map_cash:map g (cash a:Reel ι K L)=cash a:=by ext; simp
@[simp] lemma map_record:
  map g (record x s:Reel ι K L)=record (fun i ↦ g i (x i)) s:=by ext; simp
@[simp] lemma shift_cash:shift d (cash a:Reel ι K L)=cash a:=by ext; simp
@[simp] lemma shift_record_locs (c):
  shift d (record (locs c) s:Reel ι K L)=record (locs (c+d)) s:=by ext; simp
@[simp] lemma shift_record_zero:
  shift d (record 0 s:Reel ι K L)=record (locs d) s:=by
 simpa using shift_record_locs (K:=K) d s 0
@[simp] lemma pull_id:pull id F=F:=by ext; simp
@[simp] lemma map_id:map (fun _ ↦ id) F=F:=by ext; simp
@[simp] lemma shift_zero:shift 0 F=F:=by
 ext; simp only [shift_apply,Pi.zero_apply,add_zero]
 exact Factor.map_id _
@[simp] lemma pull_pull (f':N → M):
  pull f' (pull f F)=pull (fun n ↦ f (f' n)) F:=by ext; simp
@[simp] lemma map_map (g':ι → Point → Point):
  map g' (map g F)=map (fun i x ↦ g' i (g i x)) F:=by ext; simp
lemma pull_map:pull f (map g F)=map g (pull f F):=by
 ext; simp [Factor.pull_map]
lemma pull_shift:pull f (shift d F)=shift d (pull f F):=pull_map ..
@[simp] lemma shift_shift (e):shift e (shift d F)=shift (d+e) F:=by
 ext
 simp
 congr 2
 funext x; apply Space.ext <;> simp [add_assoc]
@[simp] lemma reindex_cash:
  reindex r (cash a:Reel ι K L)=cash (fun j ↦ a (r j)):=rfl
@[simp] lemma reindex_record:
  reindex r (record x s:Reel ι K L)=record (fun j ↦ x (r j)) s:=rfl
@[simp] lemma reindex_pull:
  reindex r (pull f F)=pull f (reindex r F):=rfl
@[simp] lemma reindex_map:
  reindex r (map g F)=map (fun j ↦ g (r j)) (reindex r F):=rfl
@[simp] lemma reindex_shift:
  reindex r (shift d F)=shift (fun j ↦ d (r j)) (reindex r F):=rfl
def attach (c:ι → Base) (s:M → L):Reel ι K L →* Reel ι K M:=
 (shift c).comp (pull s)
lemma attach_def:attach d f F=shift d (pull f F):=rfl
@[simp] lemma attach_apply:
  attach d f F i=Factor.map (Space.map (· + d i)) (Factor.pull f (F i)):=rfl
@[simp] lemma attach_zero:attach 0 f F=pull f F:=by simp [attach_def]
@[simp] lemma attach_id:attach d id F=shift d F:=by simp [attach_def]
@[simp] lemma shift_attach (c):
  shift d (attach c f F)=attach (c+d) f F:=by simp [attach_def]
@[simp] lemma pull_attach (f':N → M):
  pull f' (attach d f F)=attach d (fun n ↦ f (f' n)) F:=by
 simp [attach_def,pull_shift]
@[simp] lemma attach_attach (c) (f':N → M):
  attach d f' (attach c f F)=attach (c+d) (fun n ↦ f (f' n)) F:=by
 simp [attach_def,pull_shift]
@[simp] lemma attach_record_locs (c):
  attach d f (record (locs c) s:Reel ι K L) =
  record (locs (c+d)) (fun m ↦ s (f m)):=by simp [attach_def]
@[simp] lemma attach_record_zero:
  attach d f (record 0 s:Reel ι K L) =
  record (locs d) (fun m ↦ s (f m)):=by simp [attach_def]
@[simp] lemma reindex_attach:
  reindex r (attach d f F)=attach (fun j ↦ d (r j)) f (reindex r F):=rfl
end Reel
namespace Zoom
variable [CommMonoidWithZero K]
def Holds (z:Zoom ι) (F:Reel ι K L) (x:ι → Point) {D:Sort*} (s:L → D):Prop:=
 ∀ᶠ i in z.ul,(F i).Holds (x i) s
variable {z:Zoom ι} {F G:Reel ι K L} {x:ι → Point}
 {A B:Sort*} {s:L → A} {c:ι → Base}
lemma Holds.of (h:z.Holds F x s) {t:L → B}
  (ht : ∀ l m,s l=s m → t l=t m):z.Holds F x t:=
 h.mono fun _ H _ _ r ↦ ht _ _ (H r)
lemma Holds.comp (h:z.Holds F x s) (f:A → B):
  z.Holds F x (fun l ↦ f (s l)):=
 h.of fun _ _ ↦ congrArg f
lemma Holds.of_dvd (h:z.Holds F x s)
  (dvd : ∀ᶠ i in z.ul,F i∣G i):z.Holds G x s:=
 (h.and dvd).mono fun _ p ↦ p.1.dvd p.2
lemma Holds.mul (h:z.Holds F x s) (G:Reel ι K L):z.Holds (F*G) x s:=
 h.of_dvd (.of_forall fun _ ↦ dvd_mul_right _ _)
lemma Holds.mul_left (h:z.Holds F x s) (G:Reel ι K L):z.Holds (G*F) x s:=by
 rw [mul_comm]; exact h.mul G
lemma Holds.dvd (h:z.Holds F x s) (dvd:F∣G):z.Holds G x s:=by
 rcases dvd with ⟨_,rfl⟩; exact h.mul _
lemma Holds.pull (h:z.Holds F x s) (f:M → L):
  z.Holds (Reel.pull f F) x (fun m ↦ s (f m)):=
 h.mono fun _ H ↦ H.pull _
lemma Holds.map (h:z.Holds F x s) (g:ι → Point → Point):
  z.Holds (Reel.map g F) (fun i ↦ g i (x i)) s:=
 h.mono fun _ H ↦ H.map _
lemma Holds.shift (h:z.Holds F (locs c) s) (d):
  z.Holds (Reel.shift d F) (locs (c+d)) s:=
 h.map _
lemma Holds.attach (h:z.Holds F (locs c) s) (d) (f:M → L):
  z.Holds (Reel.attach d f F) (locs (c+d)) (fun m ↦ s (f m)):=
 (h.pull f).shift _
lemma holds_record (z:Zoom ι) (x) (s:L → D):
  z.Holds (Reel.record x s:Reel ι K L) x s:=
 .of_forall fun _ ↦ Factor.holds_record ..
lemma Holds.mul_record {s:L → D} (h:z.Holds F x s):
  F*Reel.record x s =ᶠ[z.ul] F:=
 h.mono fun _ H ↦ H.mul_record
def On (z:Zoom ι) (F:Reel ι K L) (S:Set Point):Prop:=
 ∀ᶠ i in z.ul,(F i).On S
def Interp (z:Zoom ι) (t:ℝ) (F G H:Reel ι K L):Prop:=
 ∀ᶠ i in z.ul,Factor.Interp t (F i) (G i) (H i)
variable {t:ℝ} {H:Reel ι K L}
lemma Interp.refl (z:Zoom ι) (t:ℝ) (F:Reel ι K L):z.Interp t F F F:=
 .of_forall fun _ ↦ .refl ..
lemma Interp.mul (h:z.Interp t F G H) {F' G' H'} (h':z.Interp t F' G' H'):
  z.Interp t (F*F') (G*G') (H*H'):=
 (h.and h').mono fun _ p ↦ p.1.mul p.2
lemma Interp.record {x y w} (h : ∀ᶠ i in z.ul,Step t (x i) (y i) (w i)) (s:L → D):
  z.Interp t (Reel.record x s:Reel ι K L) (Reel.record y s) (Reel.record w s):=
 h.mono fun _ H ↦ .record H s
end Zoom
end BSD.H
namespace BSD.H
variable {P Q K I L:Type} {t:ℝ}
namespace Step
lemma isometry [PseudoMetricSpace P] [PseudoMetricSpace Q] {x y z:P}
  (h:Step t x y z) {f:P → Q} (hf:Isometry f):
  Step t (f x) (f y) (f z):=by
 simpa only [Step,hf.dist_eq] using h
lemma affine [SeminormedAddCommGroup P] [NormedSpace ℝ P]
  (ht:t∈Set.Icc (0:ℝ) 1) {x y z:P} (hz:z=(1-t)•x+t•y):
  Step t x y z:=by
 have a:x-z=t•(x-y):=by rw [hz]; module
 have b:y-z=(1-t)•(y-x):=by rw [hz]; module
 simp only [Step,dist_eq_norm,a,b,norm_smul,norm_sub_rev y x,
  Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2),and_self]
def defect [PseudoMetricSpace P] (t:ℝ) (x y z:P):ℝ:=
 (1-t)*dist x z^2+t*dist y z^2-t*(1-t)*dist x y^2
lemma defect_zero [PseudoMetricSpace P] {x y z:P} (h:Step t x y z):
  defect t x y z=0:=by
 unfold defect; rw [h.1,h.2]; ring
section
variable [PseudoMetricSpace P]
lemma defect_ge (ht:t∈Set.Icc (0:ℝ) 1) (x y z:P):
  (dist x z-t*dist x y)^2*(1-t) +
   (dist y z-(1-t)*dist x y)^2*t≤defect t x y z:=by
 unfold defect
 have h:0≤dist x z+dist y z-dist x y:=
  sub_nonneg.mpr (dist_triangle_right x y z)
 have a:=mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  (mul_nonneg h (dist_nonneg (x:=x) (y:=y)))
 linarith
lemma defect_nonneg (ht:t∈Set.Icc (0:ℝ) 1) (x y z:P):
  0≤defect t x y z:=
 (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2))
  (mul_nonneg (sq_nonneg _) ht.1)).trans (defect_ge ht x y z)
end
section
variable [NormedAddCommGroup P] [InnerProductSpace ℝ P]
lemma defect_eq (t:ℝ) (x y z:P):
  defect t x y z=dist ((1-t)•x+t•y) z^2:=by
 simp only [defect,dist_eq_norm, ← real_inner_self_eq_norm_sq,
  inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
  real_inner_smul_left,real_inner_smul_right,real_inner_comm y x,
  real_inner_comm z x,real_inner_comm z y]
 ring
lemma eq {x y z:P} (h:Step t x y z):
  z=(1-t)•x+t•y:=
 (dist_eq_zero.mp (sq_eq_zero_iff.mp ((defect_eq ..).symm.trans h.defect_zero))).symm
end
lemma dist_sq [PseudoMetricSpace P] [PseudoMetricSpace Q] (x y:WithLp 2 (P×Q)):
  dist x y^2=dist x.fst y.fst^2+dist x.snd y.snd^2:=by
 rw [WithLp.prod_dist_eq_add (by norm_num)]
 norm_num [←Real.sqrt_eq_rpow]
 exact Real.sq_sqrt (by positivity)
lemma of_defect [MetricSpace P] (ht:t∈Set.Icc (0:ℝ) 1)
  {x y z:P} (e:defect t x y z=0):Step t x y z:=by
 rcases ht.1.eq_or_lt with rfl | t₀
 · simp [defect] at e
   simp [Step,e,dist_comm y z]
 rcases ht.2.eq_or_lt with rfl | t₁
 · simp [defect] at e
   simp [Step,e]
 have o:=sub_pos.mpr t₁
 have d:=defect_ge ht x y z
 rw [e] at d
 obtain ⟨a,b⟩:=(add_eq_zero_iff_of_nonneg (mul_nonneg (sq_nonneg _) o.le) (by positivity)).mp
  (d.antisymm (add_nonneg (mul_nonneg (sq_nonneg _) o.le) (by positivity)))
 simpa [Step,mul_eq_zero,o.ne',t₀.ne',sub_eq_zero] using And.intro a b
lemma prod [MetricSpace P] [MetricSpace Q] (ht:t∈Set.Icc (0:ℝ) 1)
  {x y z:WithLp 2 (P×Q)}:
  Step t x y z ↔ Step t x.fst y.fst z.fst∧Step t x.snd y.snd z.snd:=by
 have add:defect t x y z=defect t x.fst y.fst z.fst+defect t x.snd y.snd z.snd:=by
  simp only [defect,dist_sq]
  ring
 constructor
 · intro h
   obtain ⟨a,b⟩:=(add_eq_zero_iff_of_nonneg
    (defect_nonneg ht ..) (defect_nonneg ht ..)).mp (add.symm.trans h.defect_zero)
   exact ⟨of_defect ht a,of_defect ht b⟩
 · rintro ⟨a,b⟩
   apply of_defect ht
   rw [add,a.defect_zero,b.defect_zero,add_zero]
lemma shift {x y z:Point} (h:Step t x y z) (ht:t∈Set.Icc (0:ℝ) 1)
  {a b c:Base} (e:c=(1-t)•a+t•b):
  Step t (Space.map (· + a) x) (Space.map (· + b) y) (Space.map (· + c) z):=by
 obtain ⟨f,s⟩:=(prod ht).mp h
 refine (prod ht).mpr ⟨affine ht ?_,s⟩
 simp [f.eq,e,smul_add]
 abel
end Step
variable [PseudoMetricSpace P] [PseudoMetricSpace Q]
lemma Layout.Interp.relocate {X Y Z:Layout P I} (h:Interp t X Y Z)
  {f g k:P → Q} (e : ∀ x y z,Step t x y z → Step t (f x) (g y) (k z)):
  Interp t (X.map f) (Y.map g) (Z.map k):=by
 obtain ⟨⟨H,a,b,c,x,y,z⟩,eq⟩:=h
 let r:Ride P t → Ride Q t:=
  fun p ↦ ⟨_,_,_,e _ _ _ p.step⟩
 refine ⟨⟨H.map r, ?_, ?_, ?_,x.map r,y.map r,z.map r⟩,eq⟩
 all_goals simp only [map_fmt,a,b,c,Format.map_map,r]
variable [CommMonoidWithZero K]
namespace Factor
lemma Interp.relocate {X Y Z:Factor P K L} (h:Interp t X Y Z)
  {f g k:P → Q} (e : ∀ x y z,Step t x y z → Step t (f x) (g y) (k z)):
  Interp t (Factor.map f X) (Factor.map g Y) (Factor.map k Z):=by
 obtain ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩:=h
 exact .of (h.relocate e) _
lemma Interp.isometry {X Y Z:Factor P K L} (h:Interp t X Y Z)
  {f:P → Q} (e:Isometry f):
  Interp t (Factor.map f X) (Factor.map f Y) (Factor.map f Z):=
 h.relocate fun _ _ _ s ↦ s.isometry e
lemma Interp.shift {X Y Z:Factor Point K L} (h:Interp t X Y Z)
  (ht:t∈Set.Icc (0:ℝ) 1) {a b c:Base} (e:c=(1-t)•a+t•b):
  Interp t (Factor.map (Space.map (· + a)) X)
   (Factor.map (Space.map (· + b)) Y) (Factor.map (Space.map (· + c)) Z):=
 h.relocate fun _ _ _ s ↦ s.shift ht e
end Factor
namespace Zoom.Interp
variable {ι M:Type} {z:Zoom ι} {F G H:Reel ι K L}
lemma shift (h:z.Interp t F G H) (ht:t∈Set.Icc (0:ℝ) 1)
  {a b c:ι → Base} (e : ∀ᶠ i in z.ul,c i=(1-t)•a i+t•b i):
  z.Interp t (Reel.shift a F) (Reel.shift b G) (Reel.shift c H):=
 (h.and e).mono fun _ p ↦ p.1.shift ht p.2
end Zoom.Interp
end BSD.H
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
open MeasureTheory
open scoped RealInnerProductSpace
inductive IsCell:Set Plane → Prop
| univ:IsCell Set.univ
| inter_cut {s:Set Plane} (hs:IsCell s) (x:Plane) {b:ℝ} (hb:b≠0):
   IsCell (s∩{q | ⟪x,q⟫<b})
namespace IsCell
lemma cut (x:Plane) {b:ℝ} (hb:b≠0):IsCell {q | ⟪x,q⟫<b}:=by
 simpa using univ.inter_cut x hb
lemma inter {s t:Set Plane} (hs:IsCell s) (ht:IsCell t):IsCell (s∩t):=by
 induction ht with
 | univ => simpa using hs
 | inter_cut _ x hb ih => rw [← Set.inter_assoc]; exact ih.inter_cut x hb
lemma empty:IsCell ∅ := by
 simpa [not_lt_of_ge (zero_le_one' ℝ)] using cut 0 (b := -1) (by norm_num)
end IsCell
structure Cell where
 carrier:Set Plane
 spec:IsCell carrier
namespace Cell
instance:SetLike Cell Plane where
 coe:=carrier
 coe_injective:=by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl
instance:PartialOrder Cell := .lift _ SetLike.coe_injective
instance:IsConcreteLE Cell Plane:=⟨Iff.rfl⟩
instance:SemilatticeInf Cell where
 inf U V:=⟨_,U.spec.inter V.spec⟩
 inf_le_left _ _:=Set.inter_subset_left
 inf_le_right _ _:=Set.inter_subset_right
 le_inf _ _ _:=Set.subset_inter
instance:BoundedOrder Cell where
 top:=⟨_, .univ⟩
 bot:=⟨_, .empty⟩
 le_top _:=Set.subset_univ _
 bot_le _:=Set.empty_subset _
instance:Inhabited Cell:=⟨⊤⟩
lemma ext {U V:Cell} (h : ∀ q,q∈U ↔ q∈V):U=V:=SetLike.ext h
@[simp] lemma coe_top:(↑(⊤:Cell):Set Plane)=Set.univ:=rfl
@[simp] lemma coe_bot:(↑(⊥:Cell):Set Plane) = ∅ := rfl
@[simp] lemma coe_inf (U V:Cell):
  (↑(U⊓V):Set Plane) = ↑U ∩ ↑V:=rfl
variable {U V:Cell} {q x:Plane} {b:ℝ}
@[simp] lemma mem_top (q:Plane):q∈(⊤:Cell):=trivial
@[simp] lemma notMem_bot (q:Plane):q∉(⊥:Cell):=not_false
@[simp] lemma mem_inf:q∈U⊓V ↔ q∈U∧q∈V:=Iff.rfl
def cut (x:Plane) (b:ℝ):Cell:=if hb:b≠0 then ⟨_, .cut x hb⟩ else ⊤
@[simp] lemma cut_zero (x:Plane):cut x 0=⊤:=by simp [cut]
lemma mem_cut (hb:b≠0):q∈cut x b ↔ ⟪x,q⟫<b:=by
 rw [cut,dite_eq_left hb]; exact Iff.rfl
lemma coe_cut (hb:b≠0):(↑(cut x b):Set Plane)={q | ⟪x,q⟫<b}:=by
 ext; exact mem_cut hb
lemma induction_on (U:Cell) {P:Cell → Prop} (top:P ⊤)
  (inf_cut : ∀ (U:Cell) (x:Plane) (b:ℝ) (_:b≠0),P U → P (U⊓cut x b)):P U:=by
 obtain ⟨s,hs⟩:=U
 induction hs with
 | univ => exact top
 | @inter_cut s hs x b hb ih =>
   specialize inf_cut ⟨s,hs⟩ x b hb ih
   rw [cut,dite_eq_left hb] at inf_cut
   exact inf_cut
lemma convex (U:Cell):Convex ℝ (U:Set Plane):=by
 induction U using Cell.induction_on with
 | top => exact convex_univ
 | inf_cut U x b hb ih =>
   rw [coe_inf,coe_cut hb]
   exact ih.inter (convex_halfSpace_lt (innerSL ℝ x).isLinear _)
lemma isOpen (U:Cell):IsOpen (U:Set Plane):=by
 induction U using Cell.induction_on with
 | top => exact isOpen_univ
 | inf_cut U x b hb ih =>
   rw [coe_inf,coe_cut hb]
   exact ih.inter (isOpen_lt (innerSL ℝ x).continuous continuous_const)
lemma measurableSet (U:Cell):MeasurableSet (U:Set Plane):=U.isOpen.measurableSet
lemma exists_mem (h:U≠⊥) : ∃ q,q∈U:=by
 by_contra! H
 exact h (Cell.ext (by simp [H]))
lemma away_cut (h:0∉U) : ∃ x:Plane, ∃ b<0,U≤cut x b:=by
 induction U using induction_on with
 | top => exact False.elim (h trivial)
 | inf_cut U x b hb ih =>
   rcases lt_or_gt_of_ne hb with hneg | hpos
   · exact ⟨_,_,hneg,inf_le_right⟩
   · obtain ⟨y,d,hd,hy⟩:=ih (by
      intro hz
      exact h ⟨hz,(mem_cut hb).mpr (by simpa using hpos)⟩)
     exact ⟨y,d,hd,le_trans inf_le_left hy⟩
lemma eventually_notMem (h:0∉U) : ∀ᶠ q in 𝓝 (0:Plane),q∉U:=by
 obtain ⟨x,b,hb,hU⟩:=away_cut h
 have : ∀ᶠ q in 𝓝 (0:Plane),b<⟪x,q⟫:=
  (isOpen_lt continuous_const (innerSL ℝ x).continuous).mem_nhds
   (show b<⟪x,(0:Plane)⟫ from by simpa using hb)
 filter_upwards [this] with q hq hmem
 exact hq.not_gt ((mem_cut hb.ne).mp (hU hmem))
lemma pull_smul (u:ℝ) (U:Cell):IsCell {q:Plane | u•q∈U}:=by
 induction U using induction_on with
 | top => exact IsCell.univ
 | inf_cut U x b hb ih =>
   simpa [mem_cut hb,Set.inter_def,real_inner_smul_left,real_inner_smul_right]
    using ih.inter_cut (u•x) hb
def dilate (U:Cell) (t:ℝ):Cell:=⟨_,pull_smul t⁻¹ U⟩
variable {t:ℝ}
lemma mem_dilate:q∈U.dilate t ↔ t⁻¹•q∈U:=Iff.rfl
lemma smul_mem_dilate (ht:t≠0):t•q∈U.dilate t ↔ q∈U:=by
 rw [mem_dilate,inv_smul_smul₀ ht]
@[simp] lemma zero_mem_dilate:(0:Plane)∈U.dilate t ↔ 0∈U:=by simp [mem_dilate]
open scoped Pointwise in
lemma coe_dilate (ht:t≠0):
  (↑(U.dilate t):Set Plane)=t•(U:Set Plane):=by
 ext
 rw [SetLike.mem_coe,mem_dilate,Set.mem_smul_set_iff_inv_smul_mem₀ ht]
 exact Iff.rfl
lemma dilate_mono (h:U≤V) (t:ℝ):U.dilate t≤V.dilate t:=
 fun _ hx ↦ h hx
@[simp] lemma dilate_one (U:Cell):U.dilate 1=U:=by apply Cell.ext; intro q; simp [mem_dilate]
lemma dilate_mul (U:Cell) (s t:ℝ):U.dilate (s*t)=(U.dilate t).dilate s:=by
 apply Cell.ext; intro q; simp [mem_dilate,smul_smul]
@[simp] lemma dilate_top (t:ℝ):(⊤:Cell).dilate t=⊤:=rfl
@[simp] lemma dilate_bot (t:ℝ):(⊥:Cell).dilate t=⊥:=rfl
lemma dilate_inf (U V:Cell) (t:ℝ):
  (U⊓V).dilate t=U.dilate t⊓V.dilate t:=rfl
lemma dilate_cut (ht:0<t) (x:Plane) (b:ℝ):
  (cut x b).dilate t=cut x (t*b):=by
 by_cases hb:b=0
 · simp [hb]
 apply Cell.ext; intro q
 rw [mem_dilate,mem_cut hb,mem_cut (mul_ne_zero ht.ne' hb),
   real_inner_smul_right,inv_mul_lt_iff₀ ht]
def slab (x:Plane) (a b:ℝ):Cell:=cut (-x) (-a)⊓cut x b
lemma mem_slab {a:ℝ} (ha:a≠0) (hb:b≠0):
  q∈slab x a b ↔ a<⟪x,q⟫∧⟪x,q⟫<b:=by
 rw [slab,mem_inf,mem_cut (neg_ne_zero.mpr ha),mem_cut hb,inner_neg_left,neg_lt_neg_iff]
lemma dilate_slab (ht:0<t) (x:Plane) (a b:ℝ):
  (slab x a b).dilate t=slab x (t*a) (t*b):=by
 rw [slab,dilate_inf,dilate_cut ht,dilate_cut ht,mul_neg]; rfl
def band (e:Axis) (a b:ℝ):Cell:=slab (Base.plane e) a b
lemma mem_band {e:Axis} {a:ℝ} (ha:a≠0) (hb:b≠0):
  q∈band e a b ↔ a<horizontal e q∧horizontal e q<b:=mem_slab ha hb
lemma dilate_band (ht:0<t) (e:Axis) (a b:ℝ):
  (band e a b).dilate t=band e (t*a) (t*b):=dilate_slab ht _ _ _
@[simp] lemma mem_finset_inf {ι:Type*} (s:Finset ι) (f:ι → Cell):
  q∈s.inf f ↔ ∀ i∈s,q∈f i:=by
 classical
 induction s using Finset.induction_on <;> simp_all
lemma disjoint_iff:Disjoint U V ↔ ∀ ⦃q:Plane⦄,q∈U → q∉V:=by
 rw [disjoint_iff_inf_le]
 constructor
 · intro h q hx hy; exact h ⟨hx,hy⟩
 · intro h q hq; exact False.elim (h hq.1 hq.2)
lemma disjoint_coe:Disjoint (U:Set Plane) (V:Set Plane) ↔ Disjoint U V:=
 Set.disjoint_left.trans disjoint_iff.symm
lemma disjoint_dilate (h:Disjoint U V) (t:ℝ):
  Disjoint (U.dilate t) (V.dilate t):=
 disjoint_iff.mpr fun _ hu hv => disjoint_iff.mp h (mem_dilate.mp hu) (mem_dilate.mp hv)
lemma disjoint_cut (x:Plane) (hb:b≠0):
  Disjoint (cut x b) (cut (-x) (-b)):=by
 rw [disjoint_iff]
 simp [mem_cut hb,mem_cut (neg_ne_zero.mpr hb),inner_neg_left]
 intros
 linarith
lemma ae_cut (x:Plane) (hb:b≠0):
  ∀ᵐ q ∂volume,⟪x,q⟫≠b:=by
 let H:AffineSubspace ℝ Plane:=⟨{q | ⟪x,q⟫=b},by
  simp +contextual [-WithLp.prod_inner_apply,inner_add_right,inner_sub_right,real_inner_smul_right]⟩
 have htop:H≠⊤:=by
  intro h
  have:(0:Plane)∈H:=h ▸ AffineSubspace.mem_top _ _ _
  exact hb ((inner_zero_right x).symm.trans this).symm
 rw [ae_iff]
 simp only [not_not]
 exact volume.addHaar_affineSubspace H htop
lemma ae_mem_cut_or (x:Plane) (hb:b≠0):
  ∀ᵐ q ∂volume,q∈cut x b∨q∈cut (-x) (-b):=by
 filter_upwards [ae_cut x hb] with q h
 rw [mem_cut hb,mem_cut (neg_ne_zero.mpr hb),inner_neg_left,neg_lt_neg_iff]
 exact lt_or_gt_of_ne h
end Cell
def Band.cell (I:Band) (e:Axis):Cell := .band e I.a I.b
lemma Band.mem_cell {I:Band} {e:Axis} {q:Plane}:
  q∈I.cell e ↔ I.a<horizontal e q∧horizontal e q<I.b:=
 Cell.mem_band I.pos.ne' I.pos_b.ne'
@[simp] lemma Band.zero_notMem_cell (I:Band) (e:Axis):0∉I.cell e:=by
 rw [Band.mem_cell,map_zero]
 exact fun h ↦ I.pos.not_gt h.1
structure Tiling {ι:Type*} (S:Cell) (s:Finset ι) (U:ι → Cell):Prop where
 le : ∀ {i},i∈s → U i≤S
 disjoint:Set.Pairwise (s:Set ι) (fun i j ↦ Disjoint (U i) (U j))
 cover : ∀ᵐ q ∂volume,q∈S → ∃ i∈s,q∈U i
abbrev Tiles (S:Cell) (a:Finset Cell):=Tiling S a id
namespace Tiling
variable {ι κ:Type*} {S T:Cell} {s:Finset ι} {U:ι → Cell}
lemma exists_mem_zero (h:Tiling S s U) (h0:0∈S) : ∃ i∈s,0∈U i:=by
 contrapose! h0
 have hz : ∀ᶠ q:Plane in 𝓝 0, ∀ i∈s,q∉U i:=
  (eventually_all_finset _).mpr fun i hi ↦ Cell.eventually_notMem (h0 i hi)
 intro hS
 apply (volume.measure_pos_of_mem_nhds (inter_mem (S.isOpen.mem_nhds hS) hz)).ne'
 suffices ∀ᵐ q ∂volume, ¬(q∈S ∧ ∀ i∈s,q∉U i) by
  simpa only [ae_iff,not_not] using! this
 filter_upwards [h.cover] with q hq hq'
 obtain ⟨i,hi,hm⟩:=hq hq'.1
 exact hq'.2 i hi hm
lemma inter (h:Tiling S s U) (T:Cell):
  Tiling (S⊓T) s (fun i ↦ U i⊓T) where
 le hi:=inf_le_inf_right _ (h.le hi)
 disjoint _ hi _ hj ne:=(h.disjoint hi hj ne).mono inf_le_left inf_le_left
 cover:=by
  filter_upwards [h.cover] with q hq hqq
  obtain ⟨i,hi,hm⟩:=hq hqq.1
  exact ⟨i,hi,hm,hqq.2⟩
lemma dilate (h:Tiling S s U) (t:ℝ):
  Tiling (S.dilate t) s (fun i ↦ (U i).dilate t) where
 le hi:=Cell.dilate_mono (h.le hi) t
 disjoint _ hi _ hj ne:=Cell.disjoint_dilate (h.disjoint hi hj ne) t
 cover:=by
  by_cases ht:t=0
  · simp only [Cell.mem_dilate,ht,inv_zero,zero_smul]
    exact Eventually.of_forall fun _ ↦ h.exists_mem_zero
  · exact (volume.quasiMeasurePreserving_smul (inv_ne_zero ht)).ae h.cover
lemma pair {t:Finset κ} {V:κ → Cell}
  (h:Tiling S s U) (k:Tiling T t V):
  Tiling (S⊓T) (s ×ˢ t) (fun p ↦ U p.1⊓V p.2) where
 le hi:=inf_le_inf (h.le (Finset.mem_product.mp hi).1) (k.le (Finset.mem_product.mp hi).2)
 disjoint:=by
  rintro ⟨i,j⟩ h1 ⟨i',j'⟩ h2 ne
  rw [Finset.mem_coe,Finset.mem_product] at h1 h2
  by_cases e:i=i'
  · exact (k.disjoint h1.2 h2.2 (fun f ↦ ne (Prod.ext e f))).mono inf_le_right inf_le_right
  · exact (h.disjoint h1.1 h2.1 e).mono inf_le_left inf_le_left
 cover:=by
  filter_upwards [h.cover,k.cover] with q hq kq hq'
  obtain ⟨i,hi,hu⟩:=hq hq'.1
  obtain ⟨j,hj,hv⟩:=kq hq'.2
  exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,hu,hv⟩
lemma tiles [DecidableEq Cell] (h:Tiling S s U):Tiles S (s.image U) where
 le hi':=by obtain ⟨_,hi,rfl⟩:=Finset.mem_image.mp hi'; exact h.le hi
 disjoint _ hi' _ hj' ne:=by
  obtain ⟨_,hi,rfl⟩:=Finset.mem_image.mp hi'
  obtain ⟨_,hj,rfl⟩:=Finset.mem_image.mp hj'
  exact h.disjoint hi hj (fun e ↦ ne (congrArg U e))
 cover:=by
  filter_upwards [h.cover] with q hq hs
  obtain ⟨_,hi,hm⟩:=hq hs
  exact ⟨_,Finset.mem_image_of_mem U hi,hm⟩
lemma cut (x:Plane) {b:ℝ} (hb:b≠0):
  Tiling ⊤ Finset.univ (fun j:Bool ↦ cond j (Cell.cut x b) (Cell.cut (-x) (-b))) where
 le _:=le_top
 disjoint:=by
  rintro (_|_) _ (_|_) _ hn
  · exact (hn rfl).elim
  · exact (Cell.disjoint_cut x hb).symm
  · exact Cell.disjoint_cut x hb
  · exact (hn rfl).elim
 cover:=by
  filter_upwards [Cell.ae_mem_cut_or x hb] with q h _
  rcases h with h|h
  · exact ⟨true,Finset.mem_univ _,h⟩
  · exact ⟨false,Finset.mem_univ _,h⟩
end Tiling
lemma tiles_singleton (S:Cell):Tiles S {S} where
 le h:=le_of_eq (Finset.mem_singleton.mp h)
 disjoint _ hi _ hj ne:=(ne ((Finset.mem_singleton.mp hi).trans
  (Finset.mem_singleton.mp hj).symm)).elim
 cover:=Eventually.of_forall fun _ h => ⟨S,Finset.mem_singleton_self _,h⟩
lemma Cell.exists_tiles_mem (U:Cell) : ∃ a,Tiles ⊤ a∧U∈a:=by
 classical
 induction U using Cell.induction_on with
 | top => exact ⟨_,tiles_singleton _,Finset.mem_singleton_self _⟩
 | inf_cut U x b hb ih =>
   obtain ⟨a,ha,hu⟩:=ih
   have h:=ha.pair (Tiling.cut x hb)
   rw [inf_top_eq] at h
   exact ⟨_,h.tiles,Finset.mem_image_of_mem _ (show (U,true)∈a ×ˢ Finset.univ from
    Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩)⟩
lemma exists_tiles (s:Finset Cell):
  ∃ a,Tiles ⊤ a ∧ ∀ V∈a, ∀ W∈s,V≤W∨Disjoint V W:=by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨_,tiles_singleton _,by simp⟩
 | @insert U s _ ih =>
   obtain ⟨a,ha,ha'⟩:=ih
   obtain ⟨b,hb,hu⟩:=U.exists_tiles_mem
   have h:=ha.pair hb
   rw [inf_top_eq] at h
   refine ⟨_,h.tiles, ?_⟩
   intro V hv W hw
   obtain ⟨⟨i,j⟩,hij,rfl⟩:=Finset.mem_image.mp hv
   obtain ⟨hi,hj⟩:=Finset.mem_product.mp hij
   rcases Finset.mem_insert.mp hw with e|hw
   · subst W
     by_cases hju:j=U
     · exact Or.inl (le_trans inf_le_right (le_of_eq hju))
     · exact Or.inr ((hb.disjoint hj hu hju).mono_left inf_le_right)
   · exact (ha' i hi W hw).imp (le_trans inf_le_left) (fun h => h.mono_left inf_le_left)
end BSD.H
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
structure Prism (A:Type) [CommRing A] where
 proj:Page → Cell → A →+ A
 proj_top (P:Page) (x:A):proj P ⊤ x=x
 proj_proj (P:Page) (U V:Cell) (x:A):
  proj P U (proj P V x)=proj P (U⊓V) x
 proj_tiling (P:Page) {S:Cell} {ι:Type} {s:Finset ι} {U:ι → Cell}
  (h:Tiling S s U) (x:A):
  ∑ i∈s,proj P (U i) x=proj P S x
 prod_support (P:Page) {U:Cell} {ι:Type} {s:Finset ι}
  {V:ι → Cell} {x:ι → A} (hx : ∀ i∈s,proj P (V i) (x i)=x i)
  (h:proj P U (∏ i∈s,x i)≠0):
  ∃ q:ι → Plane,(∀ i∈s,q i∈V i) ∧ ∑ i∈s,q i∈U
 proj_absorb {P Q:Page} {d e:Plane} (h:P.place d=Q.place e) (b:ℝ) (x:A):
  proj Q (.cut e b) (proj P (.cut d b) x)=proj P (.cut d b) x
@[simp] theorem rewrite1117L36p1:BsdAux.TypeOf (@Prism.proj_top) := @Prism.proj_top
namespace Prism
variable {A:Type} [CommRing A] (p:Prism A)
variable {P Q:Page} {U V W:Cell} {x y:A}
@[simp] lemma proj_idem (P:Page) (U:Cell) (x:A):
  p.proj P U (p.proj P U x)=p.proj P U x:=by
 rw [proj_proj,inf_idem]
@[simp] lemma proj_bot (P:Page) (x:A):p.proj P ⊥ x=0:=by
 have h:Tiles ⊥ ∅ := {
  le:=by simp
  disjoint:=by simp
  cover:=by simp }
 rw [← p.proj_tiling P h]
 simp
lemma proj_disjoint (h:Disjoint U V) (P:Page) (x:A):
  p.proj P U (p.proj P V x)=0:=by
 rw [proj_proj,disjoint_iff.mp h,proj_bot]
lemma proj_eq_iff:
  p.proj P U x=x ↔ ∀ V:Cell,Disjoint U V → p.proj P V x=0:=by
 constructor
 · intro hx V hV
   rw [← hx,proj_disjoint _ hV.symm]
 · intro h
   obtain ⟨_,ha,hm⟩:=U.exists_tiles_mem
   have hsum:=p.proj_tiling P ha x
   rw [proj_top,Finset.sum_eq_single_of_mem U hm] at hsum
   · exact hsum
   · exact fun V hv ne ↦ h V (ha.disjoint hm hv ne.symm)
lemma proj_one_eq_zero (h:0∉U) (P:Page):p.proj P U 1=0:=by
 by_contra hn
 obtain ⟨_,_,hq⟩:=p.prod_support P (s:=(∅ : Finset Unit))
  (x:=fun _ ↦ 0) (V:=fun _ ↦ U) (by simp) (by simpa using hn)
 exact h (by simpa using hq)
lemma proj_zero_mono (h:U≤V) (hx:p.proj P V x=0):p.proj P U x=0:=by
 rw [← inf_eq_left.mpr h, ← proj_proj,hx,map_zero]
lemma proj_cut_add (P:Page) (x:A) (d:Plane) {b:ℝ} (hb:b≠0):
  p.proj P (.cut d b) x+p.proj P (.cut (-d) (-b)) x=x:=by
 simpa [Fintype.sum_bool] using p.proj_tiling P (Tiling.cut d hb) x
lemma proj_cut_eq {d e:Plane} (h:P.place d=Q.place e)
  (h':P.place (-d)=Q.place (-e)) (b:ℝ) (x:A):
  p.proj P (.cut d b) x=p.proj Q (.cut e b) x:=by
 by_cases hb:b=0
 · simp [hb]
 have hx:=congrArg (p.proj P (.cut d b)) (p.proj_cut_add Q x e hb)
 rw [map_add,p.proj_absorb h.symm, ← p.proj_absorb h'.symm (-b) x,
   p.proj_disjoint (Cell.disjoint_cut d hb),add_zero] at hx
 exact hx.symm
lemma proj_cut_base (P Q:Page) (d:Base) (b:ℝ) (x:A):
  p.proj P (.cut (Base.plane d) b) x=p.proj Q (.cut (Base.plane d) b) x:=by
 apply proj_cut_eq
 · simp
 · rw [← Base.plane.map_neg]; simp only [Pages.place_ofBase]
lemma proj_band (P Q:Page) (e:Axis) (a b:ℝ) (x:A):
  p.proj P (.band e a b) x=p.proj Q (.band e a b) x:=by
 rw [Cell.band,Cell.slab, ← Base.plane.map_neg, ← proj_proj,
  p.proj_cut_base P Q,p.proj_cut_base P Q,proj_proj]
variable {ι:Type} {s:Finset ι}
lemma proj_prod_eq {V:ι → Cell} {z:ι → A} (h : ∀ i∈s,p.proj P (V i) (z i)=z i)
  (hV : ∀ q:ι → Plane,(∀ i∈s,q i∈V i) → ∑ i∈s,q i∈U):
  p.proj P U (∏ i∈s,z i) = ∏ i∈s,z i:=by
 rw [proj_eq_iff]
 intro W hW
 by_contra hn
 obtain ⟨q,hq,hw⟩:=p.prod_support P h hn
 exact Cell.disjoint_iff.mp hW (hV q hq) hw
lemma mul_support (hx:p.proj P U x=x) (hy:p.proj P V y=y)
  (h:p.proj P W (x*y)≠0):
  ∃ a∈U, ∃ b∈V,a+b∈W:=by
 obtain ⟨q,hq,hw⟩:=p.prod_support P (s:=Finset.univ) (U:=W)
  (V:=fun i:Bool ↦ cond i U V) (x:=fun i ↦ cond i x y)
  (by rintro (_|_) _; exact hy; exact hx) (by simpa using h)
 exact ⟨_,hq true (Finset.mem_univ _),_,hq false (Finset.mem_univ _),by simpa using hw⟩
lemma proj_dilate_prod {z:ι → A} {w:ι → ℝ}
  (hs:s.Nonempty) (hw : ∀ i∈s,0<w i)
  (h : ∀ i∈s,p.proj P (U.dilate (w i)) (z i)=z i):
  p.proj P (U.dilate (∑ i∈s,w i)) (∏ i∈s,z i) = ∏ i∈s,z i:=by
 refine p.proj_prod_eq h fun q hq ↦ Cell.mem_dilate.mpr ?_
 have he:=U.convex.centerMass_mem (w:=w) (z:=fun i ↦ (w i)⁻¹•q i)
  (fun i hi ↦ (hw i hi).le) (Finset.sum_pos hw hs) (fun i hi ↦ Cell.mem_dilate.mp (hq i hi))
 rw [Finset.centerMass,Finset.sum_congr rfl (g:=q)
  (fun i hi ↦ smul_inv_smul₀ (hw i hi).ne' _)] at he
 exact he
lemma proj_dilate_pow (hx:p.proj P U x=x) {n:ℕ} (hn:0<n):
  p.proj P (U.dilate n) (x^n)=x^n:=by
 simpa using p.proj_dilate_prod (U:=U) (P:=P) (z:=fun _ ↦ x) (s:=Finset.range n)
  (w:=fun _ ↦ 1) ⟨0,Finset.mem_range.mpr hn⟩ (by simp) (by simp [hx])
def induce {B:Type} [CommRing B] {J:Type*}
  (f:J → B →+* A) (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
  (w:J → ℝ) (hw : ∀ j,0<w j)
  (e:Page → Cell → B → B)
  (h : ∀ j P S x,f j (e P S x)=p.proj P (S.dilate (w j)) (f j x)):
  Prism B where
 proj P S:={
  toFun:=e P S
  map_zero':=inj _ _ (by simp [h])
  map_add' _ _:=inj _ _ (by simp [h]) }
 proj_top _ _:=inj _ _ (by simp [h])
 proj_proj _ _ _ _:=inj _ _ (by simp [h,Cell.dilate_inf,p.proj_proj])
 proj_absorb hPQ _ _:=inj _ _ (fun j => by simp [h,Cell.dilate_cut (hw j),p.proj_absorb hPQ])
 proj_tiling P _ _ _ _ hT x:=inj _ _ (fun j => by
  simpa [h] using p.proj_tiling P (hT.dilate (w j)) (f j x))
 prod_support:=by
  intro P U ι s V x hx hn
  by_contra hd
  apply hn
  refine inj _ _ (fun j => ?_)
  simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,h,map_prod,map_zero]
  by_contra hj
  have he : ∀ i∈s,p.proj P ((V i).dilate (w j)) (f j (x i))=f j (x i):=
   fun i hi ↦ (h _ _ _ _).symm.trans (congrArg (f j) (hx i hi))
  obtain ⟨q,hq,hU⟩:=p.prod_support P he hj
  exact hd ⟨fun i ↦ (w j)⁻¹•q i,fun i hi ↦ Cell.mem_dilate.mp (hq i hi),by
   rw [← Finset.smul_sum]; exact Cell.mem_dilate.mp hU⟩
end Prism
end BSD.H
end CurveBSD
end
end
namespace CurveBSD
open scoped RealInnerProductSpace
namespace BSD.H.Prism
variable {A:Type} [CommRing A] (F:Prism A)
variable {a b c:ℝ} {x y:A}
section Lower
variable (P:Page) (d:Plane)
def Lower (a:ℝ) (x:A):Prop:=
 ∀ b,b<a → b≠0 → F.proj P (.cut d b) x=0
variable {F P d}
namespace Lower
lemma mono (h:F.Lower P d a x) (le:b≤a):F.Lower P d b x:=
 fun _ lt => h _ (lt.trans_le le)
lemma zero:F.Lower P d a 0:=fun _ _ _ => map_zero _
lemma one:F.Lower P d 0 1:=by
 intro b lt hb
 exact F.proj_one_eq_zero (by simp [Cell.mem_cut hb,lt.le]) P
lemma add (h:F.Lower P d a x) (k:F.Lower P d a y):
  F.Lower P d a (x+y):=by
 intro b lt hb
 rw [map_add,h b lt hb,k b lt hb,add_zero]
lemma neg (h:F.Lower P d a x):F.Lower P d a (-x):=by
 intro b lt hb
 rw [map_neg,h b lt hb,neg_zero]
lemma proj (h:F.Lower P d a x) (U:Cell):
  F.Lower P d a (F.proj P U x):=by
 intro b lt hb
 rw [proj_proj,inf_comm, ← proj_proj,h b lt hb,map_zero]
lemma full (h:F.Lower P d a x) (lt:b<a) (hb:b≠0):
  F.proj P (.cut (-d) (-b)) x=x:=by
 simpa [h b lt hb] using F.proj_cut_add P x d hb
lemma transfer (h:F.Lower P d a x) {Q:Page} {d':Plane}
  (e:P.place (-d)=Q.place (-d')):F.Lower Q d' a x:=by
 intro b lt hb
 have k:=F.proj_absorb e (-b) x
 rw [h.full lt hb] at k
 exact (add_eq_right.mp (by simpa only [k] using F.proj_cut_add Q x d' hb))
private lemma gap {a b:ℝ} (h:a<b) : ∃ c,a<c∧c<b∧c≠0:=by
 obtain ⟨c,hc,j⟩:=exists_between h
 by_cases e:c=0
 · subst c
   obtain ⟨d,hd,k⟩:=exists_between j
   exact ⟨d,hc.trans hd,k,hd.ne'⟩
 · exact ⟨c,hc,j,e⟩
lemma mul (h:F.Lower P d a x) (k:F.Lower P d b y):
  F.Lower P d (a+b) (x*y):=by
 intro c lt hc
 obtain ⟨u,hu,ha,h0⟩:=gap (show c-b<a by linarith)
 obtain ⟨v,hv,hb,k0⟩:=gap (show c-u<b by linarith)
 by_contra hn
 obtain ⟨q,hq,r,hr,hqr⟩:=F.mul_support (h.full ha h0) (k.full hb k0) hn
 rw [Cell.mem_cut (neg_ne_zero.mpr h0),inner_neg_left] at hq
 rw [Cell.mem_cut (neg_ne_zero.mpr k0),inner_neg_left] at hr
 rw [Cell.mem_cut hc,inner_add_right] at hqr
 linarith
lemma mul_zero (h:F.Lower P d 0 x) (k:F.Lower P d 0 y):
  F.Lower P d 0 (x*y):=(h.mul k).mono (by simp)
lemma pow (h:F.Lower P d a x) (n:ℕ):
  F.Lower P d (n*a) (x^n):=by
 induction n with
 | zero => simpa using (one (F:=F) (P:=P) (d:=d))
 | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h
lemma mul_error {x' y'}
  (h:F.Lower P d a (x-x')) (k:F.Lower P d a (y-y'))
  (hx:F.Lower P d 0 x) (hy:F.Lower P d 0 y'):
  F.Lower P d a (x*y-x'*y'):=by
 rw [show x*y-x'*y'=x*(y-y')+(x-x')*y' by ring]
 exact ((hx.mul k).mono (by simp)).add ((h.mul hy).mono (by simp))
lemma pow_error (h:F.Lower P d a (x-y)) (hx:F.Lower P d 0 x)
  (hy:F.Lower P d 0 y) (n:ℕ):
  F.Lower P d a (x^n-y^n):=by
 induction n with
 | zero => rw [pow_zero,pow_zero,sub_self]; exact .zero
 | succ n ih =>
   rw [pow_succ,pow_succ]
   exact ih.mul_error h ((hx.pow n).mono (by simp)) hy
end Lower
lemma upper_cut (ha:a≠0):F.Lower P (-d) (-a) (F.proj P (.cut d a) x):=by
 intro b lt hb
 apply F.proj_disjoint
 rw [Cell.disjoint_iff]
 intro q h k
 rw [Cell.mem_cut hb,inner_neg_left] at h
 rw [Cell.mem_cut ha] at k
 linarith
lemma lower_sub_cut (ha:a≠0):
  F.Lower P d a (x-F.proj P (.cut d a) x):=by
 rw [sub_eq_iff_eq_add'.mpr (F.proj_cut_add P x d ha).symm]
 simpa using (upper_cut (F:=F) (P:=P) (d := -d) (x:=x) (neg_ne_zero.mpr ha))
end Lower
variable (e:Axis)
abbrev NoMinus (x:A):=F.Lower default (Base.plane e) 0 x
def Mute (I:Ideal A) (x:A):Prop:=
 ∀ B:Band,F.proj default (B.cell e) x∈I
lemma lower_page (P:Page):
  F.Lower default (Base.plane e) a x ↔ F.Lower P (Base.plane e) a x:=by
 simp only [Lower,F.proj_cut_base default P]
lemma mute_page (P:Page) (I:Ideal A) (x:A):
  F.Mute e I x ↔ ∀ B:Band,F.proj P (B.cell e) x∈I:=by
 simp only [Mute,Band.cell,F.proj_band default P]
def Stable (I:Ideal A):Prop:=
 ∀ ⦃x⦄,x∈I → ∀ P U,F.proj P U x∈I
variable {F e} {I:Ideal A}
lemma Lower.horiz_proj (h:F.Lower default (Base.plane e) a x) (P:Page) (U:Cell):
  F.Lower default (Base.plane e) a (F.proj P U x):=
 (F.lower_page e P).mpr (((F.lower_page e P).mp h).proj U)
def nonnegative (F:Prism A) (e:Axis):Subring A :=
 { carrier:=Set.ofPred (F.NoMinus e)
 , zero_mem':=Lower.zero
 , one_mem':=Lower.one
 , add_mem':=Lower.add
 , neg_mem':=Lower.neg
 , mul_mem':=Lower.mul_zero }
lemma proj_cell (P:Page) (B:Band):
  F.proj P (B.cell e) x =
   F.proj P (.cut (Base.plane e) B.b) x-F.proj P (.cut (Base.plane e) B.a) x:=by
 have h:=congrArg (F.proj P (.cut (Base.plane e) B.b))
  (F.proj_cut_add P x (Base.plane e) B.pos.ne')
 rw [map_add,proj_proj,proj_proj,inf_eq_right.mpr _,inf_comm] at h
 · exact (sub_eq_iff_eq_add'.mpr h.symm).symm
 · intro q hq
   exact (Cell.mem_cut B.pos_b.ne').mpr (((Cell.mem_cut B.pos.ne').mp hq).trans B.lt)
namespace Mute
lemma zero:F.Mute e I 0:=by intro B; simp
lemma one:F.Mute e I 1:=by intro B; rw [F.proj_one_eq_zero (B.zero_notMem_cell e)]; simp
lemma add (h:F.Mute e I x) (k:F.Mute e I y):F.Mute e I (x+y):=by
 intro B; rw [map_add]; exact I.add_mem (h B) (k B)
lemma neg (h:F.Mute e I x):F.Mute e I (-x):=by
 intro B; rw [map_neg]; exact I.neg_mem (h B)
lemma mono {J:Ideal A} (h:F.Mute e I x) (le:I≤J):F.Mute e J x:=
 fun B => le (h B)
private lemma vanish (s:F.Stable I) (B:Band)
  (ha:a<B.a) (hc:B.b<c) {z:A}
  (h:F.Lower default (Base.plane e) c (x-y))
  (k:F.Lower default (-Base.plane e) (-a) z)
  (g:y-z∈I):
  F.proj default (B.cell e) x∈I:=by
 have h₁:=F.proj_zero_mono (show B.cell e ≤ .cut (Base.plane e) B.b from inf_le_right)
  (h _ hc B.pos_b.ne')
 rw [map_sub,sub_eq_zero] at h₁
 have h₂:=F.proj_zero_mono (show B.cell e ≤ .cut (-Base.plane e) (-B.a) from inf_le_left)
  (k _ (neg_lt_neg ha) (by simpa using B.pos.ne'))
 rw [h₁, ← sub_zero (F.proj _ _ y), ← h₂, ← map_sub]
 exact s g _ _
private lemma cuts (h:F.Mute e I x) (ha:0<a) (hc:a<c):
  F.proj default (.cut (Base.plane e) c) x-F.proj default (.cut (Base.plane e) a) x∈I:=
 (proj_cell (F:=F) (e:=e) (x:=x) default ⟨a,c,ha,hc⟩) ▸ h _
lemma mul (h:F.Mute e I x) (k:F.Mute e I y) (s:F.Stable I)
  (hx:F.NoMinus e x) (hy:F.NoMinus e y):
  F.Mute e I (x*y):=by
 intro B
 obtain ⟨c,hc⟩:=exists_gt B.b
 have hc0:=(B.pos_b.trans hc).ne'
 obtain ⟨a,ha0,ha⟩:=exists_between (half_pos B.pos)
 have lt:a<c:=by linarith [B.lt]
 refine vanish s B (a:=a+a) (by linarith) hc
  ((lower_sub_cut hc0).mul_error (lower_sub_cut hc0) hx (hy.proj _))
  ((upper_cut (x:=x) ha0.ne').mul (upper_cut (x:=y) ha0.ne') |>.mono (by linarith))
  ?_
 exact (Ideal.Quotient.eq.mp (by
  rw [map_mul,map_mul,Ideal.Quotient.eq.mpr (h.cuts ha0 lt),
   Ideal.Quotient.eq.mpr (k.cuts ha0 lt)]))
lemma gain {J:Ideal A} (h:F.Mute e I x) (s:F.Stable J)
  (hx:F.NoMinus e x)
  (n:ℕ) (r : ∀ x y,x-y∈I → x^n-y^n∈J):
  F.Mute e J (x^n):=by
 rcases n with _ | n
 · rw [pow_zero]; exact one
 intro B
 obtain ⟨c,hc⟩:=exists_gt B.b
 have hc0:=(B.pos_b.trans hc).ne'
 have hn:(1:ℝ)≤(n.succ:ℕ):=by exact_mod_cast Nat.succ_pos _
 have hn0:=zero_lt_one.trans_le hn
 obtain ⟨a,ha0,ha⟩:=exists_between (div_pos B.pos hn0)
 have b:=(lt_div_iff₀' hn0).mp ha
 have lt:=lt_of_le_of_lt (le_mul_of_one_le_left ha0.le hn)
  (b.trans (B.lt.trans hc))
 refine vanish s B b hc
  ((lower_sub_cut hc0).pow_error hx (hx.proj _) _)
  ?_
  (r _ _ (h.cuts ha0 lt))
 rw [← mul_neg]
 exact (upper_cut ha0.ne').pow _
end Mute
variable (F e)
variable {D:Type*} (p:Nat.Primes) (J:ℕ → Ideal A)
structure MuteScale:Prop where
 stable : ∀ k,F.Stable (J k)
 anti:Antitone J
 zero:J 0=⊤
 step : ∀ k (x:A),(p:ℕ)*x∈J (k+1) ↔ x∈J k
 thin : ∀ k,J 1≤J k⊔Ideal.span {(p:A)}
variable {F e p J}
lemma MuteScale.pow (s:F.MuteScale p J) {k:ℕ} (hk:k≠0)
  (x y:A) (h:x-y∈J k):
  x^(p:ℕ)-y^(p:ℕ)∈J (k+1):=by
 let z:=x-y
 have h₁:(p:ℕ)*z∈J (k+1):=(s.step k z).mpr h
 have h₂:z^2∈J (k+1):=by
  obtain ⟨u,hu,v,hv,g⟩:=Submodule.mem_sup.mp
   (s.thin (k+1) (s.anti (Nat.pos_of_ne_zero hk) h))
  obtain ⟨w,rfl⟩:=Ideal.mem_span_singleton.mp hv
  rw [show z^2=(u+(p:A)*w)*z by rw [g,sq],add_mul,mul_right_comm (p:A)]
  exact (J _).add_mem ((J _).mul_mem_right _ hu) ((J _).mul_mem_right _ h₁)
 rw [show x=z+y by simp [z],add_pow_prime_eq p.prop, add_right_comm,add_sub_cancel_right]

 exact (J _).add_mem ((J _).mem_of_dvd (pow_dvd_pow z p.prop.two_le) h₂)
  ((J _).mul_mem_right _ ((J _).mul_mem_right _ h₁))
def MuteScale.tuning (s:F.MuteScale p J) (e:Axis)
  (f:(D → ℤ) →+* A) (h : ∀ x,F.NoMinus e (f x)):
  Tuning p D where
 ring k:={
    carrier:={x | F.Mute e (J k) (f x)}
  , zero_mem':=by simp only [Set.mem_ofPred_eq,map_zero]; exact .zero
  , one_mem':=by simp only [Set.mem_ofPred_eq,map_one]; exact .one
  , add_mem':=by
     simp only [Set.mem_ofPred_eq,map_add]
     exact fun hx hy => Mute.add hx hy
  , neg_mem':=by
     simp only [Set.mem_ofPred_eq,map_neg]
     exact fun hx => Mute.neg hx
  , mul_mem':=by
     simp only [Set.mem_ofPred_eq,map_mul]
     exact fun hx hy => hx.mul hy (s.stable k) (h _) (h _)
 }
 anti:=fun _ _ le _ hx => Mute.mono hx (s.anti le)
 zero:=by
  refine top_unique (fun _ _ _ => ?_)
  simp [s.zero]
 shift x k:=by
  change F.Mute e (J (k+1)) (f ((p:ℕ)*x)) ↔ F.Mute e (J k) (f x)
  simp only [Mute, ← nsmul_eq_mul,map_nsmul]
  exact forall_congr' fun _ => (by rw [nsmul_eq_mul,s.step])
 gain x k hk hx:=by
  change F.Mute e (J (k+1)) (f (x^(p:ℕ)))
  rw [map_pow]
  exact Mute.gain hx (s.stable _) (h _) _ (s.pow hk)
lemma Stable.of_le (s:F.Stable I) {P:Page} {U V:Cell}
  (h:F.proj P V x∈I) (le:U≤V):F.proj P U x∈I:=by
 simpa only [proj_proj,inf_eq_left.mpr le] using s h P U
lemma Mute.of_shells (s:F.Stable I) (P:Page)
  {r:ℝ} (hr:1<r) (ha:0<a)
  (h : ∀ n:ℤ,F.proj P ((Cell.band e a (r*a)).dilate (r^n)) x∈I):
  F.Mute e I x:=by
 have hr0:=zero_lt_one.trans hr
 let b (n:ℤ):=r^n*a
 have pos n:0<b n:=mul_pos (zpow_pos hr0 n) ha
 let f n:=Ideal.Quotient.mk I (F.proj P (.cut (Base.plane e) (b n)) x)
 have step:Function.Periodic f 1:=by
  intro n
  apply Ideal.Quotient.eq.mpr
  have lt:b n<b (n+1):=by
   unfold b; rw [zpow_add_one₀ hr0.ne']
   exact mul_lt_mul_of_pos_right
    (lt_mul_of_one_lt_right (zpow_pos hr0 n) hr) ha
  have hn:=h n
  rw [Cell.dilate_band (zpow_pos hr0 n), ← mul_assoc, ← zpow_add_one₀ hr0.ne'] at hn
  exact proj_cell (F:=F) (x:=x) (e:=e) P ⟨_,_,pos n,lt⟩ ▸ hn
 rw [mute_page F e P]
 intro B
 obtain ⟨m,hm,-⟩:=exists_mem_Ico_zpow (div_pos B.pos ha) hr
 obtain ⟨n,-,hn⟩:=exists_mem_Ico_zpow (div_pos B.pos_b ha) hr
 have hlo:b m≤B.a:=(le_div_iff₀ ha).mp hm
 have hhi:B.b<b (n+1):=(div_lt_iff₀ ha).mp hn
 let S:Band:=⟨b m,b (n+1),pos m,hlo.trans_lt (B.lt.trans hhi)⟩
 have le:B.cell e≤S.cell e:=by
  intro q hq
  change q∈B.cell e at hq
  change q∈S.cell e
  rw [Band.mem_cell] at hq ⊢
  exact ⟨hlo.trans_lt hq.1,hq.2.trans hhi⟩
 apply s.of_le _ le
 rw [proj_cell]
 apply Ideal.Quotient.eq.mp
 have all i:f i=f 0:=by simpa using step.int_mul i 0
 exact (all (n+1)).trans (all m).symm
end BSD.H.Prism
end CurveBSD
noncomputable section
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
structure BandAlg (K:Type) [NontriviallyNormedField K] where
 carrier:Type
 [instNCR:NormedCommRing carrier]
 [instNA:NormedAlgebra K carrier]
 [instUD:IsUltrametricDist carrier]
 [instNO:NormOneClass carrier]
 [instCS:CompleteSpace carrier]
 norm_pow (x:carrier) (n:ℕ) : ‖x^n‖ = ‖x‖^n
 pr:Prism carrier
 proj_norm_le (P:Page) (U:Cell) (x:carrier):
  ‖pr.proj P U x‖ ≤ ‖x‖
 proj_smul (P:Page) (U:Cell) (c:K) (x:carrier):
  pr.proj P U (c•x)=c•pr.proj P U x
variable {K:Type} [NontriviallyNormedField K]
instance:CoeSort (BandAlg K) Type:=⟨BandAlg.carrier⟩
noncomputable instance projection1119L41p1:BsdAux.TypeOf (@BandAlg.instNCR) := @BandAlg.instNCR
noncomputable instance projection1119L41p2:BsdAux.TypeOf (@BandAlg.instNA) := @BandAlg.instNA
noncomputable instance projection1119L41p3:BsdAux.TypeOf (@BandAlg.instUD) := @BandAlg.instUD
noncomputable instance projection1119L41p4:BsdAux.TypeOf (@BandAlg.instNO) := @BandAlg.instNO
noncomputable instance projection1119L41p5:BsdAux.TypeOf (@BandAlg.instCS) := @BandAlg.instCS
namespace BandAlg
variable (A:BandAlg K)
lemma deep_proj (P:Page) (U:Cell) {x:A} {b:ℝ} (h:Deep b x):
  Deep b (A.pr.proj P U x):=h.of_norm_le (A.proj_norm_le P U x)
instance:Nontrivial A:=⟨0,1,fun h ↦ by simpa using congrArg norm h⟩
lemma deep_idem {x:A} (h:x*x=x):Deep 0 x:=by
 rw [Deep.zero_iff]
 have hh:=A.norm_pow x 2
 rw [sq,h] at hh
 nlinarith
lemma deep_listen {L:Type} [Finite L] (e:(L → K) →ₐ[K] A) {f:L → K} {b:ℝ}
  (h : ∀ i,Deep b (f i)):Deep b (e f):=by
 classical
 let:Fintype L:=Fintype.ofFinite L
 rw [← Finset.univ_sum_single f,map_sum]
 refine Deep.sum (fun i _ ↦ ?_)
 have hd:=A.deep_idem (x:=e (Pi.single i 1)) (by
  rw [← map_mul, ← Pi.single_mul,one_mul])
 have h0:(Pi.single i (f i):L → K)=f i•(Pi.single i 1:L → K):=by
  ext; simp [Pi.single_apply]
 rw [h0,map_smul]
 simpa using (h i).smul hd
end BandAlg
structure Shuttle (A B:BandAlg K) where
 Rel:ℝ → A → B → Prop
 mono {h h':ℝ} {x:A} {y:B}:Rel h x y → h≤h' → Rel h' x y
 closed (h:ℝ):IsClosed {p:A×B | Rel h p.1 p.2}
 zero (h:ℝ):Rel h 0 0
 one:Rel 0 1 1
 smul (k:K) {h:ℝ} {x:A} {y:B}:Rel h x y → Rel h (k•x) (k•y)
 add {h:ℝ} {x x':A} {y y':B}:Rel h x y → Rel h x' y' → Rel h (x+x') (y+y')
 mul {h h':ℝ} {x x':A} {y y':B}:Rel h x y → Rel h' x' y' → Rel (h+h') (x*x') (y*y')
 loss {h b:ℝ} {x:A} {y:B}:Rel h x y → Deep b x → Deep (b-h) y
namespace Shuttle
variable {A B:BandAlg K} (s:Shuttle A B) {h:ℝ} {x x':A} {y y':B}
lemma neg (r:s.Rel h x y):s.Rel h (-x) (-y):=by simpa using s.smul (-1) r
lemma sub (r:s.Rel h x y) (r':s.Rel h x' y'):s.Rel h (x-x') (y-y'):=by
 rw [sub_eq_add_neg,sub_eq_add_neg]
 exact s.add r (s.neg r')
lemma pow (r:s.Rel h x y) (n:ℕ):s.Rel (n*h) (x^n) (y^n):=by
 induction n with
 | zero => simpa using s.one
 | succ n ih =>
   rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ]
   exact s.mul ih r
variable {ι:Type*} {t:Finset ι} {f:ι → A} {g:ι → B}
lemma sum (r : ∀ i∈t,s.Rel h (f i) (g i)):
  s.Rel h (∑ i∈t,f i) (∑ i∈t,g i):=by
 classical
 induction t using Finset.induction_on with
 | empty => simpa using s.zero h
 | @insert _ _ hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   rw [Finset.forall_mem_insert] at r
   exact s.add r.1 (ih r.2)
end Shuttle
inductive Word (K α:Type)
| const (c:K)
| atom (i:α)
| add (u v:Word K α)
| mul (u v:Word K α)
| proj (P:Page) (U:Cell) (u:Word K α)
abbrev TestWord (K D:Type):=Word K (D → K)
namespace Word
variable {α β:Type}
def eval (A:BandAlg K) (f:α → A):Word K α → A
 | const c => algebraMap K A c
 | atom i => f i
 | add u v => eval A f u+eval A f v
 | mul u v => eval A f u*eval A f v
 | proj P U u => A.pr.proj P U (eval A f u)
variable (A:BandAlg K) (f:α → A)
@[simp] lemma eval_const (c:K):(const c).eval A f=algebraMap K A c:=rfl
@[simp] lemma eval_atom (i:α):(atom i).eval A f=f i:=rfl
@[simp] lemma eval_add (u v:Word K α):(add u v).eval A f=u.eval A f+v.eval A f:=rfl
@[simp] lemma eval_mul (u v:Word K α):(mul u v).eval A f=u.eval A f*v.eval A f:=rfl
@[simp] lemma eval_proj (u:Word K α) (P:Page) (U:Cell):
  (proj P U u).eval A f=A.pr.proj P U (u.eval A f):=rfl
def smul (c:K) (w:Word K α):=mul (.const c) w
def neg (w:Word K α):=smul (-1) w
def sub (u v:Word K α):=add u v.neg
@[simp] lemma eval_smul (c:K) (w:Word K α):
  (smul c w).eval A f=c•w.eval A f:=by simp [smul,Algebra.smul_def]
@[simp] lemma eval_neg (w:Word K α):w.neg.eval A f = -(w.eval A f):=by simp [neg]
@[simp] lemma eval_sub (u v:Word K α):(sub u v).eval A f=u.eval A f-v.eval A f:=by
 simp [sub,sub_eq_add_neg]
def pow (w:Word K α):ℕ → Word K α
 | 0 => .const 1
 | n+1 => (pow w n).mul w
@[simp] lemma eval_pow (w:Word K α) (n:ℕ):
  (pow w n).eval A f=w.eval A f^n:=by induction n <;> simp_all [pow,pow_succ]
def sum {ι:Type*} (s:Finset ι) (w:ι → Word K α):Word K α:=
 s.toList.foldr (fun i u => (w i).add u) (.const 0)
@[simp] lemma eval_sum {ι:Type*} (s:Finset ι) (w:ι → Word K α):
  (sum s w).eval A f = ∑ i∈s,(w i).eval A f:=by
 simp only [sum]
 trans (s.toList.map (fun i ↦ (w i).eval A f)).sum
 · induction s.toList <;> simp_all
 simp
def bind (g:α → Word K β):Word K α → Word K β
 | .const c => .const c
 | .atom i => g i
 | .add u v => .add (bind g u) (bind g v)
 | .mul u v => .mul (bind g u) (bind g v)
 | .proj P U u => .proj P U (bind g u)
lemma eval_bind (w:Word K β) (g:β → Word K α):
  (bind g w).eval A f=w.eval A (fun i ↦ (g i).eval A f):=by
 induction w <;> simp_all [bind]
def lower (p:α → ℝ):Word K α → ℝ
 | .const c => -Real.log ‖c‖
 | .atom i => p i
 | .add u v => min (lower p u) (lower p v)
 | .mul u v => lower p u+lower p v
 | .proj _ _ u => lower p u
end Word
end BSD.H
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
variable {K D E:Type} [NontriviallyNormedField K]
structure Listener (D:Type) (A:BandAlg K) extends (D → K) →ₐ[K] A where
 deep' {b:ℝ} {f:D → K}:(∀ d,Deep b (f d)) → Deep b (toFun f)
variable {A B:BandAlg K}
namespace Listener
instance:FunLike (Listener D A) (D → K) A where
 coe l:=l.toFun
 coe_injective:=by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  congr
  exact DFunLike.coe_injective h
instance:AlgHomClass (Listener D A) K (D → K) A where
 map_mul f:=f.toAlgHom.map_mul
 map_add f:=f.toAlgHom.map_add
 map_zero f:=f.toAlgHom.map_zero
 map_one f:=f.toAlgHom.map_one
 commutes f:=f.toAlgHom.commutes
lemma ext {l r:Listener D A} (h : ∀ f,l f=r f):l=r:=
 DFunLike.ext _ _ h
@[simp] lemma toAlgHom_apply (l:Listener D A) (f):l.toAlgHom f=l f:=rfl
@[simp] lemma toRingHom_apply (l:Listener D A) (f):l.toRingHom f=l f:=rfl
lemma deep (l:Listener D A) {b f} (h : ∀ d,Deep b (f d)):
  Deep b (l f):=l.deep' h
def ofFinite [Finite D] (e:(D → K) →ₐ[K] A):Listener D A:=
 ⟨e,A.deep_listen _⟩
@[simp] lemma ofFinite_apply [Finite D] (e:(D → K) →ₐ[K] A) (f):
  ofFinite e f=e f:=rfl
def comp (l:Listener D A) (s:D → E):Listener E A where
 toFun f:=l (f∘s)
 map_mul' _ _:=map_mul l _ _
 map_one':=map_one l
 map_add' _ _:=map_add l _ _
 map_zero':=map_zero l
 commutes' c:=l.commutes c
 deep' h:=l.deep (fun _ ↦ h _)
variable (l:Listener D A)
@[simp] lemma comp_apply (s:D → E) (f):l.comp s f=l (fun d ↦ f (s d)):=rfl
@[simp] lemma comp_id:l.comp id=l:=rfl
@[simp] lemma comp_comp {E':Type} (s:D → E) (t:E → E'):
  (l.comp s).comp t=l.comp (fun d ↦ t (s d)):=rfl
def hear (w:TestWord K D):A:=w.eval A l
@[simp] lemma hear_const (c:K):l.hear (.const c)=algebraMap K A c:=rfl
@[simp] lemma hear_atom (f):l.hear (.atom f)=l f:=rfl
@[simp] lemma hear_add (u v):l.hear (.add u v)=l.hear u+l.hear v:=rfl
@[simp] lemma hear_mul (u v):l.hear (.mul u v)=l.hear u*l.hear v:=rfl
@[simp] lemma hear_proj (P U u):l.hear (.proj P U u)=A.pr.proj P U (l.hear u):=rfl
@[simp] lemma hear_smul (c u):l.hear (.smul c u)=c•l.hear u:=Word.eval_smul ..
@[simp] lemma hear_neg (u):l.hear (.neg u) = -l.hear u:=Word.eval_neg ..
@[simp] lemma hear_sub (u v):l.hear (.sub u v)=l.hear u-l.hear v:=Word.eval_sub ..
@[simp] lemma hear_pow (u n):l.hear (.pow u n)=l.hear u^n:=Word.eval_pow ..
@[simp] lemma hear_sum {ι:Type*} (s:Finset ι) (u):
  l.hear (.sum s u) = ∑ i∈s,l.hear (u i):=Word.eval_sum ..
end Listener
def TestWord.comp (w:TestWord K E) (s:D → E):TestWord K D:=
 w.bind fun f ↦ .atom (f∘s)
@[simp] lemma Listener.hear_comp (l:Listener D A) (w:TestWord K E) (s:D → E):
  l.hear (w.comp s)=(l.comp s).hear w:=
 w.eval_bind ..
abbrev MicTest (K D:Type) [NontriviallyNormedField K]:=
 ∀ {A:BandAlg K},Listener D A → Prop
def ClosedTest (T:MicTest K D):Prop:=
 ∀ ⦃A:BandAlg K⦄ (l:Listener D A),
  (∀ (w:TestWord K D) (b:ℝ),
   (∀ {B:BandAlg K} (m:Listener D B),T m → Deep b (m.hear w)) →
   Deep b (l.hear w)) → T l
namespace ClosedTest
variable {T U:MicTest K D}
lemma congr (h:ClosedTest T)
  (e : ∀ {A:BandAlg K} (l:Listener D A),T l ↔ U l):
  ClosedTest U:=
 fun _ l k ↦ (e l).mp <| h l fun w b p ↦ k w b fun m t ↦ p m ((e m).mpr t)
lemma of_iff (h:ClosedTest T)
  (e : ∀ {A:BandAlg K} (l:Listener D A),U l ↔ T l):
  ClosedTest U:=
 h.congr fun m ↦ (e m).symm
lemma hear (w:TestWord K D) (b:ℝ):
  ClosedTest (fun l ↦ Deep b (l.hear w)):=
 fun _ _ k ↦ k w b fun _ h ↦ h
lemma all {ι:Sort*} {T:ι → MicTest K D} (h : ∀ i,ClosedTest (T i)):
  ClosedTest (fun l ↦ ∀ i,T i l):=
 fun _ l k i ↦ h i l (fun w b p ↦ k w b fun m t ↦ p m (t i))
lemma eq (u v:TestWord K D):
  ClosedTest (fun l ↦ l.hear u=l.hear v):=by
 apply (all (hear (.sub u v))).congr
 intro A l
 simp only [Listener.hear_sub]
 exact ⟨Deep.eq,fun h b ↦ by rw [h,sub_self]; exact .zero _⟩
end ClosedTest
namespace Listener
def Refines (m:Listener D B) (l:Listener D A):Prop:=
 ∀ w b,Deep b (l.hear w) → Deep b (m.hear w)
variable {l:Listener D A} {m:Listener D B}
lemma Refines.refl (l:Listener D A):l.Refines l:=fun _ _ ↦ id
lemma Refines.trans (h:m.Refines l)
  {C:BandAlg K} {o:Listener D C} (g:l.Refines o):m.Refines o:=
 fun w b hw ↦ h w b (g w b hw)
lemma Refines.test (h:m.Refines l) {T:MicTest K D}
  (c:ClosedTest T) (t:T l):T m:=
 c m fun w b p ↦ h w b (p _ t)
lemma Refines.comp (h:m.Refines l) (s:D → E):
  (m.comp s).Refines (l.comp s):=by
 intro w b
 simpa using h (w.comp s) b
end Listener
namespace BandAlg
def DeepAt (A:BandAlg K) (P:Page) (q:Plane) (b:ℝ) (x:A):Prop:=
 ∀ a<b, ∃ U:Cell,q∈U∧Deep a (A.pr.proj P U x)
variable {P:Page} {q:Plane} {b:ℝ} {x y:A} {U V:Cell}
lemma deep_mono (h:Deep b (A.pr.proj P U x)) (le:V≤U):
  Deep b (A.pr.proj P V x):=by
 simpa [A.pr.proj_proj,inf_eq_left.mpr le] using A.deep_proj P V h
lemma DeepAt.mono (h:A.DeepAt P q b x) {a:ℝ} (le:a≤b):
  A.DeepAt P q a x:=
 fun _ lt ↦ h _ (lt.trans_le le)
lemma DeepAt.of (mem:q∈U) (h:Deep b (A.pr.proj P U x)):
  A.DeepAt P q b x:=
 fun _ lt ↦ ⟨_,mem,h.mono lt.le⟩
lemma DeepAt.of_deep (h:Deep b x):A.DeepAt P q b x:=
 .of (Cell.mem_top _) (by simpa)
lemma DeepAt.proj (h:A.DeepAt P q b x) (U):
  A.DeepAt P q b (A.pr.proj P U x):=by
 intro _ lt
 obtain ⟨V,m,d⟩:=h _ lt
 exact ⟨V,m,by rw [A.pr.proj_proj]; exact deep_mono d inf_le_left⟩
end BandAlg
end BSD.H
end CurveBSD
end
end
section
open Filter
namespace CurveBSD
noncomputable section
namespace BSD.H
open Filter Topology
class WNice (A:Type*) [NormedCommRing A]:Prop
  extends NormOneClass A,IsUltrametricDist A,CompleteSpace A where
 power_norm (x:A) (n:ℕ) : ‖x^n‖ = ‖x‖ ^ n
class WPrime (p:Nat.Primes) (A:Type*) [NormedCommRing A]:Prop where
 norm_mul_p (x:A) : ‖((p:ℕ):A)*x‖ = (p:ℝ)⁻¹ * ‖x‖
 isUnit_p:IsUnit ((p:ℕ):A)
variable (A:Type*) [NormedCommRing A] [WNice A]
def ballRing:Subring A :=
 { carrier:={x | ‖x‖ ≤ 1}
 , zero_mem':=by simp
 , add_mem' {x y} hx hy:=(IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
 , neg_mem' {x} hx:=(norm_neg x).trans_le hx
 , one_mem':=by simp
 , mul_mem' {x y} hx hy:=(norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx) }
abbrev BallRing := ↥(ballRing A)
instance:CompleteSpace (BallRing A):=
 (isClosed_le continuous_norm continuous_const).completeSpace_coe
variable {A} (p:Nat.Primes) [WPrime p A]
lemma BallRing.norm_le_one (x:BallRing A) : ‖x‖ ≤ 1:=x.prop
omit [WNice A] in
lemma WPrime.norm_p_pow_mul (x:A) (n:ℕ):
  ‖((p:ℕ):A)^n*x‖ = (p:ℝ)⁻¹^n * ‖x‖ := by
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ',mul_assoc,WPrime.norm_mul_p,ih,pow_succ',mul_assoc]
lemma BallRing.p_pow_dvd (x:BallRing A) (n:ℕ):
  ((p:ℕ):BallRing A)^n∣x ↔ ‖x‖ ≤ (p:ℝ)⁻¹^n:=by
 have hp:0<(p:ℝ):=Nat.cast_pos.mpr p.2.pos
 constructor
 · rintro ⟨y,rfl⟩
   change ‖((p:ℕ):A)^n*(y:A)‖ ≤ _
   rw [WPrime.norm_p_pow_mul]
   exact mul_le_of_le_one_right (by positivity) y.norm_le_one
 · intro h
   have hu:IsUnit (((p:ℕ):A)^n):=WPrime.isUnit_p.pow n
   obtain ⟨y,hy⟩:=hu.dvd (a:=(x:A))
   have hy' : ‖y‖ ≤ 1:=by
    change ‖(x:A)‖ ≤ _ at h
    rw [hy,WPrime.norm_p_pow_mul] at h
    exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (by positivity)
   exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩
lemma WPrime.inv_lt_one:(p:ℝ)⁻¹<1:=
 inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
lemma WPrime.tendsto_pow:Tendsto (fun n:ℕ => (p:ℝ)⁻¹^n) atTop (𝓝 0):=
 tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one p)
instance BallRing.p_not_unit:Fact (¬ IsUnit ((p:ℕ):BallRing A)):=
  ⟨by simpa [isUnit_iff_dvd_one] using
    mt (p_pow_dvd p (1:BallRing A) 1).mp (by simpa using (WPrime.inv_lt_one p).not_ge)⟩
instance BallRing.isAdicComplete:
  IsAdicComplete (Ideal.span {((p:ℕ):BallRing A)}) (BallRing A) where
 haus' x h:=by
  simp only [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
   Ideal.mem_span_singleton,p_pow_dvd] at h
  exact norm_le_zero_iff.mp (ge_of_tendsto' (WPrime.tendsto_pow p) h)
 prec' f h:=by
  simp only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
   Ideal.mem_span_singleton,p_pow_dvd, ← dist_eq_norm_sub] at *
  obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete (u:=f) (Metric.cauchySeq_iff'.mpr (by
   intro ε hε
   obtain ⟨n,hn⟩:=((WPrime.tendsto_pow p).eventually_lt_const hε).exists
   exact ⟨n,fun _ hm => (dist_comm ..).trans_lt ((h hm).trans_lt hn)⟩))
  exact ⟨x,fun n => le_of_tendsto (tendsto_const_nhds.dist hx) ((eventually_ge_atTop n).mono (fun _ hm => h hm))⟩
end BSD.H
end
noncomputable section
namespace BSD.H
universe u
variable (p:Nat.Primes) (A:Type u) [NormedCommRing A] [WNice A]
variable [WPrime p A]
open WittVector
structure TiltModel where
 R:Type u
 [ring:CommRing R]
 [char:CharP R p]
 [perfect:PerfectRing R p]
 stage:ℕ → R →+* ModP (BallRing A) p
 stage_pow : ∀ x n,(stage (n+1) x)^(p:ℕ)=stage n x
 stage_surj : ∀ f:ℕ → ModP (BallRing A) p,(∀ n,(f (n+1))^(p:ℕ)=f n) →
  ∃ x, ∀ n,stage n x=f n
 ext : ∀ {x y},(∀ n,stage n x=stage n y) → x=y
 eval:WittVector p R →+* BallRing A
 eval_approx : ∀ x n,
  Ideal.Quotient.mk _ (eval x)=ghostComponentModPPow n (map (stage n) x)
 mk_eval : ∀ x,Ideal.Quotient.mk _ (eval x)=stage 0 (x.coeff 0)
noncomputable def tiltModel:TiltModel p A:={
 R:=PreTilt (BallRing A) p
 stage:=PreTilt.coeff
 stage_pow:=PreTilt.coeff_pow_p
 stage_surj f hf:=⟨⟨f,hf⟩,fun _ => rfl⟩
 ext h:=Perfection.ext h
 eval:=fontaineTheta _ p
 eval_approx x n:=by
  rw [mk_pow_fontaineTheta,fontaineThetaModPPow,
   RingHom.comp_apply,RingHom.comp_apply]
  congr 1
  ext i
  simp
 mk_eval:=mk_fontaineTheta
}
def Tilt:Type u:=(tiltModel p A).R
namespace Tilt
instance:CommRing (Tilt p A):=(tiltModel p A).ring
instance:CharP (Tilt p A) p:=(tiltModel p A).char
instance:PerfectRing (Tilt p A) p:=(tiltModel p A).perfect
variable {p A}
def stage (n:ℕ):Tilt p A →+* ModP (BallRing A) p:=(tiltModel p A).stage n
lemma stage_pow (x:Tilt p A) (n:ℕ):(stage (n+1) x)^(p:ℕ)=stage n x:=
 (tiltModel p A).stage_pow x n
lemma stage_surj (f:ℕ → ModP (BallRing A) p) (hf : ∀ n,(f (n+1))^(p:ℕ)=f n):
  ∃ x:Tilt p A, ∀ n,stage n x=f n:=
 (tiltModel p A).stage_surj f hf
lemma ext {x y:Tilt p A} (h : ∀ n,stage n x=stage n y):x=y:=
 (tiltModel p A).ext h
def phi (i:ℤ):Tilt p A ≃+* Tilt p A:=(frobeniusEquiv _ p)^i
lemma phi_add (i j:ℤ) (x:Tilt p A):phi (i+j) x=phi i (phi j x):=by
 rw [phi,zpow_add]
 rfl
@[simp] lemma phi_zero (x:Tilt p A):phi 0 x=x:=by rw [phi,zpow_zero]; rfl
lemma phi_one (x:Tilt p A):phi 1 x=x^(p:ℕ):=by rw [phi,zpow_one]; rfl
lemma phi_nat (x:Tilt p A) (n:ℕ):phi n x=x^((p:ℕ)^n):=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Nat.cast_succ,add_comm,phi_add,phi_one,ih, ← pow_mul,pow_succ]
lemma pow_phi_neg (x:Tilt p A) (n:ℕ):
  (phi (-n) x)^((p:ℕ)^n)=x:=by rw [← phi_nat, ← phi_add]; simp
lemma stage_phi_neg (x:Tilt p A) (m n:ℕ):
  stage m (phi (-n) x)=stage (m+n) x:=by
 induction n generalizing m with
 | zero => simp
 | succ n ih =>
   rw [← stage_pow, ← map_pow, ← phi_one, ← phi_add,show 1 + -(n+1:ℕ) = -(n:ℤ) by omega,ih]
   congr 2
   omega
open WittVector
def eval:WittVector p (Tilt p A) →+* BallRing A:=(tiltModel p A).eval
lemma eval_approx (x:WittVector p (Tilt p A)) (n:ℕ):
  Ideal.Quotient.mk _ (eval x)=ghostComponentModPPow n (map (stage n) x):=
 (tiltModel p A).eval_approx x n
def sharpPlus:Tilt p A →*₀ BallRing A:=
 (eval.toMonoidWithZeroHom).comp
  { teichmuller p with map_zero':=teichmuller_zero _ }
def sharp:Tilt p A →*₀ A:=
 ((ballRing A).subtype.toMonoidWithZeroHom).comp sharpPlus
lemma coe_sharpPlus (x:Tilt p A):(sharpPlus x:A)=sharp x:=by rfl
lemma eval_teichmuller (x:Tilt p A):eval (teichmuller p x)=sharpPlus x:=by rfl
lemma mk_eval (x:WittVector p (Tilt p A)):
  Ideal.Quotient.mk _ (eval x)=stage 0 (x.coeff 0):=
 (tiltModel p A).mk_eval x
lemma mk_sharpPlus (x:Tilt p A):
  Ideal.Quotient.mk _ (sharpPlus x)=stage 0 x:=mk_eval (teichmuller p x)
lemma mk_sharpPlus_phi_neg (x:Tilt p A) (n:ℕ):
  Ideal.Quotient.mk _ (sharpPlus (phi (-n) x))=stage n x:=by
 rw [mk_sharpPlus,stage_phi_neg,zero_add]
lemma sharpPlus_of_stage (x:Tilt p A) (f:ℕ → BallRing A)
  (hf : ∀ n,f (n+1)^(p:ℕ)=f n)
  (h : ∀ n,stage n x=Ideal.Quotient.mk _ (f n)):
  ∀ n:ℕ,sharpPlus (phi (-n) x)=f n:=by
 intro n
 rw [IsHausdorff.eq_iff_smodEq (I:=Ideal.span {((p:ℕ):BallRing A)})]
 rintro (_|m)
 · simp
 have hm:f (m+n)^((p:ℕ)^m)=f n:=by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',pow_mul,Nat.succ_add,hf,ih]
 rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top, ← Ideal.Quotient.eq,
  ← eval_teichmuller,eval_approx,map_teichmuller,stage_phi_neg,h,
  ← map_teichmuller,ghostComponentModPPow_map_mk,ghostComponent_teichmuller,hm]
lemma sharp_surj (f:ℕ → A) (hf : ∀ n,f (n+1)^(p:ℕ)=f n)
  (h : ∀ n, ‖f n‖ ≤ 1):
  ∃ x:Tilt p A, ∀ n:ℕ,sharp (phi (-n) x)=f n:=by
 let g n:BallRing A:=⟨f n,h n⟩
 have hg (n):g (n+1)^(p:ℕ)=g n:=Subtype.ext (hf n)
 obtain ⟨x,hx⟩:=stage_surj (p:=p) (fun n => Ideal.Quotient.mk _ (g n))
  (fun n => by rw [← map_pow,hg])
 exact ⟨x,fun n => congrArg Subtype.val (sharpPlus_of_stage x g hg hx n)⟩
private lemma pow_norm_sharpPlus (x:Tilt p A) (n:ℕ):
  ‖sharpPlus (phi (-n) x)‖ ^ ((p:ℕ)^n) = ‖sharp x‖ := by
 change ‖sharp (phi (-n) x)‖ ^ _=_
 rw [← WNice.power_norm, ← map_pow,pow_phi_neg]
lemma stage_zero_iff (x:Tilt p A) (n:ℕ):
  stage n x=0 ↔ ‖sharpPlus (phi (-n) x)‖ ≤ (p:ℝ)⁻¹:=by
 rw [← mk_sharpPlus_phi_neg,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
 simpa using BallRing.p_pow_dvd p (sharpPlus (phi (-n) x)) 1
lemma norm_sharp_add (x y:Tilt p A):
  ‖sharp (x+y)‖ ≤ max ‖sharp x‖ ‖sharp y‖ := by
 by_cases h : ∀ n,stage n (x+y)=0
 · rw [show x+y=0 from ext fun n => by simp [h],map_zero,norm_zero]
   positivity
 obtain ⟨n,hn⟩:=not_forall.mp h
 let t (x:Tilt p A):=sharpPlus (phi (-n) x)
 have hd : ‖t (x+y)-(t x+t y)‖ ≤ (p:ℝ)⁻¹:=by
  simpa only [pow_one] using (BallRing.p_pow_dvd p (t (x+y)-(t x+t y)) 1).mp (by
   rw [pow_one, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,map_add]
   simp only [t,mk_sharpPlus_phi_neg]; exact map_add _ _ _)
 have hz : ‖t (x+y)‖ ≤ ‖t x+t y‖ :=
  (le_max_iff.mp (by
   simpa using IsUltrametricDist.norm_add_le_max
    (t (x+y)-(t x+t y)) (t x+t y))).resolve_left
    (fun hle => hn ((stage_zero_iff _ _).mpr (hle.trans hd)))
 rcases le_max_iff.mp (hz.trans (IsUltrametricDist.norm_add_le_max _ _)) with hz | hz
 · apply le_max_of_le_left
   rw [← pow_norm_sharpPlus _ n, ← pow_norm_sharpPlus x n]
   exact pow_le_pow_left₀ (by positivity) hz _
 · apply le_max_of_le_right
   rw [← pow_norm_sharpPlus _ n, ← pow_norm_sharpPlus y n]
   exact pow_le_pow_left₀ (by positivity) hz _
lemma sharp_norm_le_one (x:Tilt p A) : ‖sharp x‖ ≤ 1:=(sharpPlus x).prop
lemma norm_sharp_neg_le (x:Tilt p A):
  ‖sharp (-x)‖ ≤ ‖sharp x‖ := by
 rw [← neg_one_mul x,map_mul]
 exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (by positivity) (sharp_norm_le_one _))
def ringNorm:RingNorm (Tilt p A) :=
 { toFun x := ‖sharp x‖
 , map_zero':=by simp
 , add_le' x y:=(norm_sharp_add x y).trans
    (max_le (by simp) (by simp))
 , neg' x:=le_antisymm (norm_sharp_neg_le _) (by simpa using norm_sharp_neg_le (-x))
 , mul_le' x y:=by rw [map_mul]; exact norm_mul_le _ _
 , eq_zero_of_map_eq_zero' x h:=by
    apply Tilt.ext; intro n
    have hp:=pow_norm_sharpPlus x n
    rw [h,pow_eq_zero_iff (pow_ne_zero _ p.2.ne_zero)] at hp
    rw [map_zero,stage_zero_iff,hp]
    positivity }
instance:NormedCommRing (Tilt p A):=
 { ringNorm.toNormedRing,(inferInstance:CommRing (Tilt p A)) with }
lemma norm_sharp (x:Tilt p A) : ‖sharp x‖ = ‖x‖ := by rfl
lemma norm_le_one (x:Tilt p A) : ‖x‖ ≤ 1:=sharp_norm_le_one x
lemma norm_pow (x:Tilt p A) (n:ℕ) : ‖x^n‖ = ‖x‖ ^ n:=by
 simp only [← norm_sharp,map_pow,WNice.power_norm]
instance:NormOneClass (Tilt p A):=⟨by rw [← norm_sharp,map_one,norm_one]⟩
instance:IsUltrametricDist (Tilt p A):=
 .isUltrametricDist_of_forall_norm_add_le_max_norm norm_sharp_add
lemma sharp_ext {x y:Tilt p A}
  (h : ∀ n:ℕ,sharp (phi (-n) x)=sharp (phi (-n) y)):x=y:=by
 apply Tilt.ext; intro n
 rw [← mk_sharpPlus_phi_neg, ← mk_sharpPlus_phi_neg,
  Subtype.ext (h n) (a1:=sharpPlus (phi (-n) x)) (a2:=sharpPlus (phi (-n) y))]
end Tilt
end BSD.H
end
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.H
section
universe u
variable (p:Nat.Primes) (A:Type u) [NormedCommRing A] [WNice A]
variable [WPrime p A]
structure FontModel where
 R:Type u
 [ring:CommRing R]
 [complete:IsAdicComplete (Ideal.span {(p:R)}) R]
 witt:R ≃+* WittVector p (Tilt p A)
noncomputable def fontModel:FontModel p A:={
 R:=WittVector p (Tilt p A)
 witt:=RingEquiv.refl _
}
def Font:Type u:=(fontModel p A).R
namespace Font
open WittVector
instance:CommRing (Font p A):=(fontModel p A).ring
instance:IsAdicComplete (Ideal.span {(p:Font p A)}) (Font p A):=
 (fontModel p A).complete
variable {p A}
def witt:Font p A ≃+* WittVector p (Tilt p A):=(fontModel p A).witt
def digit (i:ℕ) (x:Font p A):Tilt p A:=
 Tilt.phi (-i) ((witt x).coeff i)
def ofDigits (d:ℕ → Tilt p A):Font p A:=
 witt.symm (WittVector.mk p fun i => Tilt.phi i (d i))
lemma coeff_witt (x:Font p A) (i:ℕ):
  (witt x).coeff i=Tilt.phi i (x.digit i):=by
 rw [digit, ← Tilt.phi_add]; simp
lemma ext {x y:Font p A} (h : ∀ i,x.digit i=y.digit i):x=y:=by
 apply witt.injective
 exact WittVector.ext fun i => by rw [coeff_witt,coeff_witt,h]
@[simp] lemma digit_ofDigits (d:ℕ → Tilt p A) (i:ℕ):
  (ofDigits d).digit i=d i:=by
 rw [digit,ofDigits,witt.apply_symm_apply]
 change Tilt.phi _ (Tilt.phi _ _)=_
 rw [← Tilt.phi_add]; simp
@[simp] lemma digit_zero (i:ℕ):(0:Font p A).digit i=0:=by simp [digit]
def teich:Tilt p A →*₀ Font p A:=
 witt.symm.toRingHom.toMonoidWithZeroHom.comp
  { teichmuller p with map_zero':=teichmuller_zero p }
lemma witt_teich (x:Tilt p A):witt (teich x)=teichmuller p x:=
 witt.apply_symm_apply _
def lead:Font p A →+* Tilt p A:=constantCoeff.comp witt.toRingHom
lemma lead_eq_digit (x:Font p A):lead x=x.digit 0:=by
 change (witt x).coeff 0=_
 rw [coeff_witt,Nat.cast_zero,Tilt.phi_zero]
@[simp] lemma lead_teich (x:Tilt p A):lead (teich x)=x:=by
 change (witt (teich x)).coeff 0=_
 rw [witt_teich]
 rfl
@[simp] lemma digit_teich_zero (x:Tilt p A):(teich x).digit 0=x:=by
 simp [← lead_eq_digit]
@[simp] lemma digit_teich_pos (x:Tilt p A) (i:ℕ):
  (teich x).digit (i+1)=0:=by
 rw [digit,witt_teich,teichmuller_coeff_pos,map_zero]
 omega
lemma lead_surjective:Function.Surjective (lead:Font p A →+* _):=
 fun x => ⟨_,lead_teich x⟩
instance:Nontrivial (Tilt p A):=
 ⟨0,1,fun h => by simpa using congrArg norm h⟩
instance:Nontrivial (Font p A):=lead_surjective.nontrivial
lemma pow_dvd_sub (x y:Font p A) (n:ℕ):
  (p:Font p A)^n∣x-y ↔ ∀ i<n,x.digit i=y.digit i:=by
 rw [← map_dvd_iff (witt (p:=p) (A:=A)),map_sub,map_pow,map_natCast, ← Ideal.mem_span_singleton,
  mem_span_p_pow_iff_le_coeff_eq_zero, ← le_coeff_eq_iff_le_sub_coeff_eq_zero]
 simp [coeff_witt]
lemma pow_dvd (x:Font p A) (n:ℕ):
  (p:Font p A)^n∣x ↔ ∀ i<n,x.digit i=0:=by
 simpa using pow_dvd_sub x 0 n
lemma lead_zero (x:Font p A):lead x=0 ↔ (p:Font p A)∣x:=by
 simpa [lead_eq_digit] using (pow_dvd x 1).symm
@[simp] lemma digit_p_mul_zero (x:Font p A):((p:Font p A)*x).digit 0=0:=by
 rw [← lead_eq_digit,lead_zero]; exact dvd_mul_right _ _
@[simp] lemma digit_p_mul_succ (x:Font p A) (i:ℕ):
  ((p:Font p A)*x).digit (i+1)=x.digit i:=by
 rw [digit,map_mul,map_natCast,mul_comm,mul_charP_coeff_succ,
  ← Tilt.phi_one, ← Tilt.phi_add,digit,Nat.cast_succ]
 congr 2
 ring
lemma p_regular:IsRegular (p:Font p A):=by
 rw [Commute.isRegular_iff (Commute.all _)]
 exact fun _ _ h => Font.ext fun i => by simpa using congrArg (digit (i+1)) h
lemma digit_add_of_disjoint (x y:Font p A) (h : ∀ i,x.digit i=0∨y.digit i=0)
  (i:ℕ):(x+y).digit i=x.digit i+y.digit i:=by
 unfold digit
 rw [map_add,coeff_add_of_disjoint,map_add]
 simpa [coeff_witt] using h
def drop (x:Font p A):Font p A:=ofDigits fun i => x.digit (i+1)
@[simp] lemma digit_drop (x:Font p A) (i:ℕ):x.drop.digit i=x.digit (i+1):=by
 simp [drop]
@[simp] lemma digit_cons (a:Tilt p A) (x:Font p A) (i:ℕ):
  (teich a+(p:Font p A)*x).digit (i+1)=x.digit i:=by
 rw [digit_add_of_disjoint]
 · simp
 · rintro (_|i) <;> simp
lemma cons_drop (x:Font p A):teich (lead x)+(p:Font p A)*x.drop=x:=by
 apply Font.ext
 rintro (_|i)
 · rw [digit_add_of_disjoint]
   · simp [lead_eq_digit]
   · rintro (_|i) <;> simp
 · simp
@[simp] lemma digit_teich_mul (a:Tilt p A) (x:Font p A) (i:ℕ):
  (teich a*x).digit i=a*x.digit i:=by
 induction i generalizing x with
 | zero => simp [← lead_eq_digit]
 | succ i ih =>
   nth_rw 1 [← cons_drop x]
   rw [mul_add, ← map_mul,mul_left_comm,digit_cons,ih,digit_drop]
def phi (j:ℤ):Font p A ≃+* Font p A:=
 witt.trans ((RingEquiv.ofRingHom
  (map (Tilt.phi j).toRingHom)
  (map (Tilt.phi j).symm.toRingHom)
  (by ext; simp)
  (by ext; simp)).trans witt.symm)
@[simp] lemma digit_phi (x:Font p A) (j:ℤ) (i:ℕ):
  (phi j x).digit i=Tilt.phi j (x.digit i):=by
 simp [digit,phi, ← Tilt.phi_add,add_comm]
@[simp] lemma lead_phi (x:Font p A) (j:ℤ):lead (phi j x)=Tilt.phi j (lead x):=by
 simp [lead_eq_digit]
lemma phi_teich (x:Tilt p A) (j:ℤ):phi j (teich x)=teich (Tilt.phi j x):=by
 apply Font.ext; rintro (_|i) <;> simp
lemma phi_add (i j:ℤ) (x:Font p A):
  phi (i+j) x=phi i (phi j x):=by
 apply Font.ext; simp [Tilt.phi_add]
@[simp] lemma phi_zero (x:Font p A):phi 0 x=x:=by
 apply Font.ext; simp
def ghostPlus (j:ℤ):Font p A →+* BallRing A:=
 Tilt.eval.comp (witt.toRingHom.comp (phi j).toRingHom)
def ghost (j:ℤ):Font p A →+* A:=
 (ballRing A).subtype.comp (ghostPlus j)
lemma coe_ghostPlus (x:Font p A) (j:ℤ):(ghostPlus j x:A)=ghost j x:=by rfl
lemma ghost_phi (x:Font p A) (i j:ℤ):
  ghost i (phi j x)=ghost (i+j) x:=by
 simp [ghost,ghostPlus,phi_add]
lemma norm_ghost_le (x:Font p A) (j:ℤ) : ‖ghost j x‖ ≤ 1:=
 (ghostPlus j x).property
lemma ghost_teich (x:Tilt p A) (j:ℤ):ghost j (teich x)=Tilt.sharp (Tilt.phi j x):=by
 rw [← coe_ghostPlus, ← Tilt.coe_sharpPlus]
 change (Tilt.eval (witt (phi j (teich x))):A)=_
 rw [phi_teich,witt_teich,Tilt.eval_teichmuller]
lemma norm_sub_ghost_le (x:Font p A) (j:ℤ):
  ‖ghost j x-Tilt.sharp (Tilt.phi j (lead x))‖ ≤ (p:ℝ)⁻¹:=by
 nth_rw 1 [← cons_drop x]
 rw [map_add,ghost_teich,add_sub_cancel_left,map_mul,map_natCast,WPrime.norm_mul_p]
 exact mul_le_of_le_one_right (by positivity) (norm_ghost_le _ _)
lemma mk_ghostPlus_neg (x:Font p A) (n:ℕ):
  Ideal.Quotient.mk _ (ghostPlus (-n) x)=Tilt.stage n (lead x):=by
 change Ideal.Quotient.mk _ (Tilt.eval (witt (phi (-n) x)))=_
 rw [Tilt.mk_eval,coeff_witt,Nat.cast_zero,Tilt.phi_zero,digit_phi,Tilt.stage_phi_neg,
  zero_add,lead_eq_digit]
lemma ext_ghost {x y:Font p A} (h : ∀ j:ℤ,ghost j x=ghost j y):
  x=y:=by
 have hh {x y:Font p A} (h : ∀ j:ℤ,ghost j x=ghost j y):lead x=lead y:=by
  apply Tilt.ext
  intro n
  rw [← mk_ghostPlus_neg, ← mk_ghostPlus_neg,
   (Subtype.ext (h (-n)):ghostPlus (-n) x=ghostPlus (-n) y)]
 apply Font.ext
 intro i
 induction i generalizing x y with
 | zero => simpa only [← lead_eq_digit] using hh h
 | succ i ih =>
   rw [← digit_drop, ← digit_drop]
   apply ih
   intro j
   have h':=h j
   rw [← cons_drop x, ← cons_drop y,hh h,map_add,map_add, add_right_inj,map_mul,map_mul,map_natCast] at h'

   exact WPrime.isUnit_p.mul_right_inj.mp h'
def stage (k:ℕ):Font p A →+* WittVector p (ModP (BallRing A) p):=
 (map (Tilt.stage k)).comp witt.toRingHom
lemma coeff_stage_raw (x:Font p A) (k i:ℕ):
  (stage k x).coeff i=Tilt.stage k ((witt x).coeff i):=by rfl
lemma coeff_stage (x:Font p A) (k i:ℕ):
  (stage k x).coeff i=Tilt.stage 0 (Tilt.phi (i-(k:ℤ)) (x.digit i)):=by
 rw [coeff_stage_raw,coeff_witt,sub_eq_neg_add,Tilt.phi_add,
  Tilt.stage_phi_neg,zero_add]
lemma stage_compat (x:Font p A) (k:ℕ):
  WittVector.frobenius (stage (k+1) x)=stage k x:=by
 ext i
 rw [coeff_frobenius_charP,coeff_stage_raw,coeff_stage_raw,Tilt.stage_pow]
lemma stageSurj (f:ℕ → WittVector p (ModP (BallRing A) p))
  (hf : ∀ k,WittVector.frobenius (f (k+1))=f k):
  ∃ x:Font p A, ∀ k,stage k x=f k:=by
 choose a ha using fun i => Tilt.stage_surj (fun k => (f k).coeff i)
  (fun k => by rw [← coeff_frobenius_charP,hf])
 exact ⟨witt.symm (WittVector.mk p a),fun k => WittVector.ext fun i => by
  rw [coeff_stage_raw,witt.apply_symm_apply]; exact ha i k⟩
lemma ghost_approx (x:Font p A) (j:ℤ) (n k:ℕ) (hk:(n:ℤ)=j+k):
  Ideal.Quotient.mk _ (ghostPlus j x)=ghostComponentModPPow n (stage k x):=by
 change Ideal.Quotient.mk _ (Tilt.eval (witt (phi j x)))=_
 rw [Tilt.eval_approx]
 change ghostComponentModPPow n (stage n (phi j x))=_
 apply congrArg
 ext i
 rw [coeff_stage,coeff_stage,digit_phi, ← Tilt.phi_add,
  show (i:ℤ)-n+j=i-k by omega]
end Font
end
namespace Packet
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
structure Sector where
 axis:Axis
 dirs:Finset Base
lemma Sector.ext {a₁ a₂:Sector}
  (h1:a₁.axis=a₂.axis) (h2:a₁.dirs=a₂.dirs):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Sector.mk.injEq]
 exact ⟨h1,h2⟩
namespace Sector
variable (s:Sector)
def region:Set Plane:=
 {q | 0<horizontal s.axis q ∧ ∀ d∈s.dirs,⟪Base.plane d,q⟫≤0}
def share:ℝ:=
 Real.sqrt (2*Real.pi) * ∫ q in s.region,horizontal s.axis q ∂stdGaussian Plane
def full (e:Axis):Sector:=⟨e,∅⟩
@[simp] lemma axis_full (e:Axis):(full e).axis=e:=rfl
@[simp] lemma dirs_full (e:Axis):(full e).dirs = ∅ := rfl
open scoped Classical in
def slab (e z:Axis) (l r:ℝ):Sector:=
 ⟨e,{l•e.val-z.val,z.val-r•e.val}⟩
@[simp] lemma axis_slab (e z:Axis) (l r:ℝ):(slab e z l r).axis=e:=rfl
lemma mem_dirs_slab {e z:Axis} {l r:ℝ} {d:Base}:
  d∈(slab e z l r).dirs ↔ d=l•e.val-z.val∨d=z.val-r•e.val:=by
 simp [slab]
end Sector
structure Stamp where
 band:Band
 m:ℕ
lemma Stamp.ext {a₁ a₂:Stamp}
  (h1:a₁.band=a₂.band) (h2:a₁.m=a₂.m):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Stamp.mk.injEq]
 exact ⟨h1,h2⟩
namespace Stamp
variable (s:Stamp)
def mass:=s.m*s.band.mass
def len:=s.m*s.band.len
lemma mass_nonneg : 0 ≤ s.mass := mul_nonneg (Nat.cast_nonneg _) s.band.mass_pos.le
lemma len_nonneg : 0 ≤ s.len := mul_nonneg (Nat.cast_nonneg _) s.band.len_pos.le
end Stamp
structure Request where
 sector:Sector
 stamp:Stamp
 side:ℕ
lemma Request.ext {a₁ a₂:Request}
  (h1:a₁.sector=a₂.sector) (h2:a₁.stamp=a₂.stamp) (h3:a₁.side=a₂.side):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Request.mk.injEq]
 exact ⟨h1,h2,h3⟩
structure Quote where
 E:ℝ
 h:ℝ
lemma Quote.ext {a₁ a₂:Quote}
  (h1:a₁.E=a₂.E) (h2:a₁.h=a₂.h):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Quote.mk.injEq]
 exact ⟨h1,h2⟩
namespace Request
variable (r:Request)
def width:=Real.log r.side
def U (d:ℝ):=r.sector.share*(d*r.width-r.stamp.len)
def D (d:ℝ) (q:Quote):=r.U d-q.E
def X (d:ℝ) (q:Quote):=q.h-(r.stamp.mass/d)*q.E
def price (d P:ℝ) (q:Quote):=q.h+P*(r.D d q)⁺
end Request
end CurveBSD.BSD.H.Packet
end
section
open Filter
namespace CurveBSD.BSD.Common
open Function
def SupportedOn (S:Finset Nat.Primes) (n:ℕ):=
 ∀ p:Nat.Primes,(p:ℕ)∣n → p∈S
def Admissible (S:Finset Nat.Primes) (X:Type*):=
 SupportedOn S (Nat.card X)
def KilledBy (n:ℕ) (X:Type*) [AddCommGroup X]:=
 ∀ x:X,n•x=0
variable {S T:Finset Nat.Primes} {p:Nat.Primes} {m n:ℕ}
  {X Y Z:Type*}
namespace SupportedOn
end SupportedOn
section Groups
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {F:Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]
  {G:Type*} [FunLike G Y Z] [AddMonoidHomClass G Y Z]
namespace KilledBy
variable (X) in
lemma card:KilledBy (Nat.card X) X:=
 fun _ => addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
end KilledBy
end Groups
namespace Admissible
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {F:Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]
  {G:Type*} [FunLike G Y Z] [AddMonoidHomClass G Y Z]
end Admissible
open Filter
end CurveBSD.BSD.Common
end
