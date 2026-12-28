import Conjectures.Goldbach.Bsd386Dispersion.Volume010
import Conjectures.Goldbach.Bsd386Dispersion.Volume015
import Conjectures.Goldbach.Bsd386Dispersion.Volume023
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.FieldTheory.Finite.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.Common.ArtinRep
def euler {K:Type} [Field K] [NumberField K] [Places K] (A:ArtinRep K):
  Euler (FPlace K):=
 frobPoly false A.ρ
end CurveBSD.BSD.Common.ArtinRep
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory CategoryTheory Function
abbrev Br (K:Type) [Field K]:Type:=(unitsRep K).H 2
variable {F K L:Type} [Field F] [Field K] [Field L]
section
variable [Algebra K L] (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
def Br.res:Br K →+ Br L:=
 ((unitsRep K).restH (GalAbs.restrict i) 2 ≫
  (unitsRep.along i).H 2).hom.toAddMonoidHom
lemma Br.res_apply (x:Br K):
  Br.res i x =
   (unitsRep.along i).H 2 ((unitsRep K).restH (GalAbs.restrict i) 2 x):=rfl
end
namespace muRep
variable (n:ℕ)
section
variable [Algebra K L] (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
def res₂:(muRep K n).H 2 →+ (muRep L n).H 2:=
 ((muRep K n).restH (GalAbs.restrict i) 2 ≫
  (along n i).H 2).hom.toAddMonoidHom
lemma res₂_apply (x:(muRep K n).H 2):
  res₂ n i x =
   (along n i).H 2 ((muRep K n).restH (GalAbs.restrict i) 2 x):=rfl
end
variable (K)
def toBr:(muRep K n).H 2 →+ Br K:=
 ((toUnits K n).H 2).hom.toAddMonoidHom
lemma toBr_apply (x:(muRep K n).H 2):
  toBr K n x=(toUnits K n).H 2 x:=rfl
lemma toBr_res₂ {K:Type} [Field K] [Algebra K L]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (x:(muRep K n).H 2):
  toBr L n (res₂ n i x)=Br.res i (toBr K n x):=by
 rw [res₂_apply,toBr_apply,Br.res_apply,toBr_apply,
  ← ConcreteCategory.comp_apply (along n i |>.H 2), ← CRep.Hom.H_comp,
  along_toUnits,CRep.Hom.H_comp,ConcreteCategory.comp_apply]
 apply congrArg (ConcreteCategory.hom ((unitsRep.along i).H 2))
 exact ConcreteCategory.congr_hom (CRep.restH_naturality (toUnits K n) _ 2) x
variable [NeZero n]
lemma mem_range_toBr (x:Br K):
  (∃ y,toBr K n y=x) ↔ n•x=0:=by
 have he:CRep.Hom.H (n•𝟙 (unitsRep K)) 2=n•𝟙 _:=by
  let U:=unitsRep K
  let f:=CRep.HFunctor ℤ (GalAbs K) 2
  change f.map (n•𝟙 U)=n•𝟙 (f.obj U)
  rw [f.map_nsmul,f.map_id]
 refine (((strictSES K n).exact₂ 2).ex x).symm.trans ?_
 rw [he]
 rfl
end muRep
namespace Br
structure BHN where
 inv (F:Type) [NontriviallyNormedField F]:Br F →+ (AddCircle (1:ℚ))
 bijective_local (F:Type) [NontriviallyNormedField F] [LocalFld F]:
  Bijective (inv F)
 res_local {F E:Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
  [LocalFld F] [LocalFld E] [NormedAlgebra F E] [FiniteDimensional F E]
  (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E) (x:Br F):
  inv E (res i x)=Module.finrank F E•inv F x
 arch {K:Type} [Field K] [NumberField K] [Places K] (v:IPlace K):
  Injective (inv v.Completion) ∧
   ∀ t:(AddCircle (1:ℚ)),(∃ x,inv v.Completion x=t) ↔
    (if v.localDegree=1 then 2•t=0 else t=0)
 injective_global {K:Type} [Field K] [NumberField K] [Places K]
  (r:Ref K) (x:Br K):
  (∀ v:Place K,res (r v) x=0) → x=0
 finite_support {K:Type} [Field K] [NumberField K] [Places K]
  (r:Ref K) (x:Br K):
  {v:Place K | res (r v) x≠0}.Finite
 exact_global {K:Type} [Field K] [NumberField K] [Places K]
  (r:Ref K) (y : ∀ v:Place K,Br v.Completion) (hy:{v | y v≠0}.Finite):
  (∃ x, ∀ v,res (r v) x=y v) ↔ (∑ᶠ v:Place K,inv v.Completion (y v))=0
 res_independent {K L:Type} [Field K] [Field L] [Algebra K L]
  (i j:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  res i=res j
end Br
end CurveBSD.BSD.Common
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.Common.Br
open CurveBSD
open CategoryTheory CategoryTheory Function Topology
variable {F E:Type} [Field F] [Field E]
structure Char (F:Type) [Field F] where
 hom:GalAbs F →* Multiplicative QModZ
 open_ker:IsOpen (hom.ker:Set (GalAbs F))
namespace Char
variable (χ:Char F)
def val (g:GalAbs F):QModZ:=(χ.hom g).toAdd
lemma val_one:χ.val 1=0:=congrArg Multiplicative.toAdd (map_one χ.hom)
lemma val_mul (g h:GalAbs F):χ.val (g*h)=χ.val g+χ.val h:=
 congrArg Multiplicative.toAdd (map_mul χ.hom g h)
lemma mem_ker (g:GalAbs F):g∈χ.hom.ker ↔ χ.val g=0:=Iff.rfl
lemma eventual (g:GalAbs F) : ∀ᶠ g' in 𝓝 g,χ.val g'=χ.val g:=by
 have hc:Continuous (· / g):=continuous_id.div' continuous_const
 filter_upwards [hc.continuousAt (χ.open_ker.mem_nhds
  (show g/g∈χ.hom.ker by rw [div_self']; exact χ.hom.ker.one_mem))]
  with g' hg
 change χ.hom (g'/g)=1 at hg
 rw [map_div,div_eq_one] at hg
 exact congrArg Multiplicative.toAdd hg
lemma ext {χ ψ:Char F} (h : ∀ g,χ.val g=ψ.val g):χ=ψ:=by
 have he:χ.hom=ψ.hom:=DFunLike.ext _ _ h
 cases χ; cases ψ; cases he; rfl
instance [PerfectField F]:Finite χ.hom.range:=by
 have:=χ.hom.ker.quotient_finite_of_isOpen χ.open_ker
 exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange χ.hom).toEquiv
variable [Algebra F E] (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
def restrict:Char E where
 hom:=χ.hom.comp (GalAbs.restrict i).toMonoidHom
 open_ker:=χ.open_ker.preimage (GalAbs.restrict i).continuous
lemma val_restrict (g:GalAbs E):
  (χ.restrict i).val g=χ.val (GalAbs.restrict i g):=rfl
end Char
def rep (t:QModZ):ℚ:=Quotient.out t
lemma coe_rep (t:QModZ):(rep t:QModZ)=t:=Quotient.out_eq _
lemma int_of_coe_zero {q:ℚ} (h:(q:QModZ)=0) : ∃ i:ℤ,(i:ℚ)=q:=by
 obtain ⟨i,hi⟩:=AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff q).mp h)
 exact ⟨i,by simpa [zsmul_eq_mul] using hi⟩
lemma exists_carry (s t:QModZ):
  ∃ i:ℤ,(i:ℚ)=rep s+rep t-rep (s+t):=
 int_of_coe_zero (by rw [AddCircle.coe_sub,AddCircle.coe_add,coe_rep,coe_rep,coe_rep,sub_self])
def carry (s t:QModZ):ℤ:=(exists_carry s t).choose
lemma cast_carry (s t:QModZ):
  (carry s t:ℚ)=rep s+rep t-rep (s+t):=
 (exists_carry s t).choose_spec
lemma carry_cocycle (r s t:QModZ):
  carry s t-carry (r+s) t+carry r (s+t)=carry r s:=by
 apply_fun ((↑):ℤ → ℚ)
 · rw [Int.cast_add,Int.cast_sub,cast_carry,cast_carry,cast_carry,cast_carry,add_assoc]
   abel
 · exact Int.cast_injective
namespace Char
variable (χ:Char F)
open unitsRep
lemma continuous_eventual {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {f:X → Y}
  (hf : ∀ x, ∀ᶠ y in 𝓝 x,f y=f x):Continuous f:=
 continuous_iff_continuousAt.mpr fun x =>
  continuousAt_const.congr_of_eventuallyEq (hf x)
def cycle (x:Fˣ):(unitsRep F).cochains.X 2:=
 (⟨fun g => carry (χ.val (g 0)) (χ.val (g 1))•includeBase (.ofMul x),
  continuous_eventual fun g => by
   filter_upwards [(continuous_apply (0:Fin 2)).continuousAt.eventually (χ.eventual (g 0)),
    (continuous_apply (1:Fin 2)).continuousAt.eventually (χ.eventual (g 1))]
    with h h0 h1
   rw [h0,h1]⟩:(unitsRep F).Cochain 2)
lemma cycle_apply (x:Fˣ) (g):
  χ.cycle x g=carry (χ.val (g 0)) (χ.val (g 1))•includeBase (.ofMul x):=rfl
lemma d_cycle (x:Fˣ):
  (unitsRep F).cochains.d 2 (2+1) (χ.cycle x)=0:=by
 rw [show (unitsRep F).cochains.d 2 (2+1)=ModuleCat.ofHom ((unitsRep F).d 2)
   from (unitsRep F).cochains_d 2]
 refine ContinuousMap.ext fun g => (CRep.d_apply _ g).trans ?_
 have eq:(fun y => (unitsRep F).ρ (y 0)⁻¹ ((χ.cycle x:(unitsRep F).Cochain 2) (CRep.steps y))) =
   fun y => carry (χ.val (CRep.steps y 0)) (χ.val (CRep.steps y 1))•includeBase (.ofMul x):=by
  funext y
  change (unitsRep F).ρ _ (carry _ _•includeBase (.ofMul x))=_
  rw [map_zsmul,fixed_includeBase]
 rw [eq,Simplex.δ,Fin.sum_univ_four]
 generalize CRep.walk 1 g=y
 let d (i j:Fin 4):=χ.val (y i*(y j)⁻¹)
 let u:=includeBase (.ofMul x)
 change (1:ℤ)•carry (d 1 2) (d 2 3)•u+(-1:ℤ)•carry (d 0 2) (d 2 3)•u +
  (1:ℤ)•carry (d 0 1) (d 1 3)•u+(-1:ℤ)•carry (d 0 1) (d 1 2)•u=0
 have hd (i j k:Fin 4):d i j+d j k=d i k:=by
  unfold d
  rw [← χ.val_mul,mul_assoc,inv_mul_cancel_left]
 rw [one_smul,neg_one_zsmul,one_smul,neg_one_zsmul, ← sub_zsmul,
  ← add_zsmul, ← hd 0 1 2, ← hd 1 2 3,carry_cocycle,add_neg_cancel]
def symbol (x:Fˣ):Br F:=
 (unitsRep F).cochains.cls 2 (χ.cycle x) (χ.d_cycle x)
lemma symbol_mul (x y:Fˣ):χ.symbol (x*y)=χ.symbol x+χ.symbol y:=by
 unfold symbol
 rw [← CochainComplex.cls_add]
 refine CochainComplex.cls_congr _ _ (ContinuousMap.ext fun g => ?_)
 change χ.cycle _ g=χ.cycle _ g+χ.cycle _ g
 rw [cycle_apply,cycle_apply,cycle_apply,ofMul_mul,map_add,zsmul_add]
lemma symbol_one:χ.symbol 1=0:=by
 have h:=χ.symbol_mul 1 1
 rwa [mul_one,left_eq_add] at h
def symbolHom:Fˣ →* Multiplicative (Br F) where
 toFun x := .ofAdd (χ.symbol x)
 map_one':=congrArg Multiplicative.ofAdd χ.symbol_one
 map_mul' x y:=congrArg Multiplicative.ofAdd (χ.symbol_mul x y)
lemma symbol_div (x y:Fˣ):χ.symbol (x/y)=χ.symbol x-χ.symbol y:=
 congrArg Multiplicative.toAdd (map_div χ.symbolHom x y)
lemma symbol_zpow (x:Fˣ) (i:ℤ):χ.symbol (x^i)=i•χ.symbol x:=
 congrArg Multiplicative.toAdd (map_zpow χ.symbolHom x i)
lemma res_symbol [Algebra F E] (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
  (x:Fˣ):
  res i (χ.symbol x) =
   (χ.restrict i).symbol (Units.map (algebraMap F E).toMonoidHom x):=by
 unfold symbol
 rw [res_apply,CochainComplex.homologyMap_cls,CochainComplex.homologyMap_cls]
 refine CochainComplex.cls_congr _ _ (ContinuousMap.ext fun g => ?_)
 change (along i).hom (χ.cycle x (GalAbs.restrict i∘g)) =
  (χ.restrict i).cycle _ g
 rw [cycle_apply,cycle_apply,map_zsmul,along_includeBase]
 rfl
private lemma carry_square (r s t u:QModZ):
  carry s u-carry (r+s) (t+u)+carry r t =
   carry r s+carry t u-carry (r+t) (s+u):=by
 apply Int.cast_injective (α:=ℚ)
 simp only [Int.cast_add,Int.cast_sub,cast_carry]
 rw [add_add_add_comm r s]
 abel
lemma add_symbol (χ₁ χ₂:Char F) (h : ∀ g,χ.val g=χ₁.val g+χ₂.val g) (x:Fˣ):
  χ.symbol x=χ₁.symbol x+χ₂.symbol x:=by
 symm
 unfold symbol
 rw [← CochainComplex.cls_add, ← sub_eq_zero, ← CochainComplex.cls_sub,
   CochainComplex.cls_eq_zero_iff' _ 2 1 rfl]
 let u:=includeBase (.ofMul x)
 let k (g:GalAbs F):=carry (χ₁.val g) (χ₂.val g)
 let z:(unitsRep F).Cochain 1:=
  ⟨fun g => k (g 0)•u,continuous_eventual fun g => by
   filter_upwards [(continuous_apply (0:Fin 1)).continuousAt.eventually (χ₁.eventual (g 0)),
    (continuous_apply (0:Fin 1)).continuousAt.eventually (χ₂.eventual (g 0))]
    with g' h₁ h₂
   unfold k
   rw [h₁,h₂]⟩
 refine ⟨z, ?_⟩
 rw [show (unitsRep F).cochains.d 1 2=ModuleCat.ofHom ((unitsRep F).d 1)
  from (unitsRep F).cochains_d 1]
 refine ContinuousMap.ext fun g => (CRep.d_one z g).trans ?_
 change (unitsRep F).ρ (g 0) (k (g 1)•u)-k (_*_)•u+k (g 0)•u =
  χ₁.cycle x g+χ₂.cycle x g-χ.cycle x g
 unfold k u
 rw [map_zsmul,fixed_includeBase,sub_eq_add_neg, ← sub_zsmul, ← add_zsmul,
   val_mul,val_mul,carry_square,cycle_apply,cycle_apply,cycle_apply,
   sub_zsmul,add_zsmul,h,h,sub_eq_add_neg]
lemma symbol_trivial (h : ∀ g,χ.val g=0) (x:Fˣ):χ.symbol x=0:=
 left_eq_add.mp (χ.add_symbol χ χ (fun g => by rw [h,add_zero]) x)
end Char
lemma eq_torsion (A:AddSubgroup QModZ) [Finite A]:
  A=QModZ.torsion (Nat.card A):=by
 have h:A≤QModZ.torsion (Nat.card A):=by
  intro x hx
  rw [QModZ.mem_torsion]
  have t:=KilledBy.card A (⟨x,hx⟩:A)
  exact congrArg Subtype.val t
 exact AddSubgroup.eq_of_le_of_card_ge h (QModZ.card_torsion _).le
namespace Char
variable (χ:Char F)
def order:ℕ:=Nat.card χ.hom.range
variable [PerfectField F]
instance:NeZero χ.order:=⟨Nat.card_pos.ne'⟩
lemma mem_range (t:QModZ):
  Multiplicative.ofAdd t∈χ.hom.range ↔ χ.order•t=0:=by
 let A:AddSubgroup QModZ:=Subgroup.toAddSubgroup χ.hom.range
 have:Finite A:=inferInstanceAs (Finite χ.hom.range)
 change t∈A ↔ _
 rw [eq_torsion A,QModZ.mem_torsion]
 rfl
lemma order_val (g:GalAbs F):χ.order•χ.val g=0:=
 (χ.mem_range _).mp ⟨g,rfl⟩
def Label := ↥(QModZ.torsion χ.order)
deriving AddCommGroup
instance:Fintype χ.Label:=by
 unfold Label
 exact Fintype.ofFinite _
lemma card_label:Fintype.card χ.Label=χ.order:=
 Nat.card_eq_fintype_card.symm.trans (QModZ.card_torsion _)
def weight:χ.Label →+ QModZ:=(QModZ.torsion χ.order).subtype
omit [PerfectField F] in
lemma weight_injective:Injective χ.weight:=fun _ _ => Subtype.ext
def gen:χ.Label:=⟨QModZ.generator χ.order,by
 rw [QModZ.torsion_eq]
 exact AddSubgroup.mem_zmultiples _⟩
lemma gen_spans (t:χ.Label) : ∃ m:ℤ,m•χ.gen=t:=by
 have h:χ.weight t∈QModZ.torsion χ.order:=t.2
 rw [QModZ.torsion_eq] at h
 obtain ⟨m,hm⟩:=AddSubgroup.mem_zmultiples_iff.mp h
 exact ⟨m,χ.weight_injective ((map_zsmul χ.weight m χ.gen).trans hm)⟩
def label (g:GalAbs F):χ.Label:=⟨χ.val g,χ.order_val g⟩
lemma weight_label (g:GalAbs F):χ.weight (χ.label g)=χ.val g:=rfl
lemma label_surjective:Surjective χ.label:=by
 rintro ⟨t,ht⟩
 obtain ⟨g,hg⟩:=(χ.mem_range t).mpr ht
 exact ⟨g,χ.weight_injective (congrArg Multiplicative.toAdd hg)⟩
lemma label_one:χ.label 1=0:=χ.weight_injective χ.val_one
lemma label_mul (g h:GalAbs F):χ.label (g*h)=χ.label g+χ.label h:=
 χ.weight_injective (χ.val_mul g h)
lemma label_inv (g:GalAbs F):χ.label g⁻¹ = - χ.label g:=by
 rw [eq_neg_iff_add_eq_zero, ← label_mul,inv_mul_cancel,label_one]
lemma exists_offset:
  ∃ i:ℤ,(i:ℚ)=1/(χ.order:ℚ)-rep (χ.weight χ.gen):=
 int_of_coe_zero (by rw [AddCircle.coe_sub,coe_rep,sub_eq_zero]; rfl)
def notch (t:χ.Label):ℤ:=
 carry (χ.weight t) (χ.weight χ.gen)+χ.exists_offset.choose
lemma sum_notch : ∑ t:χ.Label,χ.notch t=1:=by
 let r (t:χ.Label):=rep (χ.weight t)
 have h (t:χ.Label):
   (χ.notch t:ℚ)=1/χ.order+(r t-r (t+χ.gen)):=by
  unfold notch r
  rw [Int.cast_add,cast_carry,χ.exists_offset.choose_spec,map_add]
  abel
 have hs : ∑ t:χ.Label,r (t+χ.gen) = ∑ t:χ.Label,r t:=
  Equiv.sum_comp (Equiv.addRight χ.gen) r
 apply Int.cast_injective (α:=ℚ)
 rw [Int.cast_sum,Int.cast_one]
 simp only [h]
 rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hs,sub_self,add_zero,
  Finset.sum_const,Finset.card_univ,card_label,nsmul_eq_mul,
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne χ.order))]
lemma notch_diff (t:χ.Label) (g:GalAbs F):
  carry (χ.weight (t+χ.gen)) (χ.val g)-carry (χ.weight t) (χ.val g) =
   χ.notch (t+χ.label g)-χ.notch t:=by
 unfold notch
 rw [add_sub_add_right_eq_sub,map_add,map_add,weight_label]
 apply Int.cast_injective (α:=ℚ)
 simp only [Int.cast_sub,cast_carry]
 rw [add_right_comm (χ.weight t) (χ.weight χ.gen) (χ.val g)]
 abel
end Char
end CurveBSD.BSD.Common.Br
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.Common.Br
open CategoryTheory CategoryTheory Function Topology
variable {F E:Type} [Field F] [Field E]
namespace Char
variable [PerfectField F] (χ:Char F)
instance:MulAction (GalAbs F) χ.Label where
 smul g t:=t-χ.label g
 one_smul t:=by change t-χ.label 1=_; rw [label_one,sub_zero]
 mul_smul g h t:=by
  change t-χ.label (g*h)=t-χ.label h-χ.label g
  rw [label_mul]
  abel
lemma smul_label (g:GalAbs F) (t:χ.Label):
  g•t=t-χ.label g:=rfl
instance:IsDiscreteAction (GalAbs F) χ.Label where
 eventual t g:=by
  filter_upwards [χ.eventual g] with g' hg
  have he:χ.label g'=χ.label g:=χ.weight_injective hg
  rw [smul_label,smul_label,he]
instance:MulAction.IsPretransitive (GalAbs F) χ.Label where
 exists_smul_eq t u:=by
  obtain ⟨g,hg⟩:=χ.label_surjective (t-u)
  exact ⟨g,by rw [smul_label,hg,sub_sub_cancel]⟩
lemma stabilizer_zero:
  MulAction.stabilizer (GalAbs F) (0:χ.Label)=χ.hom.ker:=by
 ext g
 rw [MulAction.mem_stabilizer_iff,smul_label,zero_sub,neg_eq_zero,mem_ker,
  ← χ.weight_injective.eq_iff,map_zero,weight_label]
abbrev perm:=(unitsRep F).perm χ.Label
lemma perm_action (g:GalAbs F) (x:χ.perm) (t:χ.Label):
  χ.perm.ρ g x t=(unitsRep F).ρ g (x (t+χ.label g)):=by
 rw [CRep.perm_ρ,smul_label,label_inv,sub_neg_eq_add]
lemma discrete:DiscreteTopology χ.perm:=
 inferInstanceAs (DiscreteTopology (χ.Label → _))
def diag:unitsRep F ⟶ χ.perm where
 hom:=LinearMap.pi (fun _ => LinearMap.id)
 comm _ _:=rfl
 cont:=continuous_of_discreteTopology
def augmentation:χ.perm ⟶ unitsRep F:=(unitsRep F).permSum χ.Label
noncomputable local instance projection610L77p1:BsdAux.TypeOf (@discrete) := @discrete
def diff:χ.perm ⟶ χ.perm where
 hom:=
  let p (t:χ.Label):χ.perm →ₗ[ℤ] unitsRep F:=LinearMap.proj t
  LinearMap.pi fun t => p (t+χ.gen)-p t
 comm g x:=by
  funext t
  change χ.perm.ρ g x (t+χ.gen)-χ.perm.ρ g x t=χ.perm.ρ g (fun t => x (t+χ.gen)-x t) t
  rw [perm_action,perm_action,perm_action,map_sub,add_right_comm]
 cont:=continuous_of_discreteTopology
lemma diff_mem (x:χ.perm):χ.augmentation (χ.diff x)=0:=by
 change ∑ t,(x (t+χ.gen)-x t)=0
 rw [Finset.sum_sub_distrib,sub_eq_zero]
 exact Equiv.sum_comp (Equiv.addRight χ.gen) x
def diff':χ.perm ⟶ χ.augmentation.ker where
 hom:=χ.diff.hom.codRestrict _ χ.diff_mem
 comm g x:=Subtype.ext (χ.diff.comm g x)
 cont:=continuous_of_discreteTopology
private lemma const_of_period {α:Type} (f:χ.Label → α)
  (h : ∀ t,f (t+χ.gen)=f t) (t:χ.Label):f t=f 0:=by
 obtain ⟨m,rfl⟩:=χ.gen_spans t
 induction m using Int.induction_on with
 | zero => rw [zero_smul]
 | succ n ih => rw [add_zsmul,one_smul,h,ih]
 | pred n ih => rw [← h,sub_zsmul,one_smul,neg_add_cancel_right,ih]
lemma diff_surjective:Surjective χ.diff':=by
 classical
 let q:=(LinearMap.range χ.diff.hom).mkQ
 let s (t:χ.Label):unitsRep F →ₗ[ℤ] χ.perm:=
  LinearMap.single ℤ (fun _ => unitsRep F) t
 have h (x:unitsRep F) (t:χ.Label):q (s t x)=q (s 0 x):=by
  refine χ.const_of_period (fun i => q (s i x)) (fun i => ?_) t
  symm
  rw [← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨s (i+χ.gen) x, ?_⟩
  funext u
  change Pi.single (M:=fun _ => unitsRep F) (i+χ.gen) x (u+χ.gen)-_ =
   Pi.single (M:=fun _ => unitsRep F) i x u-_
  rw [Pi.single_apply,add_left_inj,Pi.single_apply i]
  rfl
 rintro ⟨x,hx⟩
 change ∑ i,x i=0 at hx
 have e : ∑ i,s i (x i)=x:=Finset.univ_sum_single _
 have he:q x=0:=by
  rw [← e,map_sum,Finset.sum_congr rfl (fun i _ => h (x i) i),
   ← map_sum, ← map_sum,hx,map_zero,map_zero]
 obtain ⟨y,hy⟩:=(Submodule.Quotient.mk_eq_zero _).mp he
 exact ⟨y,Subtype.ext hy⟩
lemma sesDiff:CRep.StrictSES χ.diag χ.diff':=by
 have:DiscreteTopology χ.augmentation.ker:=
  inferInstanceAs (DiscreteTopology (LinearMap.ker χ.augmentation.hom))
 refine .of_discrete (fun x y h => congrFun h 0) (fun y => ?_) χ.diff_surjective
 constructor
 · intro h
   refine ⟨y 0, ?_⟩
   funext t
   symm
   exact χ.const_of_period y (fun u =>
    sub_eq_zero.mp (congrFun (congrArg Subtype.val h) u)) t
 · rintro ⟨x,rfl⟩
   exact Subtype.ext (funext fun _ => sub_self x)
def notchLift (x:unitsRep F):χ.perm:=
 fun t => χ.notch t•x
lemma augmentation_notchLift (x:unitsRep F):
  χ.augmentation (χ.notchLift x)=x:=by
 let f:ℤ →+ unitsRep F:=⟨⟨(· • x),zero_smul _ _⟩,add_zsmul x⟩
 change ∑ t,f (χ.notch t)=_
 rw [← map_sum,sum_notch]
 exact one_smul ℤ x
lemma sesAug:CRep.StrictSES χ.augmentation.kerι χ.augmentation:=
 χ.augmentation.strictSES_ker fun x => ⟨_,χ.augmentation_notchLift x⟩
open unitsRep
private def carryLift (x:Fˣ):χ.perm.cochains.X 1:=
 (⟨fun g t => carry (χ.weight t) (χ.val (g 0))•includeBase (.ofMul x),
  continuous_eventual fun g => by
   filter_upwards [(continuous_apply (0:Fin 1)).continuousAt.eventually (χ.eventual (g 0))]
    with h hh
   funext t
   rw [hh]⟩:χ.perm.Cochain 1)
private lemma diff_carryLift (x:Fˣ):
  χ.augmentation.kerι.cochains.f 1 (χ.diff'.cochains.f 1 (χ.carryLift x)) =
   χ.perm.cochains.d 0 1 (χ.perm.to0 (χ.notchLift (includeBase (.ofMul x)))):=by
 rw [CRep.d_to0]
 refine ContinuousMap.ext fun g => funext fun t => ?_
 let u:=includeBase (.ofMul x)
 change carry (χ.weight (t+χ.gen)) (χ.val (g 0))•u -
  carry (χ.weight t) (χ.val (g 0))•u =
  χ.perm.ρ (g 0) (χ.notchLift u) t-χ.notch t•u
 rw [sub_eq_add_neg, ← sub_zsmul,notch_diff,sub_zsmul,perm_action]
 unfold notchLift u
 rw [map_zsmul,fixed_includeBase,sub_eq_add_neg]
private lemma diag_cycle (x:Fˣ):
  χ.diag.cochains.f 2 (χ.cycle x) =
   χ.perm.cochains.d 1 2 (χ.carryLift x):=by
 rw [show χ.perm.cochains.d 1 2=ModuleCat.ofHom (χ.perm.d 1) from χ.perm.cochains_d 1]
 symm
 refine ContinuousMap.ext fun g => (CRep.d_one _ g).trans (funext fun t => ?_)
 let u:=includeBase (.ofMul x)
 change χ.perm.ρ (g 0) (fun s => carry (χ.weight s) (χ.val (g 1))•u) t -
  carry (χ.weight t) (χ.val (g 0*g 1))•u +
  carry (χ.weight t) (χ.val (g 0))•u=carry (χ.val (g 0)) (χ.val (g 1))•u
 unfold u
 rw [perm_action,map_add,weight_label,map_zsmul,fixed_includeBase,val_mul,
   sub_eq_add_neg, ← sub_zsmul, ← add_zsmul]
 congr 1
 rw [← carry_cocycle (χ.weight t) (χ.val (g 0)) (χ.val (g 1))]
 abel
private lemma δδ (x:Fˣ):
  χ.sesDiff.δ 1 (χ.sesAug.δ 0 ((unitsRep F).h0Equiv.symm (baseInv F (.ofMul x)))) =
   χ.symbol x:=by
 rw [CRep.h0Equiv_symm_apply,χ.sesAug.cochains.δ_cls 0 _ _ _ _ _ (χ.diff_carryLift x)]
 · exact χ.sesDiff.cochains.δ_cls 1 _ _ (χ.carryLift x) rfl _ (χ.diag_cycle x)
 · exact ContinuousMap.ext fun _ => χ.augmentation_notchLift _
variable [PerfectField E] [Algebra F E] [FiniteDimensional F E]
 (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
 (hi:(GalAbs.restrict i).range=χ.hom.ker)
private def comparison (j:ℤ):χ.perm.H j ⟶ (unitsRep E).H j:=
 CRep.mapH (GalAbs.restrict i)
  ((unitsRep F).permEval (GalAbs.restrict i) 0 (χ.stabilizer_zero.trans hi.symm)) j ≫
  (along i).H j
private lemma comparison_bijective (j:ℤ):
  Bijective (χ.comparison i hi j):=by
 let φ:=GalAbs.restrict i
 have he:IsOpenEmbedding φ:=GalAbs.restrict_isOpenEmbedding i
 let e:=(unitsRep F).permCoind φ he (0:χ.Label) (χ.stabilizer_zero.trans hi.symm)
 unfold comparison
 rw [← CRep.coindLift_shapiroH _ he]
 exact ConcreteCategory.bijective_of_isIso
  ((((CRep.HFunctor _ _ j).mapIso e ≪≫ CRep.shapiroH φ he _ j) ≪≫
    (CRep.HFunctor _ _ j).mapIso (asIso (along i))).hom)
include hi in
private lemma subsingleton_perm:Subsingleton (χ.perm.H 1):=
 ⟨fun _ _ => (χ.comparison_bijective i hi 1).1 ((unitsRep E).h1Equiv.injective
  (Subsingleton.elim _ _))⟩
omit [PerfectField E] [FiniteDimensional F E] in
private lemma comparison_diag (b:Br F):
  χ.comparison i hi 2 (χ.diag.H 2 b)=res i b:=by
 rw [comparison,ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (χ.diag.H 2),
   ← CRep.mapH_pre]
 let φ:=GalAbs.restrict i
 have he:χ.diag.res φ ≫ (unitsRep F).permEval φ 0 (χ.stabilizer_zero.trans hi.symm) =
   𝟙 _:=CRep.hom_ext fun _ => rfl
 rw [he]
 rfl
lemma res_eq_zero_iff_symbol
  (he:(GalAbs.restrict i).range=χ.hom.ker) (b:Br F):
  res i b=0 ↔ ∃ x:Fˣ,χ.symbol x=b:=by
 rw [← χ.comparison_diag i he,
   map_eq_zero_iff _ (χ.comparison_bijective i he 2).1]
 refine ((χ.sesDiff.exact₁ 1).ex b).trans ?_
 constructor
 · rintro ⟨y,rfl⟩
   have:Subsingleton (χ.perm.H (0+1)):=χ.subsingleton_perm i he
   obtain ⟨z,rfl⟩:=((χ.sesAug.exact₁ 0).ex y).mp (Subsingleton.elim ..)
   obtain ⟨a,rfl⟩:=(unitsRep F).h0Equiv.symm.surjective z
   obtain ⟨x,rfl⟩:=baseInv_surjective a
   exact ⟨x.toMul,(χ.δδ x.toMul).symm⟩
 · rintro ⟨x,rfl⟩
   exact ⟨_,χ.δδ x⟩
private lemma labels_of_quotient (H:Subgroup (GalAbs F))
  (h:MulAction.stabilizer (GalAbs F) (0:χ.Label)=H):
  ∃ e:GalAbs F ⧸ H ≃ χ.Label, ∀ g:GalAbs F,e ↑g=g•(0:χ.Label):=by
 subst H
 exact ⟨Equiv.ofBijective _ ⟨MulAction.injective_ofQuotientStabilizer _ _,fun t => by
   obtain ⟨g,rfl⟩:=MulAction.exists_smul_eq (GalAbs F) 0 t
   exact ⟨↑g,rfl⟩⟩,fun _ => rfl⟩
omit [PerfectField E] in
private lemma norm_sum (a:χ.perm.invariants) (x:Eˣ)
  (hx:along i (a.val 0)=includeBase (.ofMul x))
  (he:(GalAbs.restrict i).range=χ.hom.ker):
  χ.augmentation a.val =
   includeBase (.ofMul (Units.map (Algebra.norm F) x)):=by
 obtain ⟨e,hoe⟩:=χ.labels_of_quotient _ (χ.stabilizer_zero.trans he.symm)
 let v:=a.val
 have hv:unitsRep.val (v 0)=GalAbs.embedding i (x:E):=by
  apply i.injective
  exact (congrArg unitsRep.val hx).trans (GalAbs.embedding_commutes i _).symm
 have heval (q):unitsRep.val (v (e q))=GalAbs.cosetEquiv i q (x:E):=by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [hoe,GalAbs.cosetEquiv_mk]
    have h:v (g•0)=(unitsRep F).ρ g (v 0):=by
     have h0:χ.perm.ρ g v=v:=a.prop g
     exact (congrFun h0.symm _).trans (by rw [CRep.perm_ρ,inv_smul_smul])
    rw [h,val_ρ,hv]
    rfl
 apply unitsRep.ext
 change unitsRep.val (∑ t:χ.Label,v t) =
  algebraMap F _ (Algebra.norm F (x:E))
 have sum (s:Finset χ.Label):unitsRep.val (∑ t∈s,v t) =
   ∏ t∈s,unitsRep.val (v t):=by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,val_zero]
  | insert t s ht ih => rw [Finset.sum_insert ht,Finset.prod_insert ht,val_add,ih]
 let:=Fintype.ofEquiv _ e.symm
 rw [sum,Algebra.norm_eq_prod_embeddings,
  ← Equiv.prod_comp e (fun t => unitsRep.val (v t)),
  Finset.prod_congr rfl (fun q _ => heval q)]
 exact Equiv.prod_comp (GalAbs.cosetEquiv i) (fun σ => σ (x:E))
omit [PerfectField E] in
private lemma augmentation_norm (z:χ.perm.H 0) (x:Eˣ)
  (h:(unitsRep E).h0Equiv (χ.comparison i hi 0 z)=baseInv E (.ofMul x)):
  χ.augmentation.H 0 z =
   (unitsRep F).h0Equiv.symm (baseInv F (.ofMul (Units.map (Algebra.norm F) x))):=by
 rw [comparison,ConcreteCategory.comp_apply,CRep.h0Equiv_natural,
  CRep.h0Equiv_map] at h
 apply (unitsRep F).h0Equiv.injective
 rw [CRep.h0Equiv_natural,LinearEquiv.apply_symm_apply]
 exact Subtype.ext (χ.norm_sum i _ x (congrArg Subtype.val h) hi)
lemma symbol_eq_zero_iff_norm
  (he:(GalAbs.restrict i).range=χ.hom.ker) (x:Fˣ):
  χ.symbol x=0 ↔ ∃ y:Eˣ,Units.map (Algebra.norm F) y=x:=by
 rw [← χ.δδ x]
 have hδ (w):χ.sesDiff.δ 1 w=0 ↔ w=0:=by
  constructor
  · intro hw
    obtain ⟨t,rfl⟩:=((χ.sesDiff.exact₃ 1).ex _).mp hw
    have:=χ.subsingleton_perm i he
    rw [Subsingleton.elim t 0,map_zero]
  · rintro rfl
    exact map_zero _
 refine (hδ _).trans (((χ.sesAug.exact₃ 0).ex _).trans ?_)
 constructor
 · rintro ⟨z,hz⟩
   obtain ⟨y,hy⟩:=baseInv_surjective ((unitsRep E).h0Equiv (χ.comparison i he 0 z))
   refine ⟨y.toMul,Additive.ofMul.injective (baseInv_injective
    ((unitsRep F).h0Equiv.symm.injective ?_))⟩
   exact (χ.augmentation_norm i he z y.toMul hy.symm).symm.trans hz
 · rintro ⟨y,rfl⟩
   obtain ⟨t,ht⟩:=(unitsRep E).h0Equiv.surjective (baseInv E (.ofMul y))
   obtain ⟨z,rfl⟩:=(χ.comparison_bijective i he 0).2 t
   exact ⟨z,χ.augmentation_norm i he z y ht⟩
end Char
end CurveBSD.BSD.Common.Br
end
namespace CurveBSD.BSD.Common
open scoped BSD.LocalNorm ComplexConjugate
section Restrict
variable {K:Type*} [Field K] [CharZero K]
variable (n:ℕ) [NeZero n]
variable {L:Type*} [Field L] [CharZero L] [Algebra K L]
variable (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
lemma cycMod_galRestrict (g:GalAbs L):
  cycMod K n (GalAbs.restrict i g)=cycMod L n g:=
 (cycMod_restrict _ _ i.toRingHom (fun x ↦ (GalAbs.restrict_apply i g x).symm)).symm
lemma cyc_galRestrict (ℓ:Nat.Primes) (g:GalAbs L):
  cyc K ℓ (GalAbs.restrict i g)=cyc L ℓ g:=
 (cyc_restrict _ _ _ i.toRingHom (fun x ↦ (GalAbs.restrict_apply i g x).symm)).symm
end Restrict
variable {K:Type} [Field K] [NumberField K] [Places K]
section Infinite
variable (v:IPlace K)
end Infinite
section Ultra
variable {E:Type*} [NormedField E] [IsUltrametricDist E] {n:ℕ} [NeZero n]
lemma root_eq_one (hn : ‖(n:E)‖ = 1) (x:E) (hx:x^n=1) (h : ‖x-1‖ < 1):
  x=1:=by
 have hx':=(isOfFinOrder_iff_pow_eq_one.mpr ⟨n,NeZero.pos n,hx⟩).norm_eq_one
 have hpow (j:ℕ) : ‖x^j-1‖ < 1:=by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← sub_add_sub_cancel (x^j*x) x]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ h)
    rwa [← sub_one_mul,norm_mul,hx',mul_one]
 have hsum (k:ℕ) : ‖(∑ j∈Finset.range k,x^j)-k‖ < 1:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ih (hpow _))
 by_contra hne
 specialize hsum n
 rw [geom_sum_eq hne,hx,sub_self,zero_div,zero_sub,norm_neg,hn] at hsum
 exact lt_irrefl _ hsum
lemma roots_eq (hn : ‖(n:E)‖ = 1) {x y:E} (hx:x^n=1) (hy:y^n=1) (h : ‖x-y‖ < 1):
  x=y:=by
 have hy':=(isOfFinOrder_iff_pow_eq_one.mpr ⟨n,NeZero.pos n,hy⟩).norm_eq_one
 have hy0:y≠0:=norm_ne_zero_iff.mp (by rw [hy']; exact one_ne_zero)
 rw [← div_eq_one_iff_eq hy0]
 apply root_eq_one hn _ (by rw [div_pow,hx,hy,div_one])
 rwa [div_sub_one hy0,norm_div,hy',div_one]
end Ultra
section Local
variable {F:Type*} [NontriviallyNormedField F] [LocalFld F]
variable {n:ℕ} [NeZero n] {g:GalAbs F}
lemma cycMod_local_power (hn : ‖(n:F)‖ = 1) (m:ℕ)
  (h : ∀ x:AlgebraicClosure F, ‖x‖ ≤ 1 → ‖g x-x^m‖ < 1):
  (cycMod F n g).val=m:=by
 obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) n
 rw [cycMod_unique_nat _ hζ]
 apply roots_eq (n:=n)
 · simpa [hn] using norm_algebraMap (AlgebraicClosure F) (n:F)
 · rw [← map_pow,hζ.pow_eq_one,map_one]
 · rw [pow_right_comm,hζ.pow_eq_one,one_pow]
 · exact h _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,NeZero.pos n,hζ.pow_eq_one⟩).norm_eq_one.le
lemma cyc_local_power {ℓ:Nat.Primes} (hℓ : ‖(ℓ.val:F)‖ = 1) (m:ℕ)
  (h : ∀ x:AlgebraicClosure F, ‖x‖ ≤ 1 → ‖g x-x^m‖ < 1):
  (cyc F ℓ g).val=m:=by
 refine PadicInt.ext_of_toZModPow.mp fun j ↦ ?_
 rw [cyc_toZModPow,map_natCast]
 apply cycMod_local_power _ _ h
 rw [Nat.cast_pow,norm_pow,hℓ,one_pow]
lemma cycMod_localInertia (hn : ‖(n:F)‖ = 1) (hg:g∈localInertia F):
  cycMod F n g=1:=by
 apply Units.ext
 simpa using cycMod_local_power hn 1 (g:=g) fun x hx ↦ by rw [pow_one]; exact hg x hx
end Local
section Finite
variable (v:FPlace K)
lemma norm_nat_one {n:ℕ} (hn : ¬v.p.val∣n):
  ‖(n:v.Completion)‖ = 1:=by
 have h:=Padic.norm_natCast_eq_one_iff.mpr (v.p.2.coprime_iff_not_dvd.mpr hn)
 simpa [h] using norm_algebraMap v.Completion (n:ℚ_[v.p])
lemma norm_prime_one {ℓ:Nat.Primes} (h:v.p≠ℓ):
  ‖(ℓ.val:v.Completion)‖ = 1:=by
 apply norm_nat_one
 exact fun d ↦ h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.2 ℓ.2).mp d))
lemma cycMod_loc (n:ℕ) [NeZero n] (g:GalAbs v.Completion):
  cycMod K n (v.loc g)=cycMod v.Completion n g:=cycMod_galRestrict _ _ _
lemma cyc_loc (ℓ:Nat.Primes) (g:GalAbs v.Completion):
  cyc K ℓ (v.loc g)=cyc v.Completion ℓ g:=cyc_galRestrict _ _ _
lemma cycMod_inertia {n:ℕ} [NeZero n] (hn : ¬v.p.val∣n) {g:GalAbs K}
  (hg:g∈v.inertia):
  cycMod K n g=1:=by
 obtain ⟨x,hx,rfl⟩:=hg
 exact (cycMod_loc v n x).trans (cycMod_localInertia (norm_nat_one v hn) hx)
end Finite
end BSD.Common
section
open scoped ComplexConjugate
namespace BSD.Common
variable {K E:Type} [Field K] [Field E] [Algebra K E] [Normal K E] [FiniteDimensional K E]
namespace FiniteRep
variable (U:FiniteRep ℂ Gal(E/K))
def artinWith (i:E →ₐ[K] AlgebraicClosure K):ArtinRep K where
 toFiniteRep:=U.pull (GalAbs.quotient i).toMonoidHom
 openKer:=by
  apply Subgroup.isOpen_mono _ (GalAbs.quotient_openKer i)
  intro g hg
  change GalAbs.quotient i g=1 at hg
  change U.ρ (GalAbs.quotient i g)=1
  rw [hg,map_one]
abbrev artin:ArtinRep K:=U.artinWith IsAlgClosed.lift
lemma character_artinWith (i:E →ₐ[K] AlgebraicClosure K) (g:GalAbs K):
  (U.artinWith i).character g=U.character (GalAbs.quotient i g):=rfl
lemma character_artin (i:E →ₐ[K] AlgebraicClosure K) (g:GalAbs K):
  U.artin.character g=U.character (GalAbs.quotient i g):=by
 obtain ⟨σ,hσ⟩:=GalAbs.quotient_conj IsAlgClosed.lift i
 rw [artin,character_artinWith,hσ]
 exact U.ρ.char_conj ..
end FiniteRep
namespace Irr
variable (r:Irr Gal(E/K))
def artin:ArtinRep K:=(FiniteRep.of r.rep).artin
@[simp] theorem dim_artin:r.artin.dim=r.d:=by
 change Module.finrank ℂ (Fin r.d → ℂ)=_
 simp
lemma character_artin (i:E →ₐ[K] AlgebraicClosure K) (g:GalAbs K):
  r.artin.character g=r.char (GalAbs.quotient i g):=
 ((FiniteRep.of r.rep).character_artin i g).trans (congrFun r.character_rep _)
@[simp] theorem character_artin_star (g:GalAbs K):
  (star r).artin.character g=conj (r.artin.character g):=by
 simp [character_artin _ IsAlgClosed.lift]
@[simp] theorem character_artin_one (g:GalAbs K):
  (1:Irr Gal(E/K)).artin.character g=1:=by
 simp [character_artin _ IsAlgClosed.lift]
end Irr
namespace ArtinRep
variable [CharZero K]
lemma exists_artin (A:ArtinRep K):
  ∃ (L:FiniteGaloisIntermediateField K (AlgebraicClosure K))
   (U:FiniteRep ℂ Gal(L/K)),A=U.artin:=by
 rcases A with ⟨⟨V,ρ⟩,hρ⟩
 obtain ⟨L,hL⟩:=GalAbs.exists_quotient_ker_le ρ.ker hρ
 let i:L →ₐ[K] AlgebraicClosure K:=IsAlgClosed.lift
 rw [GalAbs.quotient_ker_eq _ i] at hL
 obtain ⟨τ,rfl⟩:=exists_factor_of_surjective (GalAbs.quotient i).toMonoidHom
  (GalAbs.quotient_surjective i) ρ hL
 exact ⟨L,FiniteRep.of τ,rfl⟩
end ArtinRep
end BSD.Common
end
section
open Module
open scoped ComplexConjugate BigOperators
namespace BSD.Common
section Trace
variable {G Q V:Type*} [Group G] [Group Q] [Fintype Q]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
lemma trace_inertia (ρ:Representation ℂ G V) (H:Subgroup G) (φ:H →* Q)
  (h:φ.ker≤ρ.ker.comap H.subtype) (s:Q → H) (hs:Function.RightInverse s φ)
  (g:Subgroup.normalizer (H:Set G)):
  (inertiaRep ρ H).character g=𝔼 x,ρ.character ((g:G)*s x):=by
 have he (x y:H) (hx:φ x=φ y):ρ x=ρ y:=by
  have hxy:x*y⁻¹∈φ.ker:=by simp [hx]
  have hρ:ρ (x*y⁻¹:H)=1:=h hxy
  rw [← mul_one (ρ x), ← map_one ρ, ← inv_mul_cancel (y:G),
   map_mul, ← mul_assoc, ← map_mul]
  simpa using congrArg (· * ρ y) hρ
 let P:=(Fintype.card Q:ℂ)⁻¹ • ∑ x,ρ (s x)
 have hHP (y:H):ρ y*P=P:=by
  dsimp [P]
  rw [mul_smul_comm,Finset.mul_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft (φ y))
  intro x
  rw [← map_mul]
  exact he (y*s x) _ (by rw [map_mul,hs,hs]; rfl)
 let i:=(inertiaSpace ρ H).subtype
 let p:=(inertiaRep ρ H g) ∘ₗ P.codRestrict (inertiaSpace ρ H)
  (fun v y => DFunLike.congr_fun (hHP y) v)
 have hp:p ∘ₗ i=inertiaRep ρ H g:=by
  refine LinearMap.ext fun v => Subtype.ext ?_
  change ρ g (P v)=ρ g v
  congr 1
  have hv (x:Q):ρ (s x) v=v:=v.2 (s x)
  simp [P,LinearMap.sum_apply,hv]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (NeZero.ne _)]
 rw [Representation.character, ← hp,LinearMap.trace_comp_comm']
 change LinearMap.trace ℂ V (ρ g*P)=_
 simp [P,Finset.mul_sum,Fintype.expect_eq_sum_div_card,
  Representation.character,div_eq_inv_mul]
end Trace
namespace ArtinRep
variable {K ι:Type} [Field K]
lemma trace_sample [CharZero K] [Finite ι] (A:ι → ArtinRep K)
  (H:Subgroup (GalAbs K)) (g:Subgroup.normalizer (H:Set (GalAbs K))):
  ∃ (Q:Type) (_:Fintype Q) (s:Q → H), ∀ i,
   (inertiaRep (A i).ρ H).character g=𝔼 x,(A i).character ((g:GalAbs K)*s x):=by
 let φ:H →* ∀ i,(A i).Image:=
  MonoidHom.pi fun i => (QuotientGroup.mk' (A i).ρ.ker).comp H.subtype
 let : ∀ i,Finite (A i).Image:=fun i => (A i).finite_image
 let:=Fintype.ofFinite φ.range
 obtain ⟨s,hs⟩:=φ.rangeRestrict_surjective.hasRightInverse
 refine ⟨φ.range,inferInstance,s,fun i => trace_inertia _ _ φ.rangeRestrict ?_ s hs g⟩
 intro x hx
 have h:φ x=1:=congrArg Subtype.val (show φ.rangeRestrict x=1 from hx)
 change (x:GalAbs K)∈(A i).ρ.ker
 exact (QuotientGroup.eq_one_iff _).mp (congrFun h i)
variable [Fintype ι]
def Combo (A:ArtinRep K) (B:ι → ArtinRep K) (c:ι → ℤ):Prop:=
 ∀ g,A.character g = ∑ i,(c i:ℂ)*(B i).character g
def Conj (A B:ArtinRep K):Prop:=
 ∀ g,A.character g=conj (B.character g)
@[simp] lemma character_one (A:ArtinRep K):
  A.character 1=A.dim:=
 A.ρ.char_one
lemma invDim_eq (A:ArtinRep K):
  A.invDim=finrank ℂ (inertiaSpace A.ρ ⊤):=by
 have he:inertiaSpace A.ρ ⊤=A.ρ.invariants:=by
  ext
  rw [mem_inertiaSpace]
  exact ⟨fun h g => h g trivial,fun h g _ => h g⟩
 rw [he]
namespace Combo
variable {A:ArtinRep K} {B:ι → ArtinRep K} {c:ι → ℤ}
lemma dim (h:Combo A B c):(A.dim:ℤ) = ∑ i,c i*(B i).dim:=by
 apply Int.cast_injective (α:=ℂ)
 simpa using h 1
variable [CharZero K]
lemma inertia (h:Combo A B c) (H:Subgroup (GalAbs K))
  (g:Subgroup.normalizer (H:Set (GalAbs K))):
  (inertiaRep A.ρ H).character g =
   ∑ i,(c i:ℂ)*(inertiaRep (B i).ρ H).character g:=by
 obtain ⟨Q,_,s,hs⟩:=trace_sample (fun i => Option.elim i A B) H g
 have hi (i:ι):(inertiaRep (B i).ρ H).character g =
   𝔼 x,(B i).character ((g:GalAbs K)*s x):=hs (some i)
 refine (hs none).trans ?_
 unfold Combo at h
 simp_rw [Option.elim_none,h,Finset.expect_sum_comm,hi,Finset.mul_expect]
lemma inertiaDim (h:Combo A B c) (H:Subgroup (GalAbs K)):
  (finrank ℂ (inertiaSpace A.ρ H):ℤ) =
   ∑ i,c i*finrank ℂ (inertiaSpace (B i).ρ H):=by
 apply Int.cast_injective (α:=ℂ)
 simpa [Representation.char_one] using h.inertia H 1
lemma invDim (h:Combo A B c):(A.invDim:ℤ) = ∑ i,c i*(B i).invDim:=by
 simp_rw [invDim_eq]
 exact h.inertiaDim _
end Combo
namespace Conj
variable {A B:ArtinRep K}
lemma dim (h:Conj A B):A.dim=B.dim:=by
 simpa using h 1
variable [CharZero K]
lemma inertia (h:Conj A B) (H:Subgroup (GalAbs K))
  (g:Subgroup.normalizer (H:Set (GalAbs K))):
  (inertiaRep A.ρ H).character g=conj ((inertiaRep B.ρ H).character g):=by
 obtain ⟨Q,_,s,hs⟩:=trace_sample (fun i => cond i A B) H g
 refine (hs true).trans (Eq.trans ?_ (congrArg _ (hs false).symm))
 unfold Conj at h
 simp [h,Fintype.expect_eq_sum_div_card]
lemma inertiaDim (h:Conj A B) (H:Subgroup (GalAbs K)):
  finrank ℂ (inertiaSpace A.ρ H)=finrank ℂ (inertiaSpace B.ρ H):=by
 simpa [Representation.char_one] using h.inertia H 1
lemma invDim (h:Conj A B):A.invDim=B.invDim:=by
 rw [invDim_eq,invDim_eq]
 exact h.inertiaDim _
end Conj
lemma conj_dual [CharZero K] (A:ArtinRep K):Conj A.dual A:=
 A.character_dual
lemma invDim_le (A:ArtinRep K):A.invDim≤A.dim:=
 Submodule.finrank_le _
@[simp] lemma invDim_triv:(triv K).invDim=1:=by
 have:(triv K).ρ.invariants=⊤:=eq_top_iff.mpr fun _ _ _ => rfl
 rw [FiniteRep.invDim,this,finrank_top]
 exact dim_triv
end ArtinRep
end BSD.Common
namespace BSD.Common
variable {K E:Type} [Field K] [Field E] [Algebra K E]
  [Normal K E] [FiniteDimensional K E]
namespace FiniteRep
variable (U:FiniteRep ℂ Gal(E/K))
lemma character_inertia_artin (i:E →ₐ[K] AlgebraicClosure K)
  (H:Subgroup (GalAbs K)) (g:Subgroup.normalizer (H:Set (GalAbs K))):
  (inertiaRep U.artin.ρ H).character g =
   (Law.coset (H.map (GalAbs.quotient i).toMonoidHom) (GalAbs.quotient i g)).expect
    U.character:=by
 let φ:=(GalAbs.quotient i).toMonoidHom
 let Q:=H.map φ
 let q:H →* Q:=(φ.comp H.subtype).codRestrict Q (fun x => ⟨x,x.2,rfl⟩)
 have hq:Function.Surjective q:=by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩
 obtain ⟨s,hs⟩:=hq.hasRightInverse
 have he (x:Q):GalAbs.quotient i (s x)=x:=congrArg Subtype.val (hs x)
 have hk:q.ker≤U.artin.ρ.ker.comap H.subtype:=by
  intro x hx
  have hi:(x:GalAbs K)∈(GalAbs.quotient i).ker:=
   show φ x=1 from congrArg Subtype.val (show q x=1 from hx)
  rw [GalAbs.quotient_ker_eq i IsAlgClosed.lift] at hi
  change U.ρ (GalAbs.quotient IsAlgClosed.lift x)=1
  rw [show GalAbs.quotient _ _=1 from hi,map_one]
 let:=Fintype.ofFinite Q
 rw [trace_inertia _ _ q hk s hs]
 change _=(Law.coset Q _).expect U.character
 rw [Law.expect_coset,Fintype.expect_eq_sum_div_card]
 simp_rw [← show U.artin.character=U.artin.ρ.character from rfl,
  U.character_artin i,map_mul,he]
 simp [Complex.real_smul,Nat.card_eq_fintype_card,div_eq_inv_mul]
lemma invDim_artin:U.artin.invDim=U.invDim:=by
 change finrank ℂ U.artin.ρ.invariants=finrank ℂ U.ρ.invariants
 apply congrArg (fun S:Submodule ℂ U => finrank ℂ S)
 ext x
 constructor
 · intro h σ
   obtain ⟨g,rfl⟩:=GalAbs.quotient_surjective IsAlgClosed.lift σ
   exact h g
 · intro h g
   exact h _
end FiniteRep
namespace Irr
variable (r:Irr Gal(E/K))
lemma invDim_artin [Decidable (r=1)]:
  r.artin.invDim=if r=1 then 1 else 0:=by
 classical
 rw [artin,FiniteRep.invDim_artin]
 apply Nat.cast_injective (R:=ℂ)
 change (finrank ℂ r.rep.invariants:ℂ)=_
 let:=Fintype.ofFinite Gal(E/K)
 rw [← Representation.character_invariants_dim,character_rep]
 by_cases h:r=1
 · simp [h]
 · simpa [h] using orthogonality r 1
end Irr
end BSD.Common
end
end CurveBSD
section
open CurveBSD
namespace CurveBSD
open CurveBSD
open MeasureTheory Module
namespace BSD.Common.ArtinRep
section Conductor
variable {K:Type} [Field K] [NumberField K] [Places K]
  (A:ArtinRep K)
def codim (v:FPlace K) (r:ℝ):ℝ:=
 (A.dim:ℝ)-finrank ℂ (A.ρ.pull (v.absUpper r).subtype).invariants
def conductorExp (v:FPlace K):ℝ:=
 ∫ r in Set.Ioi (-1:ℝ),A.codim v r
def logConductor:ℝ:=
 ∑' v:FPlace K,Real.log v.q*A.conductorExp v
lemma codim_nonneg (v:FPlace K) (r:ℝ):0≤A.codim v r:=
 sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_le _))
lemma conductorExp_nonneg (v:FPlace K):0≤A.conductorExp v:=
 integral_nonneg (A.codim_nonneg v)
lemma logConductor_nonneg:0≤A.logConductor:=
 tsum_nonneg fun v => mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr v.one_lt_q.le))
  (A.conductorExp_nonneg v)
end Conductor
lemma qbarConj_sq:qbarConj^2=1:=
 by rw [sq,qbarConj_mul_qbarConj]
variable (A:ArtinRep ℚ)
def dPlus:ℕ:=finrank ℂ (1-A.ρ qbarConj).ker
def dMinus:ℕ:=finrank ℂ (1+A.ρ qbarConj).ker
lemma even_dim {V:Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (T:Module.End ℂ V) (h:T^2=1):
  (finrank ℂ (1-T).ker:ℂ)=(finrank ℂ V+LinearMap.trace ℂ V T)/2:=by
 have hp:LinearMap.IsProj (1-T).ker ((2:ℂ)⁻¹•(1+T)):=by
  constructor
  · intro x
    have hx:T (T x)=x:=DFunLike.congr_fun (show T*T=1 from h) x
    simp [hx,add_comm]
  · intro x hx
    have e:T x=x:=(sub_eq_zero.mp hx).symm
    simp [e, ← two_smul ℂ]
 rw [← hp.trace,map_smul,map_add,LinearMap.trace_one,smul_eq_mul,div_eq_inv_mul]
lemma dPlus_eq:(A.dPlus:ℂ)=(A.dim+A.character qbarConj)/2:=
 even_dim _ (by rw [← map_pow,qbarConj_sq,map_one])
lemma dMinus_eq:(A.dMinus:ℂ)=(A.dim-A.character qbarConj)/2:=by
 rw [dMinus, ← sub_neg_eq_add,even_dim]
 · rw [map_neg, ← sub_eq_add_neg]; rfl
 · rw [neg_sq, ← map_pow,qbarConj_sq,map_one]
lemma dPlus_add_dMinus:A.dPlus+A.dMinus=A.dim:=by
 apply Nat.cast_injective (R:=ℂ)
 rw [Nat.cast_add,dPlus_eq,dMinus_eq]
 ring
lemma character_qbarConj:
  A.character qbarConj=(A.dPlus:ℂ)-A.dMinus:=by
 rw [dPlus_eq,dMinus_eq]
 ring
@[simp] lemma dPlus_triv:(triv ℚ).dPlus=1:=by
 apply Nat.cast_injective (R:=ℂ)
 rw [dPlus_eq]
 norm_num
@[simp] lemma dMinus_triv:(triv ℚ).dMinus=0:=by
 apply Nat.cast_injective (R:=ℂ)
 rw [dMinus_eq]
 simp
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma codim_zero_of_ker (B:ArtinRep K) (v:FPlace K) (r:ℝ)
  (h:v.absUpper r≤B.ρ.ker):B.codim v r=0:=by
 have:(B.ρ.pull (v.absUpper r).subtype).invariants=⊤:=by
  rw [eq_top_iff]
  intro x _ σ
  change B.ρ σ x=x
  rw [show B.ρ _=1 from h σ.2]
  rfl
 rw [codim,this]
 simp [FiniteRep.dim]
@[simp] lemma codim_triv (v:FPlace K) (r:ℝ):(triv K).codim v r=0:=
 codim_zero_of_ker _ _ _ (fun _ _ => rfl)
@[simp] lemma conductorExp_triv (v:FPlace K):(triv K).conductorExp v=0:=by
 simp [conductorExp]
@[simp] lemma logConductor_triv:(triv K).logConductor=0:=by
 simp [logConductor]
end BSD.Common.ArtinRep
namespace BSD.Common.ArtinRep
open scoped ComplexConjugate
variable {ι:Type} [Fintype ι]
section Rational
variable {A A':ArtinRep ℚ} {B:ι → ArtinRep ℚ} {c:ι → ℤ}
lemma Combo.dPlus (h:Combo A B c):
  (A.dPlus:ℤ) = ∑ i,c i*(B i).dPlus:=by
 apply Int.cast_injective (α:=ℂ)
 have he:(A.dim:ℂ) = ∑ i,(c i:ℂ)*(B i).dim:=by exact_mod_cast h.dim
 simp [dPlus_eq,he,h qbarConj, ← Finset.sum_add_distrib,Finset.sum_div,
  mul_add, ← mul_div_assoc]
lemma Combo.dMinus (h:Combo A B c):
  (A.dMinus:ℤ) = ∑ i,c i*(B i).dMinus:=by
 apply Int.cast_injective (α:=ℂ)
 have he:(A.dim:ℂ) = ∑ i,(c i:ℂ)*(B i).dim:=by exact_mod_cast h.dim
 simp [dMinus_eq,he,h qbarConj, ← Finset.sum_sub_distrib,Finset.sum_div,
  mul_sub, ← mul_div_assoc]
lemma Conj.at_qbarConj (h:Conj A A'):
  A.character qbarConj=A'.character qbarConj:=by
 rw [h qbarConj,character_qbarConj]
 simp
lemma Conj.dPlus (h:Conj A A'):A.dPlus=A'.dPlus:=by
 apply Nat.cast_injective (R:=ℂ)
 rw [dPlus_eq,dPlus_eq,h.dim,h.at_qbarConj]
lemma Conj.dMinus (h:Conj A A'):A.dMinus=A'.dMinus:=by
 apply Nat.cast_injective (R:=ℂ)
 rw [dMinus_eq,dMinus_eq,h.dim,h.at_qbarConj]
end Rational
variable {K:Type} [Field K] [NumberField K] [Places K]
  {A A':ArtinRep K} {B:ι → ArtinRep K} {c:ι → ℤ}
lemma Combo.codim (h:Combo A B c) (v:FPlace K) (r:ℝ):
  A.codim v r = ∑ i,(c i:ℝ)*(B i).codim v r:=by
 simp_rw [ArtinRep.codim,mul_sub,Finset.sum_sub_distrib]
 congr 1
 · exact_mod_cast h.dim
 · exact_mod_cast h.inertiaDim (v.absUpper r)
lemma Conj.codim (h:Conj A A') (v:FPlace K) (r:ℝ):
  A.codim v r=A'.codim v r:=by
 unfold ArtinRep.codim
 rw [h.dim]
 congr 2
 exact h.inertiaDim (v.absUpper r)
lemma Conj.conductorExp (h:Conj A A') (v:FPlace K):
  A.conductorExp v=A'.conductorExp v:=by
 simp_rw [ArtinRep.conductorExp,h.codim]
lemma Conj.logConductor (h:Conj A A'):
  A.logConductor=A'.logConductor:=by
 simp_rw [ArtinRep.logConductor,h.conductorExp]
end BSD.Common.ArtinRep
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace Sch
instance:HasFiniteLimits (Sch R):=
 ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence (toOver R)⟩
variable {P X Y Z:Sch R}
structure PtPullback (p:P ⟶ X) (q:P ⟶ Y) (u:X ⟶ Z) (v:Y ⟶ Z):Prop where
 w:p ≫ u=q ≫ v
 ext {S:Type} [CommRing S] {f:R →+* S} {z z':P.pt f}
  (h:p.app f z=p.app f z') (k:q.app f z=q.app f z'):z=z'
 lift {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f) (y:Y.pt f)
  (e:u.app f x=v.app f y) : ∃ z,p.app f z=x∧q.app f z=y
variable {p:P ⟶ X} {q:P ⟶ Y} {u:X ⟶ Z} {v:Y ⟶ Z}
lemma PtPullback.of (h:IsPullback p q u v):PtPullback p q u v where
 w:=h.w
 ext {S} _ {f z z'} a b:=
  (P.ofPtEquiv f).injective (by
   change P.ofPt z=_
   apply h.hom_ext <;> change _=P.ofPt z' ≫ _ <;> rw [ofPt_comp,ofPt_comp]
   · rw [a]
   · rw [b])
 lift {S} _ {f} x y e:=by
  obtain ⟨t,ht,kt⟩:=h.exists_lift (X.ofPt x) (Y.ofPt y)
   (by rw [ofPt_comp,ofPt_comp,e])
  exact ⟨_,by rw [← comp_app,ht,ofPt_app_id],by rw [← comp_app,kt,ofPt_app_id]⟩
lemma PtPullback.pb (h:PtPullback p q u v):IsPullback p q u v:=by
 apply IsPullback.mk' h.w
 · intro W a b ha hb
   exact hom_ext (fun f x => h.ext (congrArg (fun φ:Sch.NatHom _ _ => φ.app f x) ha) (congrArg (fun φ:Sch.NatHom _ _ => φ.app f x) hb))
 · intro W a b e
   have lift {S} [CommRing S] (f:R →+* S) (x:W.pt f):
     ∃ z,p.app f z=a.app f x∧q.app f z=b.app f x:=
    h.lift _ _ (congrArg (fun φ:Sch.NatHom _ _ => φ.app f x) e)
   choose t ht kt using @lift
   refine ⟨⟨t,?_⟩,hom_ext ht,hom_ext kt⟩
   intro S T _ _ f g i hi x
   apply h.ext
   · rw [ht,p.naturality,ht,a.naturality]
   · rw [kt,q.naturality,kt,b.naturality]
lemma pb_scheme (h:IsPullback p q u v):
  IsPullback p.scheme.left q.scheme.left u.scheme.left v.scheme.left:=
 (h.map (toOver R)).map (Over.forget _)
lemma PtPullback.scheme (h:PtPullback p q u v):
  IsPullback p.scheme.left q.scheme.left u.scheme.left v.scheme.left:=
 pb_scheme h.pb
variable (u v)
abbrev FiberPair (f:R →+* S):=
 {z:X.pt f×Y.pt f // u.app f z.1=v.app f z.2}
section
variable {pt:{S:Type} → [CommRing S] → (R →+* S) → Type}
 {map:{S T:Type} → [CommRing S] → [CommRing T] → {f:R →+* S} → {g:R →+* T} →
  (i:S →+* T) → i.comp f=g → pt f → pt g}
def modelVia (X:Sch R) (e : ∀ {S} [CommRing S] (f:R →+* S),pt f ≃ X.pt f)
  (h : ∀ {S T} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}
   (i:S →+* T) (w:i.comp f=g) x,e g (map i w x)=X.map i w (e f x)):
  SchemeModel (@pt) (@map) where
 obj:=X.scheme
 equiv f:=(e f).trans (X.model.equiv f)
 naturality i w x:=by simp only [Equiv.trans_apply,h,X.model.naturality]
end
abbrev pairMap {f:R →+* S} {g:R →+* T} (i:S →+* T) (w:i.comp f=g)
  (x:FiberPair u v f):FiberPair u v g:=
 ⟨(X.map i w x.val.1,Y.map i w x.val.2),by
  rw [u.naturality,v.naturality,x.property]⟩
variable {u v}
abbrev PtPullback.equiv (h:PtPullback p q u v) (f:R →+* S):
  P.pt f ≃ FiberPair u v f:=
 Equiv.ofBijective (fun z => ⟨(p.app f z,q.app f z),(congrArg (fun φ:Sch.NatHom _ _ => φ.app f z) h.w)⟩) (by
  constructor
  · intro _ _ e
    exact h.ext (congrArg (fun t => t.val.1) e) (congrArg (fun t => t.val.2) e)
  · rintro ⟨⟨x,y⟩,e⟩
    obtain ⟨z,rfl,rfl⟩:=h.lift x y e
    exact ⟨_,rfl⟩)
lemma PtPullback.equiv_map (h:PtPullback p q u v) {f:R →+* S} {g:R →+* T}
  (i:S →+* T) (w:i.comp f=g) (z:P.pt f):
  h.equiv g (P.map i w z)=pairMap u v i w (h.equiv f z):=
 Subtype.ext (Prod.ext (p.naturality i w z) (q.naturality i w z))
lemma PtPullback.pair_repr (h:PtPullback p q u v):
  Nonempty (SchemeModel (fun f => FiberPair u v f) (fun i w => pairMap u v i w)):=
 ⟨modelVia P (fun f => (h.equiv f).symm) (by
  intro S T _ _ f g i w x
  apply (h.equiv g).injective
  rw [Equiv.apply_symm_apply,h.equiv_map,Equiv.apply_symm_apply])⟩
variable (u v)
abbrev fiberProd:Sch R where
 pt f:=FiberPair u v f
 map:=pairMap u v
 representable:=(PtPullback.of (.of_hasPullback u v)).pair_repr
abbrev fiberFst:fiberProd u v ⟶ X:=⟨fun _ x => x.val.1,fun _ _ _ => rfl⟩
abbrev fiberSnd:fiberProd u v ⟶ Y:=⟨fun _ x => x.val.2,fun _ _ _ => rfl⟩
lemma fiberSquare:PtPullback (fiberFst u v) (fiberSnd u v) u v where
 w:=hom_ext (fun _ x => x.property)
 ext h k:=Subtype.ext (Prod.ext h k)
 lift x y e:=⟨⟨(x,y),e⟩,rfl,rfl⟩
variable {u v}
abbrev fiberLift (p:P ⟶ X) (q:P ⟶ Y) (e:p ≫ u=q ≫ v):
  P ⟶ fiberProd u v where
 app f z:=⟨(p.app f z,q.app f z),(congrArg (fun φ:Sch.NatHom _ _ => φ.app f z) e)⟩
 naturality i w z:=Subtype.ext (Prod.ext (p.naturality i w z) (q.naturality i w z))
end Sch
namespace GS
variable {P X Y Z:GS R}
abbrev PtPullback (p:P ⟶ X) (q:P ⟶ Y) (u:X ⟶ Z) (v:Y ⟶ Z):=
 Sch.PtPullback p.space q.space u.space v.space
variable {p:P ⟶ X} {q:P ⟶ Y} {u:X ⟶ Z} {v:Y ⟶ Z}
variable (u v)
abbrev fiberSubgroup (f:R →+* S):AddSubgroup (X.pt f×Y.pt f):=
 ((u.app f).comp (.fst _ _)).eqLocus ((v.app f).comp (.snd _ _))
abbrev fiberProd:GS R where
 pt f:=fiberSubgroup u v f
 group _:=inferInstance
 map {_ _} _ _ {f g} i w:=
  (((X.prod Y).map i w).domRestrict (fiberSubgroup u v f)).codRestrict (fiberSubgroup u v g)
   (fun x => (Sch.pairMap u.space v.space i w x).property)
 representable:=(Sch.fiberProd u.space v.space).representable
abbrev fiberFst:fiberProd u v ⟶ X where
 app f:=(AddMonoidHom.fst _ _).domRestrict (fiberSubgroup u v f)
 naturality _ _ _:=rfl
abbrev fiberSnd:fiberProd u v ⟶ Y where
 app f:=(AddMonoidHom.snd _ _).domRestrict (fiberSubgroup u v f)
 naturality _ _ _:=rfl
lemma fiberSquare:PtPullback (fiberFst u v) (fiberSnd u v) u v:=
 Sch.fiberSquare u.space v.space
variable {u v}
abbrev fiberLift (p:P ⟶ X) (q:P ⟶ Y) (e:p ≫ u=q ≫ v):
  P ⟶ fiberProd u v where
 app f:=((p.app f).prod (q.app f)).codRestrict (fiberSubgroup u v f)
  (fun z => (congrArg (fun φ:GS.NatHom _ _ => φ.app f z) e))
 naturality i w z:=Subtype.ext (Prod.ext (p.naturality i w z) (q.naturality i w z))
lemma PtPullback.comm (h:PtPullback p q u v):p ≫ u=q ≫ v:=
 (forgetSpace R).map_injective h.w
lemma isPullback_fiber (u:X ⟶ Z) (v:Y ⟶ Z):
  IsPullback (fiberFst u v) (fiberSnd u v) u v:=
 IsPullback.mk' (fiberSquare u v).comm
  (fun _ _ _ e f => hom_ext (fun a x => (fiberSquare u v).ext
   (congrArg (fun φ:GS.NatHom _ _ => φ.app a x) e) (congrArg (fun φ:GS.NatHom _ _ => φ.app a x) f)))
  (fun _ p q e => ⟨fiberLift p q e,rfl,rfl⟩)
lemma PtPullback.isPullback (h:PtPullback p q u v):IsPullback p q u v:=by
 let e:=isoOfBijective (fiberLift p q h.comm)
  (fun f => (h.equiv f).bijective)
 apply (isPullback_fiber u v).of_iso e.symm (.refl _) (.refl _) (.refl _)
 · erw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,
    ← Iso.cancel_iso_hom_left e,Iso.hom_inv_id_assoc] <;> rfl
 · erw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,
    ← Iso.cancel_iso_hom_left e,Iso.hom_inv_id_assoc] <;> rfl
 · simp
 · simp
lemma ptPullback_of (h:IsPullback p q u v):PtPullback p q u v:=by
 apply Sch.PtPullback.of
 apply (fiberSquare u v).pb.of_iso
  ((forgetSpace R).mapIso ((isPullback_fiber u v).isoIsPullback X Y h))
  (.refl _) (.refl _) (.refl _)
 · rw [Iso.refl_hom,Category.comp_id]
   exact congrArg (forgetSpace R).map ((isPullback_fiber u v).isoIsPullback_hom_fst X Y h).symm
 · rw [Iso.refl_hom,Category.comp_id]
   exact congrArg (forgetSpace R).map ((isPullback_fiber u v).isoIsPullback_hom_snd X Y h).symm
 · simp
 · simp
lemma isZero_trivial (R:Type) [CommRing R]:IsZero (trivial R):=
 (IsZero.iff_id_eq_zero _).mpr (hom_ext (fun _ _ => rfl))
instance:HasZeroObject (GS R):=(isZero_trivial R).hasZeroObject
instance:HasFiniteLimits (GS R):=by
 have:HasPullbacks (GS R):=
  @hasPullbacks_of_hasLimit_cospan _ _ (fun _ _ _ {u v} => (isPullback_fiber u v).hasPullback)
 exact hasFiniteLimits_of_hasTerminal_and_pullbacks
variable (u)
abbrev ker:GS R where
 pt f:=(u.app f).ker
 group _:=inferInstance
 map {_ _} _ _ {f g} i w:=
  ((X.map i w).domRestrict (u.app f).ker).codRestrict (u.app g).ker (fun x => by
   have h:u.app f x.val=0:=x.property
   change u.app g (X.map i w x.val)=0
   rw [u.naturality,h,map_zero])
 representable:=
  ⟨Sch.modelVia (fiberProd u (0:trivial R ⟶ Z)).space
   (fun _ => {
    toFun:=fun x => ⟨(x.val,.unit),x.property⟩
    invFun:=fun z => ⟨z.val.1,z.property⟩
    left_inv:=fun _ => rfl
    right_inv:=fun _ => rfl
   }) (fun _ _ _ => rfl)⟩
abbrev kerι:ker u ⟶ X where
 app f:=(u.app f).ker.subtype
 naturality _ _ _:=rfl
@[simp]
lemma kerι_comp:kerι u ≫ u=0:=
 hom_ext (fun _ x => x.property)
@[simp] lemma kerι_comp_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  kerι u ≫ u ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply kerι_comp <;> assumption
lemma kerSquare:
  PtPullback (kerι u) 0 u (0:trivial R ⟶ Z) where
 w:=Sch.hom_ext (fun _ x => x.property)
 ext h _:=Subtype.ext h
 lift x _ e:=⟨⟨x,e⟩,rfl,rfl⟩
@[simp] lemma kerι_app (f:R →+* S) (x:(ker u).pt f):
  (kerι u).app f x=x.val:=rfl
variable {u}
abbrev kerLift (p:P ⟶ X) (e:p ≫ u=0):P ⟶ ker u where
 app f:=(p.app f).codRestrict (u.app f).ker (fun x => (congrArg (fun φ:GS.NatHom _ _ => φ.app f x) e))
 naturality i w x:=Subtype.ext (p.naturality i w x)
@[simp] lemma kerLift_ι (p:P ⟶ X) (e:p ≫ u=0):
  kerLift p e ≫ kerι u=p:=rfl
@[simp] lemma kerLift_ι_assoc (p:P ⟶ X) (e:p ≫ u=0)
  {BXZ} (BXw:_ ⟶ BXZ):
  kerLift p e ≫ kerι u ≫ BXw=p ≫ BXw:=by
 apply BX.Follow.one
 apply kerLift_ι <;> assumption
instance:Mono (kerι u) where
 right_cancellation _ _ h:=hom_ext (fun f x => Subtype.ext (congrArg (fun φ:GS.NatHom _ _ => φ.app f x) h))
variable (u)
lemma mono_iff_app:Mono u ↔ ∀ {S} [CommRing S] (f:R →+* S),Function.Injective (u.app f):=by
 constructor
 · intro hu S _ f
   apply (injective_iff_map_eq_zero _).mpr
   intro x hx
   have h:kerι u=0:=(cancel_mono u).mp (by simp)
   exact (congrArg (fun φ:GS.NatHom (ker u) X => φ.app f ⟨x,hx⟩) h)
 · exact fun h => ⟨fun _ _ e => hom_ext (fun f x => h f (congrArg (fun φ:GS.NatHom _ _ => φ.app f x) e))⟩
lemma isIso_iff_app:
  IsIso u ↔ ∀ {S} [CommRing S] (f:R →+* S),Function.Bijective (u.app f):=by
 constructor
 · exact fun _ _ _ f => (isoPt (asIso u) f).bijective
 · exact fun h => Iso.isIso_hom (isoOfBijective u h)
end GS
namespace Sch
variable {X Y:Sch R} (u:X ⟶ Y)
lemma mono_iff_app:Mono u ↔ ∀ {S} [CommRing S] (f:R →+* S),Function.Injective (u.app f):=by
 constructor
 · intro hu S _ f x y h
   apply (X.ofPtEquiv f).injective
   change X.ofPt x=X.ofPt y
   rw [← cancel_mono u,ofPt_comp,ofPt_comp,h]
 · exact fun h => ⟨fun _ _ e => hom_ext (fun f x => h f (congrArg (fun φ:Sch.NatHom _ _ => φ.app f x) e))⟩
lemma isIso_iff_app:
  IsIso u ↔ ∀ {S} [CommRing S] (f:R →+* S),Function.Bijective (u.app f):=by
 constructor
 · exact fun _ _ _ f => (isoPt (asIso u) f).bijective
 · exact fun h => Iso.isIso_hom (isoOfBijective u h)
lemma mono_scheme_iff:Mono u.scheme.left ↔ Mono u:=
 (toOver R ⋙ Over.forget _).mono_map_iff_mono u
lemma isIso_scheme_iff:IsIso u.scheme.left ↔ IsIso u:=by
 change IsIso ((toOver R ⋙ Over.forget _).map u) ↔ _
 exact ⟨fun _ => isIso_of_reflects_iso u (toOver R ⋙ Over.forget _),fun _ => inferInstance⟩
end Sch
namespace GS
variable {X Y:GS R} (u:X ⟶ Y)
lemma mono_scheme_iff:Mono u.scheme.left ↔ Mono u:=
 (Sch.mono_scheme_iff u.space).trans ((Sch.mono_iff_app u.space).trans (mono_iff_app u).symm)
lemma isIso_scheme_iff:IsIso u.scheme.left ↔ IsIso u:=
 (Sch.isIso_scheme_iff u.space).trans ((Sch.isIso_iff_app u.space).trans (isIso_iff_app u).symm)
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
namespace Sch
variable {X Y Z:Sch R} {a:R →+* S} {b:R →+* T}
abbrev PtPred (X:Sch R) := ∀ {S} [CommRing S] {a:R →+* S},X.pt a → Prop
def DefinesOpen (p:PtPred X):Prop:=
 ∃ V:X.scheme.left.Opens, ∀ {S} [CommRing S] {a:R →+* S} (x:X.pt a),
  p x ↔ Set.range (X.probe x)⊆V
structure OpenSub (X:Sch R) where
 contains:PtPred X
 definesOpen:DefinesOpen contains
namespace OpenSub
variable (P:X.OpenSub)
def opens:X.scheme.left.Opens:=
 P.definesOpen.choose
lemma contains_iff (x:X.pt a):
  P.contains x ↔ Set.range (X.probe x)⊆P.opens:=
 P.definesOpen.choose_spec x
lemma contains_local [IsLocalRing S] (x:X.pt a):
  P.contains x ↔ X.support x∈P.opens:=
 (P.contains_iff x).trans (support_mem_iff x _).symm
lemma contains_map {x:X.pt a} (hx:P.contains x)
  (i:S →+* T) (h:i.comp a=b):P.contains (X.map i h x):=by
 rw [contains_iff,probe_map]
 rintro _ ⟨_,rfl⟩
 exact (P.contains_iff x).mp hx ⟨_,rfl⟩
lemma contains_map_local_iff [IsLocalRing S] [IsLocalRing T] (x:X.pt a)
  (i:S →+* T) [IsLocalHom i] (h:i.comp a=b):
  P.contains (X.map i h x) ↔ P.contains x:=by
 rw [contains_local,contains_local,support_map]
lemma opens_eq (V:X.scheme.left.Opens)
  (h : ∀ {S} [CommRing S] {a:R →+* S} (x:X.pt a),
   P.contains x ↔ Set.range (X.probe x)⊆V):P.opens=V:=by
 ext z
 obtain ⟨K,_,a,x,rfl⟩:=exists_support_field z
 change _∈P.opens ↔ _∈V
 rw [← contains_local,h,support_mem_iff]
abbrev ofOpens (V:X.scheme.left.Opens):X.OpenSub:=
 ⟨fun x => Set.range (X.probe x)⊆V,V,fun _ => .rfl⟩
@[simp] lemma opens_ofOpens (V:X.scheme.left.Opens):
  (ofOpens V).opens=V:=
 opens_eq _ _ (fun _ => .rfl)
lemma ext {P Q:X.OpenSub}
  (h : ∀ {S} [CommRing S] {a:R →+* S} (x:X.pt a),P.contains x ↔ Q.contains x):
  P=Q:=by
 cases P
 cases Q
 congr
 funext _ _ _ x
 exact propext (h x)
@[simp] lemma ofOpens_opens:ofOpens P.opens=P:=
 ext (fun x => (P.contains_iff x).symm)
abbrev equiv (X:Sch R):X.OpenSub ≃ X.scheme.left.Opens:=
 ⟨opens,ofOpens,ofOpens_opens,opens_ofOpens⟩
instance:CompleteLattice X.OpenSub:=(equiv X).completeLattice
abbrev orderIso (X:Sch R):X.OpenSub ≃o X.scheme.left.Opens:=
 ⟨equiv X,.rfl⟩
lemma opens_injective:Function.Injective (opens (X:=X)):=
 (equiv X).injective
@[simp] lemma opens_sup (Q:X.OpenSub):(P⊔Q).opens=P.opens⊔Q.opens:=
 (orderIso X).map_sup P Q
@[simp] lemma opens_inf (Q:X.OpenSub):(P⊓Q).opens=P.opens⊓Q.opens:=
 (orderIso X).map_inf P Q
@[simp] lemma opens_iSup {ι:Sort*} (f:ι → X.OpenSub):
  (⨆ i,f i).opens = ⨆ i,(f i).opens:=
 (orderIso X).map_iSup f
@[simp] lemma opens_top:(⊤:X.OpenSub).opens=⊤:=
 (orderIso X).map_top
@[simp] lemma opens_bot:(⊥:X.OpenSub).opens=⊥:=
 (orderIso X).map_bot
@[simp] lemma contains_inf (Q:X.OpenSub) (x:X.pt a):
  (P⊓Q).contains x ↔ P.contains x∧Q.contains x:=by
 rw [contains_iff,contains_iff,contains_iff,opens_inf]
 exact Set.subset_inter_iff
@[simp] lemma contains_top (x:X.pt a):(⊤:X.OpenSub).contains x:=by
 rw [contains_iff,opens_top]
 exact Set.subset_univ _
section
variable {P} {Q:X.OpenSub}
lemma contains_mono (h:P≤Q) {x:X.pt a} (hx:P.contains x):
  Q.contains x:=
 (Q.contains_iff x).mpr (((P.contains_iff x).mp hx).trans h)
lemma le_of_field (h : ∀ {K} [Field K] {a:R →+* K} {x:X.pt a},
  P.contains x → Q.contains x):P≤Q:=by
 intro p hp
 obtain ⟨K,_,a,x,rfl⟩:=exists_support_field p
 exact (Q.contains_local x).mp (h ((P.contains_local x).mpr hp))
end
private lemma range_comp_aux {A B C:Scheme.{0}} (f:A ⟶ B) (g:B ⟶ C)
  (V:C.Opens):Set.range (f ≫ g)⊆V ↔ Set.range f⊆g ⁻¹ᵁ V:=by
 change Set.range (g∘f)⊆_ ↔ _
 rw [Set.range_comp]
 exact Set.image_subset_iff
lemma contains_app_iff (u:Y ⟶ X) (y:Y.pt a):
  P.contains (u.app _ y) ↔ Set.range (Y.probe y)⊆u.scheme.left ⁻¹ᵁ P.opens:=by
 rw [contains_iff,probe_app,range_comp_aux]
abbrev pull (u:Y ⟶ X):Y.OpenSub where
 contains y:=P.contains (u.app _ y)
 definesOpen:=⟨_,fun y => P.contains_app_iff u y⟩
lemma opens_pull (u:Y ⟶ X):
  (P.pull u).opens=u.scheme.left ⁻¹ᵁ P.opens:=
 opens_eq _ _ (fun y => P.contains_app_iff u y)
lemma contains_bc_iff (f:S →+* T) (y:(X.bc a).pt f):
  P.contains (a:=f.comp a) y ↔
   Set.range ((X.bc a).probe y)⊆X.bcProj a ⁻¹ᵁ P.opens:=by
 rw [contains_iff, ← range_comp_aux,probe_bc]
abbrev bc (a:R →+* S):(X.bc a).OpenSub where
 contains {_} _ {f} y:=P.contains (a:=f.comp a) y
 definesOpen:=⟨_,fun y => P.contains_bc_iff _ y⟩
lemma opens_bc (a:R →+* S):
  (P.bc a).opens=X.bcProj a ⁻¹ᵁ P.opens:=
 opens_eq _ _ (fun y => P.contains_bc_iff _ y)
abbrev ofHom (u:Y ⟶ X) [IsOpenImmersion u.scheme.left]:X.OpenSub:=
 ⟨fun x => x∈Set.range (u.app _),u.scheme.left.opensRange,
  fun x => u.range_app_of_open x⟩
lemma opens_ofHom (u:Y ⟶ X) [IsOpenImmersion u.scheme.left]:
  (ofHom u).opens=u.scheme.left.opensRange:=
 opens_eq _ _ (fun x => u.range_app_of_open x)
end OpenSub
lemma exists_natHom (f:Y.scheme.left ⟶ X.scheme.left)
  (hf:f ≫ X.scheme.hom=Y.scheme.hom):
  ∃ u:Y ⟶ X,u.scheme.left=f:=by
 obtain ⟨u,hu⟩:=(toOver R).map_surjective (X:=Y) (Y:=X) (Over.homMk f hf)
 exact ⟨u,congrArg (·.left) hu⟩
lemma exists_with_scheme (W:Scheme.{0}) (s:W ⟶ Spec (.of R)):
  ∃ Y:Sch R, ∃ e:Y.scheme.left ≅ W,e.hom ≫ s=Y.scheme.hom:=by
 obtain ⟨Y,⟨e⟩⟩:=Functor.EssSurj.mem_essImage (F:=toOver R) (Over.mk s)
 exact ⟨Y,(Over.forget _).mapIso e,Over.w e.hom⟩
lemma exists_open_range (V:X.scheme.left.Opens):
  ∃ (Y:Sch R) (u:Y ⟶ X),IsOpenImmersion u.scheme.left∧Set.range u.scheme.left=V:=by
 obtain ⟨Y,e,he⟩:=exists_with_scheme _ (V.ι ≫ X.scheme.hom)
 obtain ⟨u,hu⟩:=exists_natHom (X:=X) (e.hom ≫ V.ι) (by rw [Category.assoc,he])
 refine ⟨Y,u,by rw [hu]; infer_instance,?_⟩
 rw [hu]
 exact (e.hom.surjective.range_comp V.ι).trans V.range_ι
namespace OpenSub
variable (P:X.OpenSub)
lemma exists_ofHom:
  ∃ (Y:Sch R) (u:Y ⟶ X) (_:IsOpenImmersion u.scheme.left),ofHom u=P:=by
 obtain ⟨Y,u,_,h⟩:=exists_open_range P.opens
 refine ⟨Y,u,‹_›,opens_injective ?_⟩
 rw [opens_ofHom]
 exact SetLike.coe_injective h
abbrev pt (a:R →+* S):={x:X.pt a // P.contains x}
abbrev map (i:S →+* T) (h:i.comp a=b) (x:P.pt a):P.pt b:=
 ⟨X.map i h x.val,P.contains_map x.property i h⟩
def ofHomPt (u:Y ⟶ X) [IsOpenImmersion u.scheme.left] (a:R →+* S):
  Y.pt a ≃ (ofHom u).pt a:=
 Equiv.ofInjective _ (u.app_injective_of_mono a)
lemma representable:
  Nonempty (SchemeModel (fun a => P.pt a) (fun i h => P.map i h)):=by
 obtain ⟨Y,u,_,rfl⟩:=P.exists_ofHom
 refine ⟨modelVia Y (fun a => (ofHomPt u a).symm) ?_⟩
 intro S T _ _ a b i h x
 apply (ofHomPt u b).injective
 obtain ⟨y,rfl⟩:=(ofHomPt u a).surjective x
 rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
 exact Subtype.ext (u.naturality i h y).symm
abbrev obj:Sch R where
 pt:=P.pt
 map:=P.map
 representable:=P.representable
abbrev ι:P.obj ⟶ X:=
 ⟨fun _ => Subtype.val,fun _ _ _ => rfl⟩
instance:Mono P.ι:=
 (mono_iff_app _).mpr (fun _ => Subtype.val_injective)
abbrev lift (u:Y ⟶ X)
  (h : ∀ {S} [CommRing S] {a:R →+* S} (x:Y.pt a),P.contains (u.app a x)):
  Y ⟶ P.obj where
 app a x:=⟨u.app a x,h x⟩
 naturality i hi x:=Subtype.ext (u.naturality i hi x)
abbrev isoOfHom (u:Y ⟶ X) [IsOpenImmersion u.scheme.left]:
  Y ≅ (ofHom u).obj:=
 isoOfBijective ((ofHom u).lift u (fun x => ⟨x,rfl⟩))
  (fun a => (ofHomPt u a).bijective)
instance:IsOpenImmersion P.ι.scheme.left:=by
 obtain ⟨Y,u,_,rfl⟩:=P.exists_ofHom
 let v:=(isoOfHom u).hom
 have:IsIso v.scheme.left:=(isIso_scheme_iff v).mpr (Iso.isIso_hom (isoOfHom u))
 apply (MorphismProperty.cancel_left_of_respectsIso (@IsOpenImmersion) v.scheme.left _).mp
 rw [← Over.comp_left, ← scheme_comp]
 exact inferInstanceAs (IsOpenImmersion u.scheme.left)
lemma range_ι_app (x:X.pt a):
  x∈Set.range (P.ι.app a) ↔ P.contains x:=by
 constructor
 · rintro ⟨y,rfl⟩
   exact y.property
 exact fun h => ⟨⟨x,h⟩,rfl⟩
@[simp] lemma ofHom_ι:ofHom P.ι=P:=
 ext (fun x => P.range_ι_app x)
lemma opensRange_ι:P.ι.scheme.left.opensRange=P.opens:=by
 rw [← opens_ofHom,ofHom_ι]
lemma range_ι:Set.range P.ι.scheme.left=P.opens:=
 congrArg (·.carrier) P.opensRange_ι
abbrev inclusion {P Q:X.OpenSub} (h:P≤Q):P.obj ⟶ Q.obj:=
 Q.lift P.ι (fun x => contains_mono h x.property)
@[simp]
lemma inclusion_ι {P Q:X.OpenSub} (h:P≤Q):
  inclusion h ≫ Q.ι=P.ι:=rfl
@[simp] lemma inclusion_ι_assoc {P Q:X.OpenSub} (h:P≤Q)
  {BXZ} (BXw:_ ⟶ BXZ):
  inclusion h ≫ Q.ι ≫ BXw=P.ι ≫ BXw:=by
 apply BX.Follow.one
 apply inclusion_ι <;> assumption
instance {P Q:X.OpenSub} (h:P≤Q):IsOpenImmersion (inclusion h).scheme.left:=by
 have:IsOpenImmersion ((inclusion h).scheme.left ≫ Q.ι.scheme.left):=by
  rw [← Over.comp_left, ← scheme_comp,inclusion_ι]
  infer_instance
 exact IsOpenImmersion.of_comp _ Q.ι.scheme.left
abbrev restrict (u:Y ⟶ X):(P.pull u).obj ⟶ P.obj:=
 P.lift ((P.pull u).ι ≫ u) (fun x => x.property)
lemma obj_bc (a:R →+* S):(P.bc a).obj=P.obj.bc a:=rfl
end OpenSub
def TestedByFields (p:PtPred X):Prop:=
 ∀ {S} [CommRing S] {a:R →+* S} (x:X.pt a),
  p x ↔ ∀ {K} [Field K] (i:S →+* K),p (X.map (g:=i.comp a) i rfl x)
open IsLocalRing
lemma exists_spMap_field (z:Spec (.of S)):
  ∃ (K:Type) (_:Field K) (i:S →+* K),spMap i (closedPoint K)=z:=by
 refine ⟨_,inferInstance,spPreimage ((Spec (.of S)).fromSpecResidueField z),?_⟩
 erw [spMap_spPreimage ((Spec (.of S)).fromSpecResidueField z)]
 exact Scheme.fromSpecResidueField_apply z _
lemma OpenSub.testedByFields (P:X.OpenSub):TestedByFields P.contains:=by
 intro S _ a x
 refine ⟨fun hx K _ i => P.contains_map hx i _,fun h => (P.contains_iff x).mpr ?_⟩
 rintro _ ⟨z,rfl⟩
 obtain ⟨K,_,i,rfl⟩:=exists_spMap_field z
 have hz:=(P.contains_local _).mp (h i)
 rw [support,probe_map] at hz
 exact hz
lemma TestedByFields.congr {p q:PtPred X} (hp:TestedByFields p) (hq:TestedByFields q)
  (h : ∀ {K} [Field K] {a:R →+* K} (x:X.pt a),p x ↔ q x):
  @p = @q:=by
 funext S _ a x
 apply propext
 refine (hp x).trans (Iff.trans ?_ (hq x).symm)
 exact forall_congr' (fun _ => forall_congr' fun _ => forall_congr' fun _ => h _)
universe v
lemma DefinesOpen.of_atlas {ι:Type v} (p:PtPred X) (hp:TestedByFields p)
  {c:ι → X.AffChart} (hc:IsAtlas c)
  (h : ∀ j, ∃ V:(Spec (.of (c j).S)).Opens,
   ∀ {K} [Field K] {a:R →+* K} (i:(c j).S →+* K) (hi:i.comp (c j).a=a),
    p (X.map i hi (c j).pt) ↔ spMap i (closedPoint K)∈V):
  DefinesOpen p:=by
 choose V hV using h
 let W:X.scheme.left.Opens:=
  ⟨⋃ j,(X.probe (c j).pt) '' (V j),
   isOpen_iUnion fun j => (X.probe (c j).pt).isOpenEmbedding.isOpenMap _ (V j).isOpen⟩
 let P:=OpenSub.ofOpens W
 suffices e : @p = @P.contains by rw [e]; exact P.definesOpen
 apply hp.congr P.testedByFields
 intro K _ a x
 rw [P.contains_local,show P.opens=W from OpenSub.opens_ofOpens _]
 constructor
 · intro hx
   obtain ⟨j,hj⟩:=hc.exists_contains x
   obtain ⟨i,hi,rfl⟩:=(c j).exists_lift hj
   rw [support,probe_map]
   exact Set.mem_iUnion.mpr ⟨j,_,(hV j i hi).mp hx,rfl⟩
 · intro hx
   obtain ⟨j,z,hz,e⟩:=Set.mem_iUnion.mp hx
   obtain ⟨i,hi,rfl⟩:=(c j).exists_lift (((c j).contains_iff x).mpr ⟨z,e⟩)
   rw [support,probe_map] at e
   have:z=spMap i (closedPoint K):=(X.probe (c j).pt).isOpenEmbedding.injective e
   exact (hV j i hi).mpr (this ▸ hz)
lemma DefinesOpen.of_affine (p:PtPred X)
  (h : ∀ {S} [CommRing S] {a:R →+* S} (x:X.pt a), ∃ V:(Spec (.of S)).Opens,
   ∀ {T} [CommRing T] (i:S →+* T),
    p (X.map (g:=i.comp a) i rfl x) ↔ Set.range (spMap i)⊆V):
  DefinesOpen p:=by
 have hp:TestedByFields p:=by
  intro S _ a x
  obtain ⟨V,hV⟩:=h x
  have e:p (X.map (g:=a) (.id S) rfl x) ↔ Set.range (spMap (.id S))⊆V:=
   hV (.id S)
  rw [X.map_id,spMap_id] at e
  refine e.trans ⟨fun hall K _ i => (hV i).mpr (fun z _ => hall ⟨z,rfl⟩), ?_⟩
  intro k z _
  obtain ⟨K,_,i,rfl⟩:=exists_spMap_field z
  exact (hV i).mp (k i) ⟨_,rfl⟩
 obtain ⟨ι,c,hc⟩:=X.exists_atlas
 apply of_atlas p hp hc
 intro j
 obtain ⟨V,hV⟩:=h (c j).pt
 refine ⟨V,?_⟩
 intro K _ a i hi
 subst a
 refine (hV i).trans ⟨fun h => h ⟨_,rfl⟩, ?_⟩
 rintro hz _ ⟨z,rfl⟩
 rw [show z=closedPoint K from Subsingleton.elim (α:=PrimeSpectrum K) _ _]
 exact hz
end Sch
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace Sch
section
universe v
variable {I:Type v} {X:I → Sch R} {Y Z:Sch R}
structure IsCover (u : ∀ i,X i ⟶ Y):Prop where
 openImmersion : ∀ i,IsOpenImmersion (u i).scheme.left
 covers : ∀ p:Y.scheme.left, ∃ i,p∈Set.range (u i).scheme.left
namespace IsCover
variable {u : ∀ i,X i ⟶ Y}
abbrev cover (h:IsCover u):Scheme.OpenCover.{v} Y.scheme.left:=
 have:=h.openImmersion
 Scheme.Cover.mkOfCovers I _ _ h.covers
lemma hom_ext (h:IsCover u) {f g:Y ⟶ Z}
  (he : ∀ i,u i ≫ f=u i ≫ g):f=g:=by
 apply (toOver R).map_injective
 ext1
 apply h.cover.hom_ext
 intro i
 have:=congrArg NatHom.scheme (he i)
 rw [scheme_comp,scheme_comp] at this
 exact congrArg (·.left) this
private lemma glue_cond {A B C D E:Scheme.{0}} {u:B ⟶ D} {v:C ⟶ D}
  {p:A ⟶ B} {q:A ⟶ C} (sq:IsPullback p q u v)
  {x:B ⟶ E} {y:C ⟶ E} (h:p ≫ x=q ≫ y):
  pullback.fst u v ≫ x=pullback.snd u v ≫ y:=by
 rw [← cancel_epi sq.isoPullback.hom]
 simpa using h
private lemma exists_glue_aux (h:IsCover u) (f : ∀ i,X i ⟶ Z)
  (hf : ∀ i j,pullback.fst (u i).scheme.left (u j).scheme.left ≫ (f i).scheme.left =
   pullback.snd _ _ ≫ (f j).scheme.left):
  ∃ g:Y ⟶ Z, ∀ i,u i ≫ g=f i:=by
 let k:Y.scheme.left ⟶ Z.scheme.left:=
  h.cover.glueMorphisms (fun i => (f i).scheme.left) hf
 have hk (i):(u i).scheme.left ≫ k=(f i).scheme.left:=
  h.cover.ι_glueMorphisms _ _ i
 have hov:k ≫ Z.scheme.hom=Y.scheme.hom:=by
  apply h.cover.hom_ext
  intro i
  change (u i).scheme.left ≫ _=(u i).scheme.left ≫ _
  erw [← Category.assoc,hk i,Over.w,Over.w]
 obtain ⟨g,hg⟩:=exists_natHom _ hov
 refine ⟨g,fun i => (toOver R).map_injective ?_⟩
 ext1
 change (u i ≫ g).scheme.left=(f i).scheme.left
 rw [scheme_comp,Over.comp_left,hg,hk]
lemma exists_glue (h:IsCover u) (f : ∀ i,X i ⟶ Z)
  (hf : ∀ i j {S} [CommRing S] {a:R →+* S} (x:(X i).pt a) (y:(X j).pt a),
   (u i).app a x=(u j).app a y → (f i).app a x=(f j).app a y):
  ∃ g:Y ⟶ Z, ∀ i,u i ≫ g=f i:=by
 apply h.exists_glue_aux f
 intro i j
 apply glue_cond (fiberSquare (u i) (u j)).scheme
 rw [← Over.comp_left, ← scheme_comp, ← Over.comp_left, ← scheme_comp]
 apply congrArg; apply congrArg
 exact Sch.hom_ext fun _ z => hf i j _ _ z.property
end IsCover
end
structure AtlasRel {I:Type} (X:I → Sch R) where
 rel : ∀ {i j} {S} [CommRing S] {a:R →+* S},(X i).pt a → (X j).pt a → Prop
 same : ∀ {i S} [CommRing S] {a:R →+* S} {x y:(X i).pt a},
  rel x y ↔ x=y
 symm : ∀ {i j S} [CommRing S] {a:R →+* S} {x:(X i).pt a} {y:(X j).pt a},
  rel x y → rel y x
 trans : ∀ {i j k S} [CommRing S] {a:R →+* S}
   {x:(X i).pt a} {y:(X j).pt a} {z:(X k).pt a},
  rel x y → rel y z → rel x z
 map : ∀ {i j S T} [CommRing S] [CommRing T] {a:R →+* S} {b:R →+* T}
   {x:(X i).pt a} {y:(X j).pt a},
  rel x y → ∀ f (h:f.comp a=b),rel ((X i).map f h x) ((X j).map f h y)
 domain : ∀ i j,DefinesOpen (X:=X i) (fun x => ∃ y,rel (j:=j) x y)
namespace AtlasRel
variable {I:Type}
section
variable (X:I → Scheme.{0}) (W:I×I → Scheme.{0})
 (f : ∀ i j,W (i,j) ⟶ X i)
 (t : ∀ i j,W (i,j) ⟶ W (j,i))
private def CanGlue:Prop:=
 ∃ (Y:Scheme.{0}) (u : ∀ i,X i ⟶ Y),
  (∀ i,IsOpenImmersion (u i))∧(∀ p:Y, ∃ i,p∈Set.range (u i)) ∧
  ∀ i j,IsPullback (f i j) (t i j ≫ f j i) (u i) (u j)
private lemma canGlue_data (D:Scheme.GlueData.{0}):CanGlue D.U D.V D.f D.t:=
 ⟨D.glued,D.ι,fun _ => inferInstance,D.ι_jointly_surjective,
  fun i j => IsPullback.of_isLimit (D.vPullbackConeIsLimit i j)⟩
private lemma canGlue
  (ho : ∀ i j,IsOpenImmersion (f i j))
  (hs : ∀ i,IsIso (f i i))
  (hr : ∀ i,t i i=𝟙 _)
  (ht : ∀ i j,t i j ≫ t j i=𝟙 _)
  (h : ∀ i j k, ∃ g:pullback (f i j) (f i k) ⟶ W (j,k),
   g ≫ f j k=pullback.fst _ _ ≫ t i j ≫ f j i ∧
   g ≫ t j k ≫ f k j=pullback.snd _ _ ≫ t i k ≫ f k i):
  CanGlue X W f t:=by
 choose g hg₁ hg₂ using h
 let r (i j k):pullback (f i j) (f i k) ⟶ pullback (f j k) (f j i):=
  pullback.lift (g i j k) (pullback.fst _ _ ≫ t i j) (by rw [hg₁,Category.assoc])
 have r₁ (i j k):r i j k ≫ pullback.fst _ _=g i j k:=
  pullback.lift_fst _ _ _
 have r₂ (i j k):r i j k ≫ pullback.snd _ _=pullback.fst _ _ ≫ t i j:=
  pullback.lift_snd _ _ _
 have cocycle (i j k):r i j k ≫ r j k i ≫ r k i j=𝟙 _:=by
  rw [← cancel_mono (pullback.snd (f i j) (f i k)), ← cancel_mono (f i k)]
  simp only [Category.assoc,Category.id_comp]
  rw [BX.Follow.two (r₂ k i j),BX.Follow.one (r₁ j k i),hg₂,BX.Follow.two (r₂ i j k),
   BX.Follow.cancel (ht i j),pullback.condition]
 exact canGlue_data
  { J:=I
    U:=X
    V:=W
    f:=f
    f_id:=hs
    t:=t
    t_id:=hr
    t':=r
    t_fac:=r₂
    cocycle:=cocycle
    f_open:=ho }
end
end AtlasRel
section
open CurveBSD.BSD.Common.Sch.AtlasRel
variable {I:Type}
lemma pb_of_scheme {P X Y Z:Sch R}
  {p:P ⟶ X} {q:P ⟶ Y} {u:X ⟶ Z} {v:Y ⟶ Z}
  (h:IsPullback p.scheme.left q.scheme.left u.scheme.left v.scheme.left):
  IsPullback p q u v:=by
 have e:p.scheme ≫ u.scheme=q.scheme ≫ v.scheme:=by ext1; exact h.w
 apply IsPullback.of_map (toOver R)
 · exact (toOver R).map_injective (by rw [Functor.map_comp,Functor.map_comp]; exact e)
 exact IsPullback.of_map (Over.forget _) e h
end
namespace AtlasRel
variable {I:Type}
section
variable {X:I → Sch R} {W:I → I → Sch R}
 (p : ∀ i j,W i j ⟶ X i) (q : ∀ i j,W i j ⟶ X j)
 (Y:Scheme.{0}) (u : ∀ i,(X i).scheme.left ⟶ Y)
 (ho : ∀ i,IsOpenImmersion (u i))
 (hc : ∀ y:Y, ∃ i,y∈Set.range (u i))
 (hp : ∀ i j,IsPullback (p i j).scheme.left (q i j).scheme.left (u i) (u j))
include ho hc hp
private lemma glue_base : ∃ s, ∀ i,u i ≫ s=(X i).scheme.hom:=by
 let 𝒰:Scheme.OpenCover.{0} Y:=Scheme.Cover.mkOfCovers I _ u hc
 exact ⟨𝒰.glueMorphisms (fun i => (X i).scheme.hom)
  (fun i j => IsCover.glue_cond (hp i j) (by simp)),𝒰.ι_glueMorphisms _ _⟩
private lemma glue_over : ∃ (Z:Sch R) (v : ∀ i,X i ⟶ Z),
  IsCover v ∧ ∀ i j,IsPullback (p i j) (q i j) (v i) (v j):=by
 obtain ⟨s,hs⟩:=glue_base p q Y u ho hc hp
 obtain ⟨Z,e,he⟩:=exists_with_scheme Y s
 choose v hv using fun i => exists_natHom (Y:=X i) (X:=Z) (u i ≫ e.inv)
  (by rw [← he,Category.assoc,e.inv_hom_id_assoc,hs])
 refine ⟨Z,v,⟨fun i => ?_,fun z => ?_⟩,fun i j => pb_of_scheme ?_⟩
 · rw [hv]; infer_instance
 · obtain ⟨y,rfl⟩:=e.inv.surjective z
   obtain ⟨i,x,rfl⟩:=hc y
   exact ⟨i,x,by rw [hv]; rfl⟩
 · rw [hv,hv]
   exact (hp i j).of_iso (.refl _) (.refl _) (.refl _) e.symm
    (by simp) (by simp) (by simp) (by simp)
end
section
private abbrev underlying (R:Type) [CommRing R]:Sch R ⥤ Scheme.{0}:=
 toOver R ⋙ Over.forget _
variable (X:I → Sch R) (W:I → I → Sch R)
 (f : ∀ i j,W i j ⟶ X i)
 (t : ∀ i j,W i j ⟶ W j i)
private lemma glue_sch
  (ho : ∀ i j,IsOpenImmersion (f i j).scheme.left)
  (hs : ∀ i,IsIso (f i i))
  (hr : ∀ i,t i i=𝟙 _)
  (ht : ∀ i j,t i j ≫ t j i=𝟙 _)
  (h : ∀ i j k, ∃ g:fiberProd (f i j) (f i k) ⟶ W j k,
   g ≫ f j k=fiberFst _ _ ≫ t i j ≫ f j i ∧
   g ≫ t j k ≫ f k j=fiberSnd _ _ ≫ t i k ≫ f k i):
  ∃ (Z:Sch R) (u : ∀ i,X i ⟶ Z),
   IsCover u ∧ ∀ i j,IsPullback (f i j) (t i j ≫ f j i) (u i) (u j):=by
 let F:=underlying R
 have hc:CanGlue (fun i => F.obj (X i)) (fun p => F.obj (W p.1 p.2))
   (fun i j => F.map (f i j)) (fun i j => F.map (t i j)):=by
  refine canGlue _ _ _ _ ho (fun i => ?_) (fun i => ?_) (fun i j => ?_) (fun i j k => ?_)
  · infer_instance
  · rw [hr,F.map_id]
  · rw [← F.map_comp,ht,F.map_id]
  · obtain ⟨g,hg,kg⟩:=h i j k
    have sq:=(fiberSquare (f i j) (f i k)).pb.map F
    obtain ⟨l,hl,kl⟩:=sq.exists_lift _ _ (pullback.condition)
    refine ⟨l ≫ F.map g,?_,?_⟩
    · rw [Category.assoc, ← F.map_comp,hg,F.map_comp,F.map_comp, ← Category.assoc,hl]
    · rw [Category.assoc, ← F.map_comp, ← F.map_comp,kg,
       F.map_comp,F.map_comp, ← Category.assoc,kl]
 obtain ⟨Y,u,hu,hc,hp⟩:=hc
 apply glue_over _ _ Y u hu hc
 intro i j
 change IsPullback _ (F.map _) _ _
 rw [F.map_comp]
 exact hp i j
end
variable {X:I → Sch R} (D:AtlasRel X) {a:R →+* S} {i j:I}
abbrev dom (i j:I):(X i).OpenSub:=
 ⟨_,D.domain i j⟩
abbrev W (i j:I):=(D.dom i j).obj
lemma rel_unique {x:(X i).pt a} {y z:(X j).pt a}
  (hy:D.rel x y) (hz:D.rel x z):y=z:=
 D.same.mp (D.trans (D.symm hy) hz)
lemma exists_swap (i j:I):
  ∃ t:D.W i j ⟶ D.W j i, ∀ {S} [CommRing S] {a:R →+* S} (z:(D.W i j).pt a),
   D.rel z.val (t.app a z).val:=by
 have h {S} [CommRing S] (a:R →+* S) (z:(D.W i j).pt a):
   ∃ w:(D.W j i).pt a,D.rel z.val w.val:=by
  obtain ⟨x,y,h⟩:=z
  exact ⟨⟨y,x,D.symm h⟩,h⟩
 choose t ht using @h
 refine ⟨⟨t,?_⟩,fun z => ht _ z⟩
 intro S T _ _ a b k hk z
 exact Subtype.ext (D.rel_unique (ht _ _) (D.map (ht _ z) k hk))
def swap (i j:I):D.W i j ⟶ D.W j i:=
 (D.exists_swap i j).choose
lemma rel_swap (z:(D.W i j).pt a):D.rel z.val ((D.swap i j).app a z).val:=
 (D.exists_swap i j).choose_spec z
abbrev left (i j:I):D.W i j ⟶ X i:=(D.dom i j).ι
abbrev right (i j:I):D.W i j ⟶ X j:=D.swap i j ≫ D.left j i
lemma rel_lr (z:(D.W i j).pt a):
  D.rel ((D.left i j).app a z) ((D.right i j).app a z):=
 D.rel_swap z
lemma exists_lr {x:(X i).pt a} {y:(X j).pt a} (h:D.rel x y):
  ∃ z,(D.left i j).app a z=x∧(D.right i j).app a z=y:=by
 let z:(D.W i j).pt a:=⟨x,y,h⟩
 exact ⟨z,rfl,D.rel_unique (D.rel_lr z) h⟩
lemma lift_lr {Y:Sch R} (x:Y ⟶ X i) (y:Y ⟶ X j)
  (h : ∀ {S} [CommRing S] {a:R →+* S} (v:Y.pt a),
   D.rel (x.app a v) (y.app a v)):
  ∃ z,z ≫ D.left i j=x∧z ≫ D.right i j=y:=by
 let z:Y ⟶ D.W i j:=(D.dom i j).lift x (fun v => ⟨_,h v⟩)
 exact ⟨z,rfl,hom_ext (fun a v => D.rel_unique (D.rel_lr (z.app a v)) (h v))⟩
lemma swap_same (i):D.swap i i=𝟙 _:=
 hom_ext (fun _ z => Subtype.ext (D.same.mp (D.rel_swap z)).symm)
lemma swap_swap (i j):D.swap i j ≫ D.swap j i=𝟙 _:=
 hom_ext (fun _ z => Subtype.ext (D.rel_unique (D.rel_swap _) (D.symm (D.rel_swap z))))
lemma exists_glue_aux:
  ∃ (Z:Sch R) (u : ∀ i,X i ⟶ Z),
   IsCover u ∧ ∀ i j,IsPullback (D.left i j) (D.right i j) (u i) (u j):=by
 refine glue_sch X D.W D.left D.swap (fun i j => ?_) (fun i => ?_) D.swap_same D.swap_swap ?_
 · exact inferInstanceAs (IsOpenImmersion (D.dom i j).ι.scheme.left)
 · exact (isIso_iff_app _).mpr (fun _ =>
    ⟨Subtype.val_injective,fun x => ⟨⟨x,x,D.same.mpr rfl⟩,rfl⟩⟩)
 intro i j k
 refine D.lift_lr (fiberFst _ _ ≫ D.right i j) (fiberSnd _ _ ≫ D.right i k) ?_
 rintro S _ a ⟨⟨y,z⟩,e⟩
 change (D.left _ _).app a y=(D.left _ _).app a z at e
 exact D.trans (D.symm (D.rel_lr y)) (e.symm ▸ D.rel_lr z)
lemma exists_glue:
  ∃ (Z:Sch R) (u : ∀ i,X i ⟶ Z),IsCover u ∧
   ∀ {i j S} [CommRing S] {a:R →+* S} {x:(X i).pt a} {y:(X j).pt a},
    D.rel x y ↔ (u i).app a x=(u j).app a y:=by
 obtain ⟨Z,u,hc,hp⟩:=D.exists_glue_aux
 refine ⟨Z,u,hc,?_⟩
 intro i j S _ a x y
 constructor
 · intro h
   obtain ⟨z,rfl,rfl⟩:=D.exists_lr h
   exact (congrArg (fun φ:Sch.NatHom _ _ => φ.app a z) (hp i j).w)
 intro h
 obtain ⟨z,rfl,rfl⟩:=(PtPullback.of (hp i j)).lift x y h
 exact D.rel_lr z
end AtlasRel
end Sch
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
section
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common.Sch
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
 {X Y:Sch R} (u:X ⟶ Y) {f:R →+* S}
lemma NatHom.mem_range_app (y:Y.pt f):
  y∈Set.range (u.app f) ↔ ∃ p:Spec (.of S) ⟶ X.scheme.left,
   p ≫ u.scheme.left=Y.probe y:=by
 constructor
 · rintro ⟨x,rfl⟩
   exact ⟨_,(probe_app u x).symm⟩
 · rintro ⟨p,hp⟩
   obtain ⟨x,rfl⟩:=exists_probe_of_over (f:=f) p
    (by rw [← Over.w u.scheme, ← Category.assoc,hp,probe_over])
   exact ⟨x,Y.probe_injective ((probe_app u x).trans hp)⟩
lemma exists_ideal_factor {P:Scheme} (a:P ⟶ Spec (.of S)) [IsClosedImmersion a]:
  ∃ I:Ideal S, ∀ {T:Type} [CommRing T] (i:S →+* T),
   (∃ p:Spec (.of T) ⟶ P,p ≫ a=spMap i) ↔ I≤RingHom.ker i:=by
 obtain ⟨I,e,he⟩:=IsClosedImmersion.Spec_iff.mp ‹IsClosedImmersion a›
 change Ideal S at I
 change P ≅ Spec (.of (S ⧸ I)) at e
 change a=e.hom ≫ spMap (Ideal.Quotient.mk I) at he
 refine ⟨I,fun i => ?_⟩
 constructor
 · rintro ⟨p,h⟩
   have h':i=(spPreimage (p ≫ e.hom)).comp (Ideal.Quotient.mk I):=by
    apply spMap_injective
    rw [← h,he,spMap_comp,spMap_spPreimage,Category.assoc]
   rw [h']
   exact fun x hx =>
    RingHom.mem_ker.mpr (by rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero])
 · intro h
   refine ⟨spMap (Ideal.Quotient.lift I i h) ≫ e.inv, ?_⟩
   rw [he,Category.assoc,Iso.inv_hom_id_assoc, ← spMap_comp]
   rfl
lemma NatHom.exists_ideal [IsClosedImmersion u.scheme.left] (y:Y.pt f):
  ∃ I:Ideal S, ∀ {T:Type} [CommRing T] {g:R →+* T} (i:S →+* T) (h:i.comp f=g),
   Y.map i h y∈Set.range (u.app g) ↔ I≤RingHom.ker i:=by
 obtain ⟨I,hI⟩:=exists_ideal_factor (pullback.snd u.scheme.left (Y.probe y))
 refine ⟨I,fun i h => ?_⟩
 rw [u.mem_range_app,probe_map, ← hI]
 constructor
 · rintro ⟨p,e⟩
   exact ⟨pullback.lift _ _ e,pullback.lift_snd _ _ e⟩
 · rintro ⟨q,e⟩
   exact ⟨q ≫ pullback.fst _ _,by rw [Category.assoc,pullback.condition, ← e,Category.assoc]⟩
lemma NatHom.range_app_joint [IsClosedImmersion u.scheme.left] (y:Y.pt f)
  {ι:Type*} {T:ι → Type} [∀ j,CommRing (T j)] {g : ∀ j,R →+* T j}
  (i : ∀ j,S →+* T j) (h : ∀ j,(i j).comp f=g j)
  (hi : ∀ x,(∀ j,i j x=0) → x=0)
  (hy : ∀ j,Y.map _ (h j) y∈Set.range (u.app (g j))):
  y∈Set.range (u.app f):=by
 obtain ⟨I,hI⟩:=u.exists_ideal y
 rw [← Y.map_id y,hI]
 exact fun x hx => hi x (fun j => (hI _ _).mp (hy j) hx)
lemma NatHom.factor_of_scheme {P Q:MorphismProperty Scheme} [P.RespectsIso] [Q.RespectsIso]
  {Z:Scheme} (p:X.scheme.left ⟶ Z) (q:Z ⟶ Y.scheme.left)
  (hp:P p) (hq:Q q) (h:p ≫ q=u.scheme.left):
  ∃ (W:Sch R) (v:X ⟶ W) (w:W ⟶ Y),
   P v.scheme.left∧Q w.scheme.left∧v ≫ w=u:=by
 let T:=Over.mk (q ≫ Y.scheme.hom)
 let p':X.scheme ⟶ T:=Over.homMk p
  (by change p ≫ q ≫ _=_; rw [← Category.assoc,h,Over.w])
 let q':T ⟶ Y.scheme:=Over.homMk q rfl
 let W:=(toOver R).objPreimage T
 let e:W.scheme ≅ T:=(toOver R).objObjPreimageIso T
 let v:X ⟶ W:=(toOver R).preimage (p' ≫ e.inv)
 let w:W ⟶ Y:=(toOver R).preimage (e.hom ≫ q')
 have hv:v.scheme=p' ≫ e.inv:=(toOver R).map_preimage _
 have hw:w.scheme=e.hom ≫ q':=(toOver R).map_preimage _
 refine ⟨W,v,w, ?_, ?_, ?_⟩
 · rw [hv,Over.comp_left,P.cancel_right_of_respectsIso]
   exact hp
 · rw [hw,Over.comp_left,Q.cancel_left_of_respectsIso]
   exact hq
 · apply (toOver R).map_injective
   change (v ≫ w).scheme=u.scheme
   rw [scheme_comp,hv,hw,Category.assoc,Iso.inv_hom_id_assoc]
   ext1
   exact h
end BSD.Common.Sch
end
section
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common.Sch
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
 {X Y:Sch R}
def toTrivial (X:Sch R):X ⟶ trivial R:=
 ⟨fun _ _ => .unit,fun _ _ _ => rfl⟩
lemma prod_ptPullback (X Y:Sch R):
  PtPullback (prodFst X Y) (prodSnd X Y) (toTrivial X) (toTrivial Y) where
 w:=rfl
 ext:=Prod.ext
 lift x y _:=⟨(x,y),rfl,rfl⟩
lemma trivial_isIso:IsIso (trivial R).scheme.hom:=by
 let e:(trivial R).scheme ≅ Over.mk (𝟙 _):=
  compareModel (trivial R).model (trivialModel R)
 have h:e.hom.left ≫ 𝟙 _=(trivial R).scheme.hom:=Over.w e.hom
 rw [← h,Category.comp_id]
 exact inferInstanceAs (IsIso ((Over.forget _).map e.hom))
lemma isPullback_prod (X Y:Sch R):
  IsPullback (prodFst X Y).scheme.left (prodSnd X Y).scheme.left X.scheme.hom Y.scheme.hom:=by
 have:=trivial_isIso (R:=R)
 apply (prod_ptPullback X Y).scheme.of_iso
  (.refl _) (.refl _) (.refl _) (asIso (trivial R).scheme.hom) <;> simp
lemma prodFst_prop (P:MorphismProperty Scheme) [P.IsStableUnderBaseChange]
  (h:P Y.scheme.hom):P (prodFst X Y).scheme.left:=
 MorphismProperty.of_isPullback (isPullback_prod X Y).flip h
lemma prodSnd_prop (P:MorphismProperty Scheme) [P.IsStableUnderBaseChange]
  (h:P X.scheme.hom):P (prodSnd X Y).scheme.left:=
 MorphismProperty.of_isPullback (isPullback_prod X Y) h
def diagonal (X:Sch R):X ⟶ X.prod X:=prodLift (𝟙 X) (𝟙 X)
lemma diagonal_fst:
  X.diagonal.scheme.left ≫ (prodFst X X).scheme.left=𝟙 _:=by
 rw [← Over.comp_left, ← scheme_comp]
 change (𝟙 X:X ⟶ X).scheme.left=_
 rw [scheme_id]
 rfl
lemma diagonal_isClosedImmersion (X:Sch R) [IsSeparated X.scheme.hom]:
  IsClosedImmersion X.diagonal.scheme.left:=by
 have:IsClosedImmersion (X.diagonal.scheme.left ≫ (prodFst X X).scheme.left):=by
  rw [diagonal_fst]
  infer_instance
 have:IsSeparated (prodFst X X).scheme.left:=prodFst_prop _ inferInstance
 exact IsClosedImmersion.of_comp _ (prodFst X X).scheme.left
variable {W Z:Sch R} {p:W ⟶ X} {q:W ⟶ Y} {u:X ⟶ Z} {v:Y ⟶ Z}
end BSD.Common.Sch
end
section
open CategoryTheory
namespace BSD.Common.Sch.AffChart
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
 {X:Sch R} (c:X.AffChart) {f:R →+* S} {g:R →+* T}
open Classical in
def coord (s:c.S) (x:X.pt f):S:=
 if h:c.contains x then c.lift h s else 0
lemma coord_of_contains {x:X.pt f} (hx:c.contains x) (s:c.S):
  c.coord s x=c.lift hx s:=
 dite_eq_left hx
lemma coord_map {x:X.pt f} (hx:c.contains x) (i:S →+* T) (h:i.comp f=g) (s:c.S):
  c.coord s (X.map i h x)=i (c.coord s x):=by
 rw [coord_of_contains _ (c.contains_map hx i h),coord_of_contains _ hx,lift_map]
 rfl
@[simp] lemma coord_pt (s:c.S):c.coord s c.pt=s:=by
 rw [coord_of_contains _ c.contains_pt,lift_pt]
 rfl
lemma contains_app (x:(spec c.a).pt f):c.contains (c.hom.app f x):=
 (c.contains_iff_range _).mpr ⟨x,rfl⟩
lemma lift_app (x:(spec c.a).pt f):c.lift (c.contains_app x)=x.val:=
 c.lift_map_pt x.val x.property
@[simp] lemma coord_app (s:c.S) (x:(spec c.a).pt f):
  c.coord s (c.hom.app f x)=x.val s:=by
 rw [coord_of_contains _ (c.contains_app x),lift_app]
def liftPt {x:X.pt f} (hx:c.contains x):(spec c.a).pt f:=
 ⟨c.lift hx,c.lift_a hx⟩
@[simp] lemma app_liftPt {x:X.pt f} (hx:c.contains x):
  c.hom.app f (c.liftPt hx)=x:=
 c.map_lift hx
@[simp] lemma liftPt_app (x:(spec c.a).pt f):
  c.liftPt (c.contains_app x)=x:=
 Subtype.ext (c.lift_app x)
end BSD.Common.Sch.AffChart
end
section
open MvPolynomial
namespace BSD.Common.Sch
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
 {a:R →+* S} {f:R →+* T} {g:R →+* U} {ι:Type} {x:ι → S}
def Generates (a:R →+* S) (x:ι → S):Prop:=
 Function.Surjective (eval₂Hom a x)
abbrev evalCoords (x:ι → S) (y:(spec a).pt f) (j:ι):T:=y.val (x j)
lemma exists_generates (ha:a.FiniteType):
  ∃ (n:ℕ) (x:Fin n → S),Generates a x:=by
 let:=a.toAlgebra
 have:Algebra.FiniteType R S:=ha
 obtain ⟨n,f,hf⟩:=Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
 refine ⟨n,f∘X, ?_⟩
 change Function.Surjective (aeval (R:=R) (f∘X))
 rwa [show aeval (f∘X)=f by ext; simp]
lemma evalCoords_map (i:T →+* U) (h:i.comp f=g) (y:(spec a).pt f):
  evalCoords x ((spec a).map i h y)=i∘evalCoords x y:=rfl
lemma eval_evalCoords (x:ι → S) (y:(spec a).pt f) (p:MvPolynomial ι R):
  eval₂Hom f (evalCoords x y) p=y.val (eval₂Hom a x p):=by
 rw [map_eval₂Hom,y.property] <;> rfl
namespace Generates
lemma injective_evalCoords (hx:Generates a x):
  Function.Injective (evalCoords x:(spec a).pt f → _):=by
 intro y z h
 refine Subtype.ext (RingHom.ext fun s => ?_)
 obtain ⟨p,rfl⟩:=hx s
 rw [← eval_evalCoords, ← eval_evalCoords,h]
lemma range_evalCoords (hx:Generates a x) (v:ι → T):
  v∈Set.range (evalCoords x:(spec a).pt f → _) ↔
   RingHom.ker (eval₂Hom a x)≤RingHom.ker (eval₂Hom f v):=by
 constructor
 · rintro ⟨y,rfl⟩ p hp
   rw [RingHom.mem_ker] at hp ⊢
   rw [eval_evalCoords,hp,map_zero]
 · intro h
   let j:=(eval₂Hom a x).liftOfSurjective hx ⟨_,h⟩
   have e:j.comp (eval₂Hom a x)=eval₂Hom f v:=RingHom.liftOfSurjective_comp _ _ _
   have hj:j.comp a=f:=by
    rw [← eval₂Hom_comp_C a x, ← RingHom.comp_assoc,e,eval₂Hom_comp_C]
   refine ⟨⟨j,hj⟩,funext fun k => ?_⟩
   change j (x k)=v k
   simpa using RingHom.congr_fun e (X k)
lemma mem_range_map (hx:Generates a x) (i:T →+* U) (h:i.comp f=g)
  (hi:Function.Injective i) (z:(spec a).pt g):
  z∈Set.range ((spec a).map i h) ↔ ∀ j,evalCoords x z j∈Set.range i:=by
 constructor
 · rintro ⟨y,rfl⟩ j
   exact ⟨_,rfl⟩
 intro hz
 choose v hv using hz
 obtain ⟨y,hy⟩:=(hx.range_evalCoords (f:=f) v).mpr (fun p hp => by
  rw [RingHom.mem_ker]
  apply hi
  rw [map_eval₂Hom,h,funext hv,eval_evalCoords,RingHom.mem_ker.mp hp,map_zero,map_zero])
 exact ⟨y,hx.injective_evalCoords (by rw [evalCoords_map,hy]; exact funext hv)⟩
end Generates
end BSD.Common.Sch
end
section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace BSD.Common.Sch
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T] [IsLocalRing T]
 {X Y:Sch R} {a:R →+* S} {f:R →+* T}
end BSD.Common.Sch
end
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common.Sch
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
 {X Y:Sch R} {f:R →+* S}
lemma exists_affChart_contains_le [IsLocalRing S] {x:X.pt f} {V:X.scheme.left.Opens}
  (h:X.support x∈V) : ∃ c:X.AffChart,c.contains x∧c.opens≤V:=by
 obtain ⟨c,hc,hV⟩:=exists_affChart_le h
 exact ⟨c,(c.contains_iff _).mpr hc,hV⟩
namespace AffChart
variable (c:X.AffChart)
lemma probe_lift {x:X.pt f} (h:c.contains x):
  spMap (c.lift h) ≫ X.probe c.pt=X.probe x:=by
 rw [← probe_map _ (c.lift_a h),map_lift]
lemma prop_lift {x:X.pt f} (hx:c.contains x) (P:MorphismProperty Scheme.{0})
  [IsZariskiLocalAtTarget P] (h:P (X.probe x)):P (spMap (c.lift hx)):=by
 have h':IsPullback (𝟙 _) (spMap (c.lift hx)) (X.probe x) (X.probe c.pt):=
  .of_horiz_isIso_mono ⟨by rw [Category.id_comp,probe_lift]⟩
 exact IsZariskiLocalAtTarget.of_isPullback h' h
instance openImmersion_res {c d:X.AffChart} (h:d≤c):
  IsOpenImmersion (spMap (res h)):=
 c.prop_lift _ (@IsOpenImmersion) d.openImmersion
abbrev away (s:c.S):X.AffChart where
 S:=Localization.Away s
 a:=(algebraMap c.S _).comp c.a
 pt:=X.map _ rfl c.pt
 openImmersion:=by rw [probe_map]; unfold spMap; infer_instance
lemma away_le (s:c.S):c.away s≤c:=
 c.contains_map_pt _ _
lemma res_away (s:c.S):res (c.away_le s)=algebraMap c.S (Localization.Away s):=
 c.lift_map_pt _ _
lemma contains_away_iff (s:c.S) {x:X.pt f} (hx:c.contains x):
  (c.away s).contains x ↔ IsUnit (c.lift hx s):=by
 constructor
 · intro h
   rw [lift_mono (c.away_le s) h,res_away,RingHom.comp_apply]
   exact IsUnit.map _ (IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away s) s)
 intro h
 let i:Localization.Away s →+* S:=IsLocalization.Away.lift s h
 have e:i.comp (algebraMap _ _)=c.lift hx:=IsLocalization.Away.lift_comp s h
 have w:i.comp (c.away s).a=f:=by
  change (i.comp (algebraMap _ _)).comp c.a=_
  rw [e,lift_a]
 have hx':X.map i w (c.away s).pt=x:=
  (X.map_map_eq e _).trans (c.map_lift hx)
 exact hx' ▸ (c.away s).contains_map_pt i w
variable (u:X ⟶ Y) (d:Y.AffChart)
def MapsTo:Prop:=d.contains (u.app _ c.pt)
lemma mapsTo_iff:c.MapsTo u d ↔ c.opens≤u.scheme.left ⁻¹ᵁ d.opens:=by
 rw [MapsTo,contains,probe_app]
 constructor <;> rintro h _ ⟨p,rfl⟩ <;> exact h ⟨p,rfl⟩
variable {c u d}
namespace MapsTo
variable (h:c.MapsTo u d)
lemma contains (h:c.MapsTo u d) {x:X.pt f} (hx:c.contains x):
  d.contains (u.app _ x):=by
 rw [← c.map_lift hx,u.naturality]
 exact d.contains_map h _ _
def map (h:c.MapsTo u d):d.S →+* c.S:=d.lift h
lemma triangle:h.map.comp d.a=c.a:=d.lift_a h
lemma app_pt:Y.map _ h.triangle d.pt=u.app _ c.pt:=d.map_lift h
lemma square:
  spMap h.map ≫ Y.probe d.pt=X.probe c.pt ≫ u.scheme.left:=
 (d.probe_lift h).trans (probe_app u _)
lemma lift {x:X.pt f} (hx:c.contains x):
  d.lift (h.contains hx)=(c.lift hx).comp h.map:=
 d.map_inj (hi:=d.lift_a _) (hj:=ringHom_triangle h.triangle (c.lift_a hx))
  (by rw [map_lift, ← Y.map_map _ h.triangle _ (c.lift_a hx),
   app_pt, ← u.naturality,map_lift])
lemma coord {x:X.pt f} (hx:c.contains x) (s:d.S):
  d.coord s (u.app _ x)=c.coord (h.map s) x:=by
 rw [coord_of_contains _ (h.contains hx),coord_of_contains _ hx,h.lift]
 rfl
lemma prop (P:MorphismProperty Scheme.{0})
  [IsZariskiLocalAtTarget P] [IsZariskiLocalAtSource P] (hu:P u.scheme.left):
  P (spMap h.map):=by
 refine d.prop_lift h P ?_
 rw [probe_app]
 exact IsZariskiLocalAtSource.comp hu _
lemma ringProp (P:MorphismProperty Scheme.{0})
  {Q : ∀ {S T:Type},[CommRing S] → [CommRing T] → (S →+* T) → Prop}
  [HasRingHomProperty P Q] (hu:P u.scheme.left):
  Q h.map:=
 (HasRingHomProperty.Spec_iff (P:=P)).mp (h.prop P hu)
include h
lemma shrink {b:X.AffChart} (k:b≤c):b.MapsTo u d:=
 h.contains (le_iff.mp k)
lemma away (s:c.S):(c.away s).MapsTo u d:=h.shrink (c.away_le s)
variable {Z:Sch R} {v:Y ⟶ Z} {e:Z.AffChart}
end MapsTo
lemma exists_mapsTo [IsLocalRing S] {x:X.pt f} (hx:d.contains (u.app _ x)):
  ∃ c:X.AffChart,c.contains x∧c.MapsTo u d:=by
 simp_rw [mapsTo_iff]
 apply exists_affChart_contains_le
 rw [d.contains_iff,support_app] at hx
 exact hx
end AffChart
lemma exists_of_locally [IsLocalRing T]
  {Q : ∀ {S T:Type},[CommRing S] → [CommRing T] → (S →+* T) → Prop}
  (h:RingHom.Locally Q f) (g:S →+* T):
  ∃ s,IsUnit (g s)∧Q ((algebraMap S (Localization.Away s)).comp f):=by
 obtain ⟨t,ht,h⟩:=h
 have : ∃ s∈t,IsUnit (g s):=by
  by_contra! he
  have:Ideal.span t≤(IsLocalRing.maximalIdeal T).comap g:=
   Ideal.span_le.mpr he
  exact (Ideal.comap_isPrime g (IsLocalRing.maximalIdeal T)).ne_top
   (top_le_iff.mp (by rwa [ht] at this))
 obtain ⟨s,hs,e⟩:=this
 exact ⟨s,e,h s hs⟩
lemma AffChart.exists_refine {c:X.AffChart} [IsLocalRing S] {x:X.pt f} (hx:c.contains x)
  {Q : ∀ {S T:Type},[CommRing S] → [CommRing T] → (S →+* T) → Prop}
  (h:RingHom.Locally Q c.a):
  ∃ b:X.AffChart,b.contains x∧b≤c∧Q b.a:=by
 obtain ⟨s,hs,e⟩:=exists_of_locally h (c.lift hx)
 exact ⟨c.away s,(c.contains_away_iff _ hx).mpr hs,c.away_le _,e⟩
lemma prop_of_charts (P:MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
  {Y:Scheme} (u:X.scheme.left ⟶ Y)
  (h : ∀ {K} [Field K] {g:R →+* K} (x:X.pt g), ∃ c:X.AffChart,
   c.contains x∧P (X.probe c.pt ≫ u)):
  P u:=by
 let I:={c:X.AffChart // P (X.probe c.pt ≫ u)}
 have ha:IsAtlas (fun i:I => i.val):=
  .of_exists_contains_field (by
   intro K _ g x
   obtain ⟨c,hc,hP⟩:=h x
   exact ⟨⟨c,hP⟩,hc⟩)
 rw [IsZariskiLocalAtSource.iff_of_openCover (P:=P) ha.cover]
 intro i
 exact (i:I).property
lemma AffChart.prop_hom_iff (c:X.AffChart) (u:X ⟶ Y)
  (P:MorphismProperty Scheme.{0}) [P.RespectsIso]:
  P (c.hom ≫ u).scheme.left ↔ P (X.probe c.pt ≫ u.scheme.left):=by
 rw [show c.hom ≫ u=_ from ofPt_comp u c.pt, ← prop_probe_iff P,probe_app]
lemma NatHom.prop_of_charts (u:X ⟶ Y)
  (P:MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
  (h : ∀ {K} [Field K] {g:R →+* K} (x:X.pt g), ∃ c:X.AffChart,
   c.contains x∧P (c.hom ≫ u).scheme.left):
  P u.scheme.left:=
 Sch.prop_of_charts P _ (by simp_rw [← AffChart.prop_hom_iff]; exact h)
end BSD.Common.Sch
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
open MorphismProperty
abbrev fpqcMap:MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
local instance:fpqcMap.IsStableUnderBaseChange:=by
 letI:IsStableUnderBaseChange (@Surjective ⊓ @Flat:MorphismProperty Scheme.{0}):=
  IsStableUnderBaseChange.inf
 exact IsStableUnderBaseChange.inf
namespace GeoDescent
local instance:RespectsIso (@IsClosedImmersion:MorphismProperty Scheme.{0}):=
 IsStableUnderBaseChange.respectsIso
local instance:RespectsIso (@QuasiCompact:MorphismProperty Scheme.{0}):=
 IsStableUnderBaseChange.respectsIso
instance:DescendsAlong (monomorphisms Scheme) fpqcMap:=by
 have:monomorphisms Scheme.{0}=(isomorphisms _).diagonal:=by
  ext X Y f
  change Mono f ↔ IsIso (pullback.diagonal f)
  constructor
  · exact fun _ => inferInstance
  intro _
  have h:pullback.fst f f=pullback.snd f f:=by
   rw [← cancel_epi (pullback.diagonal f),pullback.diagonal_fst,pullback.diagonal_snd]
  constructor
  intro Z u v e
  exact (pullback.lift_fst u v e).symm.trans
   ((congrArg (pullback.lift u v e ≫ ·) h).trans (pullback.lift_snd _ _ _))
 rw [this]
 exact instDescendsAlongDiagonalOfRespectsIsoOfIsStableUnderBaseChange _ _
instance:DescendsAlong @IsClosedImmersion fpqcMap:=by
 have:(@IsClosedImmersion:MorphismProperty Scheme.{0}) =
   (@UniversallyClosed ⊓ @LocallyOfFiniteType⊓monomorphisms Scheme:MorphismProperty Scheme.{0}):=by
  ext X Y f
  change IsClosedImmersion f ↔ (UniversallyClosed f∧LocallyOfFiniteType f)∧Mono f
  rw [IsClosedImmersion.iff_isProper_and_mono]
  exact ⟨fun ⟨_,h⟩ => ⟨⟨inferInstance,inferInstance⟩,h⟩,
   fun ⟨⟨_,_⟩,h⟩ => ⟨.mk,h⟩⟩
 rw [this]
 letI:DescendsAlong (@UniversallyClosed ⊓ @LocallyOfFiniteType) fpqcMap:=
  DescendsAlong.inf
 exact DescendsAlong.inf
instance:DescendsAlong @IsSeparated fpqcMap:=by
 rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
 exact instDescendsAlongDiagonalOfRespectsIsoOfIsStableUnderBaseChange _ _
instance:DescendsAlong @IsProper fpqcMap:=by
 rw [isProper_eq]
 letI:DescendsAlong (@IsSeparated ⊓ @UniversallyClosed) fpqcMap:=DescendsAlong.inf
 exact DescendsAlong.inf
lemma quasiCompact_of_surj {X Y Z:Scheme.{0}} (f:X ⟶ Y) (g:Y ⟶ Z)
  [Surjective f] [QuasiCompact (f ≫ g)]:QuasiCompact g where
 isCompact_preimage U h k:=by
  rw [← Set.image_preimage_eq (g ⁻¹' U) f.surjective]
  exact (QuasiCompact.isCompact_preimage (f:=f ≫ g) U h k).image f.continuous
instance:DescendsAlong @QuasiCompact fpqcMap where
 of_isPullback {_ X Y Z a b f g} h hf ha:=by
  have:QuasiCompact f:=hf.2
  have:Surjective b:=MorphismProperty.of_isPullback h hf.1.1
  have:QuasiCompact (b ≫ g):=by rw [← h.w]; infer_instance
  exact quasiCompact_of_surj b g
instance:DescendsAlong @QuasiSeparated fpqcMap:=by
 rw [quasiSeparated_eq_diagonal_is_quasiCompact]
 exact instDescendsAlongDiagonalOfRespectsIsoOfIsStableUnderBaseChange _ _
variable {K:Type} [Field K]
lemma lift_field {X Z:Scheme.{0}} (f:X ⟶ Z) [Surjective f]
  (y:Spec (.of K) ⟶ Z):
  ∃ (L:Type) (_:Field L) (i:Spec (.of L) ⟶ Spec (.of K))
   (l:Spec (.of L) ⟶ X),i ≫ y=l ≫ f:=by
 obtain ⟨p,-⟩:=(pullback.fst y f).surjective (IsLocalRing.closedPoint K)
 let t:=(pullback y f).fromSpecResidueField p
 have ht:(t ≫ pullback.fst y f) ≫ y=(t ≫ pullback.snd y f) ≫ f:=by
  rw [Category.assoc,Category.assoc,pullback.condition]
 exact ⟨_,inferInstance,t ≫ pullback.fst _ _,t ≫ pullback.snd _ _,
  ht⟩
lemma geo (P:ObjectProperty Scheme.{0})
  (hp : ∀ {K L} [Field K] [Field L] {W:Scheme} (s:W ⟶ Spec (.of K))
   (i:Spec (.of L) ⟶ Spec (.of K)),P (pullback s i) → P W):
  DescendsAlong (geometrically P) (@Surjective) where
 of_isPullback {A X Y Z a b f g} h hf ha:=by
  intro K _ y W t s w
  obtain ⟨L,_,i,l,e⟩:=lift_field f y
  apply hp s i
  have hbig:=(IsPullback.of_hasPullback s i).flip.paste_vert w.flip
  rw [e] at hbig
  obtain ⟨r,hr,hr'⟩:=h.exists_lift (pullback.snd s i ≫ l) (pullback.fst s i ≫ t)
   ((Category.assoc _ _ _).trans hbig.w)
  rw [← hr'] at hbig
  exact ha l _ _ (IsPullback.of_bot hbig hr.symm h).flip
instance:DescendsAlong (@GeometricallyConnected) (@Surjective:MorphismProperty Scheme.{0}):=by
 rw [GeometricallyConnected.eq_geometrically]
 apply geo
 intro K L _ _ W s i h
 exact (pullback.fst s i).surjective.connectedSpace (pullback.fst s i).continuous
instance:DescendsAlong (@GeometricallyIrreducible) (@Surjective:MorphismProperty Scheme.{0}):=by
 rw [GeometricallyIrreducible.eq_geometrically]
 apply geo
 intro K L _ _ W s i h
 exact (pullback.fst s i).surjective.irreducibleSpace (pullback.fst s i).continuous
instance:DescendsAlong (@GeometricallyReduced) (@Surjective:MorphismProperty Scheme.{0}):=by
 rw [GeometricallyReduced.eq_geometrically]
 apply geo
 intro K L _ _ W s i h
 have:=IsSchemeTheoreticallyDominant.of_isDominant i
 exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst s i)
instance:DescendsAlong (@GeometricallyIntegral) (@Surjective:MorphismProperty Scheme.{0}):=by
 rw [GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible]
 exact DescendsAlong.inf
lemma of_surjective (P:MorphismProperty Scheme.{0}) [P.DescendsAlong (@Surjective)]:
  P.DescendsAlong fpqcMap:=
 DescendsAlong.of_le (Q := @Surjective) fun _ _ _ h => h.1.1
instance:DescendsAlong (@GeometricallyConnected) fpqcMap:=of_surjective _
instance:DescendsAlong (@GeometricallyReduced) fpqcMap:=of_surjective _
instance:DescendsAlong (@GeometricallyIrreducible) fpqcMap:=of_surjective _
instance:DescendsAlong (@GeometricallyIntegral) fpqcMap:=of_surjective _
end GeoDescent
variable {K L:Type} [Field K] [Field L]
lemma fpqc_spMap_iff (a:R →+* S):fpqcMap (spMap a) ↔ a.FaithfullyFlat:=by
 have e:Flat (spMap a)∧Surjective (spMap a) ↔ a.FaithfullyFlat:=
  flat_and_surjective_SpecMap_iff (CommRingCat.ofHom a)
 rw [← e]
 exact ⟨fun h => ⟨h.1.2,h.1.1⟩,fun h => ⟨⟨h.2,h.1⟩,inferInstance⟩⟩
lemma ff_field (a:K →+* L):a.FaithfullyFlat:=
 (fpqc_spMap_iff a).mp ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩
namespace Sch
variable {X Y:Sch R} {a:R →+* S}
lemma fpqc_bcProj (X:Sch R) (ha:a.FaithfullyFlat):
  fpqcMap (X.bcProj a):=
 fpqcMap.of_isPullback (X.isPullback_bc a).flip ((fpqc_spMap_iff a).mpr ha)
lemma descend_hom (P:MorphismProperty Scheme.{0}) [P.DescendsAlong fpqcMap]
  (ha:a.FaithfullyFlat) (h:P (X.bc a).scheme.hom):P X.scheme.hom:=
 of_isPullback_of_descendsAlong (X.isPullback_bc a).flip ((fpqc_spMap_iff a).mpr ha) h
lemma descend_left (P:MorphismProperty Scheme.{0}) [P.DescendsAlong fpqcMap]
  (ha:a.FaithfullyFlat) (u:X ⟶ Y) (h:P (u.bc a).scheme.left):P u.scheme.left:=
 of_isPullback_of_descendsAlong (isPullback_bcProj u a) (Y.fpqc_bcProj ha) h
lemma isIso_of_bc_ff (ha:a.FaithfullyFlat) (u:X ⟶ Y) [IsIso (u.bc a)]:IsIso u:=
 (isIso_scheme_iff u).mp (descend_left (isomorphisms _) ha u
  ((isIso_scheme_iff _).mpr inferInstance))
end Sch
namespace GS
variable {X Y:GS R} {a:R →+* S}
lemma descend_left (P:MorphismProperty Scheme.{0}) [P.DescendsAlong fpqcMap]
  (ha:a.FaithfullyFlat) (u:X ⟶ Y) (h:P (u.bc a).scheme.left):P u.scheme.left:=
 Sch.descend_left P ha u.space h
lemma IsSmooth.of_bc_ff (X:GS R) (ha:a.FaithfullyFlat) [(X.bc a).IsSmooth]:
  X.IsSmooth:=
 ⟨X.model,Sch.descend_hom (@Smooth) (X:=X.space) ha
  (IsSmooth.onModel (X.bc a) (X.bc a).model)⟩
lemma IsSmooth.of_bc (X:GS K) (a:K →+* L) [(X.bc a).IsSmooth]:
  X.IsSmooth:=
 IsSmooth.of_bc_ff X (ff_field a)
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
open scoped TensorProduct
lemma ff_id (R:Type) [CommRing R]:(RingHom.id R).FaithfullyFlat:=
 .of_bijective Function.bijective_id
lemma ff_comp {i:R →+* S} {j:S →+* T} (hi:i.FaithfullyFlat) (hj:j.FaithfullyFlat):
  (j.comp i).FaithfullyFlat:=
 RingHom.FaithfullyFlat.stableUnderComposition i j hi hj
lemma ff_square {b:R →+* T} (hb:b.FaithfullyFlat) (a:R →+* S):
  ∃ (U:Type) (_:CommRing U) (i:S →+* U) (j:T →+* U),
   i.FaithfullyFlat∧i.comp a=j.comp b:=by
 algebraize [a,b]
 refine ⟨_,_,algebraMap S (S ⊗[R] T),Algebra.TensorProduct.includeRight.toRingHom,
  RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance, ?_⟩
 exact ((IsScalarTower.algebraMap_eq R S (S ⊗[R] T)).symm.trans
  Algebra.TensorProduct.includeRight.comp_algebraMap.symm)
lemma fpqc_effectiveEpi {X Y:Scheme.{0}} {u:X ⟶ Y} (h:fpqcMap u):
  EffectiveEpi u:=by
 obtain ⟨⟨_,_⟩,_⟩:=h
 infer_instance
namespace Sch
variable {X Y Z:Sch R} {f:R →+* S} {g:R →+* T}
lemma map_injective_ff (X:Sch R) {i:S →+* T} (hi:i.FaithfullyFlat) (w:i.comp f=g):
  Function.Injective (X.map i w):=by
 have:=fpqc_effectiveEpi ((fpqc_spMap_iff i).mpr hi)
 intro x y h
 apply X.probe_injective
 rw [← cancel_epi (spMap i), ← probe_map i w, ← probe_map i w,h]
lemma descend_ff {i:S →+* T} (hi:i.FaithfullyFlat) (w:i.comp f=g) (x:X.pt g)
  (h : ∀ {U} [CommRing U] {k:R →+* U} (a b:T →+* U)
   (ha:a.comp g=k) (hb:b.comp g=k),
    a.comp i=b.comp i → X.map a ha x=X.map b hb x):
  ∃ y,X.map i w y=x:=by
 have:=fpqc_effectiveEpi ((fpqc_spMap_iff i).mpr hi)
 have aux {W:Scheme.{0}} (u v:W ⟶ Spec (.of T)) (e:u ≫ spMap i=v ≫ spMap i):
   u ≫ X.probe x=v ≫ X.probe x:=by
  apply AffineDensity.ext
  intro U p
  obtain ⟨a,ha⟩ : ∃ a,spMap a=p ≫ u:=⟨_,spMap_spPreimage _⟩
  obtain ⟨b,hb⟩ : ∃ b,spMap b=p ≫ v:=⟨_,spMap_spPreimage _⟩
  have E:a.comp i=b.comp i:=spMap_injective (by
   rw [spMap_comp,spMap_comp,ha,hb,Category.assoc,Category.assoc,e])
  have E':a.comp g=b.comp g:=by rw [← w, ← RingHom.comp_assoc,E]; rfl
  rw [← Category.assoc, ← Category.assoc p, ← ha, ← hb, ← probe_map a E',
   ← probe_map b rfl,h a b E' rfl E]
 let d:=EffectiveEpi.desc (spMap i) (X.probe x) aux
 have fac:spMap i ≫ d=X.probe x:=EffectiveEpi.fac _ _ _
 have over:d ≫ X.scheme.hom=spMap f:=by
  rw [← cancel_epi (spMap i), ← Category.assoc,fac,probe_over, ← spMap_comp,w]
 obtain ⟨y,hy⟩:=exists_probe_of_over _ over
 exact ⟨y,X.probe_injective (by rw [probe_map,hy,fac])⟩
structure PartialGraph (X Y:Sch R) where
 rel {S:Type} [CommRing S] (f:R →+* S):X.pt f → Y.pt f → Prop
 uniq {S:Type} [CommRing S] {f:R →+* S} {x:X.pt f} {y z:Y.pt f}
  (h:rel f x y) (k:rel f x z):y=z
 map {S T:Type} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}
  (i:S →+* T) (w:i.comp f=g) {x y} (h:rel f x y):
   rel g (X.map i w x) (Y.map i w y)
 cover {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f):
  ∃ (T:Type) (_:CommRing T) (i:S →+* T),i.FaithfullyFlat ∧
   ∃ y,rel (i.comp f) (X.map i rfl x) y
lemma map_square {V:Type} [CommRing V] (X:Sch R) {k:R →+* U} {l:R →+* V}
  {i:S →+* T} {j:S →+* U} {a:T →+* V} {b:U →+* V}
  {hi:i.comp f=g} {hj:j.comp f=k} {ha:a.comp g=l} {hb:b.comp k=l}
  (e:a.comp i=b.comp j) (x:X.pt f):
  X.map a ha (X.map i hi x)=X.map b hb (X.map j hj x):=by
 rw [map_map,map_map]; exact X.map_congr e _
namespace PartialGraph
variable (G:PartialGraph X Y)
def value (x:X.pt f) (y:Y.pt f):Prop:=
 ∀ {T} [CommRing T] {g:R →+* T} (i:S →+* T) (w:i.comp f=g) {z},
  G.rel g (X.map i w x) z → Y.map i w y=z
lemma value_unique {x:X.pt f} {y z:Y.pt f} (hy:G.value x y) (hz:G.value x z):
  y=z:=by
 obtain ⟨T,_,i,hi,t,ht⟩:=G.cover x
 exact Y.map_injective_ff hi rfl ((hy i rfl ht).trans (hz i rfl ht).symm)
lemma value_map {x:X.pt f} {y:Y.pt f} (h:G.value x y) (i:S →+* T) (w:i.comp f=g):
  G.value (X.map i w x) (Y.map i w y):=by
 intro U _ k j w' z e
 rw [map_map] at e ⊢
 exact h _ _ e
lemma value_of_rel {x:X.pt f} {y:Y.pt f} (h:G.rel f x y):
  G.value x y:=by
 intro _ _ _ i w _ k
 exact G.uniq (G.map i w h) k
lemma value_exists (x:X.pt f) : ∃ y,G.value x y:=by
 obtain ⟨T,_,i,hi,t,ht⟩:=G.cover x
 obtain ⟨y,rfl⟩:=descend_ff (f:=f) hi rfl t (by
  intro U _ k a b ha hb e
  apply G.uniq (G.map a ha ht)
  have eq:X.map a ha (X.map i rfl x)=X.map b hb (X.map i rfl x):=by
   rw [map_map,map_map]; exact X.map_congr e _
  rw [eq]; exact G.map b hb ht)
 refine ⟨y,?_⟩
 intro U _ g j w z k
 obtain ⟨V,_,a,b,ha,e⟩:=ff_square hi j
 have w':b.comp (i.comp f)=a.comp g:=by rw [← RingHom.comp_assoc, ← e, ← w]; rfl
 apply Y.map_injective_ff (g:=a.comp g) ha rfl
 refine G.uniq ?_ (G.map a rfl k)
 rw [X.map_square (hj:=rfl) (hb:=w') e,Y.map_square (hj:=rfl) (hb:=w') e]
 exact G.map b w' ht
def hom:X ⟶ Y where
 app _ x:=(G.value_exists x).choose
 naturality i w x:=
  G.value_unique (G.value_exists _).choose_spec
   (G.value_map (G.value_exists x).choose_spec i w)
lemma hom_app {x:X.pt f} {y:Y.pt f} (h:G.rel f x y):
  G.hom.app f x=y:=
 G.value_unique (G.value_exists x).choose_spec (G.value_of_rel h)
end PartialGraph
def FpqcEpi (u:X ⟶ Y):Prop:=
 ∀ {S} [CommRing S] {f:R →+* S} (y:Y.pt f),
  ∃ (T:Type) (_:CommRing T) (i:S →+* T),i.FaithfullyFlat ∧
   ∃ x,u.app (i.comp f) x=Y.map i rfl y
namespace FpqcEpi
variable {u:X ⟶ Y}
lemma of_surjective
  (h : ∀ {S} [CommRing S] (f:R →+* S),Function.Surjective (u.app f)):FpqcEpi u:=
 fun {S} _ _ _ => ⟨_,_,_,ff_id S,h _ _⟩
lemma comp (hu:FpqcEpi u) {v:Y ⟶ Z} (hv:FpqcEpi v):FpqcEpi (u ≫ v):=by
 intro S _ f z
 obtain ⟨T,_,i,hi,y,hy⟩:=hv z
 obtain ⟨U,_,j,hj,x,hx⟩:=hu y
 refine ⟨_,_,_,ff_comp hi hj,x,?_⟩
 change (u ≫ v).app (j.comp (i.comp f)) x=_
 rw [comp_app,hx,v.naturality,hy,map_map]
lemma pair (h:FpqcEpi u) (y z:Y.pt f):
  ∃ (T:Type) (_:CommRing T) (i:S →+* T),i.FaithfullyFlat ∧
   ∃ x w:X.pt (i.comp f),u.app _ x=Y.map i rfl y∧u.app _ w=Y.map i rfl z:=by
 obtain ⟨T,_,i,hi,x,e⟩:=h y
 obtain ⟨U,_,j,hj,w,k⟩:=h (Y.map (g:=i.comp f) i rfl z)
 rw [map_map] at k
 exact ⟨_,_,_,ff_comp hi hj,X.map j rfl x,w,
  by rw [u.naturality,e,map_map],k⟩
lemma epi (h:FpqcEpi u):Epi u where
 left_cancellation {Z} p q e:=by
  apply Sch.hom_ext; intro S _ f y
  obtain ⟨T,_,i,hi,x,k⟩:=h y
  apply Z.map_injective_ff hi (g:=i.comp f) rfl
  rw [← p.naturality, ← q.naturality, ← k]
  exact (congrArg (fun φ:Sch.NatHom _ _ => φ.app (i.comp f) x) e)
lemma desc (h:FpqcEpi u) (p:X ⟶ Z)
  (hp : ∀ {S} [CommRing S] (f:R →+* S) (x y:X.pt f),
   u.app f x=u.app f y → p.app f x=p.app f y):
  ∃ v,u ≫ v=p:=by
 let G:PartialGraph Y Z:=
  { rel:=fun f y z => ∃ x,u.app f x=y∧p.app f x=z
    uniq:=by
     rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨w,e,rfl⟩
     exact hp _ x w e.symm
    map:=by
     rintro _ _ _ _ _ _ i w _ _ ⟨x,rfl,rfl⟩
     exact ⟨_,u.naturality i w x,p.naturality i w x⟩
    cover:=by
     intro _ _ _ y
     obtain ⟨_,_,_,hi,x,e⟩:=h y
     exact ⟨_,_,_,hi,_,x,e,rfl⟩ }
 exact ⟨G.hom,hom_ext (fun _ x => G.hom_app ⟨x,rfl,rfl⟩)⟩
end FpqcEpi
lemma bc_injective_ff {a:R →+* S} (ha:a.FaithfullyFlat):
  Function.Injective (fun u:X ⟶ Y => u.bc a):=by
 have:=fpqc_effectiveEpi (X.fpqc_bcProj ha)
 intro u v e
 apply (toOver R).map_injective
 ext1
 change u.scheme.left=v.scheme.left
 change u.bc a=v.bc a at e
 rw [← cancel_epi (X.bcProj a), ← bcProj_naturality, ← bcProj_naturality,e]
end Sch
namespace GS
variable {X Y Z:GS R} {f:R →+* S} {g:R →+* T}
lemma map_injective_ff (X:GS R) {i:S →+* T} (hi:i.FaithfullyFlat) (w:i.comp f=g):
  Function.Injective (X.map i w):=
 X.space.map_injective_ff hi w
lemma bc_injective_ff {a:R →+* S} (ha:a.FaithfullyFlat):
  Function.Injective (fun u:X ⟶ Y => u.bc a):=
 fun _ _ e => (forgetSpace R).map_injective
  (Sch.bc_injective_ff ha (congrArg (forgetSpace S).map e))
abbrev spaceApp (v:X.space ⟶ Y.space) (f:R →+* S):X.pt f → Y.pt f:=v.app f
lemma spaceApp_nat (v:X.space ⟶ Y.space) (i:S →+* T) (w:i.comp f=g) (x:X.pt f):
  spaceApp v g (X.map i w x)=Y.map i w (spaceApp v f x):=
 v.naturality i w x
abbrev homOfAdd (v:X.space ⟶ Y.space) (h : ∀ {S} [CommRing S] (f:R →+* S)
  (x y:X.pt f),spaceApp v f (x+y)=spaceApp v f x+spaceApp v f y):X ⟶ Y where
 app f:=AddMonoidHom.mk' _ (h f)
 naturality i w x:=v.naturality i w x
abbrev FpqcEpi (u:X ⟶ Y):=Sch.FpqcEpi u.space
variable {u:X ⟶ Y}
lemma FpqcEpi.epi (h:FpqcEpi u):Epi u where
 left_cancellation _ _ e:=by
  have:=Sch.FpqcEpi.epi h
  exact (forgetSpace R).map_injective ((cancel_epi u.space).mp (congrArg (forgetSpace R).map e))
lemma FpqcEpi.desc (h:FpqcEpi u) (p:X ⟶ Z)
  (hp : ∀ {S} [CommRing S] (f:R →+* S) (x y:X.pt f),
   u.app f x=u.app f y → p.app f x=p.app f y):
  ∃ v,u ≫ v=p:=by
 obtain ⟨v,e⟩:=Sch.FpqcEpi.desc h p.space hp
 refine ⟨homOfAdd v ?_,(forgetSpace R).map_injective e⟩
 have fac {T} [CommRing T] (g:R →+* T) (z:X.pt g):
   spaceApp v g (u.app g z)=p.app g z:=
  (congrArg (fun φ:Sch.NatHom _ _ => φ.app g z) e)
 intro S _ f x y
 obtain ⟨T,_,i,hi,z,w,hz,hw⟩:=h.pair x y
 apply Z.map_injective_ff hi (g:=i.comp f) rfl
 change u.app _ z=Y.map i rfl x at hz
 change u.app _ w=Y.map i rfl y at hw
 rw [map_add, ← spaceApp_nat, ← spaceApp_nat, ← spaceApp_nat,map_add, ← hz, ← hw,
  ← map_add,fac,fac,fac,map_add]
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
open scoped TensorProduct
lemma isBaseChange_comodule [Algebra R S] [Module.Flat R S] {B:Type}
  [AddCommGroup B] [Module R B] [Module S B] [IsScalarTower R S B]
  (δ:B →ₗ[S] S ⊗[R] B) (inj:Function.Injective δ)
  (coassoc : ∀ b,(δ.restrictScalars R).baseChange S (δ b) =
   (TensorProduct.mk R S B 1).baseChange S (δ b)):
  IsBaseChange S ((δ.restrictScalars R).eqLocus (TensorProduct.mk R S B 1)).subtype:=by
 let i:=((δ.restrictScalars R).eqLocus (TensorProduct.mk R S B 1)).subtype
 have fac x:δ (i.liftBaseChange S x)=i.baseChange S x:=by
  induction x with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul s b =>
    have e:δ (i b)=1 ⊗ₜ[R] i b:=b.2
    rw [LinearMap.liftBaseChange_tmul,map_smul,e,TensorProduct.smul_tmul',
     smul_eq_mul,mul_one,LinearMap.baseChange_tmul]
 change Function.Bijective (i.liftBaseChange S)
 constructor
 · have hi:Function.Injective (i.baseChange S):=
    Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective
   exact fun x y e => hi (by rw [← fac, ← fac,e])
 · intro b
   have e:=Module.Flat.eqLocus_lTensor_eq S S (δ.restrictScalars R)
    (TensorProduct.mk R S B 1)
   obtain ⟨x,hx⟩:=(SetLike.ext_iff.mp e (δ b)).mp (coassoc b)
   exact ⟨x,inj ((fac x).trans hx)⟩
namespace Sch
namespace AffineDescent
open IsScalarTower (toAlgHom)
variable {X:Sch R} [Algebra R S] {B:Type} [CommRing B]
 [Algebra R B] [Algebra S B] [IsScalarTower R S B]
structure Universal (S:Type) [CommRing S] [Algebra R S] [Algebra S B]
  [IsScalarTower R S B] (x:X.pts B):Prop where
 lift {T:Type} [CommRing T] [Algebra R T] (i:S →ₐ[R] T) (y:X.pts T):
  ∃ j:B →ₐ[R] T,j.comp (toAlgHom R S B)=i∧X.mapPts j x=y
 ext {T:Type} [CommRing T] [Algebra R T] {j k:B →ₐ[R] T}
  (h:j.comp (toAlgHom R S B)=k.comp (toAlgHom R S B))
  (e:X.mapPts j x=X.mapPts k x):j=k
variable {x:X.pts B}
lemma Universal.split (h:Universal S x)
  {δ:B →ₐ[R] S ⊗[R] B}
  (hd:δ.comp (toAlgHom R S B)=Algebra.TensorProduct.includeLeft)
  (e:X.mapPts δ x=X.mapPts Algebra.TensorProduct.includeRight x)
  [Algebra R T] {j k:B →ₐ[R] T} (u:S ⊗[R] B →ₐ[R] T)
  (hl:u.comp Algebra.TensorProduct.includeLeft=j.comp (toAlgHom R S B))
  (hr:u.comp Algebra.TensorProduct.includeRight=k)
  (he:X.mapPts j x=X.mapPts k x):
  u.comp δ=j:=by
 apply h.ext
 · rw [AlgHom.comp_assoc,hd,hl]
 · rw [← mapPts_mapPts,e,mapPts_mapPts,hr,he]
lemma Universal.coassoc (h:Universal S x)
  {δ:B →ₐ[R] S ⊗[R] B}
  (hd:δ.comp (toAlgHom R S B)=Algebra.TensorProduct.includeLeft)
  (e:X.mapPts δ x=X.mapPts Algebra.TensorProduct.includeRight x):
  (Algebra.TensorProduct.map (.id R S) δ).comp δ =
   (Algebra.TensorProduct.map (.id R S) Algebra.TensorProduct.includeRight).comp δ:=by
 apply h.ext
 · rw [AlgHom.comp_assoc,AlgHom.comp_assoc,hd,Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeLeft]
 · rw [← mapPts_mapPts, ← mapPts_mapPts,e,mapPts_mapPts,mapPts_mapPts,
    Algebra.TensorProduct.map_comp_includeRight,Algebra.TensorProduct.map_comp_includeRight,
    ← mapPts_mapPts, ← mapPts_mapPts,e]
def Compatible (x:X.pts B) (A:Subalgebra R B):Prop:=
 ∀ {T} [CommRing T] [Algebra R T] (j k:B →ₐ[R] T),X.mapPts j x=X.mapPts k x →
  j.comp A.val=k.comp A.val
open Algebra.TensorProduct in
lemma Universal.descend (h:Universal S x) [Module.Flat R S]:
  ∃ A:Subalgebra R B,Algebra.IsPushout R S A B∧Compatible x A:=by
 obtain ⟨δ,hd,e⟩:=h.lift (T:=S ⊗[R] B) includeLeft (X.mapPts includeRight x)
 let d:B →ₐ[S] S ⊗[R] B:=⟨δ.toRingHom,DFunLike.congr_fun hd⟩
 refine ⟨δ.equalizer includeRight,⟨isBaseChange_comodule d.toLinearMap ?_ ?_⟩, ?_⟩
 · let u:=Algebra.TensorProduct.lift (toAlgHom R S B) (.id R B) (fun _ _ => Commute.all _ _)
   have eq:u.comp δ = .id R B:=h.split hd e u
    (by unfold u; rw [lift_comp_includeLeft]; rfl) (by ext; simp [u]) rfl
   exact Function.LeftInverse.injective (g:=u) (DFunLike.congr_fun eq)
 · intro b
   exact DFunLike.congr_fun (h.coassoc hd e) b
 · intro T _ _ j k hj
   let u:=Algebra.TensorProduct.lift (j.comp (toAlgHom R S B)) k (fun _ _ => Commute.all _ _)
   have eq:=h.split hd e u (by unfold u; rw [lift_comp_includeLeft]) (by ext; simp [u]) hj
   have uk:u.comp includeRight=k:=by ext; simp [u]
   ext b
   exact (DFunLike.congr_fun eq.symm (b:B)).trans
    ((congrArg u b.2).trans (DFunLike.congr_fun uk (b:B)))
lemma Universal.fpqcEpi (h:Universal S x) (ff:(algebraMap R S).FaithfullyFlat):
  FpqcEpi (X.ofPt x):=by
 intro T _ a y
 obtain ⟨U,_,i,j,hi,e⟩:=ff_square ff a
 algebraize [i.comp a]
 let k:S →ₐ[R] U:=⟨j,DFunLike.congr_fun e.symm⟩
 obtain ⟨l,-,hl⟩:=h.lift k (X.map i rfl y)
 exact ⟨_,_,_,hi,⟨_,l.comp_algebraMap⟩,hl⟩
variable {A:Subalgebra R B}
lemma Compatible.desc (h:Compatible x A) (epi:FpqcEpi (X.ofPt x)):
  ∃ f:X ⟶ spec (algebraMap R A),(f.app _ x).val=A.val.toRingHom:=by
 obtain ⟨f,e⟩:=epi.desc (specMap _ A.val.comp_algebraMap) (by
  intro T _ a j k he
  algebraize [a]
  let j':B →ₐ[R] T:=⟨j.val,DFunLike.congr_fun j.property⟩
  let k':B →ₐ[R] T:=⟨k.val,DFunLike.congr_fun k.property⟩
  exact Subtype.ext (congrArg AlgHom.toRingHom (h j' k' he)))
 refine ⟨f,?_⟩
 rw [← X.ofPt_app_id x]
 exact congrArg (fun u:Sch.NatHom (spec (algebraMap R B)) (spec (algebraMap R A)) => (u.app (algebraMap R B) (specId _)).val) e
lemma Universal.desc_bijective [Algebra.IsPushout R S A B] (h:Universal S x)
  (f:X ⟶ spec (algebraMap R A)) (e:(f.app _ x).val=A.val.toRingHom)
  [Algebra R T] (i:S →ₐ[R] T):
  Function.Bijective (f.app (algebraMap R T)):=by
 have fac (j:B →ₐ[R] T):(f.app (algebraMap R T) (X.mapPts j x)).val =
   (j.comp (toAlgHom R A B)).toRingHom:=by
  rw [mapPts,f.naturality]
  exact congrArg (j.toRingHom.comp ·) e
 constructor
 · intro y z k
   obtain ⟨a,e₁,rfl⟩:=h.lift i y
   obtain ⟨b,e₂,rfl⟩:=h.lift i z
   have eq:a.comp (toAlgHom R A B)=b.comp (toAlgHom R A B):=
    AlgHom.coe_ringHom_injective ((fac a).symm.trans ((congrArg Subtype.val k).trans (fac b)))
   rw [Algebra.IsPushout.algHom_ext B eq (e₁.trans e₂.symm)]
 · intro a
   let j:=Algebra.pushoutDesc B i
    (⟨a.val,DFunLike.congr_fun a.property⟩:A →ₐ[R] T) (fun _ _ => mul_comm _ _)
   exact ⟨X.mapPts j x,Subtype.ext ((fac j).trans (by
    unfold j; rw [Algebra.lift_algHom_comp_right]))⟩
lemma Universal.affine (h:Universal S x) (ff:(algebraMap R S).FaithfullyFlat):
  IsAffineHom X.scheme.hom:=by
 have:=RingHom.faithfullyFlat_algebraMap_iff.mp ff
 obtain ⟨A,_,c⟩:=h.descend
 obtain ⟨f,e⟩:=c.desc (h.fpqcEpi ff)
 have:IsIso (f.bc (algebraMap R S)):=by
  rw [isIso_iff_app]
  intro T _ i
  algebraize [i.comp (algebraMap R S)]
  exact h.desc_bijective f e ⟨i,fun _ => rfl⟩
 have:=isIso_of_bc_ff ff f
 haveI:MorphismProperty.RespectsIso (@IsAffineHom:MorphismProperty Scheme.{0}):=
  MorphismProperty.IsStableUnderBaseChange.respectsIso
 apply (prop_model_iff (@IsAffineHom) (modelOfIso (asIso f) (specModel _)) X.model).mp
 change IsAffineHom (spMap (algebraMap R A))
 infer_instance
lemma universal_of_isPullback
  (sq:IsPullback (spMap (algebraMap S B)) (X.probe x)
   (spMap (algebraMap R S)) X.scheme.hom):
  Universal S x where
 lift {T} _ _ i y:=by
  have w:spMap i.toRingHom ≫ spMap (algebraMap R S)=X.probe y ≫ X.scheme.hom:=by
   rw [← spMap_comp,probe_over]; exact congrArg spMap i.comp_algebraMap
  obtain ⟨v,h₁,h₂⟩:=sq.exists_lift _ _ w
  obtain ⟨j,rfl⟩ : ∃ j,spMap j=v:=⟨_,spMap_spPreimage _⟩
  have hj:j.comp (algebraMap S B)=i.toRingHom:=
   spMap_injective (by rw [spMap_comp,h₁])
  have e:j.comp (algebraMap R B)=algebraMap R T:=by
   rw [IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc,hj]; exact i.comp_algebraMap
  exact ⟨⟨j,DFunLike.congr_fun e⟩,AlgHom.coe_ringHom_injective hj,
   X.probe_injective (by rw [mapPts,probe_map]; exact h₂)⟩
 ext {T} _ _ {j k} h e:=by
  apply AlgHom.coe_ringHom_injective
  apply spMap_injective
  apply sq.hom_ext
  · exact (spMap_comp _ _).symm.trans ((congrArg spMap (congrArg AlgHom.toRingHom h)).trans
     (spMap_comp _ _))
  · rw [← probe_map _ j.comp_algebraMap, ← probe_map _ k.comp_algebraMap]
    exact congrArg X.probe e
end AffineDescent
namespace AffineDescent
lemma of_spec_square {X:Sch R} {a:R →+* S} (ha:a.FaithfullyFlat)
  {i:Spec (.of T) ⟶ Spec (.of S)} {p:Spec (.of T) ⟶ X.scheme.left}
  (sq:IsPullback i p (spMap a) X.scheme.hom):IsAffineHom X.scheme.hom:=by
 obtain ⟨b,rfl⟩ : ∃ b,spMap b=i:=⟨_,spMap_spPreimage _⟩
 obtain ⟨x,rfl⟩:=exists_probe_of_over (f:=b.comp a) p
  (sq.w.symm.trans (spMap_comp _ _).symm)
 algebraize [a,b,b.comp a]
 exact (universal_of_isPullback (x:=x) sq).affine ha
lemma of_square {a:R →+* S} (ha:a.FaithfullyFlat) (Y:Over (Spec (.of R)))
  {P:Scheme.{0}} [IsAffine P] {fst:P ⟶ Spec (.of S)} {snd:P ⟶ Y.left}
  (sq:IsPullback fst snd (spMap a) Y.hom):IsAffineHom Y.hom:=by
 obtain ⟨X,⟨e⟩⟩ : ∃ X:Sch R,Nonempty (X.scheme ≅ Y):=
  ⟨_,⟨(toOver R).objObjPreimageIso Y⟩⟩
 rw [← Over.w e.inv]
 suffices IsAffineHom X.scheme.hom by infer_instance
 exact of_spec_square ha (i:=P.isoSpec.inv ≫ fst)
  (p:=P.isoSpec.inv ≫ snd ≫ e.inv.left)
  (sq.of_iso P.isoSpec (.refl _) ((Over.forget _).mapIso e.symm) (.refl _)
   (by simp) (by simp) (by simp) (by simp))
open MorphismProperty
instance:DescendsAlong @IsAffineHom fpqcMap:=by
 refine @IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact
  (@IsAffineHom:MorphismProperty Scheme.{0})
  (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat)
  (@IsStableUnderBaseChange.inf _ _ _ _
   AlgebraicGeometry.Surjective.instIsStableUnderBaseChangeScheme AlgebraicGeometry.Flat.isStableUnderBaseChange)
  (@IsStableUnderComposition.inf _ _ _ _
   (@IsMultiplicative.toIsStableUnderComposition _ _ _ instIsMultiplicativeSchemeSurjective)
   AlgebraicGeometry.Flat.instIsStableUnderCompositionScheme)
  isAffineHom_isStableUnderBaseChange ?_
  (@HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine) ?_
 · intro X Y f h
   exact ⟨h.2, @IsLocalIso.le_of_isZariskiLocalAtSource
    (@AlgebraicGeometry.Flat:MorphismProperty Scheme.{0})
    (@IsMultiplicative.toContainsIdentities _ _ _ AlgebraicGeometry.Flat.instIsMultiplicativeScheme)
    (@HasRingHomProperty.instIsZariskiLocalAtSource _ _ AlgebraicGeometry.Flat.instHasRingHomPropertyFlat)
    X Y f h.1⟩
 intro R S Y i f hi hfst
 have:=isAffine_of_isAffineHom (pullback.fst (Spec.map i) f)
 exact of_square (a:=i.hom) ((fpqc_spMap_iff i.hom).mp ⟨hi,inferInstance⟩)
  (Over.mk f) (IsPullback.of_hasPullback (Spec.map i) f)
instance:DescendsAlong @IsIntegralHom fpqcMap:=by
 rw [IsIntegralHom.eq_universallyClosed_inf_isAffineHom]
 exact DescendsAlong.inf
instance:DescendsAlong @IsFinite fpqcMap:=by
 rw [IsFinite.eq_inf]
 exact DescendsAlong.inf
end AffineDescent
end Sch
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common
variable {k S:Type} [Field k] [CommRing S]
section
variable [Finite k]
def qfrob (f:k →+* S):S →+* S:=
 letI:=f.toAlgebra
 letI:=Fintype.ofFinite k
 (FiniteField.frobeniusAlgHom k S).toRingHom
lemma qfrob_apply (f:k →+* S) (x:S):
  qfrob f x=x^Nat.card k:=by
 let:=Fintype.ofFinite k
 rw [Nat.card_eq_fintype_card]
 rfl
lemma qfrob_comp (f:k →+* S):(qfrob f).comp f=f:=by
 ext x
 simp only [RingHom.comp_apply,qfrob_apply]
 let:=Fintype.ofFinite k
 rw [← map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]
def Sch.frob (X:Sch k):X ⟶ X where
 app f:=X.map (qfrob f) (qfrob_comp f)
 naturality i h x:=by
  rw [X.map_map,X.map_map]
  congr 1
  ext
  simp [qfrob_apply]
def GS.frob (G:GS k):G ⟶ G where
 app f:=G.map (qfrob f) (qfrob_comp f)
 naturality i h x:=G.space.frob.naturality i h x
lemma GS.frob_naturality {X Y:GS k} (u:X ⟶ Y):
  X.frob ≫ u=u ≫ Y.frob:=
 GS.hom_ext fun f x => u.naturality (qfrob f) (qfrob_comp f) x
lemma Sch.frob_app (X:Sch k) (f:k →+* S):
  X.frob.app f=X.map (qfrob f) (qfrob_comp f):=rfl
@[simp] lemma GS.space_frob (G:GS k):
  G.frob.space=G.space.frob:=rfl
end
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry
def GS.FiniteHeight {k:Type} [Field k] (Y:GS k):Prop:=
 ∀ n:ℕ,0<n →
  IsFinite (n•𝟙 Y).scheme.left ∧
  Flat (n•𝟙 Y).scheme.left ∧
  Surjective (n•𝟙 Y).scheme.left
end CurveBSD.BSD.Common
end
end
