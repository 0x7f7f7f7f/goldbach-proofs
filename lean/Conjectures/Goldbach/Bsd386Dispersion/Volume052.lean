import Conjectures.Goldbach.Bsd386Dispersion.Volume047
import Conjectures.Goldbach.Bsd386Dispersion.Volume049
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits Opposite
variable {C:Type*} [Category* C] [Abelian C]
variable {X Y:C} {X' Y':Cᵒᵖ}
namespace Len
variable {M:Type*} [AddCommMonoid M] [PartialOrder M] (L:Len C M)
def opp:Len Cᵒᵖ M where
 toFun X':=L X'.unop
 zero' h:=L.len_of_isZero h.unop
 nonneg' X':=L.len_nonneg X'.unop
 iso' e:=(L.len_iso e.unop).symm
 exact' h:=(L.len_shortExact h.unop).trans (add_comm ..)
@[simp] lemma opp_apply (X':Cᵒᵖ):L.opp X'=L X'.unop:=rfl
lemma faithful_opp (h:L.Faithful):L.opp.Faithful:=
 fun _ h' => (h h').op
lemma size_opp (S:Subobject X):L.opp.size S.opp=L S.quot:=
 (L.opp.len_iso S.isoOpp).symm
lemma size_add_size_opp (S:Subobject X):L.size S+L.opp.size S.opp=L X:=by
 rw [size_opp,size_add_len_quot]
lemma rk_op (f:X ⟶ Y):L.opp.rk f.op=L.rk f:=by
 rw [L.rk_eq_len_image]
 conv_lhs => rw [← image.fac f]
 rw [op_comp,rk_epi_comp,rk_of_mono,opp_apply,unop_op]
lemma rk_unop (f:X' ⟶ Y'):L.rk f.unop=L.opp.rk f:=
 (L.rk_op f.unop).symm
lemma defect_opp (S T:Subobject X):L.opp.defect S.opp T.opp=L.defect T S:=by
 rw [L.defect_eq_rk, ← L.rk_op,op_comp,rk_comp_eq_defect,S.opp_as_image]
 rfl
lemma defect_unopp (S T:Subobject X'):L.defect S.unopp T.unopp=L.opp.defect T S:=by
 rw [← defect_opp,Subobject.opp_unopp,Subobject.opp_unopp]
def unopp (L':Len Cᵒᵖ M):Len C M where
 toFun X:=L' (op X)
 zero' h:=L'.len_of_isZero h.op
 nonneg' X:=L'.len_nonneg (op X)
 iso' e:=(L'.len_iso e.op).symm
 exact' h:=(L'.len_shortExact h.op).trans (add_comm ..)
@[simp] lemma unopp_apply (L':Len Cᵒᵖ M) (X:C):L'.unopp X=L' (op X):=rfl
@[simp] lemma unopp_opp:L.opp.unopp=L:=rfl
@[simp] lemma opp_unopp (L':Len Cᵒᵖ M):L'.unopp.opp=L':=rfl
end Len
instance [Length C]:Length Cᵒᵖ:=
 .ofLen (Length.std C).opp ((Length.std C).faithful_opp Length.faithful)
instance [LengthInf C]:LengthInf Cᵒᵖ:=
 ⟨(LengthInf.std C).opp,(LengthInf.std C).faithful_opp LengthInf.faithful⟩
section
variable [LengthInf C]
@[simp] lemma elen_op (X:C):elen (op X)=elen X:=rfl
@[simp] lemma elen_unop (X':Cᵒᵖ):elen X'.unop=elen X':=rfl
@[simp] lemma erk_op (f:X ⟶ Y):erk f.op=erk f:=
 (LengthInf.std C).rk_op f
@[simp] lemma erk_unop (f:X' ⟶ Y'):erk f.unop=erk f:=
 (LengthInf.std C).rk_unop f
@[simp] lemma edefect_opp (S T:Subobject X):edefect S.opp T.opp=edefect T S:=
 (LengthInf.std C).defect_opp S T
@[simp] lemma edefect_unopp (S T:Subobject X'):edefect S.unopp T.unopp=edefect T S:=
 (LengthInf.std C).defect_unopp S T
end
section
variable [Length C]
@[simp] lemma len_op (X:C):len (op X)=len X:=rfl
@[simp] lemma len_unop (X':Cᵒᵖ):len X'.unop=len X':=rfl
lemma size_add_size_opp (S:Subobject X):size S+size S.opp=len X:=
 (Length.std C).size_add_size_opp S
@[simp] lemma rk_op (f:X ⟶ Y):rk f.op=rk f:=
 (Length.std C).rk_op f
@[simp] lemma rk_unop (f:X' ⟶ Y'):rk f.unop=rk f:=
 (Length.std C).rk_unop f
@[simp] lemma dirDist_opp (S T:Subobject X):dirDist S.opp T.opp=dirDist T S:=by
 rw [dirDist_eq_defect,dirDist_eq_defect]
 exact (Length.std C).defect_opp S T
@[simp] lemma dirDist_unopp (S T:Subobject X'):
  dirDist S.unopp T.unopp=dirDist T S:=by
 rw [dirDist_eq_defect,dirDist_eq_defect]
 exact (Length.std C).defect_unopp S T
@[simp] lemma dist_opp (S T:Subobject X):dist S.opp T.opp=dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,dirDist_opp,dirDist_opp,add_comm]
@[simp] lemma dist_unopp (S T:Subobject X'):dist S.unopp T.unopp=dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,dirDist_unopp,dirDist_unopp,add_comm]
lemma isometry_opp:Isometry (Subobject.opp (X:=X)):=Isometry.of_dist_eq dist_opp
def oppIsometryEquiv (X:C):Subobject X ≃ᵢ Subobject (op X) where
 toEquiv:=(Subobject.oppOrderIso X).toEquiv
 isometry_toFun:=isometry_opp
instance [Length.Complete C]:Length.Complete Cᵒᵖ:=
 .of_completeSpace fun X' =>
  (oppIsometryEquiv X'.unop).completeSpace_iff.mp inferInstance
instance [MonoidalCategory C] [Length.Multiplicative C]:Length.Multiplicative Cᵒᵖ where
 len_tensor X' Y':=Length.Multiplicative.len_tensor X'.unop Y'.unop
 len_unit:=Length.Multiplicative.len_unit (C:=C)
end
end CurveBSD.BSD.SharedCat
end
section
open Filter
namespace CurveBSD.BSD.P2.Profile
open Filter Topology
structure Regular (F:Level) (p:Profile):Prop where
 lsc:p.Lsc
 bv:p.BV
 atLevel:p.AtLevel F
variable {F K:Level} {p q:Profile} {r:ℝ}
namespace Regular
lemma basic (hp:p.Regular F):p.Basic:=hp.lsc.toBasic
lemma compact (hp:p.Regular F):p.Compact:=hp.basic.compact
lemma nonneg (hp:p.Regular F):0≤p:=hp.basic.nonneg
lemma phase (hp:p.Regular F):p.Phase F:=
 ⟨hp.nonneg,hp.compact,hp.atLevel,hp.bv⟩
lemma mono (hp:p.Regular F) (h:F≤K):p.Regular K:=
 ⟨hp.lsc,hp.bv,hp.atLevel.mono h⟩
lemma zero:Regular F 0:=⟨.zero, .zero, .zero⟩
lemma add (hp:p.Regular F) (hq:q.Regular F):(p+q).Regular F:=
 ⟨hp.lsc.add hq.lsc,hp.bv.add hq.bv,hp.atLevel.add hq.atLevel⟩
lemma sup (hp:p.Regular F) (hq:q.Regular F):(p⊔q).Regular F:=
 ⟨hp.lsc.sup hq.lsc,hp.bv.sup hq.bv,hp.atLevel.sup hq.atLevel⟩
lemma inf (hp:p.Regular F) (hq:q.Regular F):(p⊓q).Regular F:=
 ⟨hp.lsc.inf hq.lsc,hp.bv.inf hq.bv,hp.atLevel.inf hq.atLevel⟩
lemma transpose (hp:p.Regular F):p.transpose.Regular F:=
 ⟨hp.lsc.transpose,hp.bv.transpose,hp.atLevel.transpose⟩
lemma smul (hp:p.Regular F) (hr:0≤r):(r•p).Regular F:=
 ⟨hp.lsc.smul hr,hp.bv.smul _,hp.atLevel.smul _⟩
lemma sum {ι:Type*} {s:Finset ι} {f:ι → Profile} (hf : ∀ i∈s,(f i).Regular F):
  (∑ i∈s,f i).Regular F:=
 Finset.sum_induction f (Regular F) (fun _ _ => add) zero hf
end Regular
end CurveBSD.BSD.P2.Profile
end
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
universe u
variable {A:Arith.{u}}
variable {W X Y Z:A.C} {c d e:Depth A}
abbrev GenHom (X Y:A.C):=A.η.obj X ⟶ A.η.obj Y
def Carries (d e:Depth A) (f:GenHom X Y):Prop:=
 ∃ φ:X ⊗ d.obj ⟶ Y ⊗ e.obj,A.η.map (φ ≫ e.tr _)=A.η.map (d.tr X) ≫ f
namespace Carries
variable {f:GenHom X Y}
lemma zero:Carries d e (0:GenHom X Y):=
 ⟨0,by simp⟩
lemma add {g:GenHom X Y} (hf:Carries d e f) (hg:Carries d e g):
  Carries d e (f+g):=by
 obtain ⟨φ,h⟩:=hf
 obtain ⟨ψ,h'⟩:=hg
 exact ⟨φ+ψ,by rw [Preadditive.add_comp,Functor.map_add,h,h',Preadditive.comp_add]⟩
lemma neg (hf:Carries d e f):Carries d e (-f):=by
 obtain ⟨φ,h⟩:=hf
 exact ⟨-φ,by rw [Preadditive.neg_comp,Functor.map_neg,h,Preadditive.comp_neg]⟩
lemma inclusion (h:e≤d):Carries d e (𝟙 (A.η.obj X)):=
 ⟨Depth.inc h _,by simp⟩
lemma map (φ:X ⟶ Y):Carries d d (A.η.map φ):=
 ⟨φ ▷ _,by rw [← d.naturality,Functor.map_comp]⟩
lemma comp {g:GenHom Y Z} (hf:Carries c d f) (hg:Carries d e g):
  Carries c e (f ≫ g):=by
 obtain ⟨φ,h⟩:=hf
 obtain ⟨ψ,h'⟩:=hg
 exact ⟨φ ≫ ψ,by rw [Category.assoc,Functor.map_comp,h', ← Category.assoc,
  ← Functor.map_comp,h,Category.assoc]⟩
lemma weaken {d' e':Depth A} (hf:Carries d e f) (hd:d≤d') (he:e'≤e):
  Carries d' e' f:=by
 simpa using ((inclusion hd).comp hf).comp (inclusion he)
lemma to_zero_iff:
  Carries d 0 f ↔ ∃ φ,A.η.map φ=A.η.map (d.tr X) ≫ f:=by
 constructor
 · rintro ⟨φ,h⟩; exact ⟨_,h⟩
 · rintro ⟨φ,h⟩
   exact ⟨φ ≫ inv ((0:Depth A).tr Y),by simpa⟩
lemma from_zero_iff:
  Carries 0 e f ↔ ∃ φ,A.η.map (φ ≫ e.tr Y)=f:=by
 constructor
 · rintro ⟨φ,h⟩
   exact ⟨inv ((0:Depth A).tr X) ≫ φ,by rw [Category.assoc,Functor.map_comp,h]; simp⟩
 · rintro ⟨φ,h⟩
   exact ⟨(0:Depth A).tr X ≫ φ,by rw [Category.assoc,Functor.map_comp,h]⟩
private lemma both_iff (c:Depth A):
  Carries (d+c) (e+c) f ↔
  ∃ (φ:(X ⊗ d.obj) ⊗ c.obj ⟶ (Y ⊗ e.obj) ⊗ c.obj),
   A.η.map (φ ≫ c.tr _ ≫ e.tr _)=A.η.map (c.tr _ ≫ d.tr X) ≫ f:=by
 constructor
 · rintro ⟨φ,h⟩
   refine ⟨(d.compIso c X).hom ≫ φ ≫ (e.compIso c Y).inv, ?_⟩
   rw [← e.compIso_hom_tr,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    Functor.map_comp,h, ← Category.assoc, ← Functor.map_comp,d.compIso_hom_tr]
 · rintro ⟨φ,h⟩
   refine ⟨(d.compIso c X).inv ≫ φ ≫ (e.compIso c Y).hom, ?_⟩
   rw [Category.assoc,Category.assoc,e.compIso_hom_tr,Functor.map_comp,h,
    ← Category.assoc, ← Functor.map_comp, ← d.compIso_hom_tr,Iso.inv_hom_id_assoc]
lemma shift_iff (c:Depth A):
  Carries (d+c) (e+c) f ↔ Carries d e f:=by
 rw [both_iff]
 constructor
 · rintro ⟨φ,h⟩
   refine ⟨c.functor.preimage φ, ?_⟩
   have hm:c.functor.preimage φ ▷ _=φ:=c.functor.map_preimage φ
   rw [← cancel_epi (A.η.map (c.tr (X ⊗ d.obj))), ← Functor.map_comp,
    c.naturality_assoc,hm,h,Functor.map_comp,Category.assoc]
 · rintro ⟨φ,h⟩
   exact ⟨φ ▷ _,by rw [← c.naturality_assoc,Functor.map_comp,h,
    ← Category.assoc, ← Functor.map_comp]⟩
end Carries
open CategoryTheory.Functor
def genTensor (f:GenHom X Y) (g:GenHom W Z):GenHom (X ⊗ W) (Y ⊗ Z):=
 (CategoryTheory.Functor.Monoidal.μIso A.η _ _).inv ≫ (f ⊗ₘ g) ≫ (CategoryTheory.Functor.Monoidal.μIso A.η _ _).hom
variable {f:GenHom X Y}
lemma genTensor_comp {U V:A.C} (f:GenHom X Y) (g:GenHom W Z)
  (f':GenHom Y U) (g':GenHom Z V):
  genTensor f g ≫ genTensor f' g'=genTensor (f ≫ f') (g ≫ g'):=by
 unfold genTensor
 rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,tensorHom_comp_tensorHom_assoc]
lemma genTensor_comp_assoc {U V:A.C} (f:GenHom X Y) (g:GenHom W Z) (f':GenHom Y U) (g':GenHom Z V)
  {BXZ} (BXw:_ ⟶ BXZ):
  genTensor f g ≫ genTensor f' g' ≫ BXw=genTensor (f ≫ f') (g ≫ g') ≫ BXw:=by
 apply BX.Follow.one
 apply genTensor_comp <;> assumption
lemma genTensor_map (f:X ⟶ Y) (g:W ⟶ Z):
  genTensor (A.η.map f) (A.η.map g)=A.η.map (f ⊗ₘ g):=
 (CategoryTheory.Functor.Monoidal.map_tensor ..).symm
lemma genTensor_braiding (f:GenHom X Y) (g:GenHom W Z):
  genTensor f g ≫ A.η.map (β_ _ _).hom =
   A.η.map (β_ _ _).hom ≫ genTensor g f:=by
 simp [genTensor,A.η.map_braiding]
lemma genTensor_braiding_assoc (f:GenHom X Y) (g:GenHom W Z)
  {BXZ} (BXw:_ ⟶ BXZ):
  genTensor f g ≫ A.η.map (β_ _ _).hom ≫ BXw=A.η.map (β_ _ _).hom ≫ genTensor g f ≫ BXw:=by
 apply BX.Follow.two
 apply genTensor_braiding <;> assumption
lemma map_whiskerLeft_genTensor (X:A.C) (g:W ⟶ Z):
  A.η.map (X ◁ g)=genTensor (𝟙 _) (A.η.map g):=by
 simpa using (genTensor_map (𝟙 X) g).symm
namespace Carries
lemma left (hf:Carries d e f) (Z:A.C):
  Carries d e (genTensor (𝟙 (A.η.obj Z)) f):=by
 obtain ⟨φ,h⟩:=hf
 refine ⟨(α_ _ _ _).hom ≫ (Z ◁ φ) ≫ (α_ _ _ _).inv, ?_⟩
 rw [e.tr_tensor,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
  ← MonoidalCategory.whiskerLeft_comp,d.tr_tensor,Functor.map_comp,Functor.map_comp,Category.assoc,
  map_whiskerLeft_genTensor,map_whiskerLeft_genTensor,genTensor_comp,h,Category.id_comp]
lemma right (hf:Carries d e f) (Z:A.C):
  Carries d e (genTensor f (𝟙 (A.η.obj Z))):=by
 have h:=((map (β_ X Z).hom).comp (hf.left Z)).comp (map (β_ Y Z).inv)
 rwa [← genTensor_braiding,Category.assoc, ← Functor.map_comp,Iso.hom_inv_id,
  A.η.map_id,Category.comp_id] at h
lemma tensor {d' e':Depth A} {g:GenHom W Z}
  (hf:Carries d e f) (hg:Carries d' e' g):
  Carries (d+d') (e+e') (genTensor f g):=by
 have h:=(shift_iff d').mpr (hf.right W)
 have h':=(shift_iff e).mpr (hg.left Y)
 rw [add_comm d' e,add_comm e' e] at h'
 have k:=h.comp h'
 rwa [genTensor_comp,Category.comp_id,Category.id_comp] at k
end Carries
variable {v:Depth A} {F:v.red X ⟶ v.red Y}
def Locates (v:Depth A) (f:GenHom X Y) (F:v.red X ⟶ v.red Y):Prop:=
 ∃ d:Depth A,v.Coprm d ∧ ∃ φ,
  A.η.map φ=A.η.map (d.tr X) ≫ f ∧
   v.redMap φ=v.redMap (d.tr X) ≫ F
lemma Depth.Coprm.isIso_redMap_tr (h:v.Coprm d) (X:A.C) [Bundle X]:
  IsIso (v.redMap (d.tr X)):=by
 have:=h.epi_redMap (d.tr X) le_rfl
 exact isIso_of_epi_of_deg_le _ ((Torsion.mass_zero inferInstance).trans
  (Torsion.mass_zero inferInstance).symm) (by simp [Depth.deg_red])
@[simp] lemma Depth.redMap_zero:
  v.redMap (0:X ⟶ Y)=0:=v.R.map_zero _ _
@[simp] lemma Depth.redMap_neg (φ:X ⟶ Y):
  v.redMap (-φ) = -v.redMap φ:=v.R.map_neg
@[simp] lemma Depth.redMap_tr_self:v.redMap (v.tr X)=0:=by
 rw [← cancel_epi (v.π _),Depth.π_redMap,Depth.tr_π,comp_zero]
lemma Carries.exists_locates [Bundle X] (hf:Carries d 0 f) (h:v.Coprm d):
  ∃ F,Locates v f F:=by
 obtain ⟨φ,hφ⟩:=to_zero_iff.mp hf
 have:=h.isIso_redMap_tr X
 exact ⟨inv (v.redMap (d.tr X)) ≫ v.redMap φ,d,h,φ,hφ,by simp⟩
lemma Carries.locates_zero (hf:Carries d v f) (h:v.Coprm d):
  Locates v f 0:=by
 obtain ⟨φ,hφ⟩:=hf
 exact ⟨d,h,_,hφ,by simp⟩
namespace Locates
lemma map (φ:X ⟶ Y):
  Locates v (A.η.map φ) (v.redMap φ):=
 ⟨0,v.coprm_zero,_ ,A.η.map_comp _ φ,v.redMap_comp _ φ⟩
lemma zero:Locates v (0:GenHom X Y) 0:=by
 simpa using (map (v:=v) (0:X ⟶ Y))
lemma redMap_eq [Bundle Y] (hf:Locates v f F)
  {φ:W ⟶ X} {ψ:W ⟶ Y} (h:A.η.map ψ=A.η.map φ ≫ f):
  v.redMap ψ=v.redMap φ ≫ F:=by
 obtain ⟨d,hd,g,hg,hg'⟩:=hf
 have he:d.tr W ≫ ψ=(φ ▷ d.obj) ≫ g:=by
  apply generic_map_injective
  rw [Functor.map_comp,h, ← Category.assoc, ← Functor.map_comp,d.naturality φ,
   Functor.map_comp,Category.assoc, ← hg, ← Functor.map_comp]
 have:=hd.epi_redMap (d.tr W) le_rfl
 rw [← cancel_epi (v.redMap (d.tr W)), ← v.redMap_comp,he,v.redMap_comp,hg',
  ← Category.assoc, ← v.redMap_comp, ← d.naturality,v.redMap_comp,Category.assoc]
lemma unique [Bundle Y] {G} (hf:Locates v f F) (hg:Locates v f G):F=G:=by
 obtain ⟨d,hd,g,hg,hg'⟩:=hg
 have:=hd.epi_redMap (d.tr X) le_rfl
 rw [← cancel_epi (v.redMap (d.tr X)), ← hg', ← hf.redMap_eq hg]
lemma comp {g:GenHom Y Z} {G:v.red Y ⟶ v.red Z}
  (hf:Locates v f F) (hg:Locates v g G):
  Locates v (f ≫ g) (F ≫ G):=by
 obtain ⟨d,hd,φ,hφ,hφ'⟩:=hf
 obtain ⟨e,he,ψ,hψ,hψ'⟩:=hg
 refine ⟨_,hd.add_right he,(d.compIso e X).inv ≫ (φ ▷ _) ≫ ψ,?_,?_⟩
 · rw [Functor.map_comp,Functor.map_comp,hψ, ← Category.assoc (A.η.map (φ ▷ _)),
    ← Functor.map_comp, ← e.naturality,Functor.map_comp,hφ]
   simp only [← Category.assoc]
   rw [← Functor.map_comp, ← Functor.map_comp,Category.assoc (d.compIso e X).inv, ← d.compIso_hom_tr,
    Iso.inv_hom_id_assoc]
 · rw [Depth.redMap_comp,Depth.redMap_comp,hψ', ← Category.assoc (v.redMap (φ ▷ _)),
    ← v.redMap_comp, ← e.naturality,Depth.redMap_comp,hφ']
   simp only [← Category.assoc]
   rw [← v.redMap_comp, ← v.redMap_comp,Category.assoc (d.compIso e X).inv, ← d.compIso_hom_tr,
    Iso.inv_hom_id_assoc]
lemma add {g:GenHom X Y} {G:v.red X ⟶ v.red Y}
  (hf:Locates v f F) (hg:Locates v g G):
  Locates v (f+g) (F+G):=by
 obtain ⟨d,hd,φ,hφ,hφ'⟩:=hf
 obtain ⟨e,he,ψ,hψ,hψ'⟩:=hg
 have h:d≤d+e:=le_add_of_nonneg_right e.nonneg
 have h':e≤d+e:=le_add_of_nonneg_left d.nonneg
 refine ⟨_,hd.add_right he,(Depth.inc h X ≫ φ)+(Depth.inc h' X ≫ ψ),?_,?_⟩
 · rw [Functor.map_add,Functor.map_comp,hφ, ← Category.assoc, ← Functor.map_comp,
    Depth.inc_tr,Functor.map_comp,hψ, ← Category.assoc, ← Functor.map_comp,
    Depth.inc_tr,Preadditive.comp_add]
 · rw [Depth.redMap_add,Depth.redMap_comp,hφ', ← Category.assoc, ← v.redMap_comp,
    Depth.inc_tr,Depth.redMap_comp,hψ', ← Category.assoc, ← v.redMap_comp,
    Depth.inc_tr,Preadditive.comp_add]
lemma sum {ι:Type*} {s:Finset ι} {f:ι → GenHom X Y} {F:ι → (v.red X ⟶ v.red Y)}
  (hf : ∀ i∈s,Locates v (f i) (F i)):
  Locates v (∑ i∈s,f i) (∑ i∈s,F i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [zero]
 | insert i s hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   exact (hf i (by simp)).add (ih (fun j hj => hf j (by simp [hj])))
end Locates
end BSD.P2.H
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.P2.Sector
def Here:Sector → Level → Prop
 | .whole _,_ => True
 | .single E _,F => E≤F
lemma eventually_here (s:Sector) : ∀ᶠ F in atTop,s.Here F:=by
 cases s
 · exact .of_forall (fun _ => trivial)
 · exact eventually_ge_atTop _
variable {F:Level}
def district (s:Sector) (F:Level):Finset (FPlace F):=
 ((s.pole.finite_support_down F).preimage (f:=Place.finite) (fun _ _ _ _ => Place.finite.inj)).toFinset
variable {s:Sector}
lemma mem_district {v:FPlace F}:
  v∈s.district F ↔ s.pole.down F (.finite v)≠0:=by simp [district]
lemma Here.atLevel (hs:s.Here F):s.pole.AtLevel F:=by
 cases s with
 | whole => exact Pole.atLevel_atBase _ _
 | single E w =>
   have h:(single E w).pole.AtLevel E:=Cell.atLevel _
   exact h.mono hs
lemma Here.gate (hs:s.Here F) (w:Place F):
  s.pole.down F w≠0 → s.pole.down F w=1 ∧ ∃ v,w = .finite v:=by
 cases s with
 | whole p =>
   rw [pole,Pole.down_atBase]
   split
   · cases w
     · exact fun _ => ⟨rfl,_,rfl⟩
     · contradiction
   · simp
 | single E u =>
   rw [((show (single E u).Here E from le_rfl).atLevel.down_of_le hs),pole,Pole.down_place]
   split
   · cases w
     · exact fun _ => ⟨rfl,_,rfl⟩
     · contradiction
   · simp
lemma Here.expand (hs:s.Here F):
  s.pole = ∑ v∈s.district F,(Cell.place F (.finite v)).pole:=by
 let q := ∑ v∈s.district F,(Cell.place F (.finite v)).pole
 have qp:q.IsPin := .sum fun _ _ => Cell.isPin_place _ _
 have ql:q.AtLevel F := .sum fun _ _ => Cell.atLevel _
 have p:s.pole.IsPin:=by cases s <;> simp [pole]
 apply Pole.ext
 rintro (x | y)
 · rw [← hs.atLevel.down_res,← ql.down_res]
   generalize x.res F=w
   simp only [q,Pole.down_sum,Pole.down_place]
   cases w with
   | finite v =>
     classical
     simp only [Place.finite.injEq,Finset.sum_ite_eq]
     by_cases h:s.pole.down F (.finite v)=0
     · simp [mem_district,h]
     · simp [mem_district,(hs.gate _ h).1]
   | infinite w =>
     have h:=hs.gate (.infinite w)
     simpa using h
 · exact (p y).trans (qp y).symm
lemma Here.weight (hs:s.Here F):
  ∑ v∈s.district F,F.mass (.finite v)=s.pole.width:=by
 rw [hs.expand]
 simp
end BSD.P2.Sector
end CurveBSD
end
section
open Filter
open scoped ContDiff
namespace CurveBSD.BSD.P1
open MeasureTheory Filter Metric Set
open scoped Convolution
namespace HullAux
private def φ:ContDiffBump (0:ℝ):=⟨1/8,1/4,by norm_num,by norm_num⟩
private def k:=φ.normed volume
private def preHull (f:ℝ → ℝ) (x:ℝ):ℝ:=sSup (f '' ball x (1/4))
private def hull (f:ℝ → ℝ):=k ⋆[ContinuousLinearMap.mul ℝ ℝ] preHull f
private lemma smooth_k:ContDiff ℝ ∞ k:=φ.contDiff_normed
private lemma compact_k:HasCompactSupport k:=φ.hasCompactSupport_normed
private lemma support_k {x:ℝ} (h:k x≠0):dist x 0<1/4:=
 (φ.support_normed_eq (μ:=volume)).subset h
private lemma int_k:Integrable k:=smooth_k.continuous.integrable_of_hasCompactSupport compact_k
private lemma nonneg_k (x:ℝ):0≤k x:=φ.nonneg_normed x
private lemma const_k (m:ℝ) : ∫ y,k y*m=m:=by
 rw [integral_mul_const,show ∫ y,k y=1 from φ.integral_normed,one_mul]
variable {f:ℝ → ℝ} {x y M:ℝ}
private lemma preHull_ne (f:ℝ → ℝ) (x:ℝ):(f '' ball x (1/4)).Nonempty:=
 (nonempty_ball.mpr (by norm_num)).image f
private lemma preHull_le (h : ∀ z,dist z x<1/4 → f z≤M):preHull f x≤M:=by
 apply csSup_le (preHull_ne ..)
 rintro _ ⟨z,hz,rfl⟩
 exact h z hz
variable (hf : ∃ M, ∀ x, |f x| ≤ M)
include hf
private lemma le_preHull (hy:dist y x<1/4):f y≤preHull f x:=by
 refine le_csSup ?_ ⟨y,hy,rfl⟩
 obtain ⟨m,hm⟩:=hf
 use m
 rintro _ ⟨z,_,rfl⟩
 exact le_trans (le_abs_self _) (hm z)
private lemma abs_preHull_le (h : ∀ z,dist z x<1/4 → |f z| ≤ M) : |preHull f x| ≤ M:=
 abs_le.mpr ⟨by
  have h0:dist x x<1/4:=by rw [dist_self]; norm_num
  exact (abs_le.mp (h x h0)).1.trans (le_preHull hf h0),
  preHull_le fun z hz => (abs_le.mp (h z hz)).2⟩
private lemma meas_preHull:Measurable (preHull f):=by
 apply LowerSemicontinuous.measurable
 intro x m hm
 obtain ⟨_,⟨y,hy,rfl⟩,h⟩:=exists_lt_of_lt_csSup (preHull_ne f x) hm
 filter_upwards [isOpen_ball.mem_nhds (mem_ball'.mpr hy)] with z hz
 exact h.trans_le (le_preHull hf (mem_ball'.mp hz))
private lemma loc_preHull:LocallyIntegrable (preHull f) volume:=by
 obtain ⟨m,hm⟩:=hf
 apply (locallyIntegrable_const m).mono (meas_preHull ⟨m,hm⟩).aestronglyMeasurable
 exact Eventually.of_forall (fun _ =>
  le_trans (abs_preHull_le ⟨m,hm⟩ (fun _ _ => hm _)) (le_abs_self m))
private lemma int_preHull (x:ℝ):Integrable (fun y => k y*preHull f (x-y)):=
 compact_k.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
  smooth_k.continuous (loc_preHull hf) x
private lemma contDiff_hull:ContDiff ℝ ∞ (hull f):=
 compact_k.contDiff_convolution_left _ smooth_k (loc_preHull hf)
private lemma le_hull (x:ℝ):f x≤hull f x:=by
 refine (const_k (f x)).symm.le.trans
  (integral_mono (int_k.mul_const _) (int_preHull hf x) (fun y => ?_))
 by_cases h:k y=0
 · simp [h]
 · refine mul_le_mul_of_nonneg_left (le_preHull hf ?_) (nonneg_k _)
   simpa [dist_eq_norm_sub] using support_k h
omit hf in
private lemma near {z:ℝ} (hy:dist y 0≤1/4) (hz:dist z (x-y)<1/4):
  dist z x<1:=by
 have hxy:dist (x-y) x≤1/4:=by simpa using hy
 linarith [dist_triangle z (x-y) x]
private lemma hull_le (h : ∀ z,dist z x<1 → f z≤M):hull f x≤M:=by
 refine le_trans (integral_mono (int_preHull hf x) (int_k.mul_const M) ?_) (const_k M).le
 intro y
 by_cases hy:k y=0
 · simp [hy]
 · refine mul_le_mul_of_nonneg_left (preHull_le ?_) (nonneg_k _)
   exact fun z hz => h z (near (support_k hy).le hz)
omit hf in
private lemma smooth_iter (n:ℕ):ContDiff ℝ ∞ (iteratedDeriv n k):=by
 induction n with
 | zero => simpa using smooth_k
 | succ n ih => rw [iteratedDeriv_succ]; exact ContDiff.deriv' (by simpa using ih)
omit hf in
private lemma compact_iter (n:ℕ):HasCompactSupport (iteratedDeriv n k):=by
 induction n with
 | zero => simpa using compact_k
 | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
omit hf in
private lemma support_iter (n:ℕ):
  tsupport (iteratedDeriv n k)⊆closedBall 0 (1/4):=by
 induction n with
 | zero =>
   rw [iteratedDeriv_zero]
   exact closure_minimal (fun _ h => (support_k h).le) isClosed_closedBall
 | succ n ih =>
   rw [iteratedDeriv_succ]
   exact tsupport_deriv_subset.trans ih
private lemma iter_hull (n:ℕ):iteratedDeriv n (hull f) =
  iteratedDeriv n k ⋆[ContinuousLinearMap.mul ℝ ℝ] preHull f:=by
 induction n with
 | zero => simp only [iteratedDeriv_zero,hull]
 | succ n ih =>
   rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
   ext x
   exact ((compact_iter n).hasDerivAt_convolution_left _
    ((smooth_iter n).of_le (by simp)) (loc_preHull hf) x).deriv
private def cost (n:ℕ) := ∫ y:ℝ, ‖iteratedDeriv n k y‖
omit hf in
private lemma cost_nonneg (n:ℕ):0≤cost n:=integral_nonneg (fun _ => norm_nonneg _)
private lemma iter_le (n:ℕ) (h : ∀ z,dist z x<1 → |f z| ≤ M):
  ‖iteratedDeriv n (hull f) x‖ ≤ cost n*M:=by
 rw [iter_hull hf,cost, ← integral_mul_const]
 apply norm_integral_le_of_norm_le
  (((smooth_iter n).continuous.integrable_of_hasCompactSupport
   (compact_iter n)).norm.mul_const M)
 refine Eventually.of_forall (fun y => ?_)
 change ‖iteratedDeriv n k y*preHull f (x-y)‖ ≤ _
 by_cases hy:iteratedDeriv n k y=0
 · simp [hy]
 · rw [norm_mul]
   refine mul_le_mul_of_nonneg_left (abs_preHull_le hf ?_) (norm_nonneg _)
   exact fun z hz => h z (near (support_iter n (subset_closure hy)) hz)
omit hf in
private lemma dist_rescale {r z:ℝ} (hr:0<r) (hz:dist z (r⁻¹*x)<1):
  dist (r*z) x<r:=by
 calc
  dist (r*z) x=r*dist z (r⁻¹*x):=by
   rw [Real.dist_eq,Real.dist_eq, ← abs_of_pos hr, ← abs_mul,abs_of_pos hr,mul_sub,
    mul_inv_cancel_left₀ hr.ne']
  _<r:=by simpa using mul_lt_mul_of_pos_left hz hr
private lemma rescale_bd (r:ℝ) : ∃ M, ∀ x, |f (r*x)| ≤ M:=
 hf.imp fun _ h _ => h _
end HullAux
open HullAux
def smoothHull (r:ℝ) (f:ℝ → ℝ) (x:ℝ):ℝ:=
 hull (fun y => f (r*y)) (r⁻¹*x)
def hullCost (k:ℕ):ℝ := ∑ n∈Finset.range (k+1),cost n
lemma hullCost_nonneg (k:ℕ):0≤hullCost k:=
 Finset.sum_nonneg fun _ _ => cost_nonneg _
section
variable {f:ℝ → ℝ} {x M r:ℝ}
 (hf : ∃ M, ∀ x, |f x| ≤ M) (hr:0<r)
include hf
lemma contDiff_smoothHull (r:ℝ):ContDiff ℝ ∞ (smoothHull r f):=
 (contDiff_hull (rescale_bd hf r)).comp (contDiff_const.mul contDiff_id)
include hr
lemma le_smoothHull (x:ℝ):f x≤smoothHull r f x:=by
 simpa [smoothHull,mul_inv_cancel_left₀ hr.ne'] using le_hull (rescale_bd hf r) (r⁻¹*x)
lemma smoothHull_le (h : ∀ z,dist z x<r → f z≤M):smoothHull r f x≤M:=
 hull_le (rescale_bd hf r) (fun _ hz => h _ (dist_rescale hr hz))
lemma smoothHull_iteratedDeriv_le {n k:ℕ} (hn:n≤k)
  (h : ∀ z,dist z x<r → |f z| ≤ M):
  ‖iteratedDeriv n (smoothHull r f) x‖ ≤ hullCost k*r⁻¹^n*M:=by
 unfold smoothHull
 rw [iteratedDeriv_comp_const_mul
  ((contDiff_hull (rescale_bd hf r)).of_le (WithTop.coe_le_coe.mpr le_top)),norm_mul,
  Real.norm_of_nonneg (by positivity:0≤r⁻¹^n),mul_comm (hullCost k),mul_assoc]
 refine mul_le_mul_of_nonneg_left ?_ (by positivity)
 refine (iter_le (rescale_bd hf r) n (fun _ hz => h _ (dist_rescale hr hz))).trans ?_
 refine mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (h x (by simpa)))
 exact Finset.single_le_sum (f:=cost) (fun _ _ => cost_nonneg _)
  (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
lemma smoothHull_support (h:smoothHull r f x≠0):
  ∃ z,dist z x<r∧f z≠0:=by
 by_contra! hn
 apply h
 refine le_antisymm (smoothHull_le hf hr (fun z hz => (hn z hz).le)) ?_
 exact (hn x (by simpa)).ge.trans (le_smoothHull hf hr x)
end
lemma decay_smoothHull {J:Type*} {f:J → ℝ → ℝ} {a M r:ℝ}
  (hf : ∀ j x,Real.exp (a * |x|) * |f j x| ≤ M)
  (ha:0≤a) (hM:0≤M) (hr:0<r):
  HasDecay a (fun j => smoothHull r (f j)) ∧
   ∀ k,decayNorm a k (fun j => smoothHull r (f j)) ≤
    hullCost k*(max 1 r⁻¹)^k*Real.exp (a*r)*M:=by
 have hf' (j) : ∃ M, ∀ x, |f j x| ≤ M:=by
  refine ⟨M,fun x => le_trans ?_ (hf j x)⟩
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
 refine hasDecay_and_norm_le _ ?_ (fun j => contDiff_smoothHull (hf' j) r) ?_
 · intro k
   have:=hullCost_nonneg k
   positivity
 intro k n hn j x
 let u:=Real.exp (a*r)*M
 have hu (z) (hz:dist z x<r) : |f j z| ≤ u/Real.exp (a * |x|):=by
  rw [le_div_iff₀' (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf j z) (Real.exp_nonneg (a*r)))
  rw [← mul_assoc, ← Real.exp_add, ← mul_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [dist_comm,Real.dist_eq] at hz
  simpa using (abs_sub_le x z 0).trans (add_le_add_left hz.le _)
 refine (mul_le_mul_of_nonneg_left (smoothHull_iteratedDeriv_le (hf' j) hr hn hu)
  (Real.exp_nonneg _)).trans ?_
 rw [← mul_div_assoc,mul_div_cancel₀ _ (Real.exp_ne_zero _),mul_assoc _ _ M]
 refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_nonneg _) hM)
 refine mul_le_mul_of_nonneg_left ?_ (hullCost_nonneg _)
 exact (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) n).trans
  (pow_le_pow_right₀ (le_max_left ..) hn)
end CurveBSD.BSD.P1
end
section
open Filter
open scoped ContDiff
namespace CurveBSD.BSD.P1
namespace Interpolation
open Filter Set MeasureTheory Topology Real
structure StripGaussian (b t M:ℝ) (F:ℂ → ℂ):Prop where
 pos:0<b
 nonneg:0≤M
 analytic (z:ℂ) (hz : |z.re| ≤ b):AnalyticAt ℂ F z
 bound (z:ℂ) (hz : |z.re| ≤ b):
  ‖F z‖ ≤ M*exp (-((z.im-t)^2)/2)
def inverse (F:ℂ → ℂ) (x:ℝ):ℂ:=
 (∫ y:ℝ,Complex.exp (-(Complex.I*y)*x)*F (Complex.I*y))/(2*π)
namespace StripGaussian
variable {b t M:ℝ} {F:ℂ → ℂ} {z:ℂ} {l k:ℕ}
def cost (b:ℝ) (k:ℕ):ℝ:=exp (k*b+(k+1:ℝ)^2/2)
lemma cost_pos (b:ℝ) (k:ℕ):0<cost b k:=exp_pos _
lemma estimate (h:StripGaussian b t M F) (hz : |z.re| ≤ b) (hl:l≤k):
  ‖(-z)^l*F z‖ ≤ (cost b k*W t^k*M)*exp (-|z.im-t|):=by
 have hb:=h.pos
 have he : ‖z‖ ≤ W t*exp (b + |z.im-t|):=calc
  _ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im _
  _≤W t*(b + |z.im-t| + 1):=by
   unfold W
   nlinarith [abs_nonneg t,abs_nonneg (z.im-t),abs_sub_abs_le_abs_sub z.im t]
  _≤_:=mul_le_mul_of_nonneg_left (add_one_le_exp _) (W_pos t).le
 have hp : ‖(-z)^l‖ ≤ (W t*exp (b + |z.im-t|))^k:=by
  rw [norm_pow,norm_neg]
  exact (pow_le_pow_left₀ (norm_nonneg _) he l).trans (pow_le_pow_right₀
   (one_le_mul_of_one_le_of_one_le (one_le_W t) (one_le_exp (by positivity))) hl)
 rw [norm_mul]
 refine (mul_le_mul hp (h.bound z hz) (norm_nonneg _) (by positivity)).trans ?_
 rw [mul_pow, ← exp_nat_mul]
 have hexp:
   exp (k*(b + |z.im-t|))*exp (-((z.im-t)^2)/2) ≤
    cost b k*exp (-|z.im-t|):=by
  rw [cost, ← exp_add, ← exp_add,exp_le_exp]
  nlinarith [sq_abs (z.im-t),sq_nonneg ((k:ℝ)+1 - |z.im-t|)]
 linarith only [mul_le_mul_of_nonneg_left hexp (mul_nonneg (pow_nonneg (W_pos t).le k) h.nonneg)]
def K (F:ℂ → ℂ) (l:ℕ) (x:ℝ) (z:ℂ):=
 Complex.exp (-z*x)*((-z)^l*F z)
def vertical (σ y:ℝ):ℂ:=σ+Complex.I*y
def integralK (F:ℂ → ℂ) (l:ℕ) (σ x:ℝ):=
 (∫ y,K F l x (vertical σ y))/(2*π)
def weight (t y:ℝ):ℝ:=exp (-|y-t|)
lemma weight_int (t:ℝ):Integrable (weight t):=by
 unfold weight
 simpa using (integrable_exp_neg_abs zero_lt_one).comp_sub_right t
lemma weight_mass (t:ℝ) : ∫ y,weight t y=2:=by
 simpa [weight] using (integral_sub_right_eq_self (fun y => exp (-1 * |y|)) t).trans
  (integral_exp_neg_abs zero_lt_one)
lemma vertical_re (σ y:ℝ):(vertical σ y).re=σ:=by simp [vertical]
lemma vertical_im (σ y:ℝ):(vertical σ y).im=y:=by simp [vertical]
lemma K_deriv (F:ℂ → ℂ) (l:ℕ) (x:ℝ) (z:ℂ):
  HasDerivAt (fun x => K F l x z) (K F (l+1) x z) x:=by
 unfold K
 convert! (((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul (-z)).cexp.mul_const _) using 1
 simp only [Complex.ofRealCLM_apply,Complex.ofReal_one]
 ring
variable (h:StripGaussian b t M F) {σ:ℝ}
include h
lemma axis : |(0:ℝ)| ≤ b:=by simpa using h.pos.le
lemma K_diff (hz : |z.re| ≤ b) (l:ℕ) (x:ℝ):
  DifferentiableAt ℂ (K F l x) z:=by
 have:=(h.analytic z hz).differentiableAt
 unfold K
 fun_prop
lemma K_bound (hσ : |σ| ≤ b) (hl:l≤k) (x y:ℝ):
  ‖K F l x (vertical σ y)‖ ≤
   (exp (-σ*x)*(cost b k*W t^k*M))*weight t y:=by
 rw [K,norm_mul,Complex.norm_exp,mul_assoc (exp _) _ (weight t y)]
 simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
  Complex.neg_re,vertical_re]
 have he:=h.estimate (z:=vertical σ y) (by rwa [vertical_re]) hl
 rw [vertical_im] at he
 exact mul_le_mul_of_nonneg_left he (exp_pos _).le
lemma K_integrable (hσ : |σ| ≤ b) (l:ℕ) (x:ℝ):
  Integrable (fun y => K F l x (vertical σ y)):=by
 refine ((weight_int t).const_mul _).mono' ?_ (.of_forall (h.K_bound hσ le_rfl x))
 apply Continuous.aestronglyMeasurable
 exact continuous_iff_continuousAt.mpr fun y =>
  (h.K_diff (by rwa [vertical_re]) l x).continuousAt.comp
   (show ContinuousAt (vertical σ) y by unfold vertical; fun_prop)
lemma derivative (l:ℕ) (x:ℝ):
  HasDerivAt (integralK F l 0) (integralK F (l+1) 0 x) x:=by
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (F:=fun x y => K F l x (vertical 0 y))
  (F':=fun x y => K F (l+1) x (vertical 0 y))
  univ_mem (.of_forall (fun x => (h.K_integrable h.axis l x).1))
  (h.K_integrable h.axis l x) (h.K_integrable h.axis (l+1) x).1
  (.of_forall (fun y u _ => ?_))
  ((weight_int t).const_mul (cost b (l+1)*W t^(l+1)*M))
  (.of_forall (fun _ _ _ => K_deriv ..))).2.div_const _
 simpa using h.K_bound h.axis (le_refl (l+1)) u y
lemma iterated (l:ℕ):
  iteratedDeriv l (inverse F)=integralK F l 0:=by
 induction l with
 | zero => ext; simp [inverse,integralK,K,vertical]
 | succ l ih =>
   rw [iteratedDeriv_succ,ih]
   exact funext (fun x => (h.derivative l x).deriv)
lemma smooth:ContDiff ℝ ∞ (inverse F):=by
 have hd (m:ℕ):Differentiable ℝ (iteratedDeriv m (inverse F)):=by
  rw [h.iterated]
  exact fun x => (h.derivative m x).differentiableAt
 exact contDiff_iff_iteratedDeriv.mpr ⟨fun m _ => (hd m).continuous,fun m _ => hd m⟩
lemma shift (hσ : |σ| ≤ b) (l:ℕ) (x:ℝ):
  integralK F l 0 x=integralK F l σ x:=by
 have hr {r:ℝ} (hr:r∈uIcc 0 σ) : |r| ≤ b:=
  abs_le.mpr (uIcc_subset_Icc (abs_le.mp h.axis) (abs_le.mp hσ) hr)
 unfold integralK vertical
 refine congrArg (fun v:ℂ => v/(2*π)) ?_
 refine vertical_shift (fun z hz => (h.K_diff (hr hz) l x).differentiableWithinAt)
  (h.K_integrable h.axis l x) (h.K_integrable hσ l x) ?_
 intro ε hε
 let C:=cost b l*W t^l*M
 have hC:0≤C:=mul_nonneg (mul_nonneg (cost_pos ..).le (by positivity)) h.nonneg
 have ht:Tendsto (fun u => (exp (b*|x|)*C)*exp (-u)) atTop (𝓝 0):=by
  simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul (exp (b*|x|)*C))
 obtain ⟨Y,hY⟩:=eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
 refine ⟨Y + |t|, fun r hr' y hy => (h.K_bound (hr hr') le_rfl x y).trans ?_⟩
 have hx : -r*x≤b*|x| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_right (hr hr') (abs_nonneg _)
 exact le_trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) hC) (exp_pos _).le)
  (hY |y-t| (by linarith [abs_sub_abs_le_abs_sub y t]))
lemma iterated_bound (hl:l≤k) (x:ℝ):
  exp (b*|x|) * ‖iteratedDeriv l (inverse F) x‖ ≤ cost b k*W t^k*M:=by
 have hb:=h.pos
 obtain ⟨σ,hσ,hx⟩ : ∃ σ, |σ| ≤ b∧b*|x| = σ*x:=by
  rcases le_total 0 x with hx|hx
  · exact ⟨b,by simp [abs_of_pos hb],by rw [abs_of_nonneg hx]⟩
  · exact ⟨-b,by simp [abs_of_pos hb],by rw [abs_of_nonpos hx,mul_neg,neg_mul]⟩
 rw [h.iterated,h.shift hσ,integralK,norm_div, ← mul_div_assoc,hx]
 have hπ:2 ≤ ‖(2*π:ℂ)‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pi_pos.le]
  norm_num
  linarith [two_le_pi]
 rw [div_le_iff₀ (by linarith)]
 have h₁:=norm_integral_le_of_norm_le ((weight_int t).const_mul _)
  (.of_forall (h.K_bound hσ hl x))
 refine (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans ?_
 rw [integral_const_mul,weight_mass, ← mul_assoc, ← mul_assoc, ← exp_add,
  neg_mul,add_neg_cancel,exp_zero,one_mul]
 exact mul_le_mul_of_nonneg_left hπ
  (mul_nonneg (mul_nonneg (cost_pos ..).le (by positivity)) h.nonneg)
lemma decay:HasDecay b (fun _:Unit => inverse F):=
 ⟨fun _ => h.smooth,fun _ => ⟨_,fun _ => h.iterated_bound le_rfl⟩⟩
lemma imaginary (t':ℝ):
  laplace (inverse F) (Complex.I*t')=F (Complex.I*t'):=by
 let f (y:ℝ):=F (Complex.I*y)
 have hc:Continuous f:=continuous_iff_continuousAt.mpr fun y =>
  (h.analytic _ (by simpa using h.axis)).continuousAt.comp (by fun_prop)
 have hi:Integrable f:=by
  unfold f
  simpa [vertical,K] using h.K_integrable h.axis 0 0
 have hπ:(2*π:ℂ)≠0:=by exact_mod_cast (show 2*π≠0 by positivity)
 have he (x:ℝ):laplace f (Complex.I*x)=inverse F (-x)*(2*π):=by
  rw [laplace,inverse,div_mul_cancel₀ _ hπ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [f,Complex.ofReal_neg]
  ring_nf
 have hL:Integrable (fun x:ℝ => laplace f (Complex.I*x)):=by
  simp_rw [he]
  exact (h.decay.reflect.integrable h.pos ()).mul_const _
 change _=f t'
 rw [← laplace_inversion hi hL hc.continuousAt,laplace,
  ← integral_neg_eq_self (μ:=volume), ← integral_div]
 refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
 dsimp only
 rw [he, ← mul_assoc,mul_div_cancel_right₀ _ hπ,Complex.ofReal_neg]
 ring_nf
lemma transform (hz : |z.re| < b):laplace (inverse F) z=F z:=by
 have hc:Convex ℝ {z:ℂ | |z.re| < b}:=by
  simp only [abs_lt,Set.ofPred_and]
  exact (convex_halfSpace_gt Complex.reCLM.isLinear _).inter
   (convex_halfSpace_lt Complex.reCLM.isLinear _)
 have ht:Tendsto (fun y:ℝ => Complex.I*y) (𝓝[≠] 0) (𝓝[≠] 0):=by
  have hc:ContinuousWithinAt (fun y:ℝ => Complex.I*y) {0}ᶜ 0:=by fun_prop
  simpa using hc.tendsto_nhdsWithin (t:={0}ᶜ) (by simp [MapsTo])
 exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
  (U:={z:ℂ | |z.re| < b})
  (fun _ hw => (h.decay.laplaceAt hw ()).analyticAt)
  (fun _ hw => h.analytic _ (le_of_lt hw)) hc.isPreconnected (by simpa using h.pos)
  (ht.frequently (Eventually.of_forall h.imaginary).frequently) hz
lemma jet (hz : |z.re| < b) (k:ℕ):
  iteratedDeriv k (laplace (inverse F)) z=iteratedDeriv k F z:=
 (show laplace (inverse F) =ᶠ[𝓝 z] F from
  (Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hz)).mono
   fun _ hw => h.transform hw).iteratedDeriv_eq k
omit h in
lemma decay_and_norm {J:Type*} {G:J → ℂ → ℂ} (hM:0≤M)
  (hG : ∀ j,StripGaussian b t M (G j)):
  HasDecay b (fun j => inverse (G j)) ∧
  ∀ k,decayNorm b k (fun j => inverse (G j))≤cost b k*W t^k*M:=
 hasDecay_and_norm_le _ (fun _ => mul_nonneg
  (mul_nonneg (cost_pos ..).le (by positivity)) hM)
  (fun j => (hG j).smooth)
  (fun _ _ hl j x => (hG j).iterated_bound hl x)
end StripGaussian
end Interpolation
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD.BSD.P1
namespace Interpolation
open Filter Topology
open scoped ComplexConjugate
variable {J E:Type*} {a:ℝ} {m:ℝ → ℕ}
abbrev shift (t:ℝ) (f:J → ℝ → E):J → ℝ → E:=
 fun j x => f j (x-t)
abbrev realPart (f:J → ℝ → ℂ):J → ℝ → ℝ:=
 fun j x => (f j x).re
abbrev complexify (f:J → ℝ → ℝ):J → ℝ → ℂ:=
 fun j x => (f j x:ℂ)
def jetC (f:J → ℝ → ℂ) (y:ℝ) (k:ℕ) (j:J):ℂ:=
 iteratedDeriv k (laplace (f j)) (iy y)
def jet (f:J → ℝ → ℝ):ℝ → ℕ → J → ℂ:=
 jetC (complexify f)
structure SameJet (f g:J → ℝ → ℝ) (y:ℝ) (k:ℕ):Prop where
 eq (hy:y≠0) (j:J):jet f y k j=jet g y k j
 diff (i j:J):jet f y k i-jet f y k j=jet g y k i-jet g y k j
def JetMatch (m:ℝ → ℕ) (f g:J → ℝ → ℝ):Prop:=
 ∀ y k, k < m y → SameJet f g y k
lemma iy_ok (ha:0<a) (y:ℝ) : |(iy y).re| < a:=by simpa
lemma conj_iy (y:ℝ):conj (iy y)=iy (-y):=by simp [iy]
lemma jet_realPart (ha:0<a) {f:J → ℝ → ℂ} (hf:HasDecay a f)
  (y:ℝ) (k:ℕ) (j:J):
  jet (realPart f) y k j=(jetC f y k j+conj (jetC f (-y) k j))/2:=by
 let g (x:ℝ):=conj (f j x)
 have h:LaplaceAt (f j) (conj (iy y)):=by
  rw [conj_iy]
  exact hf.laplaceAt (iy_ok ha _) j
 have he:complexify (realPart f) j=fun x => (2:ℂ)⁻¹*(f j+g) x:=by
  ext
  simp [complexify,realPart,g,Complex.add_conj]
 simp only [jet,jetC,he]
 rw [iteratedDeriv_laplace_const_mul,
  (hf.laplaceAt (iy_ok ha _) j).iterated_add (show LaplaceAt g _ from h.conjugate),
  show g=(fun x => conj (f j x)) from rfl,
  h.iterated_conj,conj_iy,div_eq_inv_mul]
@[simp] lemma jet_zero (y:ℝ) (k:ℕ) (j:J):jet 0 y k j=0:=by
 simp only [jet,jetC,show complexify 0 j=0 by ext; simp [complexify]]
 simp
variable {f g f' g':J → ℝ → ℝ}
lemma jet_conj (ha:0<a) (hf:HasDecay a f) (y:ℝ) (k:ℕ) (j:J):
  conj (jet f (-y) k j)=jet f y k j:=by
 have h:LaplaceAt (complexify f j) (conj (iy y)):=by
  rw [conj_iy]
  exact hf.ofReal.laplaceAt (iy_ok ha _) j
 rw [jet,jetC, ← conj_iy, ← h.iterated_conj,
  show (fun x => conj (complexify f j x))=complexify f j by ext; simp [complexify]]
 rfl
lemma jet_add (ha:0<a) (hf:HasDecay a f) (hg:HasDecay a g)
  (y:ℝ) (k:ℕ) (j:J):
  jet (f+g) y k j=jet f y k j+jet g y k j:=by
 rw [jet,show complexify (f+g)=complexify f+complexify g by ext; simp [complexify]]
 exact hf.ofReal.laplace_jet_add hg.ofReal (iy_ok ha _) k j
lemma jet_smul (f:J → ℝ → ℝ) (r y:ℝ) (k:ℕ) (j:J):
  jet (r•f) y k j=r*jet f y k j:=by
 rw [jet,jetC,show complexify (r•f) j =
  (fun x => (r:ℂ)*complexify f j x) by ext; simp [complexify]]
 exact iteratedDeriv_laplace_const_mul ..
lemma jet_shift (ha:0<a) (hf:HasDecay a f) (t y:ℝ) (n:ℕ) (j:J):
  jet (shift t f) y n j =
   ∑ k∈Finset.range (n+1), ↑(n.choose k)*jet f y k j *
    ((t:ℂ)^(n-k)*Complex.exp (t*iy y)):=
 (hf.ofReal.laplaceAt (iy_ok ha y) j).iterated_shift t n
namespace SameJet
variable {y:ℝ} {k:ℕ}
lemma of_eq (h : ∀ j,jet f y k j=jet g y k j):SameJet f g y k:=
 ⟨fun _ => h,fun i j => by rw [h,h]⟩
lemma trans (h:SameJet f g y k) (h':SameJet g f' y k):SameJet f f' y k:=
 ⟨fun hy j => (h.eq hy j).trans (h'.eq hy j),
  fun i j => (h.diff i j).trans (h'.diff i j)⟩
variable {ι:Type*}
lemma limit (ha:0<a) {u v:ι → J → ℝ → ℝ} {l:Filter ι} [l.NeBot]
  (hu:DecayLimit a u l f) (hv:DecayLimit a v l g)
  (h : ∀ᶠ i in l,SameJet (u i) (v i) y k):SameJet f g y k:=by
 have hf:=hu.ofReal.laplace_jet ha (iy_re y) k
 have hg:=hv.ofReal.laplace_jet ha (iy_re y) k
 exact ⟨fun hy j => tendsto_nhds_unique_of_eventuallyEq (hf j) (hg j)
   (h.mono fun _ hi => hi.eq hy j),
  fun i j => tendsto_nhds_unique_of_eventuallyEq ((hf i).sub (hf j)) ((hg i).sub (hg j))
   (h.mono fun _ hi => hi.diff i j)⟩
end SameJet
namespace JetMatch
lemma refl:JetMatch m f f:=fun _ _ _ => .of_eq (fun _ => rfl)
lemma trans (h:JetMatch m f g) (h':JetMatch m g f'):JetMatch m f f':=
 fun _ _ hk => (h _ _ hk).trans (h' _ _ hk)
lemma add (h:JetMatch m f f') (h':JetMatch m g g') (ha:0<a)
  (hf:HasDecay a f) (hf':HasDecay a f') (hg:HasDecay a g) (hg':HasDecay a g'):
  JetMatch m (f+g) (f'+g'):=by
 intro y k hk
 constructor
 · intro hy j
   rw [jet_add ha hf hg,jet_add ha hf' hg',(h y k hk).eq hy,(h' y k hk).eq hy]
 · intro i j
   simp only [jet_add ha hf hg,jet_add ha hf' hg']
   rw [add_sub_add_comm,add_sub_add_comm (jet f' y k i),(h y k hk).diff,(h' y k hk).diff]
lemma smul (h:JetMatch m f g) (r:ℝ):JetMatch m (r•f) (r•g):=by
 intro y k hk
 constructor
 · intro hy j
   rw [jet_smul,jet_smul,(h y k hk).eq hy]
 · intro i j
   simp only [jet_smul, ← mul_sub,(h y k hk).diff]
lemma shift (h:JetMatch m f g) (ha:0<a) (hf:HasDecay a f) (hg:HasDecay a g) (t:ℝ):
  JetMatch m (shift t f) (shift t g):=by
 intro y n hn
 have hk (k:ℕ) (hk:k∈Finset.range (n+1)):=
  h y k (by rw [Finset.mem_range] at hk; omega)
 constructor
 · intro hy j
   rw [jet_shift ha hf,jet_shift ha hg]
   exact Finset.sum_congr rfl (fun k hkn => by rw [(hk k hkn).eq hy])
 · intro i j
   simp only [jet_shift ha hf,jet_shift ha hg, ← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
   exact Finset.sum_congr rfl (fun k hkn => by rw [(hk k hkn).diff])
lemma sum {ι:Type*} {u v:ι → J → ℝ → ℝ}
  (ha:0<a) (hu : ∀ i,HasDecay a (u i)) (hv : ∀ i,HasDecay a (v i))
  (h : ∀ i,JetMatch m (u i) (v i)) (s:Finset ι):
  JetMatch m (∑ i∈s,u i) (∑ i∈s,v i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using (refl (m:=m) (f:=(0:J → ℝ → ℝ)))
 | insert i s hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   exact (h i).add ih ha (hu i) (hv i) (.sum (fun i _ => hu i)) (.sum (fun i _ => hv i))
lemma limit {ι:Type*} {u v:ι → J → ℝ → ℝ} {l:Filter ι} [l.NeBot]
  (ha:0<a) (hu:DecayLimit a u l f) (hv:DecayLimit a v l g)
  (h : ∀ i,JetMatch m (u i) (v i)):JetMatch m f g:=
 fun y k hk => .limit ha hu hv (.of_forall (fun i => h i y k hk))
lemma clusters {ι:Type*} {B:ℝ}
  {p:ι → J → ℝ → ℝ} {v:ι → J → ℝ → ℂ}
  (ha:0<a) (hB:0<B) (hsymm : ∀ y,m (-y)=m y)
  (hp:DecaySeries B p) (hv:DecaySeries B v)
  (hm : ∀ i,JetMatch m (p i) (realPart (v i)))
  (hf:HasDecay a f)
  (hjet : ∀ (y : ℝ) (k : ℕ), k < m y →
   ∃ i,jetC (v i) y k=jet f y k ∧ ∀ l≠i,jetC (v l) y k=0):
  JetMatch m (∑' i,p i) f:=by
 have main (y : ℝ) (k : ℕ) (hk : k < m y) (j : J) :
   jetC (∑' i,v i) y k j=jet f y k j:=by
  obtain ⟨i,hi,hi'⟩:=hjet y k hk
  rw [jetC, ← hi, ← (hv.laplace_jet hB (iy_re y) k j).tsum_eq]
  exact tsum_eq_single i (fun l h => congrFun (hi' l h) j)
 have step:JetMatch m (∑' i,p i) (realPart (∑' i,v i)):=by
  refine limit hB hp.limit (hv.limit.clm Complex.reCLM) (fun s => ?_)
  have hs:realPart (∑ i∈s,v i) = ∑ i∈s,realPart (v i):=by ext; simp [realPart]
  change JetMatch _ _ (realPart _)
  rw [hs]
  exact sum hB hp.term (fun i => (hv.term i).re) hm s
 refine step.trans fun y k hk => .of_eq fun j => ?_
 rw [jet_realPart hB hv.decay,main _ _ hk,main _ _ (by rwa [hsymm]),jet_conj ha hf]
 ring
end JetMatch
end Interpolation
end CurveBSD.BSD.P1
end
section
open Filter
open scoped ContDiff
namespace CurveBSD.BSD.P1
namespace Interpolation
namespace CoinLaw
open MeasureTheory Real Set
variable {b:ℝ}
def phi (b x:ℝ):=exp (-b * √(1+x^2))
private lemma deriv_phi (b x:ℝ):
  HasDerivAt (phi b) (phi b x*(-b*sin (arctan x))) x:=by
 have hx:=(((hasDerivAt_id' x).pow 2).const_add 1).sqrt (show 1+x^2≠0 by positivity)
 rw [sin_arctan]
 convert! (hx.const_mul (-b)).exp using 1
 simp only [Pi.pow_apply,phi]
 ring
private lemma phi_iterated (b:ℝ) (k:ℕ):
  ∃ p:ℝ → ℝ,ContDiff ℝ ∞ p ∧
   iteratedDeriv k (phi b)=fun x => phi b x*p (arctan x):=by
 induction k with
 | zero => exact ⟨fun _ => 1,contDiff_const,by simp⟩
 | succ k ih =>
   obtain ⟨p,hp,he⟩:=ih
   obtain ⟨hd,hd'⟩:=contDiff_infty_iff_deriv.mp hp
   refine ⟨fun y => -b*sin y*p y+deriv p y*cos y^2,by fun_prop, ?_⟩
   rw [iteratedDeriv_succ,he]
   ext x
   refine ((deriv_phi b x).mul ((hd _).hasDerivAt.comp x (hasDerivAt_arctan x))).deriv.trans ?_
   dsimp
   rw [cos_arctan,div_pow,sq_sqrt (by positivity)]
   ring
abbrev base (b:ℝ) (_:Unit):=phi b
lemma base_decay (hb:0<b):HasDecay b (base b):=by
 constructor
 · intro j
   unfold base phi
   exact (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
    (fun x => show 1+x^2≠0 by positivity))).exp
 intro k
 obtain ⟨p,hp,he⟩:=phi_iterated b k
 obtain ⟨C,hC⟩:=(isCompact_Icc (a := -(π/2)) (b:=π/2)).exists_bound_of_continuousOn
  hp.continuous.continuousOn
 refine ⟨C,fun j x => ?_⟩
 rw [base,he,norm_mul,phi,norm_of_nonneg (exp_pos _).le,
  ← mul_assoc, ← exp_add]
 have hs : |x| ≤ √(1+x^2):=by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by linarith)
 refine (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr ?_)).trans
  (hC _ (Ioo_subset_Icc_self (arctan_mem_Ioo _)))
 linarith [mul_le_mul_of_nonneg_left hs hb.le]
section
variable (hb:0<b)
include hb
private lemma diff_phi (k:ℕ):Differentiable ℝ (iteratedDeriv k (phi b)):=
 ((base_decay hb).smooth ()).differentiable_iteratedDeriv k
  (by exact_mod_cast WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
private lemma norm_phi {l k:ℕ} (hl:l≤k) (x y:ℝ):
  ‖iteratedDeriv l (phi b) (x-y)‖ ≤
   decayNorm b k (base b)*exp (-b*|x|)*exp (b*|y|):=by
 rw [mul_assoc, ← exp_add]
 refine ((base_decay hb).iteratedDeriv_le hl () (x-y)).trans
  (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (decayNorm_nonneg ..))
 have ht : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
 linarith [mul_le_mul_of_nonneg_left ht hb.le]
end
variable {Ω ι:Type} [MeasurableSpace Ω] {μ:Measure Ω} {X:Ω → ℝ}
  {d:ι → ℝ} {M:ℝ → ℝ}
def average (μ:Measure Ω) (X:Ω → ℝ) (b:ℝ) (_:Unit) (x:ℝ):=
 ∫ w,phi b (x-X w) ∂μ
variable (h:CoinLaw d M μ X)
include h
lemma moments_abs (b:ℝ):Integrable (fun w => exp (b*|X w|)) μ ∧
  ∫ w,exp (b*|X w|) ∂μ≤M b+M (-b):=by
 have hs:=(h.moments b).1.add (h.moments (-b)).1
 have hbound w:exp (b*|X w|)≤exp (b*X w)+exp (-b*X w):=by
  rcases abs_choice (X w) with he|he
  · rw [he]; exact le_add_of_nonneg_right (exp_nonneg _)
  · rw [he,mul_neg,neg_mul]; exact le_add_of_nonneg_left (exp_nonneg _)
 have hi:Integrable (fun w => exp (b*|X w|)) μ:=hs.mono'
  (measurable_const.mul (continuous_abs.measurable.comp h.meas)).exp.aestronglyMeasurable
  (.of_forall fun w => by rw [norm_of_nonneg (exp_nonneg _)]; exact hbound w)
 refine ⟨hi,(integral_mono hi hs hbound).trans ?_⟩
 rw [integral_add' (h.moments _).1 (h.moments _).1]
 exact add_le_add (h.moments _).2 (h.moments _).2
variable (hb:0<b)
include hb
private lemma integrable_phi (k:ℕ) (x:ℝ):
  Integrable (fun w => iteratedDeriv k (phi b) (x-X w)) μ:=
 ((h.moments_abs b).1.const_mul _).mono'
  ((diff_phi hb k).continuous.measurable.comp (measurable_const.sub h.meas)).aestronglyMeasurable
  (.of_forall fun w => norm_phi hb le_rfl x (X w))
private lemma deriv_average (k:ℕ) (x:ℝ):
  HasDerivAt (fun t => ∫ w,iteratedDeriv k (phi b) (t-X w) ∂μ)
   (∫ w,iteratedDeriv (k+1) (phi b) (x-X w) ∂μ) x:=by
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
  (.of_forall fun t => (h.integrable_phi hb k t).1) (h.integrable_phi hb k x)
  (F':=fun t w => iteratedDeriv (k+1) (phi b) (t-X w))
  (h.integrable_phi hb (k+1) x).1 ?_
  ((h.moments_abs b).1.const_mul (decayNorm b (k+1) (base b))) ?_).2
 · exact .of_forall fun w t _ => (norm_phi hb le_rfl t (X w)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (decayNorm_nonneg ..)
     (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hb.le) (abs_nonneg _)))) (exp_nonneg _))
 · refine .of_forall fun w t _ => ?_
   rw [iteratedDeriv_succ]
   simpa using! ((diff_phi hb k) (t-X w)).hasDerivAt.comp t
    ((hasDerivAt_id' t).sub_const (X w))
lemma average_bound:
  HasDecay b (average μ X b) ∧
  ∀ k,decayNorm b k (average μ X b)≤decayNorm b k (base b)*(M b+M (-b)):=by
 obtain ⟨hi,hm⟩:=h.moments_abs b
 have he (k:ℕ) (j):iteratedDeriv k (average μ X b j) =
   fun x => ∫ w,iteratedDeriv k (phi b) (x-X w) ∂μ:=by
  induction k with
  | zero => simp only [iteratedDeriv_zero]; rfl
  | succ k ih => rw [iteratedDeriv_succ,ih]; exact funext fun x => (h.deriv_average hb k x).deriv
 refine hasDecay_and_norm_le _ (fun _ => mul_nonneg (decayNorm_nonneg ..)
  ((integral_nonneg fun _ => exp_nonneg _).trans hm)) ?_ ?_
 · exact fun j => contDiff_of_differentiable_iteratedDeriv fun k _ => by
    rw [he]
    exact fun x => (h.deriv_average hb k x).differentiableAt
 intro k l hl j x
 rw [he]
 have hbound:=norm_integral_le_of_norm_le (hi.const_mul _)
  (.of_forall fun w => norm_phi hb hl x (X w))
 rw [integral_const_mul] at hbound
 refine (mul_le_mul_of_nonneg_left hbound (exp_nonneg _)).trans ?_
 rw [← mul_assoc,mul_left_comm,neg_mul, ← exp_add,add_neg_cancel,exp_zero,mul_one]
 exact mul_le_mul_of_nonneg_left hm (decayNorm_nonneg ..)
variable [IsProbabilityMeasure μ]
def sigma (d:ι → ℝ) := √(∑' i,d i^2)
lemma average_lower (x:ℝ):
  exp (-b*|x|)*exp (-b*(1+sigma d))≤average μ X b () x:=by
 have hi:=(h.moments_abs (-b)).1
 have hj:=convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
  (.of_forall fun _ => mem_univ _) (h.integrable.abs.const_mul (-b)) hi
 rw [integral_const_mul] at hj
 rw [mul_add,exp_add, ← mul_assoc]
 have hl:=(exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.abs_le (by linarith : -b≤0))).trans hj
 refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
 rw [← integral_const_mul]
 have hp:=h.integrable_phi hb 0 x
 rw [iteratedDeriv_zero] at hp
 refine integral_mono (hi.const_mul _) hp (fun w => ?_)
 dsimp only
 rw [← exp_add, ← exp_add, ← mul_add, ← mul_add,phi]
 refine exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
 have he : √(1+(x-X w)^2)≤1 + |x-X w| := by
  rw [sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_abs (x-X w),abs_nonneg (x-X w)]⟩
 linarith [abs_sub x (X w)]
open ProbabilityTheory
lemma average_transform {z:ℂ} (hz : |z.re| < b):
  laplace (complexify (average μ X b) ()) z =
   complexMGF X μ z*laplace (complexify (base b) ()) z:=by
 let f (x:ℝ) w:=Complex.exp (z*x)*phi b (x-X w)
 have hi:Integrable (Function.uncurry f) (volume.prod μ):=by
  have hv:=integrable_exp_neg_abs (sub_pos.mpr hz)
  refine ((hv.const_mul (decayNorm b 0 (base b))).mul_prod (h.moments_abs b).1).mono'
   ?_ (.of_forall fun ⟨x,w⟩ => ?_)
  · have:=h.meas
    unfold Function.uncurry f phi
    fun_prop
  dsimp [f]
  rw [norm_mul,Complex.norm_exp,Complex.norm_real]
  have he:(z*(x:ℂ)).re ≤ |z.re| * |x| := by
   simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero, ← abs_mul]
   exact le_abs_self _
  have hp:=norm_phi hb (le_refl 0) x (X w)
  rw [iteratedDeriv_zero] at hp
  refine (mul_le_mul (exp_le_exp.mpr he) hp (norm_nonneg _) (exp_nonneg _)).trans_eq ?_
  rw [show -(b - |z.re|)*|x| = |z.re| *|x| + -b*|x| by ring,exp_add]
  ring
 have hout w : ∫ x,f x w=Complex.exp (z*X w)*laplace (complexify (base b) ()) z:=
  laplace_shift (complexify (base b) ()) (X w) z
 calc
  _ = ∫ x, ∫ w,f x w ∂μ:=by
   simp [laplace,complexify,average,f,integral_const_mul,integral_complex_ofReal]
  _=_:=by rw [integral_integral_swap hi]; simp [hout,integral_mul_const,complexMGF]
open Filter Topology
lemma average_jet {s:Finset ι} {t y:ℝ} (hs : ∀ i∈s,d i=t)
  (hy:Complex.cosh (iy y*t)=0) {k:ℕ} (hk:k<s.card):
  jet (average μ X b) y k ()=0:=by
 obtain ⟨G,hG,he⟩:=h.factor s
 have hz:=iy_ok hb y
 let F (z:ℂ):=Complex.cosh (z*t)
 have hf:AnalyticAt ℂ F (iy y):=by unfold F Complex.cosh; fun_prop
 have h₁:1≤analyticOrderAt F (iy y):=
  Order.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr hy)
 have ha:=(((h.average_bound hb).1.ofReal).laplaceAt hz ()).analyticAt
 refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp ?_ k hk
 have hg:=(hG (iy y)).mul ((base_decay hb).ofReal.laplaceAt hz ()).analyticAt
 have he':laplace (complexify (average μ X b) ()) =ᶠ[𝓝 (iy y)]
   (F^s.card)*(G*laplace (complexify (base b) ())):=by
  filter_upwards [Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hz)]
   with z hz'
  have hh : ∏ i∈s,Complex.cosh (z*d i)=F z^s.card:=by
   rw [← Finset.prod_const]
   exact Finset.prod_congr rfl fun i hi => by rw [hs i hi]
  rw [h.average_transform hb hz',congrFun he z,hh,mul_assoc]
  rfl
 rw [analyticOrderAt_congr he',analyticOrderAt_mul (hf.pow _) hg,analyticOrderAt_pow hf]
 refine le_add_right ?_
 simpa using nsmul_le_nsmul_right h₁ s.card
end CoinLaw
end Interpolation
end CurveBSD.BSD.P1
end
namespace CurveBSD.BSD.P1.Interpolation
section
structure Majorant (b:ℝ) (m:ℝ → ℕ) (q:Unit → ℝ → ℝ):Prop where
 decay:HasDecay b q
 lower (x:ℝ):Real.exp (-b * |x|)≤q () x
 vanish (y : ℝ) (hy : y ≠ 0) (k : ℕ) (hk : k < m y) : jet q y k () = 0
end
namespace Signs
open Real CoinLaw LogSparse
private def posPart (m:ℝ → ℕ) (y:ℝ):=if 0<y then m y else 0
private abbrev Index (m:ℝ → ℕ):=(y:ℝ)×Fin (posPart m y)
variable {m:ℝ → ℕ} {D δ:ℝ}
private def step (i:Index m):=(π/2)/i.1
private def w (i:Index m):=1/W i.1^2
private lemma w_pos (i:Index m):0<w i:=by unfold w; positivity
private lemma bound_y (hg : ZeroGap m δ) (i : Index m) : δ ≤ i.1 := by
 have ht:=i.2.isLt
 unfold posPart at ht
 split at ht
 · next hy => simpa [abs_of_pos hy] using hg.le i.1 (by omega) hy.ne'
 omega
private def total (D:ℝ):=kernelC*D*log (W 0)
private lemma total_pos (hD:0<D):0<total D:=
 mul_pos (mul_pos kernelC_pos hD) (log_W_pos _)
private lemma weight (hm:LogSparse m D):
  Summable (w (m:=m))∧(∑' i:Index m,w i)≤total D:=by
 have h:LogSparse (posPart m) D:=hm.mono (fun y => by unfold posPart; split <;> simp)
 have hf (y:ℝ):(∑' j,w (m:=m) ⟨y,j⟩)=(posPart m y:ℝ)/W (0-y)^2:=by
  simp [w,tsum_fintype,W,div_eq_mul_inv]
 have hs:Summable (w (m:=m)):=by
  refine (summable_sigma_of_nonneg (fun i => (w_pos i).le)).mpr
   ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa only [hf] using h.summable_kernel 0
 refine ⟨hs, ?_⟩
 rw [hs.tsum_sigma]
 simpa only [hf,total] using h.tsum_kernel 0
private lemma countable_index (hm:LogSparse m D):Countable (Index m):=
 Set.countable_univ_iff.mp ((weight hm).1.countable_support.mono fun i _ => (w_pos i).ne')
private def amp (δ:ℝ):=3*(π/2)*(1+1/δ)
private def gain (x δ:ℝ):=9*(|x|/δ+x^2)
private lemma amp_pos (hδ:0<δ):0<amp δ:=by unfold amp; positivity
private lemma gain_nonneg (x:ℝ) (hδ:0<δ):0≤gain x δ:=by unfold gain; positivity
private lemma cost (hδ:0<δ) {y:ℝ} (hy:δ≤y) (x:ℝ):
  ((π/2)/y)*W y≤amp δ ∧
  log (cosh (x/y))*W y^2≤gain x δ:=by
 unfold amp gain
 have hy':=hδ.trans_le hy
 have hn:=(W_pos y).le
 rcases le_total y 1 with hs|hs
 · have hw:W y≤3:=by rw [W,abs_of_pos hy']; linarith
   constructor
   · calc
      _≤(π/2)/δ*3:=by gcongr
      _=3*(π/2)*(1/δ):=by ring
      _≤_:=by gcongr; linarith
   · have hl:log (cosh (x/y)) ≤ |x/y| := by
      refine (log_le_iff_le_exp (cosh_pos _)).mpr ?_
      rw [← cosh_abs,cosh_eq]
      linarith [exp_le_exp.mpr (neg_le_self (abs_nonneg (x/y)))]
     rw [abs_div,abs_of_pos hy'] at hl
     calc
      _ ≤ |x|/y*3^2:=by gcongr
      _ ≤ |x|/δ*3^2:=by gcongr
      _≤_:=by linarith [sq_nonneg x]
 · have hw:W y≤3*y:=by rw [W,abs_of_pos hy']; linarith
   constructor
   · calc
      _≤(π/2)/y*(3*y):=by gcongr
      _=3*(π/2)*1:=by field_simp
      _≤_:=by gcongr; exact le_add_of_nonneg_right (by positivity)
   · have hl:=(log_le_iff_le_exp (cosh_pos _)).mpr (cosh_le_exp_half_sq (x/y))
     calc
      _≤(x/y)^2/2*(3*y)^2:=by gcongr
      _=9*(x^2/2):=by field_simp; ring
      _≤_:=by linarith [sq_nonneg x,show 0 ≤ |x|/δ by positivity]
private lemma variance (hm:LogSparse m D) (hg:ZeroGap m δ):
  Summable (fun i:Index m => step i^2) ∧
  sigma (step (m:=m))≤amp δ * √(total D):=by
 obtain ⟨hs,hb⟩:=weight hm
 have hp:=hg.pos
 have h (i:Index m):step i^2≤amp δ^2*w i:=by
  have hy:=bound_y hg i
  have:=hp.trans_le hy
  rw [w,mul_one_div,le_div_iff₀ (by positivity), ← mul_pow,step]
  exact pow_le_pow_left₀ (by positivity) (cost hp hy 0).1 _
 have ht:=(hs.mul_left _).of_nonneg_of_le (fun i => sq_nonneg _) h
 refine ⟨ht,(sqrt_le_sqrt (ht.tsum_le_tsum h (hs.mul_left _))).trans ?_⟩
 rw [tsum_mul_left,sqrt_mul (sq_nonneg _),sqrt_sq (amp_pos hp).le]
 exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb) (amp_pos hp).le
private def ceiling (D δ t:ℝ):=exp (gain (t*(π/2)) δ*total D)
private lemma coshes (hm:LogSparse m D) (hg:ZeroGap m δ) (s:Finset (Index m)) (t:ℝ):
  ∏ i∈s,cosh (t*step i)≤ceiling D δ t:=by
 obtain ⟨hs,hb⟩:=weight hm
 let x:=t*(π/2)
 have h (i:Index m):log (cosh (t*step i))≤gain x δ*w i:=by
  rw [w,mul_one_div,le_div_iff₀ (by positivity),step, ← mul_div_assoc]
  exact (cost hg.pos (bound_y hg i) x).2
 rw [ceiling, ← log_le_iff_le_exp (Finset.prod_pos fun _ _ => cosh_pos _),
  log_prod (fun _ _ => (cosh_pos _).ne')]
 refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
 rw [← Finset.mul_sum]
 exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum s (fun i _ => (w_pos i).le)).trans hb)
  (gain_nonneg _ hg.pos)
private lemma hit (hsymm : ∀ y,m (-y)=m y) {y:ℝ} (hy:y≠0):
  ∃ (s:Finset (Index m)) (t:ℝ),s.card=m y∧(∀ i∈s,step i=t) ∧
   Complex.cosh (iy y*t)=0:=by
 suffices aux : ∀ z,0<z →
   ∃ (s:Finset (Index m)) (t:ℝ),s.card=m z∧(∀ i∈s,step i=t) ∧
    Complex.cosh (iy z*t)=0 by
  rcases lt_or_gt_of_ne hy with h|h
  · simpa only [hsymm,iy_neg,neg_mul,Complex.cosh_neg] using aux (-y) (neg_pos.mpr h)
  · exact aux y h
 intro z hz
 let e:Fin (posPart m z) ↪ Index m:=
  ⟨fun j => ⟨z,j⟩,fun _ _ h => by simpa using h⟩
 refine ⟨Finset.univ.map e,(π/2)/z,by rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]; simp [posPart,hz],fun i hi => ?_, ?_⟩
 · obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hi
   rfl
 · have:(z:ℂ)≠0:=by exact_mod_cast hz.ne'
   rw [show iy z*(((π/2)/z:ℝ):ℂ)=(π:ℂ)/2*Complex.I by
     rw [iy]; push_cast; field_simp,
    Complex.cosh_mul_I,Complex.cos_pi_div_two]
private lemma build {b:ℝ} (hb:0<b) (hm:LogSparse m D) (hg:ZeroGap m δ)
  (hsymm : ∀ y,m (-y)=m y):
  ∃ q,Majorant b m q ∧ ∀ k,
   decayNorm b k q≤exp (b*(1+amp δ * √(total D))) *
    (decayNorm b k (base b)*(2*ceiling D δ b)):=by
 have:=countable_index hm
 obtain ⟨hv,hσ⟩:=variance hm hg
 obtain ⟨Ω,m',μ,hμ,X,h⟩:=exists_coinLaw hv (coshes hm hg)
 obtain ⟨hdec,hbound⟩:=h.average_bound hb
 let σ:=sigma (step (m:=m))
 refine ⟨exp (b*(1+σ))•average μ X b,
  ⟨hdec.const_smul _,fun x => ?_, ?_⟩,fun k => ?_⟩
 · have hlo:=mul_le_mul_of_nonneg_left (h.average_lower hb x)
    (exp_pos (b*(1+σ))).le
   rw [mul_left_comm, ← exp_add,neg_mul b (1+_),add_neg_cancel,exp_zero,mul_one] at hlo
   exact hlo
 · intro y hy k hk
   obtain ⟨s,t,hs,ht,hz⟩:=hit hsymm hy
   rw [jet_smul,h.average_jet hb ht hz (by rwa [hs]),mul_zero]
 · refine (hdec.norm_const_smul _ k).trans ?_
   rw [norm_of_nonneg (exp_nonneg _)]
   have hneg:ceiling D δ (-b)=ceiling D δ b:=by simp [ceiling,gain]
   refine mul_le_mul (exp_le_exp.mpr ?_) ?_ (decayNorm_nonneg ..) (exp_pos _).le
   · gcongr
   · simpa only [hneg,two_mul] using hbound k
end Signs
open Real Signs CoinLaw
section
lemma exists_majorant {b D:ℝ} (hb:0<b) (hD:0<D):
  ∃ H:ℝ,0<H ∧ ∃ C:ℕ → ℝ,(∀ k,0<C k) ∧
   ∀ {m:ℝ → ℕ} {δ:ℝ},LogSparse m D → ZeroGap m δ → (∀ y,m (-y)=m y) →
    ∃ q,Majorant b m q ∧ ∀ k,decayNorm b k q≤C k*exp (H/δ):=by
 let T:=total D
 let x:=b*(π/2)
 let c:=3*(π/2) * √T
 have hT:=total_pos hD
 have hx:0<x:=by unfold x; positivity
 have hc:0<c:=by unfold c T; positivity
 let H:=b*c+9*x*T
 let B:=b*(1+c)+9*x^2*T
 refine ⟨H,by unfold H T; positivity,
  fun k => 1+decayNorm b k (base b)*2*exp B,fun k => ?_, ?_⟩
 · have:=decayNorm_nonneg b k (base b)
   positivity
 intro m δ hm hg hsymm
 obtain ⟨q,hq,h⟩:=build hb hm hg hsymm
 have he:exp (b*(1+amp δ * √T))*ceiling D δ b=exp B*exp (H/δ):=by
  rw [ceiling,gain,abs_of_pos hx, ← exp_add, ← exp_add]
  congr 1
  unfold H B T c x amp
  ring
 refine ⟨q,hq,fun k => (h k).trans ?_⟩
 rw [← mul_assoc (decayNorm ..),mul_left_comm,he, ← mul_assoc (_*2)]
 exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le
variable {J:Type*} {v:J → ℝ → ℂ} {m:ℝ → ℕ} {b:ℝ} {q:Unit → ℝ → ℝ}
def majorize (N:ℝ) (q:Unit → ℝ → ℝ) (v:J → ℝ → ℂ):J → ℝ → ℝ:=
 realPart v+N•(fun _ => q ())
lemma Majorant.majorize_spec (h:Majorant b m q) (hb:0<b) (hv:HasDecay b v)
  {N:ℝ} (hNv:decayNorm b 0 v≤N):
  0 ≤ majorize N q v ∧
  HasDecay b (majorize N q v) ∧
  JetMatch m (majorize N q v) (realPart v) ∧
  ∀ k,decayNorm b k (majorize N q v)≤decayNorm b k v+N*decayNorm b k q:=by
 have hN:=(decayNorm_nonneg ..).trans hNv
 have hd:=h.decay.reindex (fun _:J => ())
 have hu:=hd.const_smul N
 refine ⟨fun j x => ?_,hv.re.add hu, ?_,fun k => ?_⟩
 · have h₁:=((Complex.abs_re_le_norm (v j x)).trans (hv.apply_le j x)).trans
    (mul_le_mul hNv (h.lower x) (exp_pos _).le hN)
   exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans h₁)
 · have hj:JetMatch m (fun _:J => q ()) 0:=by
    intro y k hk
    constructor
    · intro hy j
      rw [jet_zero]
      exact h.vanish y hy k hk
    · intro i j
      rw [jet_zero,jet_zero]
      exact (sub_self (jet q y k ())).trans (sub_self _).symm
   have hj':=hj.smul N
   rw [smul_zero] at hj'
   simpa only [majorize,add_zero] using JetMatch.refl.add hj' hb hv.re hv.re hu .zero
 · refine (hv.re.norm_add hu k).trans ?_
   refine add_le_add (hv.norm_re k) ((hd.norm_const_smul _ k).trans ?_)
   rw [Real.norm_of_nonneg hN]
   exact mul_le_mul_of_nonneg_left (h.decay.norm_reindex _ k) hN
end
end CurveBSD.BSD.P1.Interpolation
section
open Filter
namespace CurveBSD.BSD.P1
open Real
def stepCost (k:ℕ) (r:ℝ):ℝ:=
 max 1 |r| ^ k*(∑ i∈Finset.range (k+1),trStep.bound i)
lemma stepCost_nonneg (k : ℕ) (r : ℝ) : 0 ≤ stepCost k r :=
 mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (trStep.bound_pos _).le)
variable {J:Type*}
lemma decay_trStep (a b:ℝ):
  HasDecay 0 (fun _:J => trStep a b) ∧
  ∀ k, decayNorm 0 k (fun _ : J => trStep a b) ≤ stepCost k (b-a)⁻¹ := by
 refine hasDecay_and_norm_le _ (fun k => stepCost_nonneg ..)
  (fun _ => trStep.contDiff a b) (fun k l hl _ x => ?_)
 rw [zero_mul,exp_zero,one_mul,Real.norm_eq_abs]
 refine (trStep.deriv_le' a b l x).trans ?_
 refine mul_le_mul ?_ ?_ (trStep.bound_pos _).le (by positivity)
 · exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) l).trans
    (pow_le_pow_right₀ (le_max_left ..) hl)
 · exact Finset.single_le_sum (f:=trStep.bound)
    (fun _ _ => (trStep.bound_pos _).le) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hl))
def plateauCost (k:ℕ) (r s:ℝ):ℝ:=
 2^k*stepCost k r*stepCost k s
lemma plateauCost_nonneg (k:ℕ) (r s:ℝ):0≤plateauCost k r s:=
 mul_nonneg (mul_nonneg (by positivity) (stepCost_nonneg ..)) (stepCost_nonneg ..)
lemma decay_trPlateau (a b c d:ℝ):
  HasDecay 0 (fun _:J => trPlateau a b c d) ∧
  ∀ k,decayNorm 0 k (fun _:J => trPlateau a b c d) ≤
   plateauCost k (b-a)⁻¹ (d-c)⁻¹:=by
 obtain ⟨h,h'⟩:=decay_trStep (J:=J) a b
 obtain ⟨g,g'⟩:=decay_trStep (J:=J) (-d) (-c)
 rw [show -c - -d=d-c by ring] at g'
 constructor
 · have:=h.mul g.reflect
   rw [add_zero] at this
   exact this
 intro k
 have:=h.norm_mul g.reflect k
 rw [add_zero] at this
 exact this.trans (mul_le_mul (mul_le_mul_of_nonneg_left (h' k) (by positivity))
  ((g.norm_reflect k).trans (g' k)) (decayNorm_nonneg ..)
  (mul_nonneg (by positivity) (stepCost_nonneg ..)))
def cutoff (T:ℝ):ℝ → ℝ:=
 trPlateau (-(T+1)) (-T) T (T+1)
namespace cutoff
variable (T x:ℝ)
lemma nonneg:0≤cutoff T x:=trPlateau.nonneg ..
lemma le_one:cutoff T x≤1:=trPlateau.le_one ..
@[simp] lemma neg:cutoff T (-x)=cutoff T x:=by
 simpa only [neg_neg] using! trPlateau.flip (-(T+1)) (-T) T (T+1) x
variable {T x}
lemma one (h : |x| ≤ T):cutoff T x=1:=
 trPlateau.one (by linarith) (by linarith) (abs_le.mp h)
lemma support (h:cutoff T x≠0) : |x| < T+1:=
 abs_lt.mpr (trPlateau.support_subset h)
lemma decay (T:ℝ):HasDecay 0 (fun _:J => cutoff T):=
 (decay_trPlateau ..).1
lemma norm_le (T:ℝ) (k:ℕ):
  decayNorm 0 k (fun _:J => cutoff T)≤plateauCost k 1 1:=by
 simpa only [show -T - -(T+1)=1 by ring,show T+1-T=1 by ring,inv_one] using!
  (decay_trPlateau (J:=J) (-(T+1)) (-T) T (T+1)).2 k
end cutoff
def cutCost (k:ℕ):ℝ:=1+2^k*plateauCost k 1 1
lemma cutCost_pos (k:ℕ):0<cutCost k:= add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (plateauCost_nonneg ..))

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def cutSignal (f:J → ℝ → E) (T:ℝ) (j:J) (x:ℝ):E:=
 cutoff T x•f j x
namespace HasDecay
variable {a b:ℝ} {f:J → ℝ → E}
lemma cut (hf:HasDecay a f) (T:ℝ):HasDecay a (cutSignal f T):=by
 simpa only [zero_add] using! (cutoff.decay T).smul hf
private lemma norm_cut' (hf:HasDecay a f) (T:ℝ) (k:ℕ):
  decayNorm a k (cutSignal f T) ≤
   2^k*plateauCost k 1 1*decayNorm a k f:=by
 have:=(cutoff.decay T).norm_smul hf k
 rw [zero_add] at this
 exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
  (cutoff.norm_le T k) (by positivity)) (decayNorm_nonneg ..))
lemma norm_tail (hf:HasDecay a f) (h:b≤a) (T:ℝ) (k:ℕ):
  decayNorm b k (f-cutSignal f T) ≤
   Real.exp ((b-a)*T)*(cutCost k*decayNorm a k f):=by
 refine ((hf.sub (hf.cut T)).norm_weight (exp_nonneg ((b-a)*T)) ?_ k).trans ?_
 · intro j x hx
   apply exp_le_exp.mpr
   refine mul_le_mul_of_nonpos_left ?_ (sub_nonpos.mpr h)
   by_contra! he
   exact hx (by simp [cutSignal,cutoff.one he.le])
 · refine mul_le_mul_of_nonneg_left ((hf.norm_sub (hf.cut T) k).trans ?_) (exp_nonneg _)
   rw [cutCost,add_mul,one_mul]
   exact add_le_add le_rfl (hf.norm_cut' T k)
open Filter Topology
lemma tendsto_tail (hf:HasDecay a f) (h:b<a) (k:ℕ):
  Tendsto (fun T => decayNorm b k (f-cutSignal f T)) atTop (𝓝 0):=by
 refine squeeze_zero (fun T => decayNorm_nonneg ..) (fun T => hf.norm_tail h.le T k) ?_
 have he:=tendsto_exp_atBot.comp
  (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr h))
 simpa only [zero_mul] using! he.mul_const (cutCost k*decayNorm a k f)
end HasDecay
end CurveBSD.BSD.P1
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory
namespace BSD.P2.Tape
open H SharedCat
variable {A:Arith}
def Passes (T:Tape A) (F:Level) {X:A.C} (f:TimeAxis → Cut X) {w:ℝ}
  (Y:Cut (T.obj w ⊗ X)):Prop:=
 ∀ ε>0, ∃ δ>0, ∀ z {p:Profile},p.Basic → p.AtLevel F → p.Within F z δ →
  dirDist Y (cylL (T.kernel w p) X⊔cylR _ (f z))≤p.mu*ε
variable (T:Tape A)
structure Photograph {X:A.C} (f:TimeAxis → Cut X):Prop where
 scale (z):Rational (f z)∧cutDeg (f z)=z.R*cutDeg (f 1)
 resolve : ∀ ε>0, ∃ (w:ℝ) (p:Profile) (Y:Cut (T.obj w ⊗ X)),
  0≤p∧0<p.mu∧p.mu≤w∧Clear Y ∧ ∀ z,
   let k:=cylL (T.kernel w (p.right z)) X
   dist (k⊔cylR _ (f z)) (k⊔Y)≤p.mu*ε
structure Orbit (F:Level) {X:A.C} (s:Cut X) (f:TimeAxis → Cut X):Prop where
 one:f 1=s
 factors:Function.FactorsThrough f F.resTime
 core_family:f∈closure {g | T.Photograph g}
open scoped Classical
def Core (F:Level) {X:A.C} (s:Cut X):Prop:=
 ∃ f,T.Orbit F s f
def tr (z:TimeAxis) {X:A.C} (s:Cut X):Cut X:=
 Classical.epsilon (fun f => ∃ F,T.Orbit F s f) z
def Γ (w:ℝ) {X:A.C} (s:Cut X):Cut (T.obj w ⊗ X):=
 sSup {Y | ∃ F f,T.Orbit F s f∧T.Passes F f Y}
def diag (a b:ℝ) (p:Profile):Cut (T.obj a ⊗ T.obj b):=
 T.Γ a (T.kernel b p)
variable (F:Level)
structure Translation (X:A.C):Prop where
 continuous {s:Cut X} {f}:T.Orbit F s f → Continuous f
 move {s:Cut X} {f}:T.Orbit F s f → ∀ z,T.Orbit F (f z) (fun u => f (z*u))
 isometry {s t:Cut X} {f g}:T.Orbit F s f → T.Orbit F t g → ∀ z,dist (f z) (g z)=dist s t
 degree {s:Cut X} {f}:T.Orbit F s f → Rational s →
  ∀ z,Rational (f z)∧cutDeg (f z)=z.R*cutDeg s
 clear {s:Cut X}:Clear s → T.Orbit F s (fun _ => s)
 inf {s t:Cut X} {f g}:T.Orbit F s f → T.Orbit F t g → T.Orbit F (s⊓t) (fun z => f z⊓g z)
 sup {s t:Cut X} {f g}:T.Orbit F s f → T.Orbit F t g → T.Orbit F (s⊔t) (fun z => f z⊔g z)
 tensor {Y:A.C} [Neutral Y] {s:Cut X} {t:Cut Y} {f g}:
  T.Orbit F s f → T.Orbit F t g → T.Orbit F ((BSD.P2.H.tensorCut s t)) (fun z => (BSD.P2.H.tensorCut (f z) (g z)))
 push {Y:A.C} [Neutral Y] (u:X ⟶ Y) {s f}:
  T.Orbit F s f → T.Orbit F (pushCut u s) (fun z => pushCut u (f z))
 pull {Y:A.C} [Neutral Y] (u:Y ⟶ X) {s f}:
  T.Orbit F s f → T.Orbit F (pullCut u s) (fun z => pullCut u (f z))
 uncyl {Y:A.C} [Neutral Y] {s:Cut X} {f:TimeAxis → Cut X}:
  T.Orbit F (cylR Y s) (fun z => cylR Y (f z)) → 0 < P2.H.mass Y → T.Orbit F s f
 optimize {s t:Cut X} {f g}:T.Orbit F s f → T.Orbit F t g → Rational s → s≤t → ∀ r,
  (∀ z,betweenH (f z) (g z) (z.R*r)=z.R*betweenH s t r) ∧
  T.Orbit F (betweenGE s t r) (fun z => betweenGE (f z) (g z) (z.R*r)) ∧
  T.Orbit F (betweenGT s t r) (fun z => betweenGT (f z) (g z) (z.R*r))
structure Translations:Prop where
 translation (X:A.C) [Neutral X]:T.Translation F X
 kernel (w:ℝ) {p:Profile}:0≤p → p.AtLevel F →
  T.Orbit F (T.kernel w p) (fun z => T.kernel w (p.right z))
structure Sections (X:A.C):Prop where
 clear {s:Cut X} {f}:T.Orbit F s f → ∀ w,Clear (T.Γ w s)
 size {s:Cut X} {f}:T.Orbit F s f → ∀ w,size (T.Γ w s)=Hcut s w
 passes_iff {s:Cut X} {f}:T.Orbit F s f →
  ∀ {w} {Y:Cut (T.obj w ⊗ X)},T.Passes F f Y ↔ Y≤T.Γ w s
 prior_size {s:Cut X} {f}:T.Orbit F s f →
  ∀ w {m:Profile},m.Basic →
   SharedCat.size (T.Γ w s⊓cylL (T.kernel w m) X)=Hcut s (w-m.mu)
 prior_leak {s:Cut X} {f}:T.Orbit F s f →
  ∀ ε>0, ∃ δ>0, ∀ w z {m p:Profile},
   m.Basic → m.AtLevel F → p.Basic → p.AtLevel F → p.Within F z δ →
   dirDist (T.Γ w s⊓cylL (T.kernel w m) X)
    (cylL (T.kernel w (m+p)) X⊔cylR _ (f z))≤p.mu*ε
 of_clear {s:Cut X}:Clear s → ∀ w,T.Γ w s=cylR _ s
 inf {s t:Cut X} {f g}:T.Orbit F s f → T.Orbit F t g →
  ∀ w,T.Γ w (s⊓t)=T.Γ w s⊓T.Γ w t
 cyl {s:Cut X} {f}:T.Orbit F s f → ∀ w (Y:A.C) [Neutral Y],
  T.Γ w (cylL s Y)=pushCut (α_ _ _ _).hom (cylL (T.Γ w s) Y)
 pull {Y:A.C} [Neutral Y] (u:Y ⟶ X) {s f}:T.Orbit F s f →
  ∀ w,T.Γ w (pullCut u s)=pullCut (_ ◁ u) (T.Γ w s)
 pull_tape {s:Cut X} {f}:T.Orbit F s f → ∀ {w v} (u:T.obj w ⟶ T.obj v),
  (∀ {p:Profile},p.Basic → p.AtLevel F → pullCut u (T.kernel v p)=T.kernel w p) →
  pullCut (u ▷ X) (T.Γ v s)=T.Γ w s
structure Diagonal (p:Profile):Prop where
 Hcut_zero (b:ℝ):Hcut (T.kernel b p) p.nu=0
 transpose (a b:ℝ):pushCut (β_ _ _).hom (T.diag a b p)=T.diag b a p.transpose
 prior_rect {m n f g:Profile}:
  m.Basic → n.Basic → f.Basic → g.Basic →
  p.TestPair f g →
  ∀ a b,T.diag a b p⊓((BSD.P2.H.tensorCut (T.kernel a m) (T.kernel b n)))≤T.rect a b (m+f) (n+g)
 generation {a b} {Y:Cut (T.obj a ⊗ T.obj b)}:
  (∀ f g:Profile,f.AtLevel F → g.AtLevel F → f.IsPacket → g.IsPacket →
   p.StrictPair f g → Y≤T.rect a b f g) →
  Y≤T.diag a b p
 prior_size {m n:Profile}:m.Basic → n.Basic →
  ∀ a b,size (T.diag a b p⊓((BSD.P2.H.tensorCut (T.kernel a m) (T.kernel b n)))) =
   size (T.diag (a-m.mu) (b-n.mu) p)
 compare {q:Profile}:q.Lsc → q.AtLevel F → q.StrictlyInside p →
  ∃ δ>0, ∀ {f:Profile},f.Lsc → f.AtLevel F → f.Within F 1 δ → ∀ a b,
   T.diag a b p≤T.rect a b f q ∧
   ∀ Y:Cut (T.obj a ⊗ T.obj b),Rational Y → Y≤T.rect a b f p →
    cutDeg Y+f.nu*dirDist Y (T.diag a b q)≤cutDeg (Y⊓T.diag a b q)
end BSD.P2.Tape
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Bundles.Degree
open BSD.SharedCat MeasureTheory Filter Set Topology
variable {X Y:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 (D:Degree X) (E:Degree Y)
section Split
variable [CompleteSpace X] [CompleteSpace Y]
lemma conv_le_split (a b:ℝ):
  D.conv E (a+b)≤D.call a*size (⊤:Y)+size (⊤:X)*E.call b:=by
 rw [mul_comm _ (size _), ← E.law_univ, ← smul_eq_mul, ← integral_const,
  ← E.integral_call, ← integral_const_mul,
  ← integral_add (integrable_const _) ((E.integrable_call _).const_mul _)]
 refine integral_mono (D.conv_integrable E _) ((integrable_const _).add
  ((E.integrable_call _).const_mul _)) fun t ↦ ?_
 dsimp only
 rcases le_total t b with h | h
 · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
   exact D.call_anti (by linarith)
 · rw [max_eq_left (sub_nonneg.mpr h)]
   linarith only [D.call_sub_le (show a+b-t≤a by linarith)]
end Split
variable {ι:Type*} {l:Filter ι}
private lemma halfLine {f:ι → ℝ → ℝ} {g:ℝ → ℝ}
  (anti : ∀ᶠ i in l,Antitone (f i)∧(∀ t,0≤f i t))
  (lim : ∀ t,Tendsto (fun i ↦ f i t) l (𝓝 (g t)))
  (cont:Continuous g) (high:Tendsto g atTop (𝓝 0))
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ i in l, ∀ t,0≤t → |f i t-g t| ≤ ε:=by
 obtain ⟨b,hb⟩:=eventually_atTop.1 (Metric.tendsto_nhds.mp high (ε/3) (by positivity))
 have late (t:ℝ) : ∀ᶠ i in l, -(ε/3)<f i t-g t∧f i t-g t<ε/3:=by
  simpa only [Real.dist_eq,abs_lt] using Metric.tendsto_nhds.mp (lim t) (ε/3) (by positivity)
 have compact : ∀ᶠ i in l, ∀ t∈Icc 0 b, |f i t-g t| ≤ ε:=by
  refine isCompact_Icc.induction_on (p:=fun J ↦ ∀ᶠ i in l, ∀ t∈J, |f i t-g t| ≤ ε)
   (by simp) (fun _ _ h k ↦ k.mono fun _ hi _ ht ↦ hi _ (h ht))
   (fun _ _ h k ↦ (h.and k).mono fun _ hi t ht ↦ Or.elim ht (hi.1 t) (hi.2 t)) ?_
  intro t _
  obtain ⟨c,d,⟨hc,hd⟩,h⟩:=mem_nhds_iff_exists_Ioo_subset.mp
   (Metric.tendsto_nhds.mp (cont.tendsto t) (ε/3) (by positivity))
  obtain ⟨u,hcu,hut⟩:=exists_between hc
  obtain ⟨v,htv,hvd⟩:=exists_between hd
  have uv:=(hut.trans htv).le
  have small (s) (hs:s∈Icc u v) : -(ε/3)<g s-g t∧g s-g t<ε/3:=
   abs_lt.mp (h ⟨hcu.trans_le hs.1,hs.2.trans_lt hvd⟩)
  refine ⟨Icc u v,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hut htv), ?_⟩
  filter_upwards [late u,late v,anti] with i hu hv hi s hs
  exact abs_le.mpr ⟨by linarith only [hi.1 hs.2,(small _ hs).2,hv.1,(small v ⟨uv,le_rfl⟩).1],
   by linarith only [hi.1 hs.1,(small _ hs).1,hu.2,(small u ⟨le_rfl,uv⟩).2]⟩
 simp only [Real.dist_eq,sub_zero,abs_lt] at hb
 filter_upwards [compact,late b,anti] with i h k hi t ht
 rcases le_total t b with htb | hbt
 · exact h t ⟨ht,htb⟩
 · exact abs_le.mpr ⟨by linarith only [hi.2 t,(hb t hbt).2,hε],
    by linarith only [k.2,hi.1 hbt,(hb t hbt).1,(hb b le_rfl).2]⟩
variable {X' Y':ι → Type*}
 [∀ i,Lattice (X' i)] [∀ i,BoundedOrder (X' i)] [∀ i,MetricSpace (X' i)]
 [∀ i,LengthLattice (X' i)]
 [∀ i,Lattice (Y' i)] [∀ i,BoundedOrder (Y' i)] [∀ i,MetricSpace (Y' i)]
 [∀ i,LengthLattice (Y' i)]
structure CallLimit (l:Filter ι) (α:ι → ℝ) (Ds : ∀ i,Degree (X' i)) (D:Degree X):Prop where
 nonneg : ∀ᶠ i in l,0≤α i
 mass:Tendsto (fun i ↦ α i*size (⊤:X' i)) l (𝓝 (size (⊤:X)))
 deg:Tendsto (fun i ↦ α i*(Ds i).val ⊤) l (𝓝 (D.val ⊤))
 call (s:ℝ):Tendsto (fun i ↦ α i*(Ds i).call s) l (𝓝 (D.call s))
namespace CallLimit
variable {D E}
 {α β:ι → ℝ} {Ds : ∀ i,Degree (X' i)} {Es : ∀ i,Degree (Y' i)}
 (h:CallLimit l α Ds D)
include h
lemma puts (s:ℝ):Tendsto (fun i ↦ α i*(Ds i).put s) l (𝓝 (D.put s)):=
 ((h.call s).sub (h.deg.sub (h.mass.const_mul s))).congr (fun _ ↦ by unfold put; ring)
variable [CompleteSpace X]
lemma uniform {ε:ℝ} (hε:0<ε):
  ∀ᶠ i in l, ∀ t, |α i*(Ds i).call t-D.call t -
   (α i*size (⊤:X' i)-size (⊤:X))*max (-t) 0| ≤ ε:=by
 have c:=halfLine (f:=fun i t ↦ α i*(Ds i).call t)
  (h.nonneg.mono fun i hi ↦
   ⟨fun _ _ le ↦ mul_le_mul_of_nonneg_left ((Ds i).call_anti le) hi,
    fun _ ↦ mul_nonneg hi (call_nonneg _ _)⟩)
  h.call D.call_lipschitz.continuous D.lim_call hε
 have cont:Continuous D.put:=
  D.call_lipschitz.continuous.sub (continuous_const.sub (continuous_id.mul continuous_const))
 have p:=halfLine (f:=fun i t ↦ α i*(Ds i).put (-t)) (g:=fun t ↦ D.put (-t))
  (h.nonneg.mono fun i hi ↦
   ⟨fun _ _ le ↦ mul_le_mul_of_nonneg_left ((Ds i).put_mono (neg_le_neg le)) hi,
    fun _ ↦ mul_nonneg hi (put_nonneg _ _)⟩)
  (fun t ↦ h.puts _) (cont.comp continuous_neg) (D.lim_put.comp tendsto_neg_atTop_atBot)
  (half_pos hε)
 filter_upwards [c,p,Metric.tendsto_nhds.mp h.deg _ (half_pos hε)] with i hc hp hd t
 rcases le_total 0 t with ht|ht
 · simpa [max_eq_right (neg_nonpos.mpr ht)] using hc t ht
 rw [max_eq_left (neg_nonneg.mpr ht)]
 specialize hp (-t) (neg_nonneg.mpr ht)
 rw [neg_neg,put,put,abs_le] at hp
 rw [Real.dist_eq,abs_lt] at hd
 rw [abs_le]
 constructor <;> linarith only [hp,hd]
variable [∀ i,CompleteSpace (X' i)] [∀ i,CompleteSpace (Y' i)]
private lemma diff (k:CallLimit l β Es E) (s:ℝ):
  Tendsto (fun i ↦ β i*(α i*(Ds i).conv (Es i) s-D.conv (Es i) s)) l (𝓝 0):=by
 let δ i:=α i*size (⊤:X' i)-size (⊤:X)
 let I i:=α i*(Ds i).conv (Es i) s-D.conv (Es i) s-δ i*(Es i).call s
 have aux:Tendsto (fun i ↦ β i*I i) l (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩:=exists_gt (size (⊤:Y))
  have hη:=div_pos hε ((size_nonneg _).trans_lt hM)
  filter_upwards [h.uniform hη,k.mass.eventually (gt_mem_nhds hM),k.nonneg] with i hu hm hb
  have bound : ‖I i‖ ≤ ε/M*size (⊤:Y' i):=by
   unfold I
   rw [conv,conv, ← integral_call, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub' (((Ds i).conv_integrable _ _).const_mul _) (D.conv_integrable _ _),
    ← integral_sub' ((((Ds i).conv_integrable _ _).const_mul _).sub (D.conv_integrable _ _))
     (((Es i).integrable_call _).const_mul _), ← (Es i).law_univ]
   apply norm_integral_le_of_norm_le_const
   exact Eventually.of_forall fun t ↦ by simpa [δ] using hu (s-t)
  rw [dist_zero_right,norm_mul,Real.norm_of_nonneg hb]
  apply (mul_le_mul_of_nonneg_left bound hb).trans_lt
  rw [mul_left_comm]
  exact (mul_lt_mul_of_pos_left hm hη).trans_eq
   (div_mul_cancel₀ _ ((size_nonneg _).trans_lt hM).ne')
 have a:Tendsto δ l (𝓝 0):=by simpa using h.mass.sub_const (size (⊤:X))
 have b:=aux.add (a.mul (k.call s))
 rw [zero_mul,add_zero] at b
 exact b.congr fun i ↦ by dsimp [I]; ring
omit h [CompleteSpace X] in
lemma const (l:Filter ι) (D:Degree X):CallLimit l (fun _ ↦ 1) (fun _ ↦ D) D where
 nonneg := .of_forall (fun _ ↦ zero_le_one)
 mass:=by simpa using tendsto_const_nhds (x:=size (⊤:X)) (f:=l)
 deg:=by simpa using tendsto_const_nhds (x:=D.val ⊤) (f:=l)
 call s:=by simpa using tendsto_const_nhds (x:=D.call s) (f:=l)
lemma conv [CompleteSpace Y] (k:CallLimit l β Es E) (s:ℝ):
  Tendsto (fun i ↦ α i*β i*(Ds i).conv (Es i) s) l (𝓝 (D.conv E s)):=by
 have r:=((h.diff k s).add (k.diff (const l D) s)).add_const (D.conv E s)
 rw [zero_add,zero_add] at r
 refine r.congr fun i ↦ ?_
 rw [D.conv_comm E,D.conv_comm (Es i)]
 ring
end CallLimit
end CurveBSD.BSD.H.Bundles.Degree
end
section
universe u
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace DenseTest
open scoped NNReal
variable {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
  (D:Degree L)
def Near (p:ℕ → Tilt L) (q:Tilt L):Prop:=
 ∀ ε>(0:ℝ), ∀ᶠ n in atTop, ∀ x, |(p n).score x-q.score x| ≤ ε
variable {p p':ℕ → Tilt L} {q q':Tilt L}
lemma nil:Near (L:=L) (fun _ ↦ []) []:=
 fun _ h ↦ .of_forall (fun _ _ ↦ by simpa using h.le)
lemma Near.append (h:Near p q) (h':Near p' q'):
  Near (fun n ↦ p n ++ p' n) (q ++ q'):=by
 intro ε he
 filter_upwards [h _ (half_pos he),h' _ (half_pos he)] with n h₁ h₂ x
 rw [Tilt.score_append,Tilt.score_append,add_sub_add_comm]
 exact (abs_add_le ..).trans ((add_le_add (h₁ x) (h₂ x)).trans_eq (add_halves _))
lemma singleton (w:ℝ≥0) {a:ℕ → L} {b:L} (h:Tendsto a atTop (𝓝 b)):
  Near (fun n ↦ [(a n,w)]) [(b,w)]:=by
 have t:Tendsto (fun n ↦ (w:ℝ)*dist (a n) b) atTop (𝓝 0):=by
  simpa using (h.dist (tendsto_const_nhds (x:=b))).const_mul (w:ℝ)
 intro ε he
 filter_upwards [t.eventually (ge_mem_nhds he)] with n hn x
 simp only [Tilt.score_cons,Tilt.score_nil,add_zero, ← mul_sub,abs_mul,
  abs_of_nonneg w.coe_nonneg]
 apply le_trans _ hn
 apply mul_le_mul_of_nonneg_left _ w.coe_nonneg
 apply (dist_size_le ..).trans
 simpa using (LengthLattice.lip_inf_left x).dist_le_mul (a n) b
lemma near_via {A:Type*} (w:Tilt A) {f:ℕ → A → L} {g:A → L}
  (h : ∀ a,Tendsto (fun n ↦ f n a) atTop (𝓝 (g a))):
  Near (fun n ↦ w.via (f n)) (w.via g):=by
 induction w with
 | nil => exact nil
 | cons i _ ih => exact (singleton i.2 (h i.1)).append ih
private lemma call_le (q q':Tilt L) (s ε:ℝ)
  (h : ∀ x,q.score x-q'.score x≤ε):
  (D.tilt q).call s≤(D.tilt q').call s+ε:=by
 refine Degree.call_le fun x hx ↦ ?_
 have hr:=(Degree.tilt_rat ..).mp hx
 have k:=Degree.le_call (hr.tilt q') s
 rw [D.tilt_val _ hr]
 rw [D.tilt_val _ hr] at k
 linarith only [k,h x]
lemma Near.call (h:Near p q) (s:ℝ):
  Tendsto (fun n ↦ (D.tilt (p n)).call s) atTop (𝓝 ((D.tilt q).call s)):=by
 refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
 filter_upwards [h _ (half_pos he)] with n hn
 have h₁:=call_le D (p n) q s _ (fun x ↦ le_of_abs_le (hn x))
 have h₂:=call_le D q (p n) s (ε/2) (fun x ↦ by
  linarith only [(abs_le.mp (hn x)).1])
 exact abs_lt.mpr ⟨by linarith only [h₂,he],by linarith only [h₁,he]⟩
lemma Near.limit (h:Near p q):
  Degree.CallLimit atTop (fun _ ↦ 1) (fun n ↦ D.tilt (p n)) (D.tilt q) where
 nonneg := .of_forall (fun _ ↦ zero_le_one)
 mass:=tendsto_const_nhds.congr (fun _ ↦ (one_mul _).symm)
 deg:=by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [h _ (half_pos he)] with n hn
  rw [one_mul,D.tilt_val _ D.rat_top,D.tilt_val _ D.rat_top,dist_add_left]
  exact (hn _).trans_lt (half_lt_self he)
 call s:=(h.call D s).congr (fun _ ↦ (one_mul _).symm)
variable {M:Type*} [Lattice M] [BoundedOrder M] [MetricSpace M] [LengthLattice M]
  {N:Type*} [Lattice N] [BoundedOrder N] [MetricSpace N] [LengthLattice N]
  (E:Degree M) (S:Degree N)
  {l:L → N} {r:M → N}
lemma continuous_left (ops:FrameOps l r):Continuous l:=by
 apply LipschitzWith.continuous (K:=⟨size (⊤:M),size_nonneg _⟩)
 refine lipschitzWith_iff_dist_le_mul.mpr (fun x y ↦ ?_)
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq, ← ops.l_sup, ← ops.l_inf,
   ops.size_l,ops.size_l, ← sub_mul,mul_comm]
 exact le_rfl
private lemma near_twice {A B:Type*} (w:Tilt A) {f:ℕ → A → B} {k:B → L} {g:A → L}
  (h : ∀ a,Tendsto (fun n ↦ k (f n a)) atTop (𝓝 (g a))):
  Near (fun n ↦ (w.via (f n)).via k) (w.via g):=by
 simp only [Tilt.via_via]
 exact near_via w h
private lemma approx {A:Type*} {f:A → L} (hf:DenseRange f) (p:Tilt L)
  {l:L → N} (hl:Continuous l):
  ∃ p':ℕ → Tilt A,Near (fun n ↦ (p' n).via f) p ∧
   Near (fun n ↦ ((p' n).via f).via l) (p.via l):=by
 have seqs (x:L) : ∃ h:ℕ → A,Tendsto (fun n ↦ f (h n)) atTop (𝓝 x):=by
  obtain ⟨u,hu,t⟩:=mem_closure_iff_seq_limit.mp (hf x)
  choose h e using hu
  exact ⟨h,t.congr fun n ↦ (e n).symm⟩
 choose h t using seqs
 refine ⟨fun n ↦ p.via (fun x ↦ h x n), ?_, ?_⟩
 · simpa only [Tilt.via_id] using
    (near_twice p (f:=fun n x ↦ h x n) (k:=f) (g:=id) t)
 · simp only [Tilt.via_via]
   exact near_via p (fun x ↦ (hl.tendsto x).comp (t x))
lemma upper [CompleteSpace L] [CompleteSpace M] (ops:FrameOps l r)
  {A B:Type*} {f:A → L} {g:B → M}
  (hf:DenseRange f) (hg:DenseRange g)
  (h : ∀ (p:Tilt A) (q:Tilt B) (s:ℝ),
   (S.tilt ((p.via f).via l ++ (q.via g).via r)).call s ≤
    (D.tilt (p.via f)).conv (E.tilt (q.via g)) s)
  (p:Tilt L) (q:Tilt M) (s:ℝ):
  (S.tilt (p.via l ++ q.via r)).call s≤(D.tilt p).conv (E.tilt q) s:=by
 obtain ⟨p',a,a'⟩:=approx hf p (continuous_left ops)
 obtain ⟨q',b,b'⟩:=approx hg q (continuous_left ops.swap)
 refine le_of_tendsto_of_tendsto' ((a'.append b').call S s)
  ((a.limit D).conv (b.limit E) s) (fun n ↦ ?_)
 rw [one_mul,one_mul]
 exact h (p' n) (q' n) s
end DenseTest
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits
namespace BSD.H.Bundles
namespace Envelope
open SharedCat
open SharedCat.FM
variable {G:Type*} [Category* G] [Abelian G]
variable {X Y Z W:G}
def pair (A:Subobject X) (B:Subobject Y):Subobject (X ⊞ Y):=
 A.pull biprod.fst⊓B.pull biprod.snd
variable (A:Subobject X) (B:Subobject Y) (S:Subobject (X ⊞ Y))
lemma pair_eq_sup:
  pair A B=A.push biprod.inl⊔B.push biprod.inr:=by
 rw [FM.ext_iff]
 intro x
 simp only [pair,mem_inf,mem_pull,mem_sup,mem_push]
 constructor
 · rintro ⟨h,k⟩
   exact ⟨_,⟨_,h,rfl⟩,_,⟨_,k,rfl⟩,biPair_eta x⟩
 · rintro ⟨_,⟨_,h,rfl⟩,_,⟨_,k,rfl⟩,rfl⟩
   simp [h,k]
lemma pair_bot_left:
  pair (⊥:Subobject X) B=B.push biprod.inr:=by simp [pair_eq_sup]
lemma pair_bot_right:
  pair A (⊥:Subobject Y)=A.push biprod.inl:=by simp [pair_eq_sup]
lemma pair_top_left:
  pair (⊤:Subobject X) B=B.pull biprod.snd:=by simp [pair]
lemma pair_top_right:
  pair A (⊤:Subobject Y)=A.pull biprod.fst:=by simp [pair]
lemma pair_top:pair (⊤:Subobject X) (⊤:Subobject Y)=⊤:=by simp [pair]
lemma pair_bot:pair (⊥:Subobject X) (⊥:Subobject Y)=⊥:=by simp [pair_eq_sup]
lemma pull_pair (f:Z ⟶ X) (g:W ⟶ Y):
  (pair A B).pull (biprod.map f g)=pair (A.pull f) (B.pull g):=by
 simp [pair,Subobject.pull_inf, ←Subobject.pull_comp]
lemma inf_axis_left:
  pair ⊤ ⊥⊓S=pair (S.pull biprod.inl) ⊥:=by
 rw [pair_bot_right,pair_bot_right,Subobject.push_pull,Subobject.push_top]
lemma sup_axis_left:
  pair ⊤ ⊥⊔S=pair ⊤ (S.push biprod.snd):=by
 rw [pair_top_left,pair_top_left,Subobject.pull_push,Subobject.pull_bot]
lemma inf_axis_right:
  pair ⊥ ⊤⊓S=pair ⊥ (S.pull biprod.inr):=by
 rw [pair_bot_left,pair_bot_left,Subobject.push_pull,Subobject.push_top]
lemma sup_axis_right:
  pair ⊥ ⊤⊔S=pair (S.push biprod.fst) ⊤:=by
 rw [pair_top_right,pair_top_right,Subobject.pull_push,Subobject.pull_bot]
variable (f:X ⟶ Y)
lemma graph_pull_left:(graphSub f).pull biprod.inl=kernelSubobject f:=by
 rw [FM.ext_iff]
 simp [graphSub_eq_kernel,graphProj]
lemma graph_pull_right:(graphSub f).pull biprod.inr=⊥:=by
 rw [FM.ext_iff]
 simp [graphSub_eq_kernel,graphProj]
lemma graph_push_left:(graphSub f).push biprod.fst=⊤:=by
 rw [graphSub_eq_image, ← Subobject.image_comp,graphIncl_fst]
 exact Subobject.image_eq_top_iff.mpr inferInstance
lemma graph_push_right:(graphSub f).push biprod.snd=imageSubobject f:=by
 rw [graphSub_eq_image, ← Subobject.image_comp,graphIncl_snd]
lemma graph_after (g:Y ⟶ Z):
  (graphSub f).push (biprod.map (𝟙 _) g)=graphSub (f ≫ g):=by
 rw [graphSub_eq_image, ← Subobject.image_comp,graphSub_eq_image]
 congr 1; ext <;> simp
lemma graph_before (g:Z ⟶ X):
  (graphSub f).pull (biprod.map g (𝟙 _))=graphSub (g ≫ f):=by
 rw [FM.ext_iff]
 simp [graphSub_eq_kernel,graphProj]
lemma graph_reverse (e:X ≅ Y):
  (graphSub e.hom).push (biprod.braiding _ _).hom=graphSub e.inv:=by
 have h:graphIncl e.hom ≫ (biprod.braiding _ _).hom=e.hom ≫ graphIncl e.inv:=by
  ext <;> simp
 rw [graphSub_eq_image, ← Subobject.image_comp,h,graphSub_eq_image]
 rw [Subobject.image_comp,Subobject.image_eq_top_iff.mpr inferInstance,Subobject.push_top]
lemma graph_zero:graphSub (0:X ⟶ Y)=pair ⊤ ⊥:=by
 rw [graphSub_eq_image,pair_bot_right,Subobject.push_top]
 congr 1; ext <;> simp
lemma shear_image:
  (pair ⊤ ⊥).push (Biprod.unipotentUpper f).hom=graphSub f:=by
 rw [pair_bot_right,Subobject.push_top, ← Subobject.image_comp,graphSub_eq_image]
 congr 1; ext <;> simp
lemma shear_inv_image:
  (pair ⊤ ⊥).push (Biprod.unipotentUpper f).inv=graphSub (-f):=by
 rw [pair_bot_right,Subobject.push_top, ← Subobject.image_comp,graphSub_eq_image]
 congr 1; ext <;> simp
lemma sup_graph (g:X ⟶ Y):
  pair A ⊤⊔graphSub g=⊤:=by
 have h:pair (⊥:Subobject X) (⊤:Subobject Y)≤pair A ⊤:=by
  rw [pair_bot_left,pair_eq_sup]
  exact le_sup_right
 refine top_le_iff.mp (le_trans ?_ (sup_le_sup_right h (graphSub g)))
 rw [sup_axis_right,graph_push_left,pair_top]
lemma inf_graph (g:X ⟶ Y):
  pair A ⊤⊓graphSub g=A.push (graphIncl g):=by
 have h:(pair A (⊤:Subobject Y)).pull (graphIncl g)=A:=by
  rw [pair_top_right, ← Subobject.pull_comp,graphIncl_fst,Subobject.pull_id]
 rw [graphSub_eq_image,inf_comm, ← Subobject.push_pull,h]
lemma joint (g:X ⊞ Y ⟶ Z):
  (pair (graphSub f) ⊤⊓graphSub g).push (biprod.associator _ _ _).hom =
  graphSub (biprod.lift f (graphIncl f ≫ g)):=by
 rw [inf_graph, ← Subobject.push_comp,graphSub_eq_image,
  ← Subobject.image_comp,graphSub_eq_image]
 congr 1; ext <;> simp
variable (k:X ⟶ Y ⊞ Z)
lemma project_push:
  ((graphSub k).push (biprod.associator _ _ _).inv).push biprod.fst =
  graphSub (k ≫ biprod.fst):=by
 rw [← Subobject.push_comp, ← graph_after]
 congr 2
 ext <;> simp
lemma project_pull:
  ((graphSub k).push (biprod.associator _ _ _).inv).pull biprod.inr=⊥:=by
 rw [← Iso.symm_hom,Subobject.push_iso, ← Subobject.pull_comp]
 rw [FM.ext_iff]
 simp [graphSub_eq_kernel,graphProj]
 exact fun x => ⟨fun h => by simpa using congrArg (ap biprod.snd) h,by rintro rfl; simp [biPair]⟩
lemma graph_snd:
  (graphSub (biprod.snd ≫ f)).push (biprod.associator Z X Y).hom =
  pair ⊤ (graphSub f):=by
 rw [Subobject.push_iso,pair_top_left,FM.ext_iff]
 simp [graphSub_eq_kernel,graphProj]
variable {R:Type*} [Category* R] [Preadditive R] [HasBinaryBiproducts R]
 (F:R ⥤ G) [F.Additive]
 {X' Y' Z' W':R}
 (i:X ⟶ F.obj X') (j:Y ⟶ F.obj Y')
 (r:Z ⟶ F.obj Z') (s:W ⟶ F.obj W')
noncomputable local instance projection1660L189p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
def pack:X ⊞ Y ⟶ F.obj (X' ⊞ Y'):=
 biprod.desc (i ≫ F.map biprod.inl) (j ≫ F.map biprod.inr)
lemma pack_eq:
  pack F i j=biprod.map i j ≫ (F.mapBiprod _ _).inv:=by
 rw [F.mapBiprod_inv]
 ext <;> simp [pack]
instance [Mono i] [Mono j]:Mono (pack F i j):=by
 rw [pack_eq]
 infer_instance
section
omit [F.Additive]
lemma push_pair_pack:
  (pair A B).push (pack F i j) =
   (A.push i).push (F.map biprod.inl)⊔(B.push j).push (F.map biprod.inr):=by
 simp [pair_eq_sup,Subobject.push_sup, ← Subobject.push_comp,pack]
lemma pack_swap:
  pack F i j ≫ F.map (biprod.braiding _ _).hom =
   (biprod.braiding _ _).hom ≫ pack F j i:=by
 ext <;> simp [pack, ← Functor.map_comp] <;> congr 2 <;> ext <;> simp
lemma pack_assoc:
  pack F (pack F i j) r ≫ F.map (biprod.associator _ _ _).hom =
   (biprod.associator _ _ _).hom ≫ pack F i (pack F j r):=by
 ext <;> simp [pack, ← Functor.map_comp] <;> congr 2 <;> ext <;> simp
lemma pack_map (f:X ⟶ Z) (g:Y ⟶ W) (f':X' ⟶ Z') (g':Y' ⟶ W')
  (hf:i ≫ F.map f'=f ≫ r) (hg:j ≫ F.map g'=g ≫ s):
  pack F i j ≫ F.map (biprod.map f' g') =
  biprod.map f g ≫ pack F r s:=by
 ext <;> simp [pack, ← Functor.map_comp]
 · rw [F.map_comp, ← Category.assoc,hf,Category.assoc]
 · rw [F.map_comp, ← Category.assoc,hg,Category.assoc]
end
lemma pack_shear:
  pack F i i ≫ F.map (Biprod.unipotentUpper (𝟙 _)).hom =
  (Biprod.unipotentUpper (𝟙 _)).hom ≫ pack F i i:=by
 ext <;> simp [pack, ← Functor.map_comp]
 all_goals
  symm; rw [← Category.assoc]; simp
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.P2.H
open SharedCat Functor.LaxMonoidal
variable {A:Arith} {X Y Z X' Y':A.C}
def orCut (U:Cut X) (V:Cut Y):=
 (tensorCut U (⊤:Cut Y))⊔(tensorCut (⊤:Cut X) V)
lemma orCut_mono {U U':Cut X} {V V':Cut Y} (hu:U≤U') (hv:V≤V'):
  orCut U V≤orCut U' V':=
 sup_le_sup (tensorCut_mono hu le_rfl) (tensorCut_mono le_rfl hv)
lemma orCut_sup_sup (U U':Cut X) (V V':Cut Y):
  orCut (U⊔U') (V⊔V')=orCut U V⊔orCut U' V':=by
 unfold orCut
 rw [sup_tensorCut,tensorCut_sup]
 ac_rfl
lemma orCut_sup_right (U:Cut X) (V V':Cut Y):
  orCut U (V⊔V')=orCut U V⊔orCut U V':=by
 rw [← orCut_sup_sup,sup_idem]
lemma size_orCut (U:Cut X) (V:Cut Y):
  size (orCut U V)=size U*mass Y+mass X*size V-size U*size V:=by
 have h:=size_inf_add_size_sup ((tensorCut U (⊤:Cut Y))) ((tensorCut (⊤:Cut X) V))
 rw [← tensorCut_eq_inf,size_tensorCut,size_tensorCut,size_tensorCut,
   size_cut_top,size_cut_top] at h
 unfold orCut
 exact eq_sub_of_add_eq' h
lemma orCut_inf_right (U:Cut X) (V V':Cut Y):
  orCut U (V⊓V')=orCut U V⊓orCut U V':=by
 refine eq_of_le_of_size_le (le_inf (orCut_mono le_rfl inf_le_left)
  (orCut_mono le_rfl inf_le_right)) (le_of_eq ?_)
 have h:=size_inf_add_size_sup (orCut U V) (orCut U V')
 rw [← orCut_sup_right,size_orCut,size_orCut,size_orCut] at h
 rw [size_orCut]
 linear_combination h-(mass X-size U)*size_inf_add_size_sup V V'
private lemma pull_μ_orCut (U:Cut X) (V:Cut Y):
  Subobject.pull (μ A.η X Y) (orCut U V)=U.tensor ⊤⊔(⊤:Cut X).tensor V:=by
 rw [orCut,tensorCut_eq_push,tensorCut_eq_push,
  ← Subobject.push_sup,Subobject.pull_push_of_mono]
lemma pullCut_orCut (f:X ⟶ X') (g:Y ⟶ Y') (U:Cut X') (V:Cut Y'):
  pullCut (f ⊗ₘ g) (orCut U V)=orCut (pullCut f U) (pullCut g V):=by
 apply Subobject.pull_injective (μ A.η X Y)
 rw [pullCut, ← Subobject.pull_comp, ← μ_natural,Subobject.pull_comp,
  pull_μ_orCut,pull_μ_orCut]
 have h:=Subobject.kernel_comp (A.η.map f ⊗ₘ A.η.map g) (U.proj ⊗ₘ V.proj)
 rw [tensorHom_comp_tensorHom,Subobject.kernel_tensor,Subobject.kernel_tensor,
  Subobject.kernel_comp,Subobject.kernel_comp,Subobject.kernel_proj,
  Subobject.kernel_proj] at h
 exact h.symm
end BSD.P2.H
end CurveBSD
end
namespace CurveBSD.BSD.P2
section
def ExpFamily {ι:Type*} (w:ι → ℕ) (f:ι → Qbar):Prop:=
 ∃ p:Pole,p.IsPin∧0≤p ∧
  ∀ (v:AbsPlace) (i:ι),v.abs (f i)≤Real.exp ((w i+1)*p (.inl v))
namespace ExpFamily
variable {ι κ:Type*} {w:ι → ℕ} {f g:ι → Qbar}
lemma congr (hf:ExpFamily w f) (h : ∀ i,f i=g i):ExpFamily w g:=
 funext h ▸ hf
lemma comp (hf:ExpFamily w f) (j:κ → ι):
  ExpFamily (fun i => w (j i)) (fun i => f (j i)):=by
 obtain ⟨p,h,hp,hb⟩:=hf
 exact ⟨p,h,hp,fun v i => hb v _⟩
lemma mono (hf:ExpFamily w f) {w':ι → ℕ} (h : ∀ i,w i≤w' i):
  ExpFamily w' f:=by
 obtain ⟨p,hp,h0,hb⟩:=hf
 exact ⟨p,hp,h0,fun v i => (hb v i).trans (Real.exp_le_exp.mpr
  (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (h i)) (h0 _)))⟩
lemma split [Finite κ] (c:ι → κ)
  (h : ∀ k,ExpFamily (fun i:{i // c i=k} => w i) (fun i => f i)):
  ExpFamily w f:=by
 let:=Fintype.ofFinite κ
 choose p hp h0 hb using h
 refine ⟨∑ k,p k,Pole.IsPin.sum (fun k _ => hp k),
  Finset.sum_nonneg (fun k _ => h0 k),fun v i => ?_⟩
 have hle:p (c i) ≤ ∑ k,p k:=
  Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ _)
 exact (hb (c i) v ⟨i,rfl⟩).trans (Real.exp_le_exp.mpr
  (mul_le_mul_of_nonneg_left (hle _) (by positivity)))
lemma choose [Finite κ] (c:ι → κ)
  {g:κ → ι → Qbar} (h : ∀ k,ExpFamily w (g k)):
  ExpFamily w (fun i => g (c i) i):=
 split c fun k => ((h k).comp Subtype.val).congr (fun i => by rw [i.property])
lemma mul (hf:ExpFamily w f) (hg:ExpFamily w g):
  ExpFamily w (fun i => f i*g i):=by
 obtain ⟨p,hp,hp0,hpb⟩:=hf
 obtain ⟨q,hq,hq0,hqb⟩:=hg
 refine ⟨p+q,hp.add hq,add_nonneg hp0 hq0,fun v i => ?_⟩
 rw [map_mul,Pole.add_apply,mul_add,Real.exp_add]
 exact mul_le_mul (hpb v i) (hqb v i) (v.abs.nonneg _) (Real.exp_pos _).le
lemma sum_exp {J:ι → Type*} [∀ i,Fintype (J i)] {f : ∀ i,J i → Qbar}
  {c:ℝ} (hc:0≤c)
  (hlen : ∀ i,Fintype.card (J i)≤Real.exp ((w i+1)*c))
  (h:ExpFamily (fun x:Sigma J => w x.1) (fun x => f x.1 x.2)):
  ExpFamily w (fun i => ∑ j,f i j):=by
 obtain ⟨p,hp,h0,hb⟩:=h
 refine ⟨c•Pole.H+p,(Pole.isPin_H.smul _).add hp, add_nonneg (smul_nonneg hc Pole.H_nonneg) h0,fun v i => ?_⟩

 rw [Pole.add_apply,Pole.smul_apply,Pole.H_inl]
 split_ifs with hv
 · rw [mul_one,mul_add,Real.exp_add]
   calc
    _≤_:=v.abs.sum_le _ _
    _ ≤ ∑ _j:J i,Real.exp ((w i+1)*p (.inl v)):=
     Finset.sum_le_sum (fun j _ => hb v ⟨i,j⟩)
    _≤_:=by simpa using
     mul_le_mul_of_nonneg_right (hlen i) (Real.exp_pos ((w i+1)*p (.inl v))).le
 · rw [mul_zero,zero_add]
   exact AbsPlace.abs_sum_le_of_not_isArch hv (Real.exp_pos _).le
    (fun j _ => hb v ⟨i,j⟩)
lemma sum {J:ι → Type*} [∀ i,Fintype (J i)] {f : ∀ i,J i → Qbar}
  (c:ℕ) (hlen : ∀ i,Fintype.card (J i)≤c*(w i+1))
  (h:ExpFamily (fun x:Sigma J => w x.1) (fun x => f x.1 x.2)):
  ExpFamily w (fun i => ∑ j,f i j):=by
 refine sum_exp (Nat.cast_nonneg c) (fun i => ?_) h
 rw [mul_comm]
 exact (show (Fintype.card (J i):ℝ)≤(c:ℝ)*(w i+1) by exact_mod_cast hlen i).trans
  (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))
end ExpFamily
open PowerSeries
def SeriesFamily {ι:Type*} (w:ι → ℕ) (f:ι → Qbar⟦X⟧):Prop:=
 ExpFamily (fun x:ι×ℕ => w x.1+x.2) (fun x => (f x.1).coeff x.2)
lemma seriesGrowth_iff (f:Qbar⟦X⟧):
  SeriesGrowth f ↔ ExpFamily id (fun i => f.coeff i):=Iff.rfl
namespace SeriesFamily
variable {ι κ:Type*} {w:ι → ℕ} {f g:ι → Qbar⟦X⟧}
lemma const {f:Qbar⟦X⟧} (hf:SeriesGrowth f):SeriesFamily w (fun _ => f):=
 (((seriesGrowth_iff _).mp hf).comp Prod.snd).mono (fun _ => Nat.le_add_left _ _)
lemma coeff (hf:SeriesFamily w f) (c:ι → ℕ):
  ExpFamily (fun i => w i+c i) (fun i => (f i).coeff (c i)):=
 ExpFamily.comp hf (fun i => (i,c i))
lemma comp (hf:SeriesFamily w f) (j:κ → ι):
  SeriesFamily (fun i => w (j i)) (fun i => f (j i)):=
 ExpFamily.comp hf (fun x:κ×ℕ => (j x.1,x.2))
lemma mono (hf:SeriesFamily w f) {w':ι → ℕ} (h : ∀ i,w i≤w' i):
  SeriesFamily w' f:=
 ExpFamily.mono hf (fun i => Nat.add_le_add_right (h i.1) i.2)
lemma choose [Finite κ] (c:ι → κ)
  {g:κ → ι → Qbar⟦X⟧} (h : ∀ k,SeriesFamily w (g k)):
  SeriesFamily w (fun i => g (c i) i):=
 ExpFamily.choose (fun x:ι×ℕ => c x.1) h
lemma mul (hf:SeriesFamily w f) (hg:SeriesFamily w g):
  SeriesFamily w (fun i => f i*g i):=by
 unfold SeriesFamily
 have e (x:ι×ℕ):(f x.1*g x.1).coeff x.2 =
   ∑ p:Finset.antidiagonal x.2,
    (f x.1).coeff p.1.1*(g x.1).coeff p.1.2:=by
  rw [coeff_mul, ← Finset.sum_coe_sort]
 simp_rw [e]
 let A:=Σ x:ι×ℕ,Finset.antidiagonal x.2
 refine ExpFamily.sum 1 (fun x => by simp) ?_
 apply ExpFamily.mul
 · refine ((hf.comp (fun i:A => i.1.1)).coeff (fun i => i.2.1.1)).mono ?_
   intro i
   have:=Finset.mem_antidiagonal.mp i.2.2
   omega
 · refine ((hg.comp (fun i:A => i.1.1)).coeff (fun i => i.2.1.2)).mono ?_
   intro i
   have:=Finset.mem_antidiagonal.mp i.2.2
   omega
private lemma geom (n:ℕ) (A:ℝ):
  ∑ i∈Finset.range n,Real.exp (A-(i+1))≤Real.exp A:=by
 induction n generalizing A with
 | zero => simp [(Real.exp_pos A).le]
 | succ n ih =>
   rw [Finset.sum_range_succ',Nat.cast_zero,zero_add]
   simp_rw [Nat.cast_add,Nat.cast_one,show ∀ i:ℝ,A-(i+1+1)=A-1-(i+1) from
    fun i => by ring]
   refine (add_le_add (ih _) le_rfl).trans ?_
   calc
    _≤Real.exp (A-1)*Real.exp 1:=by
     rw [← mul_two]
     gcongr
     simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    _=_:=by rw [← Real.exp_add,sub_add_cancel]
lemma powers {s:Qbar⟦X⟧} (hs:SeriesGrowth s):
  SeriesFamily id (fun n:ℕ => s^n):=by
 obtain ⟨p,hp,h0,hb⟩:=hs
 refine ⟨p+Pole.H,hp.add Pole.isPin_H,add_nonneg h0 Pole.H_nonneg,?_⟩
 rintro v ⟨n,j⟩
 let c:=(p+Pole.H) (.inl v)
 have hc:0≤c:=add_nonneg (h0 _) (Pole.H_nonneg _)
 change v.abs ((s^n).coeff j)≤Real.exp ((↑(n+j)+1)*c)
 rw [Nat.cast_add]
 induction n generalizing j with
 | zero =>
   apply le_trans _ (Real.one_le_exp (by positivity))
   rw [pow_zero,coeff_one]
   split_ifs <;> simp
 | succ n ih =>
   rw [pow_succ',coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l => s.coeff i*(s^n).coeff l)]
   let A:=((n.succ:ℝ)+j+1)*c
   have he (i:ℕ) (hi:i∈Finset.range j.succ):
     v.abs (s.coeff i*(s^n).coeff (j-i)) ≤
      Real.exp (A-(i+1)*Pole.H (.inl v)):=by
    rw [map_mul]
    refine (mul_le_mul (hb v _) (ih _) (v.abs.nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    apply Real.exp_le_exp.mpr
    unfold A c
    rw [Nat.cast_succ,Pole.add_apply]
    exact le_of_eq (by ring)
   simp_rw [Pole.H_inl] at he
   by_cases hv:v.IsArch
   · simp only [hv,ite_true,mul_one] at he
     exact (v.abs.sum_le _ _).trans ((Finset.sum_le_sum he).trans (geom _ A))
   · simp only [hv,ite_false,mul_zero,sub_zero] at he
     exact AbsPlace.abs_sum_le_of_not_isArch hv (Real.exp_pos _).le he
end SeriesFamily
end
section
open PowerSeries
lemma Pencil.exists_term_bound (P:Pencil) [P.IsArith] (x:P.Point):
  ∃ p:Pole,p.IsPin∧0≤p ∧
   ∀ (v:AbsPlace) (m:P.Mon) (n:ℕ),
    v.abs ((P.term x m).coeff n)≤Real.exp (((n:ℝ)+P.weight m+1)*p (.inl v)):=by
 have h:SeriesFamily P.weight (P.term x):=by
  unfold PencilData.term
  refine SeriesFamily.mul (.mul ?_ ?_) ?_
  · exact SeriesFamily.choose (fun m:P.Mon => m.gen) (g:=fun g _ => P.tGen x g)
     (fun g => SeriesFamily.const (Pencil.IsArith.growth_tGen _ g))
  · refine ((SeriesFamily.powers (Pencil.IsArith.growth_tX x)).comp
     (fun m:P.Mon => m.x)).mono ?_
    intro i
    simp [PencilData.weight]
    omega
  · refine ((SeriesFamily.powers (Pencil.IsArith.growth_tY x)).comp
     (fun m:P.Mon => m.y)).mono ?_
    intro i
    simp [PencilData.weight]
 obtain ⟨p,hp,h0,hb⟩:=h
 exact ⟨p,hp,h0,fun v m n => by rw [add_comm (n:ℝ), ← Nat.cast_add]; exact hb v (m,n)⟩
namespace SeriesGrowth
variable {s t:Qbar⟦X⟧}
end SeriesGrowth
end
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
variable {F L:Level}
lemma Pencil.AtLevel.times {P:Pencil} (hP:P.AtLevel F) (m n u):
  P.times m n u∈F.toIntermediateField:=by
 by_cases h:P.times m n u=0
 · rw [h]; exact zero_mem _
 obtain ⟨v,rfl⟩:=P.exists_shift_of_times_ne_zero h
 rw [P.times_shift]; exact hP ..
namespace Sec
variable {ι:Type} {P:ι → Pencil} {s t:Sec P}
def AtLevel (s:Sec P) (F:Level):Prop:=
 ∀ m,s.coeff m∈F.toIntermediateField
namespace AtLevel
lemma zero:(0:Sec P).AtLevel F:=by simp [AtLevel]
lemma single {m} {a} (ha:a∈F.toIntermediateField):(single P m a).AtLevel F:=by
 intro n
 rw [coeff_single]
 rcases eq_or_ne n m with rfl | h
 · simpa
 · rw [Finsupp.single_eq_of_ne h]; exact zero_mem _
lemma ofMon {m}:(ofMon P m).AtLevel F:=single (one_mem _)
lemma one:(1:Sec P).AtLevel F:=ofMon
lemma add (hs:s.AtLevel F) (ht:t.AtLevel F):(s+t).AtLevel F:=by
 intro m; simpa using add_mem (hs m) (ht m)
lemma sub (hs:s.AtLevel F) (ht:t.AtLevel F):(s-t).AtLevel F:=by
 intro m; simpa using sub_mem (hs m) (ht m)
lemma smul (hs:s.AtLevel F) {a} (ha:a∈F.toIntermediateField):
  ((a:Qbar)•s).AtLevel F:=by
 intro m; simpa using mul_mem ha (hs m)
lemma sum {I:Type*} {T:Finset I} {f:I → Sec P} (h : ∀ i∈T,(f i).AtLevel F):
  (∑ i∈T,f i).AtLevel F:=
 Finset.sum_induction f (·.AtLevel F) (fun _ _ => add) zero h
variable [Finite ι]
lemma tensor {v : ∀ i,(P i).Mon →₀ Qbar} (h : ∀ i m,v i m∈F.toIntermediateField):
  (tensor P v).AtLevel F:=by
 let:=Fintype.ofFinite ι
 intro m; rw [coeff_tensor]; exact prod_mem (fun i _ => h i _)
variable (hP : ∀ i,(P i).AtLevel F)
include hP
lemma mul (hs:s.AtLevel F) (ht:t.AtLevel F):(s*t).AtLevel F:=by
 rw [mul_def]
 exact sum fun m _ => sum fun n _ =>
  smul (tensor fun i => (hP i).times _ _) (mul_mem (hs m) (ht n))
lemma pow (hs:s.AtLevel F) (k:ℕ):(s^k).AtLevel F:=by
 induction k with
 | zero => rw [pow_zero]; exact one
 | succ k ih => rw [pow_succ]; exact ih.mul hP hs
end CurveBSD.BSD.P2.Sec.AtLevel
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil}
section
variable {s t:P.USec} {x:P.Point}
def ratio (P:Pencil) (s t:P.USec) (x:P.Point):Qbar:=
 P.uVal x s/P.uVal x t
def aim (P:Pencil) (t:P.USec) (x:P.Point):P.USec →ₗ[Qbar] P.USec where
 toFun s:=s-P.ratio s t x•t
 map_add':=by intros; rw [ratio,map_add,add_div,add_smul]; unfold ratio; abel
 map_smul':=by intros; rw [ratio,map_smul,smul_eq_mul,mul_div_assoc,mul_smul,← smul_sub]; rfl
lemma val_aim (hne:P.uVal x t≠0) (s:P.USec):P.uVal x (P.aim t x s)=0:=by
 simp [aim,ratio,div_mul_cancel₀ _ hne]
lemma aim_eq (h:P.uVal x s=0) (t:P.USec):P.aim t x s=s:=by simp [aim,ratio,h]
lemma At.aim {k} (hs:P.At k s) (ht:P.At k t) (x):P.At k (P.aim t x s):=
 hs.sub (ht.smul _)
structure Clear (P:Pencil) (s t:P.USec):Prop where
 left:P.At P.very s
 right:P.At P.very t
 sep (x:P.Point):P.uVal x t=0 → P.uVal x s≠0
lemma At.zero_val (hs:P.At P.very s) : ∃ x,P.uVal x s=0:=by
 by_cases ne:s=0
 · exact ⟨Classical.ofNonempty,by simp [ne]⟩
 obtain ⟨x,hx⟩:=hs.zeros_support_nonempty ne P.very_pos
 exact ⟨x,(hs.mem_zeros_iff ne x).mp hx⟩
namespace Clear
lemma duo (h:P.Clear s t):P.Duo P.very s t:=by
 obtain ⟨x,hx⟩:=h.left.zero_val
 obtain ⟨y,hy⟩:=h.right.zero_val
 exact ⟨le_rfl,h.left,h.right,fun he ↦ h.sep y hy (by rw [he,map_zero]),
  x,hx,fun he ↦ h.sep x he hx⟩
lemma sub (h:P.Clear s t) (z:Qbar):P.Clear (s-z•t) t:=
 ⟨h.duo.at_sub z,h.right,fun x hx ↦ by simpa [hx] using h.sep x hx⟩
lemma simple (h:P.Clear s t) (full:P.IsFull):
  ∀ᶠ z:Qbar in cofinite,P.Simple P.very (s-z•t):=
 h.duo.simple full (fun x hx ht ↦ (h.sep x ht hx).elim)
end Clear
open Finset
private lemma ground (F:Level) {p:Qbar → Prop} (h : ∀ᶠ z in cofinite,p z):
  ∃ z∈F.toIntermediateField,p z:=by
 have hinf:(↑F.toIntermediateField:Set Qbar).Infinite:=Set.infinite_coe_iff.mp (by infer_instance)
 by_contra! hc
 exact hinf ((eventually_cofinite.mp h).subset hc)
structure Palette (P:Pencil) (k:ℕ) (C:P.USec → Prop):Prop where
 start : ∃ s,P.At k s∧C s
 move {s t:P.USec}:P.At k s → P.At k t → C s → C t∨(∃ m,P.uMon m=t) →
  ∃ᶠ z:Qbar in cofinite,C (s-z•t)
variable {k:ℕ} {C:P.USec → Prop}
private lemma general (pal:P.Palette k C) {ι:Type} [Finite ι] (f:ι → P.USec →ₗ[Qbar] Qbar)
  (h : ∀ i, ∃ s,P.At k s∧f i s≠0):
  ∃ s,P.At k s∧C s ∧ ∀ i,f i s≠0:=by
 let:=Fintype.ofFinite ι
 suffices ∀ I:Finset ι, ∃ s,P.At k s∧C s ∧ ∀ i∈I,f i s≠0 by
  simpa using this univ
 intro I
 induction I using Finset.induction with
 | empty => obtain ⟨s,a⟩:=pal.start; exact ⟨s,a.1,a.2,by simp⟩
 | @insert i I _ ih =>
   obtain ⟨s,hs,hsF,hsI⟩:=ih
   obtain ⟨m,hm⟩ : ∃ m:P.HMon k,f i (P.uMon m.1)≠0:=by
    obtain ⟨s,hs,hne⟩:=h i
    by_contra! he
    exact hne (hs.zero _ he)
   have : ∀ᶠ z:Qbar in cofinite, ∀ j∈insert i I,f j (s-z•P.uMon m.1)≠0:=by
    refine (finite_toSet _).eventually_all.mpr fun j hj ↦ ?_
    simp only [map_sub,map_smul,smul_eq_mul]
    apply Duo.vary_ne
    rcases mem_insert.mp hj with rfl | hj
    · exact .inr hm
    exact .inl (hsI j hj)
   obtain ⟨z,hz,hzI⟩:=((pal.move hs (Grid.uMon_pure m) hsF (.inr ⟨_,rfl⟩)).and_eventually this).exists
   exact ⟨_,hs.sub ((Grid.uMon_pure m).smul z),hz,hzI⟩
private lemma vary_simple (full:P.IsFull) (le:P.very≤k)
  (hs:P.At k s) (ht:P.At k t)
  (hx:P.uVal x s=0) (hjet:P.uJet x 1 s≠0)
  (h : ∀ y∈s.zeros.support,y≠x → P.uVal y t≠0):
  ∀ᶠ z:Qbar in cofinite,P.Simple k (s-z•t):=by
 have ne:s≠0:=fun he ↦ hjet (by rw [he,map_zero])
 have mult:s.zeros x=1:=by
  exact_mod_cast (hs.zeros_eq ne x).trans ((P.order_one_iff ..).mpr ⟨hx,hjet⟩)
 obtain ⟨y,hy,hne⟩ : ∃ y∈s.zeros.support,y≠x:=by
  by_contra! bad
  have one:1<k*P.deg:=by have:=P.le_very.trans (Nat.mul_le_mul_right _ le); omega
  rw [← hs.zeros_sum ne,Finsupp.sum_eq_single x,mult] at one
  · exact (lt_irrefl _ one)
  · intro y hy hn; exact (hn (bad y (Finsupp.mem_support_iff.mpr hy))).elim
  · simp
 have d:P.Duo k s t:=⟨le,hs,ht,ne,y,(hs.mem_zeros_iff ne _).mp hy,h y hy hne⟩
 apply d.simple full
 intro y hy he
 by_cases hn:y=x
 · rwa [hn]
 exact (h y ((hs.mem_zeros_iff ne _).mpr hy) hn he).elim
lemma IsFull.numerator (full:P.IsFull) (le:P.very≤k)
  (pal:P.Palette k C) (S:Finset P.Point)
  (ht:P.At k t) (ne:t≠0) (htS : ∀ x∈S,P.uVal x t≠0):
  ∃ s,P.At k s∧(∀ x,P.uVal x t=0 → P.uVal x s≠0)∧C s ∧
   Set.InjOn (P.ratio s t) S ∧ ∀ x∈S,P.Simple k (P.aim t x s):=by
 let f:(S⊕t.zeros.support) → P.USec →ₗ[Qbar] Qbar:=
  Sum.elim (fun x ↦ P.uJet x 1 ∘ₗ P.aim t x) (fun x ↦ (P.uVal x).toLinearMap)
 have hf : ∀ i, ∃ s,P.At k s∧f i s≠0:=by
  rintro (x|x)
  · obtain ⟨s,hs,h0,h1⟩:=full.jet_at le x 0 1
    refine ⟨s,hs,?_⟩
    change P.uJet x 1 (P.aim t x s)≠0
    rw [aim_eq h0,h1]
    exact one_ne_zero
  · obtain ⟨s,hs,h0,_⟩:=full.jet_at le x 1 0
    exact ⟨s,hs,h0.symm ▸ one_ne_zero⟩
 obtain ⟨s,hs,hsF,hsf⟩:=general pal f hf
 let T (x):=((P.aim t x s).zeros.support∪S).erase x
 let g:((x:S)×T x) → P.USec →ₗ[Qbar] Qbar:=
  fun i ↦ (P.uVal i.2).toLinearMap ∘ₗ P.aim t i.1
 have hg : ∀ i, ∃ r,P.At k r∧g i r≠0:=by
  intro i
  obtain ⟨r,hr,h0,h1⟩:=full.separate_at le (mem_erase.mp i.2.property).1.symm 0 1
  refine ⟨r,hr,?_⟩
  change P.uVal i.2 (P.aim t i.1 r)≠0
  rw [aim_eq h0,h1]; exact one_ne_zero
 obtain ⟨r,hr,hrF,hrg⟩:=general pal g hg
 have simp : ∀ᶠ z:Qbar in cofinite, ∀ x∈S,P.Simple k (P.aim t x (s-z•r)):=by
  refine S.finite_toSet.eventually_all.mpr fun x hx ↦ ?_
  simp only [map_sub,map_smul]
  exact vary_simple full le (hs.aim ht x) (hr.aim ht x) (val_aim (htS x hx) s)
   (hsf (.inl ⟨x,hx⟩)) fun y hy hn ↦ hrg ⟨⟨x,hx⟩,y,mem_erase.mpr ⟨hn,mem_union_left _ hy⟩⟩
 have sep : ∀ᶠ z:Qbar in cofinite, ∀ y∈t.zeros.support,P.uVal y (s-z•r)≠0:=by
  refine (finite_toSet _).eventually_all.mpr fun y hy ↦ ?_
  simp only [map_sub,map_smul,smul_eq_mul]
  exact Duo.vary_ne (.inl (hsf (.inr ⟨y,hy⟩)))
 have avoid : ∀ᶠ z:Qbar in cofinite, ∀ i,g i (s-z•r)≠0:=by
  refine eventually_all.mpr fun i ↦ ?_
  simp only [map_sub,map_smul,smul_eq_mul]
  exact Duo.vary_ne (.inr (hrg i))
 obtain ⟨z,hz,A,H,I⟩:=
  ((pal.move hs hr hsF (.inl hrF)).and_eventually (avoid.and (sep.and simp))).exists
 refine ⟨_,hs.sub (hr.smul z),fun x hx ↦ H x ((ht.mem_zeros_iff ne x).mpr hx),hz,?_,I⟩
 intro x hx y hy eq
 by_contra different
 apply A ⟨⟨x,hx⟩,y,mem_erase.mpr ⟨Ne.symm different,mem_union_right _ hy⟩⟩
 change P.uVal y (_-P.ratio _ _ x•_)=_
 rw [eq]
 exact val_aim (htS y hy) _
end
open Finset
variable {x:P.Point}
def denominator (P:Pencil) (b:Qbar):=P.linearForm b^P.very
variable {F:Level} {S:Finset P.Point}
lemma denominator_ne (P:Pencil) (b):P.denominator b≠0:=
 pow_ne_zero _ (P.linearForm_ne_zero b)
lemma denominator_level (hF:P.AtLevel F) {b:Qbar} (hb:b∈F.toIntermediateField):
  (P.denominator b).AtLevel F:=
 Sec.AtLevel.pow (fun _ ↦ hF) (Sec.AtLevel.ofMon.sub (Sec.AtLevel.ofMon.smul hb)) _
structure Mirror (P:Pencil) (F:Level) (S:Finset P.Point) where
 b:Qbar
 s:P.USec
 clear:P.Clear s (P.denominator b)
 bF:b∈F.toIntermediateField
 sF:s.AtLevel F
 den : ∀ x∈S,P.uVal x (P.denominator b)≠0
 clean : ∀ x∈S,P.Simple P.very (P.aim (P.denominator b) x s)
lemma IsFull.mirror (full:P.IsFull) (F:Level) (S:Finset P.Point):
  Nonempty (P.Mirror F S):=by
 have den : ∀ᶠ b in cofinite, ∀ x∈S,P.uVal x (P.denominator b)≠0:=by
  refine S.finite_toSet.eventually_all.mpr fun x _ ↦ ?_
  filter_upwards [eventually_cofinite_ne (P.x0 x)] with b hb
  rw [denominator,map_pow]
  apply pow_ne_zero
  intro h
  exact hb (((P.order_linearForm_ne_zero b x).mp ((P.order_ne_zero_iff ..).mpr h)).2.symm)
 obtain ⟨b,hb,H⟩:=ground F den
 have pal:P.Palette P.very (fun s ↦ s.AtLevel F):=by
  refine ⟨⟨0,Sec.pure_zero _ _,Sec.AtLevel.zero⟩,fun {s t} _ _ hs ht bad ↦ ?_⟩
  have tF:t.AtLevel F:=ht.elim id fun ⟨_,e⟩ => e ▸ Sec.AtLevel.ofMon
  obtain ⟨z,hz,fail⟩:=ground F bad
  exact fail (hs.sub (tF.smul hz))
 have ht:=At.power_one (P.pure_linearForm b) P.very
 obtain ⟨s,hs,sep,hsF,-,clean⟩:=full.numerator le_rfl pal S ht (P.denominator_ne b) H
 exact ⟨⟨b,s,⟨hs,ht,sep⟩,hb,hsF,H,clean⟩⟩
namespace Mirror
variable (m:P.Mirror F S)
abbrev t:=P.denominator m.b
lemma tF (hF:P.AtLevel F):m.t.AtLevel F:=denominator_level hF m.bF
def z:=P.ratio m.s m.t
def form (u:Qbar):=m.s-u•m.t
lemma at_form (u):P.At P.very (m.form u):=m.clear.duo.at_sub u
lemma ne (u):m.form u≠0:=m.clear.duo.sub_ne u
lemma val_iff (u x):
  P.uVal x (m.form u)=0 ↔ P.uVal x m.t≠0∧m.z x=u:=by
 by_cases h:P.uVal x m.t=0
 · exact iff_of_false ((m.clear.sub u).sep x h) (fun he ↦ he.1 h)
 rw [form,map_sub,map_smul,smul_eq_mul,sub_eq_zero,and_iff_right h,z,ratio,div_eq_iff h]
lemma hits (hx:x∈S):P.uVal x (m.form (m.z x))=0:=
 (m.val_iff ..).mpr ⟨m.den x hx,rfl⟩
lemma simple_z (hx:x∈S):P.Simple P.very (m.form (m.z x)):=m.clean x hx
lemma simple (full:P.IsFull) : ∀ᶠ u in cofinite,P.Simple P.very (m.form u):=
 m.clear.simple full
end Mirror
end CurveBSD.BSD.P2.Pencil
end
section
open CurveBSD Filter
namespace CurveBSD.BSD.CAT
open CurveBSD
open Set Filter Filter Topology
end CAT
end BSD
section
open CurveBSD
open Set Filter Filter Topology
lemma DenseRange.exists_continuous_of_dist {ι X Y:Type*}
  [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y]
  {e:ι → X} (he:DenseRange e) (f:ι → Y) {K:ℝ}
  (h : ∀ i j,dist (f i) (f j)≤K * dist (e i) (e j)):
  ∃ g:X → Y,Continuous g ∧ ∀ i,g (e i)=f i:=by
 let:=PseudoMetricSpace.induced e ‹_›
 have hi:IsUniformInducing e:=⟨rfl⟩
 have hf:UniformContinuous f:=by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε/(|K|+1),by positivity,fun {i j} hij => (h i j).trans_lt ?_⟩
  change K * dist i j<ε
  rw [lt_div_iff₀' (by positivity)] at hij
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) dist_nonneg) hij
 exact ⟨_,(uniformContinuous_uniformly_extend hi he hf).continuous,
  uniformly_extend_of_ind hi he hf⟩
end
namespace BSD
namespace CAT
open CurveBSD
open Set Filter Filter Topology
def transverseFilter:Ultrafilter ℝ:=Ultrafilter.of atTop
lemma transverse_le:(transverseFilter:Filter ℝ)≤atTop:=Ultrafilter.of_le _
namespace Direction
variable {X:Type*} [MetricSpace X] (D:Direction X) (o:X)
def region:Set (UL transverseFilter (D.flow o)):=
 closure (range (fun p:ℝ×X => UL.mk _ _ (fun t => D.flow p.2 (t+p.1))))
lemma isClosed_region:IsClosed (D.region o):=isClosed_closure
instance:CompleteSpace (UL transverseFilter (D.flow o)):=by
 choose f hf using (fun t:ℝ => exists_nat_gt t)
 refine UL.complete ⟨f,tendsto_atTop.2 fun n => transverse_le ?_⟩
 filter_upwards [eventually_ge_atTop (n:ℝ)] with t ht
 exact_mod_cast ht.trans (hf t).le
instance:CompleteSpace (D.region o):=(D.isClosed_region o).isComplete.completeSpace_coe
def enterBack (a:ℝ) (x:X):D.region o:=
 ⟨_,subset_closure ⟨(a,x),rfl⟩⟩
lemma dense_enterBack:DenseRange (Function.uncurry (D.enterBack o)):=by
 intro p
 rw [closure_subtype, ← range_comp]
 exact p.property
lemma rep_enterBack (a:ℝ) (x:X):
  (D.enterBack o a x).val.Rep (fun t => D.flow x (t+a)):=by
 apply UL.Bd.rep
 refine ⟨|a| * D.speed+dist x o,transverse_le ?_⟩
 filter_upwards [eventually_ge_atTop (-a),eventually_ge_atTop (0:ℝ)] with t ha ht
 apply (dist_triangle _ (D.flow x t) _).trans
 rw [D.ray _ (by linarith) ht,add_sub_cancel_left]
 exact add_le_add le_rfl (D.short ..)
def enter (x:X):D.region o:=D.enterBack o 0 x
@[simp] theorem enterBack_zero (x:X):D.enterBack o 0 x=D.enter o x:=rfl
lemma rep_enter (x:X):(D.enter o x).val.Rep (D.flow x):=by
 simpa using D.rep_enterBack o 0 x
lemma zero_mem_region:0∈D.region o:=by
 rw [← (D.rep_enter o o).unique UL.rep_zero]
 exact (D.enter o o).property
instance:Zero (D.region o):=⟨⟨0,D.zero_mem_region o⟩⟩
@[simp] theorem val_zero:(0:D.region o).val=0:=rfl
@[simp] theorem enter_base:D.enter o o=0:=
 Subtype.ext ((D.rep_enter o o).unique UL.rep_zero)
lemma short_enterBack (a:ℝ) (x y:X):
  dist (D.enterBack o a x) (D.enterBack o a y)≤dist x y:=
 le_of_tendsto' ((D.rep_enterBack o a x).dist_lim (D.rep_enterBack o a y))
  (fun _ => D.short ..)
lemma short_enter (x y:X):
  dist (D.enter o x) (D.enter o y)≤dist x y:=
 D.short_enterBack o 0 x y
lemma line_enterBack (x:X) (a b:ℝ):
  dist (D.enterBack o a x) (D.enterBack o b x) = |a-b| * D.speed:=by
 apply tendsto_nhds_unique_of_eventuallyEq
  ((D.rep_enterBack o a x).dist_lim (D.rep_enterBack o b x))
  tendsto_const_nhds
 apply transverse_le
 filter_upwards [eventually_ge_atTop (-a),eventually_ge_atTop (-b)] with t ha hb
 rw [D.ray _ (by linarith) (by linarith),add_sub_add_left_eq_sub]
variable [CAT0 X]
lemma enterBack_flow (x:X) (a:ℝ) {t:ℝ} (ht:0≤t):
  D.enterBack o a (D.flow x t)=D.enterBack o (a+t) x:=by
 apply Subtype.ext
 exact (D.rep_enterBack o a _).unique ((D.rep_enterBack o (a+t) _).congr (transverse_le (by
  filter_upwards [eventually_ge_atTop (-a)] with s hs
  rw [← D.flow_add _ ht (by linarith), ← add_assoc,add_comm t])))
lemma enterBack_rebase (x:X) {a t:ℝ} (h:0≤t+a):
  D.enterBack o (-t) (D.flow x (t+a))=D.enterBack o a x:=by
 rw [D.enterBack_flow _ _ _ h,neg_add_cancel_left]
lemma dist_enterBack_le (x y:X) {a b t:ℝ} (h:0≤t+a) (h':0≤t+b):
  dist (D.enterBack o a x) (D.enterBack o b y) ≤
   dist (D.flow x (t+a)) (D.flow y (t+b)):=by
 rw [← D.enterBack_rebase _ _ h, ← D.enterBack_rebase _ _ h']
 exact D.short_enterBack ..
lemma dist_enterBack (x y:X) (a b:ℝ):
  Tendsto (fun t => dist (D.flow x (t+a)) (D.flow y (t+b))) atTop
   (𝓝 (dist (D.enterBack o a x) (D.enterBack o b y))):=by
 rw [tendsto_order]
 constructor
 · intro c hc
   filter_upwards [eventually_ge_atTop (-a),eventually_ge_atTop (-b)] with t ha hb
   exact hc.trans_le (D.dist_enterBack_le _ _ _ (by linarith) (by linarith))
 intro c hc
 have hd:=(D.rep_enterBack o a x).dist_lim (D.rep_enterBack o b y)
 obtain ⟨s,hs,ha,hb⟩:=((hd.eventually (gt_mem_nhds hc)).and
  (((eventually_ge_atTop (-a)).and (eventually_ge_atTop (-b))).filter_mono transverse_le)).exists
 filter_upwards [eventually_ge_atTop s] with t ht
 apply lt_of_le_of_lt _ hs
 rw [show t+a=s+a+(t-s) by ring,show t+b=s+b+(t-s) by ring,
  D.flow_add _ (by linarith) (sub_nonneg.mpr ht),
  D.flow_add _ (by linarith) (sub_nonneg.mpr ht)]
 exact D.short ..
lemma dist_enter (x y:X):
  Tendsto (fun t => dist (D.flow x t) (D.flow y t)) atTop
   (𝓝 (dist (D.enter o x) (D.enter o y))):=by
 simpa using D.dist_enterBack o x y 0 0
private lemma enter_mix_aux (x y:X) (a b:ℝ) {s:ℝ} (hs:s∈Icc 0 1):
  Tendsto (fun t => (D.enterBack o (-t) (mix s (D.flow x (t+a)) (D.flow y (t+b)))).val)
   atTop (𝓝 (mix s (D.enterBack o a x).val (D.enterBack o b y).val)):=by
 rw [Metric.tendsto_nhds]
 intro ε hε
 have hd:=(((D.dist_enterBack o x y a b).pow 2).sub
   (tendsto_const_nhds (x:= (dist (D.enterBack o a x) (D.enterBack o b y))^2))).const_mul (s*(1-s))
 rw [sub_self,mul_zero] at hd
 filter_upwards [hd.eventually (gt_mem_nhds (sq_pos_of_pos hε)),
  eventually_ge_atTop (-a),eventually_ge_atTop (-b)] with t hd ha hb
 apply lt_of_pow_lt_pow_left₀ 2 hε.le
 refine (dist_mix_sq_le hs ..).trans_lt (lt_of_le_of_lt ?_ hd)
 rw [← D.enterBack_rebase o x (show 0≤t+a by linarith),
  ← D.enterBack_rebase o y (show 0≤t+b by linarith)]
 rw [mul_sub _ (_^2)]
 apply sub_le_sub _ le_rfl
 rw [dist_comm]
 simp only [← Subtype.dist_eq]
 apply le_trans (add_le_add
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (D.short_enterBack ..) 2)
   (sub_nonneg.mpr hs.2))
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (D.short_enterBack ..) 2) hs.1))
 rw [dist_mix_left hs,dist_mix_right hs]
 exact le_of_eq (by ring)
instance:MixClosed (D.region o) where
 mix_mem {s} hs {x y} hx hy:=by
  suffices ∀ a b:D.region o,mix s a.val b.val∈D.region o from this ⟨_,hx⟩ ⟨_,hy⟩
  intro p q
  refine (D.dense_enterBack o).induction_on₂ ?_ ?_ p q
  · exact (D.isClosed_region o).preimage (by
     exact CurveBSD.Continuous.catMix continuous_const
      continuous_fst.subtype_val continuous_snd.subtype_val)
  rintro ⟨a,x⟩ ⟨b,y⟩
  apply (D.isClosed_region o).mem_of_tendsto (D.enter_mix_aux o x y a b hs)
  exact Eventually.of_forall fun _ => Subtype.property _
lemma exists_long:
  ∃ S:Splitter (D.region o),S.speed=D.speed ∧
   ∀ s a x,S.shift s (D.enterBack o a x)=D.enterBack o (s+a) x:=by
 have hd (s a b:ℝ) (x y:X):
   dist (D.enterBack o (s+a) x) (D.enterBack o (s+b) y) =
    dist (D.enterBack o a x) (D.enterBack o b y):=by
  apply tendsto_nhds_unique (D.dist_enterBack ..)
  simpa only [Function.comp_def,add_assoc,id_eq] using
   (D.dist_enterBack o x y a b).comp (tendsto_atTop_add_const_right _ s tendsto_id)
 have h (s:ℝ):=(D.dense_enterBack o).exists_continuous_of_dist (K:=1)
  (fun p => D.enterBack o (s+p.1) p.2) (fun p q => by rw [hd,one_mul]; rfl)
 choose sh cont he using h
 refine ⟨⟨sh,D.speed, ?_, ?_, ?_⟩,rfl,fun s a x => he s (a,x)⟩
 · intro p
   refine (D.dense_enterBack o).induction_on p (isClosed_eq (cont _) continuous_id') ?_
   intro i; rw [he,zero_add]; rfl
 · intro p s t
   refine (D.dense_enterBack o).induction_on p
    (isClosed_eq ((cont _).dist (cont _)) continuous_const) ?_
   intro i
   rw [he,he,D.line_enterBack,add_sub_add_right_eq_sub]
 · intro p q s
   refine (D.dense_enterBack o).induction_on₂ ?_ ?_ p q
   · apply isClosed_le <;> fun_prop
   intro i j
   rw [he,he,hd]
   exact le_rfl
def long:Splitter (D.region o):=(D.exists_long o).choose
@[simp] theorem long_speed:(D.long o).speed=D.speed:=
 (D.exists_long o).choose_spec.1
lemma long_shift_enterBack (s a:ℝ) (x:X):
  (D.long o).shift s (D.enterBack o a x)=D.enterBack o (s+a) x:=
 (D.exists_long o).choose_spec.2 s a x
lemma long_shift_enter (s:ℝ) (x:X):
  (D.long o).shift s (D.enter o x)=D.enterBack o s x:=by
 simpa using D.long_shift_enterBack o s 0 x
lemma enter_flow (x:X) {t:ℝ} (ht:0≤t):
  D.enter o (D.flow x t)=(D.long o).shift t (D.enter o x):=by
 rw [long_shift_enter, ← enterBack_zero,enterBack_flow _ _ _ _ ht,zero_add]
theorem rep_long_shift_zero {s : ℝ} (hs : 0 ≤ s) :
  ((D.long o).shift s 0).val.Rep (fun t => D.flow (D.flow o t) s):=by
 rw [← D.enter_base o,long_shift_enter]
 apply (D.rep_enterBack ..).congr
 apply transverse_le
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using D.flow_add o ht hs
lemma long_coord_lim {p:D.region o} {x:ℝ → X} (hx:p.val.Rep x):
  Tendsto (fun t => -D.bus (D.flow o t) (x t)) (transverseFilter:Filter ℝ)
   (𝓝 ((D.long o).coord 0 p)):=by
 apply Tendsto.neg
 refine bus_lim _ _ _ ?_ ?_
 · simp only [Splitter.dir_speed,long_speed]; exact tendsto_const_nhds
 intro s hs
 rw [Splitter.dir_flow _ _ hs]
 exact hx.dist_lim (D.rep_long_shift_zero o hs)
lemma long_coord_enter (x:X):
  (D.long o).coord 0 (D.enter o x) = -D.bus o x:=by
 apply tendsto_nhds_unique_of_eventuallyEq (D.long_coord_lim o (D.rep_enter o x))
  tendsto_const_nhds
 apply transverse_le
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 rw [← D.bus_sub o,bus_flow _ _ _ ht,bus_flow _ _ _ ht,bus_self]
 ring
omit [CAT0 X] in
lemma continuous_enter:Continuous (D.enter o):=by
 apply UniformContinuous.continuous
 rw [Metric.uniformContinuous_iff]
 exact fun ε h => ⟨ε,h,fun {_ _} h => (D.short_enter ..).trans_lt h⟩
lemma continuous_enterBack {ι:Type*} [TopologicalSpace ι]
  {a:ι → ℝ} {x:ι → X} (ha:Continuous a) (hx:Continuous x):
  Continuous (fun i => D.enterBack o (a i) (x i)):=by
 simp only [← long_shift_enter]
 exact CurveBSD.Continuous.splitShift (D.long o) ha ((D.continuous_enter o).comp hx)
lemma dist_enter_eq_of_zero (h:D.speed=0) (x y:X):
  dist (D.enter o x) (D.enter o y)=dist x y:=by
 have:=Nonempty.intro o
 obtain rfl:=D.speed_eq_zero.mp h
 exact tendsto_nhds_unique (Direction.dist_enter 0 o x y) tendsto_const_nhds
variable [Zero X] [IsCone X]
@[simp] theorem norm_enter (x:X):dist 0 (D.enter 0 x)=dist 0 x:=by
 rw [← D.enter_base]
 refine tendsto_nhds_unique (D.dist_enter ..) (tendsto_const_nhds.congr (fun t => ?_))
 rw [flow_eq_plus,flow_eq_plus,plus_zero_left,plus_comm,dist_plus]
lemma coord_enter_pair (x:X):
  (D.long 0).coord 0 (D.enter 0 x)=pair x D.point:=by
 rw [long_coord_enter,bus_eq_neg_pair,neg_neg]
private lemma ray_enter (x:X):
  Ray (fun s => D.enter 0 (scale s x)) (dist 0 x):=by
 intro s t hs ht
 apply le_antisymm ((D.short_enter ..).trans (ray_scale x hs ht).le)
 rw [← abs_of_nonneg (dist_nonneg (x:=0) (y:=x)), ← abs_mul,sub_mul,
  ← dist_zero_scale hs, ← dist_zero_scale ht, ← D.norm_enter (scale s x),
  ← D.norm_enter (scale t x)]
 rw [dist_comm 0,dist_comm 0]
 exact abs_dist_sub_le _ _ _
private lemma ray_enterBack (a:ℝ) (x:X):
  Ray (fun s => D.enterBack 0 (s*a) (scale s x)) (dist 0 (D.enterBack 0 a x)):=by
 intro s t hs ht
 apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
 simp only [← long_shift_enter]
 rw [Splitter.dist_shift_shift_sq, ← (D.long 0).coord_sub 0,coord_enter_pair,coord_enter_pair,
  pair_scale_left hs,pair_scale_left ht,ray_enter _ _ hs ht,mul_pow,sq_abs,mul_pow,sq_abs,
  Splitter.dist_shift_sq,coord_enter_pair,norm_enter]
 ring
private theorem dilation_enterBack {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) (x y : X) :
  dist (D.enterBack 0 (s*a) (scale s x)) (D.enterBack 0 (s*b) (scale s y)) =
   s*dist (D.enterBack 0 a x) (D.enterBack 0 b y):=by
 rcases hs.eq_or_lt with h|h
 · subst s; simp
 apply tendsto_nhds_unique_of_eventuallyEq
  ((D.dist_enterBack ..).comp (tendsto_id.const_mul_atTop h))
  ((D.dist_enterBack ..).const_mul s)
 filter_upwards [eventually_ge_atTop (-a),eventually_ge_atTop (-b)] with t ha hb
 simp only [Function.comp_apply,id_eq, ← mul_add,flow_eq_plus]
 rw [← dist_scale_scale hs,scale_plus,scale_plus,scale_scale hs (by linarith),
  scale_scale hs (by linarith)]
instance:IsCone (D.region 0):=by
 have hd (s:ℝ):=
  (D.dense_enterBack 0).exists_continuous_of_dist (K:=max s 0)
   (fun p => D.enterBack 0 (max s 0*p.1) (scale (max s 0) p.2))
   (fun p q => (D.dilation_enterBack (le_max_right s 0) ..).le)
 choose f cont he using hd
 have hf {s : ℝ} (hs : 0 ≤ s) (a x) :
   f s (D.enterBack 0 a x)=D.enterBack 0 (s*a) (scale s x):=by
  simpa [max_eq_left hs] using he s (a,x)
 constructor
 refine ⟨f, ?_, ?_, ?_, ?_⟩
 · intro p
   refine (D.dense_enterBack 0).induction_on p (isClosed_eq (cont _) continuous_const) ?_
   rintro ⟨a,x⟩; simpa using hf le_rfl a x (s:=0)
 · intro p
   refine (D.dense_enterBack 0).induction_on p (isClosed_eq (cont _) continuous_id) ?_
   rintro ⟨a,x⟩; simpa using hf zero_le_one a x
 · intro p s t hs ht
   refine (D.dense_enterBack 0).induction_on p ?_ ?_
   · apply isClosed_eq <;> fun_prop
   rintro ⟨a,x⟩
   simp only [Function.uncurry_apply_pair,hf hs,hf ht]
   exact D.ray_enterBack a x hs ht
 · intro s hs p q
   refine (D.dense_enterBack 0).induction_on₂ ?_ ?_ p q
   · apply isClosed_eq <;> fun_prop
   rintro ⟨a,x⟩ ⟨b,y⟩
   simp only [Function.uncurry_apply_pair,hf hs]
   exact D.dilation_enterBack hs ..
theorem scale_enterBack {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (x : X) :
  scale s (D.enterBack 0 a x)=D.enterBack 0 (s*a) (scale s x):=by
 simpa using ((D.ray_enterBack a x).eq_scale (by simp) hs).symm
lemma scale_enter (s:ℝ) (x:X):
  scale s (D.enter 0 x)=D.enter 0 (scale s x):=by
 simpa using D.scale_enterBack (le_max_right s 0) 0 x
end Direction
end CurveBSD.BSD.CAT
end
end
